module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Data
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Scope

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanAttached
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_sq sqNorm sqNorm_nonneg vsmul)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.TenDisk DiskCovering.N30.Lower.Classification.OneDeep
open scoped BigOperators Classical
noncomputable section

/-- The three probe families charge the same physical centres. When all
nonowners are inside the block, no price for an exterior nonowner is required. -/
theorem charged_radial {ρ : ℝ} (M : StrictModel ρ) {o s : ℕ} {allow : Bool}
    (profile : ∀ {u : ℝ}, 0≤u ∧ u≤4200 → ∃ F : Priced o s allow, F.span.Mem u)
    (hN : M.diagram.m≤o+(originalBlock M.root).card)
    (card : (originalBlock M.root).card=s+1)
    (complete : allow=false → interiorSites M.diagram.center⊆originalBlock M.root)
    (z : Fin M.diagram.m) (hz : z∈originalBlock M.root)
    (hshell : ∀ i∈originalBlock M.root, i≠z → 1-3*M.diagram.rho≤length (M.diagram.center i)) : False := by
  classical
  let D := M.diagram
  let Q := originalBlock M.root
  let S := Q.erase z
  let E := (Finset.univ : Finset (Fin D.m)) \ Q
  let O := unitBoundaryCells D.center
  have sCount : S.card=s := by
    change (Q.erase z).card=s
    rw [Finset.card_erase_of_mem hz]
    omega
  have eCount : E.card≤o := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q),Finset.card_univ,Fintype.card_fin]
    change M.diagram.m - (originalBlock M.root).card ≤ o
    omega
  have osub : O⊆E := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => (mem_interiorSites.mp (originalBlock_subset M.root h)) hi⟩
  have dis : Disjoint S E := by
    apply Finset.disjoint_left.mpr
    intro i hS hE
    exact (Finset.mem_sdiff.mp hE).2 (Finset.mem_erase.mp hS).2
  obtain ⟨q,t,ht,haxis⟩ := DiskCovering.N30.Lower.Classification.TenDisk.alignment (D.center z)
  let u := 45820*t
  have hlen : length (D.center z)=t := by
    unfold length
    rw [←q.sqNorm_apply (D.center z),haxis]
    simp [sqNorm,Real.sqrt_sq_eq_abs,abs_of_nonneg ht]
  have eccentric := eccentricity_radial M hshell
  rw [hlen] at eccentric
  norm_num [upperRadius,upperRadiusQ] at eccentric
  have hu : 0≤u ∧ u≤4200 := by dsimp [u]; constructor <;> linarith only [eccentric,ht]
  obtain ⟨F,hF⟩ := profile hu
  let C := centers M q
  have hprimary : C z = (u, 0) := by
    change vsmul 45820 (q.apply (D.center z)) = (u, 0)
    rw [haxis]
    simp [u, vsmul]
  have world (i : Fin D.m) : DiskCovering.N30.Lower.Classification.OneDeep.world.Mem (C i) := by
    apply DiskCovering.N30.Lower.Classification.OneDeep.world_mem
    rw [center_norm]
    nlinarith only [sq_nonneg D.rho,D.radial_wall i]
  have radial (i : Fin D.m) (v : Int) (hv : 0≤v)
      (hh : (v:ℝ)≤45820*length (D.center i)) : (v:ℝ)^2≤sqNorm (C i) := by
    have hs := pow_le_pow_left₀ (show (0:ℝ)≤v by exact_mod_cast hv) hh 2
    rwa [mul_pow,length_sq,←center_norm M q i] at hs
  let a (i : Fin D.m) := score u (C i) (rows F.inner)
  let b (i : Fin D.m) := score u (C i) (rows F.annulus)
  let c (i : Fin D.m) := score u (C i) (rows F.boundary)
  have avoids {ps : List Probe} (all : ps.all (missesPrimary F.span)=true)
      (v : Probe) (hv : v∈ps) {i : Fin D.m} (hi : sqDist (v.point u) (C i)≤10000^2) : i≠z := by
    intro he
    rw [he,hprimary] at hi
    exact (misses_sound hF ((List.all_eq_true.mp all) v hv)).not_ge hi
  have localMass : mass (rows F.inner)≤∑ i∈S,a i := by
    apply mass_le_scores
    intro v hv
    obtain ⟨i,hi,h⟩ := inner_cover M q (v.point u)
      (innerTarget_sound hF ((List.all_eq_true.mp F.inner_target) v hv))
    exact ⟨i,Finset.mem_erase.mpr ⟨avoids F.inner_misses v hv h,hi⟩,h⟩
  have fieldMass : mass (rows F.annulus)≤(∑ i∈S,b i)+∑ i∈E,b i := by
    rw [← Finset.sum_union dis]
    apply mass_le_scores
    intro v hv
    obtain ⟨i,h⟩ := field_cover M q (v.point u)
      (fieldTarget_sound hF ((List.all_eq_true.mp F.field_target) v hv))
    refine ⟨i,Finset.mem_union.mpr ?_,h⟩
    by_cases hi : i∈Q
    · exact Or.inl (Finset.mem_erase.mpr ⟨avoids F.field_misses v hv h,hi⟩)
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩)
  have outerMass : mass (rows F.boundary)≤∑ i∈O,c i := by
    apply mass_le_scores
    intro v hv
    obtain ⟨hl,hh⟩ := outerTarget_sound hF ((List.all_eq_true.mp F.boundary_target) v hv)
    exact boundary_cover M q (v.point u) hl hh
  have core (i : Fin D.m) (hi : i∈S) : a i+b i≤F.shellPrice := by
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hi
    have hfar := hshell i hm hn
    have hnorm := radial i 15820 (by decide) (by norm_num; linarith only [hfar,scaled_radius M])
    have h := check_sound (s:=F.span) (f:=F.inner++F.annulus)
      (fun j hj => (List.mem_append.mp hj).elim (F.inner_sound j) (F.annulus_sound j))
      34 (world i) hF hnorm F.shell_checked
    change score u (C i) (rows F.inner) + score u (C i) (rows F.annulus) ≤ F.shellPrice
    simpa only [rows, List.flatMap_append, DiskCovering.N30.Lower.Classification.OneDeep.score_append] using h
  have outside (i : Fin D.m) (hi : i∈O) : c i+b i≤F.otherPrice := by
    have hfar := boundary_center_far D.covering hi
    have hnorm := radial i 35820 (by decide) (by norm_num; linarith only [hfar,scaled_radius M])
    have h := check_sound (s:=F.span) (f:=F.boundary++F.annulus)
      (fun j hj => (List.mem_append.mp hj).elim (F.boundary_sound j) (F.annulus_sound j))
      34 (world i) hF hnorm F.outer_checked
    change score u (C i) (rows F.boundary) + score u (C i) (rows F.annulus) ≤ F.otherPrice
    simpa only [rows, List.flatMap_append, DiskCovering.N30.Lower.Classification.OneDeep.score_append] using h
  have extra (i : Fin D.m) (hi : i∈E\O) : b i≤F.otherPrice := by
    by_cases h : allow=true
    · exact check_sound F.annulus_sound 34 (world i) hF
        (show ((0:Int):ℝ)^2≤sqNorm (C i) by simpa using sqNorm_nonneg (C i)) (F.extra_checked h)
    · have off : allow=false := by cases allow <;> simp_all
      obtain ⟨hiE,hout⟩ := Finset.mem_sdiff.mp hi
      exact False.elim ((Finset.mem_sdiff.mp hiE).2 (complete off (mem_interiorSites.mpr hout)))
  have hcore := Finset.sum_le_sum (s:=S) core
  have ho := Finset.sum_le_sum (s:=O) outside
  have hE := Finset.sum_le_sum (s:=E\O) extra
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,sCount] at hcore
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at ho
  rw [Finset.sum_const,nsmul_eq_mul] at hE
  change (∑ i ∈ S, a i) + (∑ i ∈ S, b i) ≤ s * F.shellPrice at hcore
  change (∑ i ∈ O, c i) + (∑ i ∈ O, b i) ≤ O.card * F.otherPrice at ho
  change (∑ i ∈ E \ O, b i) ≤ (E \ O).card * F.otherPrice at hE
  have split := Finset.sum_sdiff (f:=b) osub
  have sizes : (E\O).card+O.card=E.card := by
    rw [Finset.card_sdiff_of_subset osub,Nat.sub_add_cancel (Finset.card_le_card osub)]
  have pay : (E\O).card*F.otherPrice+O.card*F.otherPrice≤o*F.otherPrice := by
    rw [← Nat.add_mul,sizes]
    exact Nat.mul_le_mul_right _ eCount
  have paid : (∑ i ∈ E, b i) + (∑ i ∈ O, c i) ≤ o * F.otherPrice := by
    rw [←split]
    omega
  have charged : mass (rows F.inner) + mass (rows F.annulus) + mass (rows F.boundary) ≤
      o * F.otherPrice + s * F.shellPrice := by
    omega
  exact F.total.not_ge charged

theorem charged {ρ : ℝ} (M : StrictModel ρ) {o s : ℕ} {allow : Bool}
    (profile : ∀ {u : ℝ}, 0≤u ∧ u≤4200 → ∃ F : Priced o s allow, F.span.Mem u)
    (hN : M.diagram.m≤o+(originalBlock M.root).card)
    (card : (originalBlock M.root).card=s+1)
    (complete : allow=false → interiorSites M.diagram.center⊆originalBlock M.root)
    (z : Fin M.diagram.m) (hz : z∈originalBlock M.root)
    (hshell : ∀ i∈originalBlock M.root, i≠z → i∈shellSites M.diagram.center) : False :=
  charged_radial M profile hN card complete z hz
    (fun i hi ne=>shell_far M.diagram.covering (hshell i hi ne))

/-- Ten shell sites and one deep site in an eleven-site original block.
Exterior sites may be arbitrary. -/
theorem exclude {ρ : ℝ} (M : StrictModel ρ) (hN : M.diagram.m≤30)
    (h11 : (originalBlock M.root).card=11) (z : Fin M.diagram.m)
    (hz : z∈originalBlock M.root)
    (hshell : ∀ i∈originalBlock M.root, i≠z → i∈shellSites M.diagram.center) : False :=
  charged M (o:=19) (s:=10) (allow:=true) exists_family (by omega) h11 (by intro h; cases h) z hz hshell

theorem ten_impossible {ρ : ℝ} (M : StrictModel ρ) (hN : M.diagram.m≤30)
    (h11 : (originalBlock M.root).card=11) (h : DiskCovering.N30.Lower.Classification.TwoFanAttachments.TenShell M) : False := by
  obtain ⟨z,hz,hm,_,_,_⟩ := h
  apply exclude M hN h11 z hm
  intro i hi hine
  by_contra hs
  have hdeep : i∈deepSites M.diagram.center :=
    Finset.mem_sdiff.mpr ⟨originalBlock_subset M.root hi,hs⟩
  rw [hz,Finset.mem_singleton] at hdeep
  exact hine hdeep

/-- Every eleven-site original block with at most three attachments reaches
one of the two residual long, zero-ear fans. -/
theorem eleven_long {ρ : ℝ} (M : StrictModel ρ) (hN : M.diagram.m≤30)
    (hB : M.diagram.B≤19) (h11 : (originalBlock M.root).card=11)
    (hthin : M.diagram.m<M.diagram.B+(originalBlock M.root).card+4) :
    DiskCovering.N30.Lower.Classification.TwoFanResidual.LongFans M :=
  (DiskCovering.N30.Lower.Classification.TwoFanAttachments.eleven M hB h11 hthin).resolve_right (ten_impossible M hN h11)

end
end DiskCovering.N30.Lower.Classification.TwoFanAttached
