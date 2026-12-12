module

public import DiskCovering.N30.Lower.Classification.OneDeep.Profiles

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_sq sqNorm sqNorm_scale unitDisk_iff vsmul)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.N30.Lower.Classification.TenDisk DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ}

theorem singleton_impossible (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (hB : D.B ≤ 19) {z : Fin D.m} (hz : deepSites D.center={z})
    (hS : (shellSites D.center).card ≤ 10) : False := by
  classical
  obtain ⟨q,t,ht,haxis⟩ := DiskCovering.N30.Lower.Classification.TenDisk.alignment (D.center z)
  have htlen : length (D.center z)=t := by
    have h := q.sqNorm_apply (D.center z)
    rw [haxis] at h
    unfold length
    rw [←h]
    simp [sqNorm,Real.sqrt_sq_eq_abs,abs_of_nonneg ht]
  let u := 45863*t
  have hecc := DiskCovering.N30.Lower.Classification.ProtectedCore.eccentricity D hU hz
  rw [htlen] at hecc
  have hu : 0≤u ∧ u≤4200 := by
    dsimp [u]
    norm_num [upperRadius,upperRadiusQ] at hecc
    constructor <;> linarith only [ht,hecc]
  obtain ⟨P,hP⟩ := exists_profile hu
  let C := fun i => vsmul 45863 (q.apply (D.center i))
  have hprimary : C z=(u,0) := by simp [C,u,haxis,vsmul]
  have hnorm (i : Fin D.m) : sqNorm (C i) = 45863^2*sqNorm (D.center i) := by
    simp only [C,sqNorm_scale,q.sqNorm_apply]
  have hworld (i : Fin D.m) : OneDeep.world.Mem (C i) := by
    apply OneDeep.world_mem
    rw [hnorm]
    nlinarith only [sq_nonneg D.rho,D.radial_wall i]
  have hr : 45863*D.rho ≤ 10000 := by
    norm_num [upperRadius,upperRadiusQ] at hU
    linarith
  have scaled (x : Point) (hx : sqNorm x ≤ 45863^2) :
      ∃ i, sqDist x (C i) ≤ 10000^2 := by
    let a := vsmul (1/45863) x
    have ha : inUnitDisk a := by
      rw [unitDisk_iff]
      dsimp only [a]
      rw [sqNorm_scale]
      linarith
    obtain ⟨i,hi⟩ := ((q.covers_apply D.center D.rho).mpr D.covering).2 a ha
    have hid : vsmul 45863 a=x := by dsimp [a,vsmul]; ext <;> ring
    have hnorm' := mul_le_mul_of_nonneg_left hi (sq_nonneg (45863:ℝ))
    rw [←sqDist_scale,hid] at hnorm'
    have hrSq : (45863 * D.rho)^2 ≤ (10000 : ℝ)^2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) D.radius_nonneg) hr 2
    exact ⟨i, hnorm'.trans (by simpa only [mul_pow] using hrSq)⟩
  let O := unitBoundaryCells D.center
  let S := shellSites D.center
  let ps := rows P.trees
  let g := fun i => score u (C i) ps
  have hresp : mass ps ≤ ∑ i ∈ O∪S, g i := by
    apply mass_le_scores
    intro v hv
    have htarget := (List.all_eq_true.mp P.target) v hv
    obtain ⟨i,hi⟩ := scaled (v.point u) (inside_sound hP htarget)
    refine ⟨i,?_,hi⟩
    by_contra hbad
    have hiv := not_or.mp (fun h : i∈O ∨ i∈S => hbad (Finset.mem_union.mpr h))
    have hdeep : i∈deepSites D.center := Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr hiv.1,hiv.2⟩
    rw [hz,Finset.mem_singleton] at hdeep
    subst i
    rw [hprimary] at hi
    exact (misses_sound hP ((List.all_eq_true.mp P.misses) v hv)).not_ge hi
  have hbound (i : Fin D.m) (v : Int) (hv : 0≤v)
      (hfar : (v:ℝ) ≤ 45863*length (D.center i)) : (v:ℝ)^2 ≤ sqNorm (C i) := by
    have hs := pow_le_pow_left₀ (show 0≤(v:ℝ) by exact_mod_cast hv) hfar 2
    rwa [mul_pow,length_sq,←hnorm] at hs
  have ho (i : Fin D.m) (hi : i∈O) : g i ≤ P.outer := by
    refine check_sound P.sound 34 (hworld i) hP ?_ P.outer_checked
    apply hbound i 35863 (by decide)
    have hf := boundary_center_far D.covering hi
    norm_num
    linarith only [hf,hr]
  have hs (i : Fin D.m) (hi : i∈S) : g i ≤ P.shell := by
    refine check_sound P.sound 34 (hworld i) hP ?_ P.shell_checked
    apply hbound i 15863 (by decide)
    have hf := shell_far D.covering hi
    norm_num
    linarith only [hf,hr]
  have hdis : Disjoint O S := Finset.disjoint_left.mpr fun i hi hsi =>
    (mem_interiorSites.mp (Finset.mem_filter.mp hsi).1) hi
  rw [Finset.sum_union hdis] at hresp
  have houter := Finset.sum_le_sum (s:=O) (fun i hi => ho i hi)
  have hshell := Finset.sum_le_sum (s:=S) (fun i hi => hs i hi)
  have hcard : O.card ≤ 19 := D.boundary.count_eq_boundary_card.symm.le.trans hB
  have a : (∑ i∈O, g i) ≤ 19*P.outer := by
    refine houter.trans ?_
    rw [Finset.sum_const, Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_right P.outer hcard
  have b : (∑ i∈S, g i) ≤ 10*P.shell := by
    refine hshell.trans ?_
    rw [Finset.sum_const, Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_right P.shell (show S.card ≤ 10 from hS)
  exact P.total.not_ge (hresp.trans (Nat.add_le_add a b))

theorem critical_nine (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (hN : D.m=D.B+11) (hB : D.B≤19) (root : InteriorVertex D.center)
    (horigin : VoronoiCell D.center root.val (0,0)) (hroot : root.val∉shellSites D.center) :
    originalBlock root=interiorSites D.center ∧
    ∃ P : Data D.center (originalBlock root), P.size=9 ∧
      (deepSites D.center).card=2 ∧
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock root)).card=11 ∧
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges D.center (originalBlock root)).card=21 ∧
      (∑ i : Fin P.size, DiskCovering.Geometry.Basic.SignedAngle.turn (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P i)
        (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P (finRotate P.size i)))=1 := by
  obtain ⟨hQ,P,hk,hf,he,hw⟩ := DiskCovering.N30.Lower.Classification.EightRim.critical D hU hN hB root horigin hroot
  have hc := DiskCovering.N30.Lower.Classification.ProtectedCore.card_of_rim D root hQ hN P
  have hsub : shellSites D.center ⊆ interiorSites D.center := Finset.filter_subset _ _
  have hsize : P.size = (shellSites D.center).card := by
    calc
      P.size = (originalBlock root ∩ shellSites D.center).card := P.size_eq_shell_card
      _ = _ := by rw [hQ, Finset.inter_eq_right.mpr hsub]
  rcases hk with hk | hk
  · exact ⟨hQ,P,hk,by omega,by omega,by omega,hw⟩
  · obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show (deepSites D.center).card=1 by omega)
    exact False.elim (singleton_impossible D hU hB hz (by omega))

end
end DiskCovering.N30.Lower.Classification.OneDeep
