module

public import DiskCovering.N30.Lower.Classification.NineRimChords
public import DiskCovering.Geometry.Circle.CircleDiskCapacity
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N30.Lower.Classification.NineRimChords
meta import DiskCovering.Geometry.Circle.CircleDiskCapacity
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.NineShellCaps
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_triangle radialProjection sqNorm sqNorm_eq_zero_iff vsmul vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover length_radialProjection length_vsmul_nonneg radialProjectionAt_rescale radialProjection_nonexpansive sqDist_swap sqDist_vsmul)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

def L : ℝ := 1-2*upperRadius
def u : ℝ := 0.3867
def proj (p : Point) : Point := radialProjection (vsmul (1/L) p)

theorem L_pos : 0<L := by norm_num [L,upperRadius,upperRadiusQ]
theorem u_pos : 0<u := by norm_num [u]
theorem radius_upper {r : ℝ} (hr : r<upperRadius) : r/L≤u := by
  apply (div_le_iff₀ L_pos).mpr
  exact hr.le.trans (by norm_num [L,u,upperRadius,upperRadiusQ])

theorem proj_distance {p q : Point} {r : ℝ} (hd : sqDist p q≤r^2) :
    sqDist (proj p) (proj q)≤(r/L)^2 := by
  have h := radialProjection_nonexpansive (vsmul (1/L) p) (vsmul (1/L) q)
  rw [sqDist_vsmul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans_eq (by ring))

theorem join_rods {p q c : Point} {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hp : sqDist p q≤a^2) (hq : sqDist q c≤b^2) : sqDist p c≤(a+b)^2 := by
  have hn := (length_vsub_triangle p q c).trans
    (add_le_add (length_le_radius_of_sqDist_le ha hp) (length_le_radius_of_sqDist_le hb hq))
  have hh := pow_le_pow_left₀ (length_nonneg _) hn 2
  simpa only [length_sq,sqNorm,vsub,sqDist] using hh

def Footprint (c : Point) (r W : ℝ) : Prop :=
  ∀ t, sqDist (boundaryPoint t) c≤r^2 → DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center c) W t

theorem cap_of_cos {c : Point} {r W H : ℝ} (hd : 0<length c) (hw : W∈Set.Icc (0:ℝ) 1)
    (hcos : Real.cos (Real.pi*W)≤H) (hq : 2*(length c)*H≤(length c)^2+1-r^2) :
    Footprint c r W := by
  have hw' : DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 r (length c)≤W := by
    have hrat : Real.cos (Real.pi*W) ≤ ((length c)^2+1^2-r^2)/(2*length c*1) := by
      apply hcos.trans
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [hq]
    have hh := Real.arccos_le_arccos hrat
    rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le hw.1)
      (by simpa using mul_le_mul_of_nonneg_left hw.2 Real.pi_pos.le)] at hh
    exact (div_le_iff₀ Real.pi_pos).mpr ((by simpa only [mul_comm Real.pi W] using hh))
  intro t ht
  have hx : sqDist (vsmul 1 (boundaryPoint t)) c ≤ r^2 := by simpa only [vsmul,one_mul,Prod.mk.eta] using ht
  obtain ⟨k,hk⟩ := DiskCovering.Geometry.Circle.CircleDiskCapacity.disk_footprint (by norm_num : (0:ℝ)<1) hd hx
  exact ⟨k,hk.trans (by linarith)⟩

theorem small_cap {c : Point} {r W H : ℝ} (hr0 : 0≤r) (hr : r<1) (hw : W∈Set.Icc (0:ℝ) 1)
    (hcos : Real.cos (Real.pi*W)≤H) (hc : H^2+r^2≤1) : Footprint c r W := by
  by_cases hd : 0<length c
  · exact cap_of_cos hd hw hcos (by nlinarith only [hc,sq_nonneg (length c-H)])
  intro t ht
  have hzlen := le_antisymm (le_of_not_gt hd) (length_nonneg c)
  have he : sqNorm c=0 := by rw [←length_sq,hzlen]; norm_num
  have hz := (sqNorm_eq_zero_iff c).mp he
  subst c
  have h1 : sqDist (boundaryPoint t) (0,0)=1 := by
    simpa only [sqDist,sub_zero,sqNorm] using boundaryPoint_sqNorm t
  have hrs := mul_pos (sub_pos.mpr hr) (show 0<1+r by linarith)
  exfalso
  nlinarith only [ht,h1,hrs]

theorem checked_cos {W H : ℚ} (hc : Exact.Interval.RationalTrig.checkCosTurn (W/2) (-1) H = true) :
    Real.cos (Real.pi*(W:ℝ))≤(H:ℝ) := by
  have h := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hc).2
  push_cast at h
  rwa [show 2*Real.pi*((W:ℝ)/2)=Real.pi*(W:ℝ) by ring] at h

theorem singleton_cap (c : Point) : Footprint c u 0.1265 := by
  apply small_cap u_pos.le (by norm_num [u]) (by constructor <;> norm_num) (H:=0.9221)
  · exact_mod_cast checked_cos (W:=0.1265) (H:=0.9221) (by native_decide)
  · norm_num [u]

theorem face_cap (c : Point) : Footprint c (2*u) 0.282 := by
  apply small_cap (r:=2*u) (by norm_num [u]) (by norm_num [u]) (by constructor <;> norm_num) (H:=0.633)
  · exact_mod_cast checked_cos (W:=0.282) (H:=0.633) (by native_decide)
  · norm_num [u]

theorem neighborhood_cap {c : Point} (hc : 1-u ≤ length c) : Footprint c (3*u) 0.493 := by
  have hd : 0.6133 ≤ length c := by unfold u at hc; linarith
  apply cap_of_cos (by linarith : 0<length c) (by constructor <;> norm_num) (H:=0.022)
  · exact_mod_cast checked_cos (W:=0.493) (H:=0.022) (by native_decide)
  · unfold u
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (show 0≤length c+0.6133-2*0.022 by linarith),hd]

/-- The large groups and the remaining singleton roles are charged exactly once. -/
theorem charge {n k : ℕ} (rest : Finset (Fin n)) (single : Fin n → Point)
    (group : Fin k → Point) {r W : ℝ} (hw : W∈Set.Icc (0:ℝ) 1)
    (hc : ∀ j, Footprint (group j) r W)
    (cov : ∀ t, (∃ i ∈ rest, sqDist (boundaryPoint t) (single i) ≤ u^2) ∨
      (∃ j, sqDist (boundaryPoint t) (group j) ≤ r^2)) :
    1 ≤ (k:ℝ)*W+(rest.card:ℝ)*0.1265 := by
  let ctr : Fin k ⊕ {i // i∈rest} → Point := Sum.elim group (fun i => single i.val)
  let cap : Fin k ⊕ {i // i∈rest} → ℝ := Sum.elim (fun _ => W) (fun _ => 0.1265)
  have hs := DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths (fun i => DiskCovering.Geometry.CentralPatch.DiskRayCone.center (ctr i)) cap
    (fun i => DiskCovering.Geometry.CentralPatch.DiskRayCone.center_mem _) (fun i => by
      cases i with
      | inl j => exact hw
      | inr j => exact (show (0.1265:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num))
    (fun t _ => by
      rcases cov t with ⟨i,hi,hd⟩ | ⟨j,hd⟩
      · exact ⟨Sum.inr ⟨i,hi⟩,singleton_cap _ _ hd⟩
      · exact ⟨Sum.inl j,hc j _ hd⟩)
  simpa [cap,Fintype.sum_sum_type,nsmul_eq_mul] using hs

variable {n : ℕ} {R : ℝ}

theorem cover (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius) (A : CutData D.center)
    (t : ℝ) : ∃ i∈A.blockShell, sqDist (boundaryPoint t) (proj (D.center i)) ≤ u^2 := by
  let : NeZero D.m := ⟨D.positive.ne'⟩
  have hquarter : D.rho < 1/4 := hU.trans (by norm_num [upperRadius,upperRadiusQ])
  obtain ⟨i,hi,hd⟩ := projected_circle_cover A D.covering L_pos
    (by norm_num [L,upperRadius,upperRadiusQ]) (by unfold L; linarith)
    (fun j hj => by linarith [shell_far D.covering hj]) (boundaryPoint t) (boundaryPoint_sqNorm t)
  rw [radialProjectionAt_rescale L_pos] at hd
  exact ⟨i,hi,hd.trans (pow_le_pow_left₀ (div_nonneg D.radius_nonneg L_pos.le) (radius_upper hU) 2)⟩

theorem proj_rod (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius) {p q : Point}
    (hd : sqDist p q≤D.rho^2) : sqDist (proj p) (proj q) ≤ u^2 :=
  (proj_distance hd).trans (pow_le_pow_left₀ (div_nonneg D.radius_nonneg L_pos.le) (radius_upper hU) 2)

theorem disjoint_faces (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius)
    (A : CutData D.center) (hk : A.blockShell.card=9) (f g : D.Face)
    (hf : f.val⊆A.blockShell) (hg : g.val⊆A.blockShell) : ¬ Disjoint f.val g.val := by
  classical
  intro hdis
  let rest := A.blockShell \ (f.val∪g.val)
  have hcard : rest.card=3 := by
    rw [show rest=A.blockShell \ (f.val∪g.val) from rfl,
      Finset.card_sdiff_of_subset (Finset.union_subset hf hg),
      Finset.card_union_of_disjoint hdis,hk,D.face_card f,D.face_card g]
  let group := fun j : Fin 2 => if j=0 then proj (D.witness f) else proj (D.witness g)
  have grow (F : D.Face) (i : Fin D.m) (hi : i∈F.val) (t : ℝ)
      (ht : sqDist (boundaryPoint t) (proj (D.center i)) ≤ u^2) :
      sqDist (boundaryPoint t) (proj (D.witness F)) ≤ (2*u)^2 := by
    have hrod := proj_rod D hU (D.witness_rods F hi)
    rw [sqDist_swap] at hrod
    simpa only [two_mul] using join_rods u_pos.le u_pos.le ht hrod
  have hbudget := charge rest (fun i => proj (D.center i)) group
    (show (0.282:ℝ)∈Set.Icc 0 1 by constructor <;> norm_num) (fun j => face_cap (group j))
    (fun t => by
      obtain ⟨i,hi,hd⟩ := cover D hU A t
      by_cases hif : i∈f.val
      · exact Or.inr ⟨0,by simpa [group] using grow f i hif t hd⟩
      by_cases hig : i∈g.val
      · exact Or.inr ⟨1,by simpa [group] using grow g i hig t hd⟩
      exact Or.inl ⟨i,Finset.mem_sdiff.mpr ⟨hi,fun h => (Finset.mem_union.mp h).elim hif hig⟩,hd⟩)
  rw [hcard] at hbudget
  norm_num at hbudget

def neighbors (D : RadialStrictVoronoiCover n R) (A : CutData D.center) (i : Fin D.m) :
    Finset (Fin D.m) := by
  classical
  exact A.blockShell.filter fun j => VoronoiAdjacent D.center i j

theorem shell_degree (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius)
    (A : CutData D.center) (hk : A.blockShell.card=9) {i : Fin D.m} (hi : i∈A.blockShell) :
    (neighbors D A i).card≤3 := by
  classical
  by_contra! hdeg
  let N := neighbors D A i
  let cluster := insert i N
  let rest := A.blockShell \ cluster
  have hnot : i∉N := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hsub : cluster⊆A.blockShell := Finset.insert_subset hi (Finset.filter_subset _ _)
  have hcard : rest.card ≤ 4 := by
    change (A.blockShell \ insert i N).card ≤ 4
    rw [Finset.card_sdiff_of_subset hsub,hk,Finset.card_insert_of_notMem hnot]
    change 3 < N.card at hdeg
    omega
  have hfar := shell_far D.covering (Finset.mem_inter.mp hi).2
  have hnum : (1-u)*L ≤ 1-3*upperRadius := by norm_num [u,L,upperRadius,upperRadiusQ]
  have hlen : 1-u ≤ length (proj (D.center i)) := by
    rw [proj,length_radialProjection,length_vsmul_nonneg _ _ (div_nonneg zero_le_one L_pos.le)]
    apply le_min
    · rw [one_div,mul_comm,←div_eq_mul_inv]
      exact (le_div_iff₀ L_pos).mpr (by linarith only [hnum,hfar,hU])
    · linarith only [u_pos]
  let group := fun _ : Fin 1 => proj (D.center i)
  have hbudget := charge rest (fun j => proj (D.center j)) group
    (show (0.493:ℝ)∈Set.Icc 0 1 by constructor <;> norm_num) (fun _ => neighborhood_cap hlen)
    (fun t => by
      obtain ⟨j,hj,hd⟩ := cover D hU A t
      by_cases hc : j∈cluster
      · refine Or.inr ⟨0,?_⟩
        rcases Finset.mem_insert.mp hc with hj' | hN
        · subst j
          exact hd.trans (by norm_num [u])
        · obtain ⟨_,p,hpi,hpj⟩ := (Finset.mem_filter.mp hN).2
          have h1 := proj_rod D hU (cell_distance_le D.covering hpj)
          have h2 := proj_rod D hU (cell_distance_le D.covering hpi)
          rw [sqDist_swap] at h1
          have hsum := join_rods u_pos.le u_pos.le h1 h2
          have hlast := join_rods u_pos.le (add_nonneg u_pos.le u_pos.le) hd hsum
          simpa only [show 3*u=u+(u+u) by ring] using hlast
      · exact Or.inl ⟨j,Finset.mem_sdiff.mpr ⟨hj,hc⟩,hd⟩)
  have hcard' : (rest.card : ℝ) ≤ 4 := by exact_mod_cast hcard
  norm_num at hbudget
  linarith only [hbudget,hcard']

end
end DiskCovering.N30.Lower.Classification.NineShellCaps
