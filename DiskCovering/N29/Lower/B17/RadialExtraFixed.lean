module

public import DiskCovering.N29.Lower.B17.RadialExtraDemand

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra
open Geometry.Radial (sqDist_vsmul)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm unitDisk_iff vsmul vsub)
open DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle B18.Classification.Eighteen Classification.Eighteen Classification.TenInnerRadial Geometry.Circle.HarmonicCircleMass Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

def rest (a : Fin 2) := Finset.univ.erase (deep a)
def scaledSite {n : Nat} (d : Fin n→Point) (l : Fin 29 ↪ Fin n) (j : Fin 29) := vsmul Q (d (l j))

/-- Any of the three fixed observation circles is covered after deleting the
one near site. The label bijection and the comparison contraction apply to the
original minimum; even a centre at the origin contributes no positive witness. -/
theorem fixed_demand {n : Nat} {d : Fin n→Point} {r : ℝ} (l : Fin 29 ↪ Fin n)
    (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (a : Fin 2)
    (near : length (pairAt d l a)≤E) {R : ℝ} (lo : 1+E<R) (hi : R≤Q) :
    Real.pi≤∑ j∈rest a,beta R (length (scaledSite d l j)) := by
  have larger : 29≤n := by simpa using Fintype.card_le_of_injective l l.injective
  obtain rfl : n=29 := by have := L.count_le;omega
  have onto : Function.Surjective l := Finite.surjective_of_injective l.injective
  let z := scaledSite d l
  let F := (rest a).filter fun j => 0<length (z j)
  have qp : 0<Q := by norm_num
  have rp : 0<R := by norm_num at lo;linarith
  have rad : Q*r≤1 := (mul_le_mul_of_nonneg_left hu qp.le).trans (by norm_num [Root.cap])
  have covers (p : Point) (hp : sqNorm p=R^2) : ∃ j : ↥F,sqDist p (z j.val)≤1^2 := by
    let y := vsmul (1/Q) p
    have ny : sqNorm y=(R/Q)^2 := by
      have sm : sqNorm y=(1/Q)^2*sqNorm p := by dsimp [y,vsmul,sqNorm];ring
      rw [sm,hp];ring
    have inside : inUnitDisk y := (unitDisk_iff y).mpr (ny.trans_le (by
      have := pow_le_pow_left₀ (div_nonneg rp.le qp.le) ((div_le_one qp).mpr hi) 2
      simpa using this))
    obtain ⟨index,dist⟩ := L.covering.2 y inside
    obtain ⟨j,rfl⟩ := onto index
    have back : p=vsmul Q y := by ext <;> dsimp [y,vsmul] <;> field_simp [qp.ne']
    have dist' : sqDist p (z j)≤1^2 := by
      change sqDist p (vsmul Q _)≤_
      rw [back,sqDist_vsmul]
      have h := mul_le_mul_of_nonneg_left dist (sq_nonneg Q)
      nlinarith only [h,pow_le_pow_left₀ (mul_nonneg qp.le L.covering.1) rad 2]
    have qlen : length p=R := (sq_eq_sq₀ (length_nonneg _) rp.le).mp ((length_sq _).trans hp)
    have triangle := length_vsub_triangle p (z j) (0,0)
    rw [length_vsub_zero,length_vsub_zero,qlen] at triangle
    have nearRod := length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤1) dist'
    have gt : E<length (z j) := by linarith only [lo,triangle,nearRod]
    have non : j≠deep a := by
      rintro rfl
      exact (not_lt_of_ge near) gt
    exact ⟨⟨j,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨non,Finset.mem_univ _⟩,(by norm_num : (0:ℝ)<E).trans gt⟩⟩,dist'⟩
  have h := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths (fun j : ↥F => z j.val) R 1 rp
    (fun j => (Finset.mem_filter.mp j.property).2) covers
  have sub : Real.pi≤∑ j∈F,beta R (length (z j)) := by
    have mass := mul_le_mul_of_nonneg_right h Real.pi_pos.le
    simp only [one_mul,Finset.sum_mul] at mass
    rw [←Finset.sum_coe_sort]
    exact mass
  apply sub.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro j _ _
  exact mul_nonneg (div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le) Real.pi_pos.le

noncomputable def harmonic (z x : Point) := capMass linear quad (length z) (length (vsub z x)) (sqNorm x)
noncomputable def rimMass (t : ℝ) := (rimWeight:ℝ)*beta Q t
def demand : ℚ := lam+weight 0+weight 1+rimWeight

theorem rim_demand {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) :
    Real.pi≤∑ j : Fin 17,beta Q (length (scaledSite d T.label (site j.val))) := by
  let z (j : Fin 17) := scaledSite d T.label (site j.val)
  let F := Finset.univ.filter fun j : Fin 17 => 0<length (z j)
  have qp : 0<Q := by norm_num
  have rad : Q*r≤1 := (mul_le_mul_of_nonneg_left hu qp.le).trans (by norm_num [Root.cap])
  have covers (p : Point) (hp : sqNorm p=Q^2) : ∃ j : ↥F,sqDist p (z j.val)≤1^2 := by
    let y := vsmul (1/Q) p
    have edge : sqNorm y=1 := by
      rw [show sqNorm y=(1/Q)^2*sqNorm p by dsimp [y,vsmul,sqNorm];ring,hp]
      norm_num
    obtain ⟨index,member,least⟩ := positive_owner_at_boundary L (⟨y,edge⟩ : Rim)
    obtain ⟨c,cd⟩ := L.covering.2 y ((unitDisk_iff _).mpr edge.le)
    rw [←T.order.2.1] at member
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp member
    have rod : sqDist y (d (T.label (site j.val)))≤r^2 := (least c).trans cd
    have back : p=vsmul Q y := by ext <;> dsimp [y,vsmul] <;> field_simp [qp.ne']
    have dist : sqDist p (z j)≤1^2 := by
      change sqDist p (vsmul Q _)≤_
      rw [back,sqDist_vsmul]
      have charge := mul_le_mul_of_nonneg_left rod (sq_nonneg Q)
      nlinarith only [charge,pow_le_pow_left₀ (mul_nonneg qp.le L.covering.1) rad 2]
    have len := (sq_eq_sq₀ (length_nonneg p) qp.le).mp ((length_sq _).trans hp)
    have tri := length_vsub_triangle p (z j) (0,0)
    rw [length_vsub_zero,length_vsub_zero,len] at tri
    have near := length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤1) dist
    have pos : 0<length (z j) := by norm_num at tri;linarith
    exact ⟨⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩⟩,dist⟩
  have raw := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths (fun j : ↥F => z j.val) Q 1 qp
    (fun j => (Finset.mem_filter.mp j.property).2) covers
  have sub : Real.pi≤∑ j∈F,beta Q (length (z j)) := by
    have mass := mul_le_mul_of_nonneg_right raw Real.pi_pos.le
    simp only [one_mul,Finset.sum_mul] at mass
    rw [←Finset.sum_coe_sort]
    exact mass
  apply sub.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro j _ _
  exact mul_nonneg (div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le) Real.pi_pos.le

/-- All three fixed circles and the translated harmonic circle refer to one
placement. Exactly six graph-labelled neighbours pay the moving density. -/
theorem original_budget {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) {i : Nat}
    (special : Fan.B17Unit22.FanFine.isRadial T.word i=true) (a : Fin 2) (near : length (pairAt d T.label a)≤E) :
    let z := scaledSite d T.label
    (demand:ℝ)*Real.pi≤(∑ j∈rest a,fixedMass (length (z j)))+(∑ j : Fin 17,rimMass (length (z (site j.val))))+
      ∑ j∈marked a,(lam:ℝ)*harmonic (z j) (z (deep a)) := by
  let z := scaledSite d T.label
  have circle (k : Fin 2) := fixed_demand T.label L hu a near (R:=(radius k:ℝ))
    (by fin_cases k <;> norm_num [radius]) (by fin_cases k <;> norm_num [radius])
  have positive : ∀ k : Fin 2,(0:ℝ)≤weight k := by intro k;fin_cases k <;> norm_num [weight]
  have x := mul_le_mul_of_nonneg_left (circle 0) (positive 0)
  have y := mul_le_mul_of_nonneg_left (circle 1) (positive 1)
  have f := mul_le_mul_of_nonneg_left (rim_demand T L hu)
    (show 0≤(rimWeight:ℝ) by norm_num [rimWeight])
  have h := mul_le_mul_of_nonneg_left (moving_demand T L hu special a near) (show (0:ℝ)≤lam by norm_num [lam])
  change (demand:ℝ)*Real.pi≤(∑ j∈rest a,fixedMass (length (z j)))+(∑ j : Fin 17,rimMass (length (z (site j.val))))+
      ∑ j∈marked a,(lam:ℝ)*harmonic (z j) (z (deep a))
  simp only [Finset.mul_sum] at x y f h
  unfold fixedMass rimMass harmonic demand;push_cast
  simp only [Fin.sum_univ_two,Finset.sum_add_distrib]
  dsimp only [z,scaledSite]
  dsimp only [scaledSite] at x y f
  linarith only [x,y,f,h]

end
end DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra
