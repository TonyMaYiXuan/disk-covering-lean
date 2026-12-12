module

public import DiskCovering.Geometry.Basic.PlaneTriangleTopology

@[expose] public section

/-!
A finite set of exceptional vertices cannot separate an open planar disk.
For the application we do not assume this as a topological black box:
finite line avoidance selects a segment from an interior open set to any
putative exterior open set, missing all exceptional vertices.
-/

namespace DiskCovering.Geometry.Basic.PlaneTriangleTopology
open DiskCovering.Geometry.Rod (orient orient_first orient_second)

open scoped Classical
noncomputable section

theorem exists_avoiding_curves_in_open (curves : Finset PerturbationCurve)
    {V : Set Point} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ p ∈ V, ∀ curve ∈ curves, ¬curve.contains p := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hV z hz
  obtain ⟨p,hx,hy,havoid⟩ := exists_point_avoiding_finite_perturbation_curves curves
    (xlo := z.1-ε) (xhi := z.1+ε) (ylo := z.2-ε) (yhi := z.2+ε)
    (by linarith) (by linarith)
  refine ⟨p,hball ?_,havoid⟩
  change dist p z < ε
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
  exact ⟨abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩,
    abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩⟩

def lineThrough (a b : Point) (hab : a ≠ b) : PerturbationCurve :=
  .line (a.2-b.2) (b.1-a.1) (a.1*b.2-a.2*b.1) (by
    by_cases hx : a.1 = b.1
    · left
      intro hy
      apply hab
      exact Prod.ext hx (sub_eq_zero.mp hy)
    · right
      intro hz
      exact hx (sub_eq_zero.mp hz).symm)

theorem lineThrough_contains_iff (a b p : Point) (hab : a ≠ b) :
    (lineThrough a b hab).contains p ↔ orient a b p = 0 := by
  change (a.2-b.2)*p.1+(b.1-a.1)*p.2+(a.1*b.2-a.2*b.1) = 0 ↔ _
  have he : (a.2-b.2)*p.1+(b.1-a.1)*p.2+(a.1*b.2-a.2*b.1) =
      orient a b p := by unfold orient cross vsub; ring
  rw [he]

theorem exists_point_not_sites_in_open {ι : Type*} [Fintype ι]
    (sites : ι → Point) {V : Set Point} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ p ∈ V, ∀ i, p ≠ sites i := by
  let curves := Finset.univ.image (fun i => DiskCovering.Geometry.Basic.PerturbationCurve.circle (sites i) 0)
  obtain ⟨p,hp,havoid⟩ := exists_avoiding_curves_in_open curves hV hne
  refine ⟨p,hp,?_⟩
  intro i he
  apply havoid (DiskCovering.Geometry.Basic.PerturbationCurve.circle (sites i) 0)
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  simp [DiskCovering.Geometry.Basic.PerturbationCurve.contains,he]

theorem exists_point_avoiding_site_lines {ι : Type*} [Fintype ι]
    (sites : ι → Point) (y : Point) (hy : ∀ i, y ≠ sites i)
    {V : Set Point} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ p ∈ V, ∀ i, orient y (sites i) p ≠ 0 := by
  let curves := Finset.univ.image (fun i => lineThrough y (sites i) (hy i))
  obtain ⟨p,hp,havoid⟩ := exists_avoiding_curves_in_open curves hV hne
  refine ⟨p,hp,?_⟩
  intro i hz
  exact havoid (lineThrough y (sites i) (hy i))
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    ((lineThrough_contains_iff y (sites i) p (hy i)).mpr hz)

theorem blend_avoids_sites {ι : Type*} (sites : ι → Point)
    {x y : Point} (hy : ∀ i, y ≠ sites i)
    (hx : ∀ i, orient y (sites i) x ≠ 0) (t : ℝ) :
    ∀ i, blend t x y ≠ sites i := by
  intro i he
  have hz : t * orient y (sites i) x = 0 := by
    have hor := congrArg (orient y (sites i)) he
    simpa only [orient_blend,orient_first,orient_second,mul_zero,add_zero] using hor
  have ht : t = 0 := (mul_eq_zero.mp hz).resolve_right (hx i)
  exact hy i (by simpa [ht,blend] using he)

theorem blend_sqNorm_lt {x y : Point} {M t : ℝ}
    (hx : sqNorm x < M) (hy : sqNorm y < M) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    sqNorm (blend t x y) < M := by
  have hgap : 0 < t*(M-sqNorm x)+(1-t)*(M-sqNorm y) := by
    by_cases htpos : 0 < t
    · exact add_pos_of_pos_of_nonneg (mul_pos htpos (sub_pos.mpr hx))
        (mul_nonneg (sub_nonneg.mpr ht1) (sub_pos.mpr hy).le)
    · have hz : t = 0 := le_antisymm (le_of_not_gt htpos) ht
      simpa [hz] using sub_pos.mpr hy
  have hd : 0 ≤ t*(1-t)*sqDist x y := mul_nonneg
    (mul_nonneg ht (sub_nonneg.mpr ht1)) (sqNorm_nonneg (vsub x y))
  rw [blend_sqNorm]
  nlinarith only [hgap,hd]

/-- A finite set of sites cannot separate a convex open planar set into an
interior and an exterior open portion.  The only geometric input is that
segments stay in the chosen open set. -/
theorem open_convex_subset_of_frontier_avoids {ι : Type*} [Fintype ι]
    (sites : ι → Point) {K D : Set Point} (hK : IsClosed K) (hD : IsOpen D)
    (hblend : ∀ x ∈ D, ∀ y ∈ D, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → blend t x y ∈ D)
    (hseed : (interior K ∩ D).Nonempty)
    (hfront : ∀ p ∈ frontier K, (∀ i, p ≠ sites i) → p ∉ D) : D ⊆ K := by
  intro z hz
  by_contra hzK
  obtain ⟨y,hy,hySites⟩ := exists_point_not_sites_in_open sites
    (hK.isOpen_compl.inter hD) ⟨z,hzK,hz⟩
  obtain ⟨x,hx,hxLines⟩ := exists_point_avoiding_site_lines sites y hySites
    (isOpen_interior.inter hD) hseed
  let S : Set Point := (fun t : ℝ => blend t x y) '' Set.Icc 0 1
  have hS : IsPreconnected S :=
    isPreconnected_Icc.image (fun t : ℝ => blend t x y) (by fun_prop [blend])
  have hcover : S ⊆ interior K ∪ Kᶜ := by
    rintro p ⟨t,ht,rfl⟩
    by_cases hpK : blend t x y ∈ K
    · left
      by_contra hpint
      have hpf : blend t x y ∈ frontier K :=
        ⟨by rwa [hK.closure_eq],hpint⟩
      exact hfront _ hpf (blend_avoids_sites sites hySites hxLines t)
        (hblend x hx.2 y hy.2 t ht.1 ht.2)
    · exact Or.inr hpK
  have hxS : x ∈ S := ⟨1,by norm_num,by simp [blend]⟩
  have hyS : y ∈ S := ⟨0,by norm_num,by simp [blend]⟩
  obtain ⟨p,hp⟩ := hS (interior K) Kᶜ isOpen_interior hK.isOpen_compl
    hcover ⟨x,hxS,hx.1⟩ ⟨y,hyS,hy.1⟩
  exact hp.2.2 (interior_subset hp.2.1)

/-- A closed planar set with a nonempty interior portion in an open disk
contains that entire disk if every non-site frontier point is outside it.
Only the finite site set is exceptional; no smoothness or polygon premise
is assumed. -/
theorem disk_subset_of_frontier_barrier {ι : Type*} [Fintype ι]
    (sites : ι → Point) {K : Set Point} {M : ℝ} (hK : IsClosed K)
    (hseed : (interior K ∩ {p | sqNorm p < M}).Nonempty)
    (hfront : ∀ p ∈ frontier K, (∀ i, p ≠ sites i) → M ≤ sqNorm p) :
    {p | sqNorm p < M} ⊆ K := by
  apply open_convex_subset_of_frontier_avoids sites hK
    (isOpen_lt (by fun_prop [sqNorm]) continuous_const)
    (fun _ hx _ hy _ ht ht1 => blend_sqNorm_lt hx hy ht ht1) hseed
  exact fun p hp hn hsmall => not_lt_of_ge (hfront p hp hn) hsmall

end
end DiskCovering.Geometry.Basic.PlaneTriangleTopology
