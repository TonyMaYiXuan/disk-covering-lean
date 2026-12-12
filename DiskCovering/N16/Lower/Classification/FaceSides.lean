module

public import DiskCovering.N16.Lower.Classification.Edge

@[expose] public section

/-! Opposite-side geometry for two actual Voronoi faces sharing a pair.
The proof is local: it uses the nearest-site inequalities at the two
vertices and an exact two-dimensional determinant identity. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular cross dot sqDist_pos sqNorm vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

private theorem sqDist_difference_change (p q a b : Point) :
    (sqDist q b - sqDist q a) - (sqDist p b - sqDist p a) =
      -2 * dot (vsub b a) (vsub q p) := by
  dsimp [sqDist, dot, vsub]
  ring

private theorem cross_dot_product_identity (e a d : Point) :
    cross e a * cross e d = sqNorm e * dot a d - dot e a * dot e d := by
  dsimp [cross, sqNorm, dot]
  ring

/-- If a nearest site ties another site, the second site is also an owner at
the very same point. -/
theorem voronoi_owner_of_equal_distance {m : ℕ} {centers : Fin m → Point}
    {i j : Fin m} {p : Point} (hi : VoronoiCell centers i p)
    (hij : sqDist p (centers i) = sqDist p (centers j)) :
    VoronoiCell centers j p := by
  refine ⟨hi.1, ?_⟩
  intro k
  rw [← hij]
  exact hi.2 k

/-- A non-owner is strictly farther than any owner at the same point. -/
theorem voronoi_strictly_farther_of_not_owner {m : ℕ}
    {centers : Fin m → Point} {i j : Fin m} {p : Point}
    (hi : VoronoiCell centers i p) (hj : ¬ VoronoiCell centers j p) :
    sqDist p (centers i) < sqDist p (centers j) := by
  apply lt_of_le_of_ne (hi.2 j)
  intro heq
  exact hj (voronoi_owner_of_equal_distance hi heq)

/-- At two Voronoi vertices sharing the sites `i,j`, if the third owner at
each vertex is absent at the other, the two third sites lie strictly on
opposite sides of the line through the shared sites. -/
theorem voronoi_shared_pair_opposite_of_exclusive_owners {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    {i j k l : Fin m} (hij : i ≠ j) {p q : Point}
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hkp : VoronoiCell centers k p)
    (hiq : VoronoiCell centers i q) (hjq : VoronoiCell centers j q)
    (hlq : VoronoiCell centers l q)
    (hlp : ¬ VoronoiCell centers l p) (hkq : ¬ VoronoiCell centers k q) :
    cross (vsub (centers j) (centers i)) (vsub (centers k) (centers i)) *
      cross (vsub (centers j) (centers i)) (vsub (centers l) (centers i)) < 0 := by
  let e := vsub (centers j) (centers i)
  let a := vsub (centers k) (centers i)
  let b := vsub (centers l) (centers i)
  let d := vsub q p
  have hpij : sqDist p (centers i) = sqDist p (centers j) :=
    le_antisymm (hip.2 j) (hjp.2 i)
  have hqij : sqDist q (centers i) = sqDist q (centers j) :=
    le_antisymm (hiq.2 j) (hjq.2 i)
  have hpik : sqDist p (centers i) = sqDist p (centers k) :=
    le_antisymm (hip.2 k) (hkp.2 i)
  have hqil : sqDist q (centers i) = sqDist q (centers l) :=
    le_antisymm (hiq.2 l) (hlq.2 i)
  have hqik := voronoi_strictly_farther_of_not_owner hiq hkq
  have hpil := voronoi_strictly_farther_of_not_owner hip hlp
  have hdotE : dot e d = 0 := by
    have h := sqDist_difference_change p q (centers i) (centers j)
    dsimp [e, d]
    linarith
  have hdotA : dot a d < 0 := by
    have h := sqDist_difference_change p q (centers i) (centers k)
    dsimp [a, d]
    linarith
  have hdotB : 0 < dot b d := by
    have h := sqDist_difference_change p q (centers i) (centers l)
    dsimp [b, d]
    linarith
  have hposE : 0 < sqNorm e := by
    have hne : centers j ≠ centers i := by
      intro heq
      exact hij (hinj heq).symm
    have hd := sqDist_pos hne
    simpa [e, sqDist, sqNorm, vsub] using hd
  have hcrossA : cross e a * cross e d < 0 := by
    rw [cross_dot_product_identity, hdotE, mul_zero, sub_zero]
    exact mul_neg_of_pos_of_neg hposE hdotA
  have hcrossB : 0 < cross e b * cross e d := by
    rw [cross_dot_product_identity, hdotE, mul_zero, sub_zero]
    exact mul_pos hposE hdotB
  have hprod : (cross e a * cross e d) * (cross e b * cross e d) < 0 :=
    mul_neg_of_neg_of_pos hcrossA hcrossB
  have hab : cross e a * cross e b < 0 := by
    by_contra hnot
    have hnonneg : 0 ≤ cross e a * cross e b := le_of_not_gt hnot
    have hsq : 0 ≤ (cross e d)^2 := sq_nonneg _
    have hmul := mul_nonneg hnonneg hsq
    have hid : cross e a * cross e b * (cross e d)^2 =
        (cross e a * cross e d) * (cross e b * cross e d) := by ring
    rw [hid] at hmul
    exact (not_lt_of_ge hmul) hprod
  simpa [e, a, b] using hab

/-- Exact face-level version: the same extracted faces and their chosen
circumcenter witnesses provide the two exclusive third owners. -/
theorem VoronoiFace.shared_pair_opposite {m : ℕ}
    {centers : Fin m → Point} (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f g : VoronoiFace centers) {i j k l : Fin m} (hij : i ≠ j)
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hkf : k ∈ f.val)
    (hig : i ∈ g.val) (hjg : j ∈ g.val) (hlg : l ∈ g.val)
    (hlf : l ∉ f.val) (hkg : k ∉ g.val) :
    cross (vsub (centers j) (centers i)) (vsub (centers k) (centers i)) *
      cross (vsub (centers j) (centers i)) (vsub (centers l) (centers i)) < 0 := by
  apply voronoi_shared_pair_opposite_of_exclusive_owners centers hinj hij
    (f.witness_mem hnoThree i hif) (f.witness_mem hnoThree j hjf)
    (f.witness_mem hnoThree k hkf)
    (g.witness_mem hnoThree i hig) (g.witness_mem hnoThree j hjg)
    (g.witness_mem hnoThree l hlg)
  · intro h
    exact hlf ((f.owners_iff hnoThree hnoFour hnoBoundary l).mp h)
  · intro h
    exact hkg ((g.owners_iff hnoThree hnoFour hnoBoundary k).mp h)

theorem VoronoiFace.eq_three_members {m : ℕ}
    {centers : Fin m → Point} (f : VoronoiFace centers)
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : i ∈ f.val) (hj : j ∈ f.val) (hk : k ∈ f.val) :
    f.val = {i, j, k} := by
  classical
  have hsub : ({i, j, k} : Finset (Fin m)) ⊆ f.val := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({i, j, k} : Finset (Fin m)).card = 3 := by
    simp [hij, hik, hjk]
  have hle : f.val.card ≤ ({i, j, k} : Finset (Fin m)).card := by
    rw [f.card, hcard]
  exact (Finset.eq_of_subset_of_card_le hsub hle).symm

/-- The opposite-side conclusion for any two different actual faces sharing
two sites. The third labels are genuine members of the respective faces. -/
theorem VoronoiFace.distinct_shared_pair_opposite {m : ℕ}
    {centers : Fin m → Point} (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f g : VoronoiFace centers) (hfg : f ≠ g) {i j k l : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hil : i ≠ l) (hjl : j ≠ l)
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hkf : k ∈ f.val)
    (hig : i ∈ g.val) (hjg : j ∈ g.val) (hlg : l ∈ g.val) :
    cross (vsub (centers j) (centers i)) (vsub (centers k) (centers i)) *
      cross (vsub (centers j) (centers i)) (vsub (centers l) (centers i)) < 0 := by
  classical
  have hf := f.eq_three_members hij hik hjk hif hjf hkf
  have hg := g.eq_three_members hij hil hjl hig hjg hlg
  have hkl : k ≠ l := by
    intro h
    apply hfg
    apply Subtype.ext
    calc
      f.val = {i, j, k} := hf
      _ = {i, j, l} := by rw [h]
      _ = g.val := hg.symm
  have hlf : l ∉ f.val := by
    rw [hf]
    simp [Ne.symm hil, Ne.symm hjl, Ne.symm hkl]
  have hkg : k ∉ g.val := by
    rw [hg]
    simp [Ne.symm hik, Ne.symm hjk, hkl]
  exact f.shared_pair_opposite hinj hnoThree hnoFour hnoBoundary g hij
    hif hjf hkf hig hjg hlg hlf hkg

end DiskCovering.N16.Lower.Classification
