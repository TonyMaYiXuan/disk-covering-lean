module

public import DiskCovering.N27.Lower.Classification.Bundle02
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import DiskCovering.Geometry.FiniteComplex.FiniteOrientedBoundary

@[expose] public section

/-!
Actual positive face orientations and their reduced directed boundary.

These proofs are re-bound to the shared `UnitDiskVoronoi.VoronoiFace` and
its original circumcenter witness.  This module imports only the N27 boundary definitions and shared geometry library.
-/

namespace DiskCovering.N27.Lower.Classification.ActualFaceGeometry
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve cross dot sqDist_pos sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators

set_option maxHeartbeats 0

abbrev Face {m : ℕ} (centers : Fin m → Point) := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace centers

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
theorem Face.shared_pair_opposite {m : ℕ}
    {centers : Fin m → Point} (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f g : Face centers) {i j k l : Fin m} (hij : i ≠ j)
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

theorem Face.eq_three_members {m : ℕ}
    {centers : Fin m → Point} (f : Face centers)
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
theorem Face.distinct_shared_pair_opposite {m : ℕ}
    {centers : Fin m → Point} (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f g : Face centers) (hfg : f ≠ g) {i j k l : Fin m}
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

noncomputable section

def Face.originalOrientation {m : ℕ} {centers : Fin m → Point}
    (f : Face centers) : ℝ :=
  cross (vsub (centers (f.labels 1)) (centers (f.labels 0)))
    (vsub (centers (f.labels 2)) (centers (f.labels 0)))

def Face.positiveSecond {m : ℕ} {centers : Fin m → Point}
    (f : Face centers) : Fin m := by
  classical
  exact if 0 < f.originalOrientation then f.labels 1 else f.labels 2

def Face.positiveThird {m : ℕ} {centers : Fin m → Point}
    (f : Face centers) : Fin m := by
  classical
  exact if 0 < f.originalOrientation then f.labels 2 else f.labels 1

def Face.positiveEdges {m : ℕ} {centers : Fin m → Point}
    (f : Face centers) : Finset (Fin m × Fin m) :=
  {(f.labels 0, f.positiveSecond), (f.positiveSecond, f.positiveThird),
    (f.positiveThird, f.labels 0)}

theorem Face.positive_labels {m : ℕ} {centers : Fin m → Point}
    (f : Face centers) :
    f.labels 0 ≠ f.positiveSecond ∧
    f.positiveSecond ≠ f.positiveThird ∧
    f.labels 0 ≠ f.positiveThird ∧
    f.labels 0 ∈ f.val ∧ f.positiveSecond ∈ f.val ∧ f.positiveThird ∈ f.val := by
  classical
  have h01 : f.labels 0 ≠ f.labels 1 := f.labels.injective.ne (by decide)
  have h02 : f.labels 0 ≠ f.labels 2 := f.labels.injective.ne (by decide)
  have h12 : f.labels 1 ≠ f.labels 2 := f.labels.injective.ne (by decide)
  by_cases h : 0 < f.originalOrientation
  · simp [positiveSecond, positiveThird, h, h01, h02, h12, f.labels_mem]
  · simp [positiveSecond, positiveThird, h, h01, h02, Ne.symm h12, f.labels_mem]

theorem Face.positive_orientation {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : Face centers) :
    0 < cross (vsub (centers f.positiveSecond) (centers (f.labels 0)))
      (vsub (centers f.positiveThird) (centers (f.labels 0))) := by
  classical
  have hne : f.originalOrientation ≠ 0 := by
    apply hnoThree (f.labels 0) (f.labels 1) (f.labels 2)
      (f.labels.injective.ne (by decide))
      (f.labels.injective.ne (by decide))
      (f.labels.injective.ne (by decide))
  by_cases h : 0 < f.originalOrientation
  · simp only [positiveSecond, positiveThird, h, ite_true]
    exact h
  · have hnegative : f.originalOrientation < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
    have hswap : cross (vsub (centers (f.labels 2)) (centers (f.labels 0)))
        (vsub (centers (f.labels 1)) (centers (f.labels 0))) = -f.originalOrientation := by
      dsimp [originalOrientation, cross, vsub]
      ring
    simp only [positiveSecond, positiveThird, h, ite_false]
    rw [hswap]
    linarith

/-- The shoelace sum of each oriented actual face is strictly positive. -/
theorem Face.positive_edges_area {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : Face centers) :
    0 < ∑ e ∈ f.positiveEdges, cross (centers e.1) (centers e.2) := by
  classical
  let a := f.labels 0
  let b := f.positiveSecond
  let c := f.positiveThird
  have hd := f.positive_labels
  have hab : a ≠ b := hd.1
  have hbc : b ≠ c := hd.2.1
  have hac : a ≠ c := hd.2.2.1
  have hABBC : (a,b) ≠ (b,c) := fun h => hab (congrArg Prod.fst h)
  have hABCA : (a,b) ≠ (c,a) := fun h => hac (congrArg Prod.fst h)
  have hBCCA : (b,c) ≠ (c,a) := fun h => hbc (congrArg Prod.fst h)
  have hsum : (∑ e ∈ f.positiveEdges, cross (centers e.1) (centers e.2)) =
      cross (centers a) (centers b) + cross (centers b) (centers c) +
        cross (centers c) (centers a) := by
    simp [positiveEdges, a, b, c, hABBC, hABCA, hBCCA, add_assoc]
  have hshoelace : cross (centers a) (centers b) + cross (centers b) (centers c) +
      cross (centers c) (centers a) =
        cross (vsub (centers b) (centers a)) (vsub (centers c) (centers a)) := by
    dsimp [cross, vsub]
    ring
  rw [hsum, hshoelace]
  exact f.positive_orientation hnoThree

end

theorem Face.positive_edge_side {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : Face centers) (e : Fin m × Fin m) (he : e ∈ f.positiveEdges) :
    e.1 ≠ e.2 ∧ ∃ k, e.1 ≠ k ∧ e.2 ≠ k ∧ e.1 ∈ f.val ∧ e.2 ∈ f.val ∧ k ∈ f.val ∧
      0 < cross (vsub (centers e.2) (centers e.1)) (vsub (centers k) (centers e.1)) := by
  classical
  let a := f.labels 0
  let b := f.positiveSecond
  let c := f.positiveThird
  have hd := f.positive_labels
  have hab : a ≠ b := hd.1
  have hbc : b ≠ c := hd.2.1
  have hac : a ≠ c := hd.2.2.1
  have ha : a ∈ f.val := hd.2.2.2.1
  have hb : b ∈ f.val := hd.2.2.2.2.1
  have hc : c ∈ f.val := hd.2.2.2.2.2
  have harea : 0 < cross (vsub (centers b) (centers a))
      (vsub (centers c) (centers a)) := f.positive_orientation hnoThree
  have hcyc1 : cross (vsub (centers c) (centers b)) (vsub (centers a) (centers b)) =
      cross (vsub (centers b) (centers a)) (vsub (centers c) (centers a)) := by
    dsimp [cross, vsub]
    ring
  have hcyc2 : cross (vsub (centers a) (centers c)) (vsub (centers b) (centers c)) =
      cross (vsub (centers b) (centers a)) (vsub (centers c) (centers a)) := by
    dsimp [cross, vsub]
    ring
  have he' : e = (a,b) ∨ e = (b,c) ∨ e = (c,a) := by
    simpa [Face.positiveEdges, a, b, c] using he
  rcases he' with h | h | h
  · subst e
    exact ⟨hab, c, hac, hbc, ha, hb, hc, harea⟩
  · subst e
    exact ⟨hbc, a, hab.symm, hac.symm, hb, hc, ha, by rw [hcyc1]; exact harea⟩
  · subst e
    exact ⟨hac.symm, b, hbc.symm, hab, hc, ha, hb, by rw [hcyc2]; exact harea⟩

/-- Distinct actual faces cannot contain the same positively oriented edge. -/
theorem positive_actual_edge_unique {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f g : Face centers) (e : Fin m × Fin m)
    (hf : e ∈ f.positiveEdges) (hg : e ∈ g.positiveEdges) : f = g := by
  by_contra hfg
  obtain ⟨hij, k, hik, hjk, hif, hjf, hkf, hsidef⟩ :=
    f.positive_edge_side hnoThree e hf
  obtain ⟨_, l, hil, hjl, hig, hjg, hlg, hsideg⟩ :=
    g.positive_edge_side hnoThree e hg
  have hopposite := f.distinct_shared_pair_opposite hinj hnoThree hnoFour hnoBoundary
    g hfg hij hik hjk hil hjl hif hjf hkf hig hjg hlg
  exact (not_lt_of_ge (le_of_lt (mul_pos hsidef hsideg))) hopposite

/-- A triangle contains both distinct sites exactly when one orientation of
their pair is among its three positively oriented edges. -/
theorem Face.positive_edge_iff_pair {m : ℕ} {centers : Fin m → Point}
    (f : Face centers) (e : Fin m × Fin m) (hne : e.1 ≠ e.2) :
    (e ∈ f.positiveEdges ∨ e.swap ∈ f.positiveEdges) ↔
      e.1 ∈ f.val ∧ e.2 ∈ f.val := by
  classical
  have hd := f.positive_labels
  have hval := f.eq_three_members hd.1 hd.2.2.1 hd.2.1
    hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
  have hmem (x : Fin m) : x ∈ f.val ↔
      x = f.labels 0 ∨ x = f.positiveSecond ∨ x = f.positiveThird := by
    rw [hval]
    simp
  rcases e with ⟨i,j⟩
  change i ≠ j at hne
  change ((i,j) ∈ f.positiveEdges ∨ (j,i) ∈ f.positiveEdges) ↔
    i ∈ f.val ∧ j ∈ f.val
  rw [hmem i, hmem j]
  simp only [positiveEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · tauto
  · rintro ⟨hi, hj⟩
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj
    all_goals try { exact (hne (hi.trans hj.symm)).elim }
    all_goals subst i
    all_goals subst j
    all_goals simp only [true_and, and_true, true_or, or_true]

/-- Every nonempty subset of the actual three-center face set has an actual
site pair that occurs in exactly one of those faces. -/
theorem actual_faces_have_free_edge {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (Face centers)) (hne : faces.Nonempty) :
    ∃ i j : Fin m, i ≠ j ∧
      (faces.filter (fun f => i ∈ f.val ∧ j ∈ f.val)).card = 1 := by
  classical
  have hpositive : ∀ f ∈ faces, 0 < ∑ e ∈ f.positiveEdges,
      cross (centers e.1) (centers e.2) := by
    intro f _
    exact f.positive_edges_area hnoThree
  have hunique : ∀ f ∈ faces, ∀ g ∈ faces, ∀ e,
      e ∈ f.positiveEdges → e ∈ g.positiveEdges → f = g := by
    intro f hf g hg e he1 he2
    exact positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary f g e he1 he2
  obtain ⟨e, he, hcount⟩ := DiskCovering.Geometry.FiniteComplex.FiniteOrientedBoundary.exists_free_edge
    faces Face.positiveEdges centers hne hpositive hunique
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp he
  have hdist := (f.positive_edge_side hnoThree e hef).1
  refine ⟨e.1, e.2, hdist, ?_⟩
  have heq : DiskCovering.Geometry.FiniteComplex.FiniteOrientedBoundary.incidentFaces faces Face.positiveEdges e =
      faces.filter (fun f => e.1 ∈ f.val ∧ e.2 ∈ f.val) := by
    ext g
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteOrientedBoundary.incidentFaces, Finset.mem_filter]
    rw [g.positive_edge_iff_pair e hdist]
  simpa [heq] using hcount

open scoped BigOperators

noncomputable section

def actualDirectedEdges {m : ℕ} {centers : Fin m → Point}
    (faces : Finset (Face centers)) : Finset (Fin m × Fin m) :=
  faces.biUnion Face.positiveEdges

def actualDirectedBoundary {m : ℕ} {centers : Fin m → Point}
    (faces : Finset (Face centers)) : Finset (Fin m × Fin m) := by
  classical
  exact (actualDirectedEdges faces).filter (fun e => e.swap ∉ actualDirectedEdges faces)

private def edgeFlow {m : ℕ} (v : Fin m) (e : Fin m × Fin m) : ℤ :=
  (if e.1 = v then 1 else 0) - (if e.2 = v then 1 else 0)

/-- Each positively oriented triangular boundary has zero net flow. -/
private theorem Face.positive_edges_flow {m : ℕ}
    {centers : Fin m → Point} (f : Face centers) (v : Fin m) :
    (∑ e ∈ f.positiveEdges, edgeFlow v e) = 0 := by
  classical
  let a := f.labels 0
  let b := f.positiveSecond
  let c := f.positiveThird
  have hd := f.positive_labels
  have hab : a ≠ b := hd.1
  have hbc : b ≠ c := hd.2.1
  have hac : a ≠ c := hd.2.2.1
  have hABBC : (a,b) ≠ (b,c) := fun h => hab (congrArg Prod.fst h)
  have hABCA : (a,b) ≠ (c,a) := fun h => hac (congrArg Prod.fst h)
  have hBCCA : (b,c) ≠ (c,a) := fun h => hbc (congrArg Prod.fst h)
  have hsum : (∑ e ∈ f.positiveEdges, edgeFlow v e) =
      edgeFlow v (a,b) + edgeFlow v (b,c) + edgeFlow v (c,a) := by
    simp [Face.positiveEdges, a, b, c,
      hABBC, hABCA, hBCCA, add_assoc]
  rw [hsum]
  dsimp [edgeFlow]
  ring

/-- The reduced directed boundary has no loop and never keeps both directions. -/
theorem actualDirectedBoundary_simple {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (faces : Finset (Face centers)) :
    (∀ e ∈ actualDirectedBoundary faces, e.1 ≠ e.2) ∧
      (∀ e ∈ actualDirectedBoundary faces, e.swap ∉ actualDirectedBoundary faces) := by
  classical
  constructor
  · intro e he
    have heall : e ∈ actualDirectedEdges faces := (Finset.mem_filter.mp he).1
    obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp heall
    exact (f.positive_edge_side hnoThree e hef).1
  · intro e he hrev
    have hnot := (Finset.mem_filter.mp he).2
    exact hnot (Finset.mem_filter.mp hrev).1

/-- The remaining directed boundary is balanced at every actual site. -/
theorem actualDirectedBoundary_balanced {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (Face centers)) (v : Fin m) :
    ((actualDirectedBoundary faces).filter (fun e => e.1 = v)).card =
      ((actualDirectedBoundary faces).filter (fun e => e.2 = v)).card := by
  classical
  let all := actualDirectedEdges faces
  let paired := all.filter (fun e => e.swap ∈ all)
  let boundary := actualDirectedBoundary faces
  have hdisj : (↑faces : Set (Face centers)).PairwiseDisjoint
      Face.positiveEdges := by
    intro f hf g hg hfg
    apply Finset.disjoint_left.mpr
    intro e hef heg
    exact hfg (positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary f g e hef heg)
  have hall : (∑ e ∈ all, edgeFlow v e) = 0 := by
    change (∑ e ∈ faces.biUnion Face.positiveEdges, edgeFlow v e) = 0
    rw [Finset.sum_biUnion hdisj]
    apply Finset.sum_eq_zero
    intro f _
    exact f.positive_edges_flow v
  have hnoloop : ∀ e ∈ all, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp he
    exact (f.positive_edge_side hnoThree e hef).1
  have hpaired : (∑ e ∈ paired, edgeFlow v e) = 0 := by
    apply Finset.sum_involution (fun e _ => e.swap)
    · intro e he
      dsimp [edgeFlow]
      ring
    · intro e he hn hswap
      have heq : e.2 = e.1 := by simpa using congrArg Prod.fst hswap
      exact (hnoloop e (Finset.mem_filter.mp he).1) heq.symm
    · intro e he
      exact Prod.swap_swap e
    · intro e he
      have hp := Finset.mem_filter.mp he
      apply Finset.mem_filter.mpr
      exact ⟨hp.2, by simpa using hp.1⟩
  have hpart : (∑ e ∈ boundary, edgeFlow v e) +
      (∑ e ∈ paired, edgeFlow v e) = ∑ e ∈ all, edgeFlow v e := by
    simpa [boundary, paired, actualDirectedBoundary, all] using
      (Finset.sum_filter_add_sum_filter_not all
        (fun e => e.swap ∉ all) (edgeFlow v))
  have hflow : (∑ e ∈ boundary, edgeFlow v e) = 0 := by linarith
  have hout : (∑ e ∈ boundary, if e.1 = v then (1 : ℤ) else 0) =
      ((boundary.filter (fun e => e.1 = v)).card : ℤ) := by simp
  have hin : (∑ e ∈ boundary, if e.2 = v then (1 : ℤ) else 0) =
      ((boundary.filter (fun e => e.2 = v)).card : ℤ) := by simp
  simp only [edgeFlow, Finset.sum_sub_distrib] at hflow
  rw [hout, hin] at hflow
  exact_mod_cast (sub_eq_zero.mp hflow)

/-- An antisymmetric weight can be evaluated after all opposite face edges
have canceled. No geometric interpretation of the canceled edges is needed. -/
theorem actualDirectedBoundary_sum {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (Face centers)) (w : Fin m × Fin m → ℝ)
    (hw : ∀ e, w e.swap = -w e) :
    (∑ e ∈ actualDirectedBoundary faces, w e) =
      ∑ f ∈ faces, ∑ e ∈ f.positiveEdges, w e := by
  classical
  let all := actualDirectedEdges faces
  let paired := all.filter (fun e => e.swap ∈ all)
  have hdisj : (↑faces : Set (Face centers)).PairwiseDisjoint
      Face.positiveEdges := by
    intro f hf g hg hfg
    apply Finset.disjoint_left.mpr
    intro e hef heg
    exact hfg (positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary f g e hef heg)
  have hall : (∑ e ∈ all, w e) =
      ∑ f ∈ faces, ∑ e ∈ f.positiveEdges, w e := by
    change (∑ e ∈ faces.biUnion Face.positiveEdges, w e) = _
    rw [Finset.sum_biUnion hdisj]
  have hpaired : (∑ e ∈ paired, w e) = 0 := by
    apply Finset.sum_involution (fun e _ => e.swap)
    · intro e he
      rw [hw]
      ring
    · intro e he hn hswap
      have h := hw e
      rw [hswap] at h
      exact hn (by linarith)
    · intro e he
      exact Prod.swap_swap e
    · intro e he
      have hp := Finset.mem_filter.mp he
      apply Finset.mem_filter.mpr
      exact ⟨hp.2, by simpa using hp.1⟩
  have hpart : (∑ e ∈ actualDirectedBoundary faces, w e) +
      (∑ e ∈ paired, w e) = ∑ e ∈ all, w e := by
    simpa [paired, actualDirectedBoundary, all] using
      (Finset.sum_filter_add_sum_filter_not all
        (fun e => e.swap ∉ all) w)
  linarith

end




end DiskCovering.N27.Lower.Classification.ActualFaceGeometry
