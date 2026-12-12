module

public import DiskCovering.Geometry.Basic.GeneralPosition
public import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi

@[expose] public section

/-! General-position tie geometry for finitely many labelled sites in the closed unit disk. -/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve sqNorm unitDisk_iff)

noncomputable section

/-- Four distinct centers cannot tie at one point when no four centers are
cocircular.  In particular, the stable general-position subcover has no
fourfold Voronoi vertex, including at the unit-circle boundary. -/
theorem no_four_way_voronoi_tie_of_no_cocircular
    {m : ℕ} (centers : Fin m → Point)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    {p : Point} {i j k l : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p)
    (hk : VoronoiCell centers k p) (hl : VoronoiCell centers l p) : False := by
  have hijDist : sqDist p (centers i) = sqDist p (centers j) :=
    le_antisymm (hi.2 j) (hj.2 i)
  have hikDist : sqDist p (centers i) = sqDist p (centers k) :=
    le_antisymm (hi.2 k) (hk.2 i)
  have hilDist : sqDist p (centers i) = sqDist p (centers l) :=
    le_antisymm (hi.2 l) (hl.2 i)
  exact hnoFour i j k l hij hik hil hjk hjl hkl ⟨p, hijDist, hikDist, hilDist⟩

/-- A unit-circle point cannot be tied among three distinct centers if no
triple of centers has its circumcenter on the boundary. -/
theorem no_three_way_boundary_voronoi_tie_of_no_boundary_circumcenter
    {m : ℕ} (centers : Fin m → Point)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {p : Point} (hp : sqNorm p = 1) {i j k : Fin m}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p)
    (hk : VoronoiCell centers k p) : False := by
  have hijDist : sqDist p (centers i) = sqDist p (centers j) :=
    le_antisymm (hi.2 j) (hj.2 i)
  have hikDist : sqDist p (centers i) = sqDist p (centers k) :=
    le_antisymm (hi.2 k) (hk.2 i)
  exact hnoBoundary i j k hij hjk hik ⟨p, hp, hijDist, hikDist⟩

/-- Every interior Voronoi vertex in a generic subcover has exactly three
owners, and their centers form a nondegenerate triangle. -/
theorem triple_voronoi_tie_is_trivalent_interior
    {m : ℕ} (centers : Fin m → Point)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {p : Point} {i j k : Fin m}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p)
    (hk : VoronoiCell centers k p) :
    sqNorm p < 1 ∧
    Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0 ∧
    ∀ l, VoronoiCell centers l p → l = i ∨ l = j ∨ l = k := by
  have hijDist : sqDist p (centers i) = sqDist p (centers j) :=
    le_antisymm (hi.2 j) (hj.2 i)
  have hikDist : sqDist p (centers i) = sqDist p (centers k) :=
    le_antisymm (hi.2 k) (hk.2 i)
  have hpUnit : sqNorm p ≤ 1 := (unitDisk_iff p).mp hi.1
  have hpNotBoundary : sqNorm p ≠ 1 := by
    intro heq
    exact hnoBoundary i j k hij hjk hik ⟨p, heq, hijDist, hikDist⟩
  refine ⟨?_, hnoThree i j k hij hjk hik, ?_⟩
  · by_contra hnot
    have heq : sqNorm p = 1 := le_antisymm hpUnit (le_of_not_gt hnot)
    exact hpNotBoundary heq
  · intro l hl
    by_cases hli : l = i
    · exact Or.inl hli
    by_cases hlj : l = j
    · exact Or.inr (Or.inl hlj)
    by_cases hlk : l = k
    · exact Or.inr (Or.inr hlk)
    have hil : i ≠ l := by intro heq; exact hli heq.symm
    have hjl : j ≠ l := by intro heq; exact hlj heq.symm
    have hkl : k ≠ l := by intro heq; exact hlk heq.symm
    exact False.elim (no_four_way_voronoi_tie_of_no_cocircular centers hnoFour
      hij hik hil hjk hjl hkl hi hj hk hl)

end
end DiskCovering.Geometry.UnitDiskVoronoi
