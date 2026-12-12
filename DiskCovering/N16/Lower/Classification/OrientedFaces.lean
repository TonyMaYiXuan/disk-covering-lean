module

public import DiskCovering.N16.Lower.Classification.FaceSides
public import DiskCovering.Geometry.FiniteComplex.FiniteOrientedBoundary

@[expose] public section

/-! Positive orientations of the actual extracted Voronoi faces. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (cross vsub)

open DiskCovering.N16.Root

noncomputable section

def VoronoiFace.originalOrientation {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) : ℝ :=
  cross (vsub (centers (f.labels 1)) (centers (f.labels 0)))
    (vsub (centers (f.labels 2)) (centers (f.labels 0)))

def VoronoiFace.positiveSecond {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) : Fin m := by
  classical
  exact if 0 < f.originalOrientation then f.labels 1 else f.labels 2

def VoronoiFace.positiveThird {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) : Fin m := by
  classical
  exact if 0 < f.originalOrientation then f.labels 2 else f.labels 1

def VoronoiFace.positiveEdges {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) : Finset (Fin m × Fin m) :=
  {(f.labels 0, f.positiveSecond), (f.positiveSecond, f.positiveThird),
    (f.positiveThird, f.labels 0)}

theorem VoronoiFace.positive_labels {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) :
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

theorem VoronoiFace.positive_orientation {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) :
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
theorem VoronoiFace.positive_edges_area {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) :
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
end DiskCovering.N16.Lower.Classification
