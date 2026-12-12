module

public import DiskCovering.N16.Lower.Classification.Angles

@[expose] public section

/-! Rotation preserves the actual covering, private witnesses and general
position; these facts bind the normalized boundary anchors to one rotated
configuration. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve cross sqNorm unitDisk_iff vsub)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell)

open DiskCovering.N16.Root

theorem rotatePoint_inverse (turn : ℝ) (p : Point) :
    rotatePoint turn (rotatePoint (-turn) p) = p := by
  let c := Real.cos (2 * Real.pi * turn)
  let s := Real.sin (2 * Real.pi * turn)
  have hcs : c^2 + s^2 = 1 := by
    dsimp [c, s]
    exact Real.cos_sq_add_sin_sq _
  have hneg : 2 * Real.pi * (-turn) = -(2 * Real.pi * turn) := by ring
  apply Prod.ext
  · simp only [rotatePoint, Geometry.UnitDiskVoronoi.rotatePoint, hneg, Real.cos_neg, Real.sin_neg]
    change c * (c*p.1 - (-s)*p.2) - s * ((-s)*p.1 + c*p.2) = p.1
    calc
      _ = (c^2 + s^2) * p.1 := by ring
      _ = p.1 := by rw [hcs]; ring
  · simp only [rotatePoint, Geometry.UnitDiskVoronoi.rotatePoint, hneg, Real.cos_neg, Real.sin_neg]
    change s * (c*p.1 - (-s)*p.2) + c * ((-s)*p.1 + c*p.2) = p.2
    calc
      _ = (c^2 + s^2) * p.2 := by ring
      _ = p.2 := by rw [hcs]; ring

theorem rotatePoint_sqDist (turn : ℝ) (p q : Point) :
    sqDist (rotatePoint turn p) (rotatePoint turn q) = sqDist p q := by
  change sqNorm (vsub (rotatePoint turn p) (rotatePoint turn q)) = sqNorm (vsub p q)
  rw [rotatePoint_vsub, sqNorm_rotatePoint]

theorem rotatePoint_unrotate_sqDist (turn : ℝ) (p q : Point) :
    sqDist (rotatePoint (-turn) p) q = sqDist p (rotatePoint turn q) := by
  have h := rotatePoint_sqDist turn (rotatePoint (-turn) p) q
  rw [rotatePoint_inverse] at h
  exact h.symm

theorem rotatePoint_inUnitDisk (turn : ℝ) (p : Point) :
    inUnitDisk (rotatePoint turn p) ↔ inUnitDisk p := by
  rw [unitDisk_iff, unitDisk_iff, sqNorm_rotatePoint]

theorem rotatePoint_injective (turn : ℝ) : Function.Injective (rotatePoint turn) := by
  intro p q hpq
  have h := congrArg (rotatePoint (-turn)) hpq
  have hp : rotatePoint (-turn) (rotatePoint turn p) = p := by
    simpa using rotatePoint_inverse (-turn) p
  have hq : rotatePoint (-turn) (rotatePoint turn q) = q := by
    simpa using rotatePoint_inverse (-turn) q
  exact hp.symm.trans (h.trans hq)

theorem rotatePoint_cross (turn : ℝ) (p q : Point) :
    cross (rotatePoint turn p) (rotatePoint turn q) = cross p q := by
  let c := Real.cos (2 * Real.pi * turn)
  let s := Real.sin (2 * Real.pi * turn)
  have hcs : c^2 + s^2 = 1 := by
    dsimp [c, s]
    exact Real.cos_sq_add_sin_sq _
  have hpoly : cross (rotatePoint turn p) (rotatePoint turn q) =
      (c^2 + s^2) * cross p q := by
    dsimp [rotatePoint, Geometry.UnitDiskVoronoi.rotatePoint, cross, c, s]
    ring
  rw [hpoly, hcs, one_mul]

theorem rotatePoint_voronoi {m : ℕ} (turn : ℝ) (centers : Fin m → Point)
    (i : Fin m) (p : Point) :
    VoronoiCell (fun j => rotatePoint turn (centers j)) i (rotatePoint turn p) ↔
      VoronoiCell centers i p := by
  simp only [VoronoiCell, rotatePoint_inUnitDisk, rotatePoint_sqDist]

theorem rotatePoint_covers {m : ℕ} (turn : ℝ) (centers : Fin m → Point)
    {r : ℝ} (hcover : covers m centers r) :
    covers m (fun j => rotatePoint turn (centers j)) r := by
  refine ⟨hcover.1, ?_⟩
  intro p hp
  let q := rotatePoint (-turn) p
  have hq : inUnitDisk q := (rotatePoint_inUnitDisk (-turn) p).mpr hp
  obtain ⟨i, hi⟩ := hcover.2 q hq
  refine ⟨i, ?_⟩
  have heq := rotatePoint_sqDist turn q (centers i)
  have hqrot : rotatePoint turn q = p := by simpa [q] using rotatePoint_inverse turn p
  rw [hqrot] at heq
  exact heq.trans_le hi

theorem rotatePoint_private_witnesses {m : ℕ} (turn : ℝ) (centers : Fin m → Point)
    {r : ℝ} (hprivate : PrivateWitnesses centers r) :
    PrivateWitnesses (fun j => rotatePoint turn (centers j)) r := by
  intro i
  obtain ⟨p, hp, hi, hother⟩ := hprivate i
  refine ⟨rotatePoint turn p, (rotatePoint_inUnitDisk turn p).mpr hp, ?_, ?_⟩
  · simpa [rotatePoint_sqDist] using hi
  · intro j hji
    simpa [rotatePoint_sqDist] using hother j hji

theorem rotatePoint_noThree {m : ℕ} (turn : ℝ) (centers : Fin m → Point)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0) :
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (rotatePoint turn (centers i))
        (rotatePoint turn (centers j)) (rotatePoint turn (centers k)) ≠ 0 := by
  intro i j k hij hjk hik
  have heq : SitePerturbationCurve.orientation (rotatePoint turn (centers i))
      (rotatePoint turn (centers j)) (rotatePoint turn (centers k)) =
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) := by
    dsimp [SitePerturbationCurve.orientation, Geometry.Basic.PerturbationCurve.orientation]
    rw [rotatePoint_vsub, rotatePoint_vsub, rotatePoint_cross]
  rw [heq]
  exact hnoThree i j k hij hjk hik

theorem rotatePoint_noFour {m : ℕ} (turn : ℝ) (centers : Fin m → Point)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l)) :
    ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (rotatePoint turn (centers i)) (rotatePoint turn (centers j))
        (rotatePoint turn (centers k)) (rotatePoint turn (centers l)) := by
  intro i j k l hij hik hil hjk hjl hkl hbad
  obtain ⟨p, hpj, hpk, hpl⟩ := hbad
  apply hnoFour i j k l hij hik hil hjk hjl hkl
  refine ⟨rotatePoint (-turn) p, ?_, ?_, ?_⟩
  · simpa only [rotatePoint_unrotate_sqDist] using hpj
  · simpa only [rotatePoint_unrotate_sqDist] using hpk
  · simpa only [rotatePoint_unrotate_sqDist] using hpl

theorem rotatePoint_noBoundary {m : ℕ} (turn : ℝ) (centers : Fin m → Point)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (rotatePoint turn (centers i))
        (rotatePoint turn (centers j)) (rotatePoint turn (centers k)) := by
  intro i j k hij hjk hik hbad
  obtain ⟨p, hp, hpj, hpk⟩ := hbad
  apply hnoBoundary i j k hij hjk hik
  refine ⟨rotatePoint (-turn) p, ?_, ?_, ?_⟩
  · simpa [sqNorm_rotatePoint] using hp
  · simpa only [rotatePoint_unrotate_sqDist] using hpj
  · simpa only [rotatePoint_unrotate_sqDist] using hpk

end DiskCovering.N16.Lower.Classification
