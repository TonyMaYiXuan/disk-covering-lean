module

public import DiskCovering.Geometry.Basic.PreparedCover
public import DiskCovering.Geometry.Basic.Rotation

@[expose] public section

/-! Relabeling and one common rotation of the SAME actual prepared cover.
The actual nearest cells, general position and private witnesses are all
transported.  No new covering sites or independent face rods are chosen. -/

namespace DiskCovering

noncomputable section

namespace Rotation

/-- A turn parameter rotates every point about the same fixed origin. -/
def ofTurn (t : ℝ) : Rotation :=
  ⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t),
    Real.cos_sq_add_sin_sq _⟩

theorem ofTurn_boundaryPoint (t u : ℝ) :
    (ofTurn t).apply (UnitDiskVoronoi.boundaryPoint u) =
      UnitDiskVoronoi.boundaryPoint (u + t) := by
  exact UnitDiskVoronoi.rotatePoint_boundaryPoint t u

@[simp] theorem apply_zero (q : Rotation) : q.apply (0, 0) = (0, 0) := by
  simp [Rotation.apply]

theorem apply_injective (q : Rotation) : Function.Injective q.apply := by
  intro p v h
  have he := congrArg q.inverse.apply h
  simpa only [q.inverse_apply] using he

theorem orientation_apply (q : Rotation) (a b c : Point) :
    PerturbationCurve.orientation (q.apply a) (q.apply b) (q.apply c) =
      PerturbationCurve.orientation a b c := by
  calc
    _ = (q.c ^ 2 + q.s ^ 2) * PerturbationCurve.orientation a b c := by
      dsimp [PerturbationCurve.orientation, Rotation.apply, cross, vsub]
      ring
    _ = _ := by rw [q.unit, one_mul]

theorem sqDist_inverse_left (q : Rotation) (w p : Point) :
    sqDist (q.inverse.apply w) p = sqDist w (q.apply p) := by
  simpa only [q.inverse_apply] using q.inverse.sqDist_apply w (q.apply p)

end Rotation

theorem covers_reindex {n m : ℕ} (c : Fin n → Point) (e : Fin m ≃ Fin n)
    {ρ : ℝ} (hc : covers n c ρ) : covers m (fun i => c (e i)) ρ := by
  refine ⟨hc.1, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := hc.2 p hp
  exact ⟨e.symm i, by simpa only [e.apply_symm_apply] using hi⟩

theorem SiteGeneralPosition.rotate {n : ℕ} {c : Fin n → Point}
    (h : SiteGeneralPosition c) (q : Rotation) :
    SiteGeneralPosition (fun i => q.apply (c i)) := by
  refine ⟨q.apply_injective.comp h.injective, ?_, ?_, ?_⟩
  · intro i j k hij hjk hik
    rw [q.orientation_apply]
    exact h.no_three i j k hij hjk hik
  · intro i j k l hij hik hil hjk hjl hkl hbad
    obtain ⟨w, hw1, hw2, hw3⟩ := hbad
    apply h.no_four i j k l hij hik hil hjk hjl hkl
    refine ⟨q.inverse.apply w, ?_, ?_, ?_⟩
    · simpa only [q.sqDist_inverse_left] using hw1
    · simpa only [q.sqDist_inverse_left] using hw2
    · simpa only [q.sqDist_inverse_left] using hw3
  · intro i j k hij hjk hik hbad
    obtain ⟨w, hw, hw1, hw2⟩ := hbad
    apply h.no_boundary_three i j k hij hjk hik
    refine ⟨q.inverse.apply w, ?_, ?_, ?_⟩
    · simpa only [q.inverse.sqNorm_apply] using hw
    · simpa only [q.sqDist_inverse_left] using hw1
    · simpa only [q.sqDist_inverse_left] using hw2

/-- The new label is mapped bijectively to the original finite site family. -/
def PreparedRadialCover.isometric {n : ℕ} {ρ : ℝ}
    (C : PreparedRadialCover n ρ) {m : ℕ} (e : Fin m ≃ Fin C.m)
    (q : Rotation) : PreparedRadialCover n ρ := by
  have hm : m = C.m := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  refine {
    m := m
    positive := by simpa only [hm] using C.positive
    within_budget := by simpa only [hm] using C.within_budget
    center := fun i => q.apply (C.center (e i))
    cover := (q.covers_apply _ ρ).mpr (covers_reindex C.center e C.cover)
    private_points := ?_
    normalized := fun i => (q.inUnitDisk_apply _).mpr (C.normalized (e i))
    general_position := (C.general_position.comp e e.injective).rotate q
    radial_wall := fun i => by rw [q.sqNorm_apply]; exact C.radial_wall (e i)
  }
  intro i
  obtain ⟨p, hp, hi, hother⟩ := C.private_points (e i)
  refine ⟨q.apply p, (q.inUnitDisk_apply _).mpr hp, ?_, ?_⟩
  · simpa only [q.sqDist_apply] using hi
  · intro j hji
    simpa only [q.sqDist_apply] using hother (e j) (e.injective.ne hji)

@[simp] theorem PreparedRadialCover.isometric_center {n : ℕ} {ρ : ℝ}
    (C : PreparedRadialCover n ρ) {m : ℕ} (e : Fin m ≃ Fin C.m)
    (q : Rotation) (i : Fin m) :
    (C.isometric e q).center i = q.apply (C.center (e i)) := rfl

theorem voronoiCell_isometry {n m : ℕ} (c : Fin n → Point)
    (e : Fin m ≃ Fin n) (q : Rotation) (i : Fin m) (p : Point) :
    VoronoiCell (fun j => q.apply (c (e j))) i (q.apply p) ↔
      VoronoiCell c (e i) p := by
  constructor
  · rintro ⟨hp, hnear⟩
    refine ⟨(q.inUnitDisk_apply _).mp hp, ?_⟩
    intro j
    simpa only [q.sqDist_apply, e.apply_symm_apply] using hnear (e.symm j)
  · rintro ⟨hp, hnear⟩
    refine ⟨(q.inUnitDisk_apply _).mpr hp, ?_⟩
    intro j
    simpa only [q.sqDist_apply] using hnear (e j)

theorem boundaryCell_isometry {n m : ℕ} (c : Fin n → Point)
    (e : Fin m ≃ Fin n) (q : Rotation) (i : Fin m) :
    i ∈ unitBoundaryCells (fun j => q.apply (c (e j))) ↔
      e i ∈ unitBoundaryCells c := by
  classical
  simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, hnear⟩
    refine ⟨q.inverse.apply p, ?_, ?_⟩
    · simpa only [q.inverse.sqNorm_apply] using hp
    · apply (voronoiCell_isometry c e q i (q.inverse.apply p)).mp
      simpa only [q.apply_inverse] using hnear
  · rintro ⟨p, hp, hnear⟩
    refine ⟨q.apply p, ?_, (voronoiCell_isometry c e q i p).mpr hnear⟩
    simpa only [q.sqNorm_apply] using hp

end
end DiskCovering
