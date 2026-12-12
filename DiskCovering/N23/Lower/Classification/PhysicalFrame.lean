module

public import DiskCovering.N23.Lower.Classification.PhysicalBinding
public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame
meta import DiskCovering.Geometry.Rod.CyclicBoundaryFrame
meta import DiskCovering.N23.Lower.Classification.PhysicalBinding

@[expose] public section

/-! A rotation/reflection acts on physical owners, switches, witnesses,
and the lifted turn table together.  The one-step shift of a reflected
switch is explicit.  Only finite modular identities are checked below. -/
namespace DiskCovering.N23.Lower.Classification
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase
open scoped Classical
noncomputable section

namespace CyclicLift.Chart
variable {b : ℕ} {cap : ℝ} (C : DiskCovering.N23.Lower.Classification.CyclicLift.Chart b cap)

def naturalTurn (k : ℕ) : ℝ :=
  if h : k < b + 1 then C.turn ⟨k, h⟩ else 0

theorem naturalTurn_fin (i : Fin (b + 1)) : C.naturalTurn i.val = C.turn i := by
  simp only [naturalTurn, dite_eq_left i.isLt]

theorem naturalTurn_period : C.naturalTurn b = C.naturalTurn 0 + 1 := by
  rw [show C.naturalTurn b = C.turn (Fin.last b) from C.naturalTurn_fin (Fin.last b),
    show C.naturalTurn 0 = C.turn 0 from C.naturalTurn_fin 0, C.initial, C.final]
  ring

def reindex (m : CyclicMap b) : DiskCovering.N23.Lower.Classification.CyclicLift.Chart b cap where
  positive := C.positive
  turn i := m.turn C.naturalTurn i.val
  initial := m.turn_zero _
  final := by
    change m.turn C.naturalTurn b = 1
    rw [m.turn_period, m.turn_zero, zero_add]
  adjacent i := by
    change 0 ≤ m.turn C.naturalTurn (i.val + 1) - m.turn C.naturalTurn i.val ∧
      m.turn C.naturalTurn (i.val + 1) - m.turn C.naturalTurn i.val ≤ cap
    rw [m.turn_step C.naturalTurn C.naturalTurn_period i]
    let j : Fin b := ⟨m.gapIndex i, m.gapIndex_lt i⟩
    have h := C.adjacent j
    simpa only [← C.naturalTurn_fin j.succ, ← C.naturalTurn_fin j.castSucc,
      Fin.val_succ, Fin.val_castSucc] using h

theorem reindex_point (m : CyclicMap b) (i : Fin b) :
    (C.reindex m).point i =
      m.frame C.naturalTurn (C.point ⟨m.index i.val, m.index_lt i.val⟩) := by
  have h := m.frame_point C.naturalTurn i.val
  rw [C.naturalTurn_fin ⟨m.index i.val, by have h := m.index_lt i.val; omega⟩] at h
  exact h.symm
end CyclicLift.Chart

namespace PhysicalFrame

def anchor {b : ℕ} (m : CyclicMap b) (i : Fin b) : Fin b :=
  ⟨m.index i.val, m.index_lt i.val⟩

def owner {b : ℕ} (m : CyclicMap b) (i : Fin b) : Fin b :=
  if m.reversed then finRotate b (anchor m i) else anchor m i

/-- At most 15 owners: this checks modular index laws, with no geometric
or catalogue statement hidden in the finite gate. -/
private theorem owner_index_check : ∀ b : Fin 16, ∀ rev : Bool, ∀ shift : Fin b.val,
    let m : CyclicMap b.val := ⟨shift, rev⟩
    Function.Injective (owner m) ∧
    ∀ i : Fin b.val,
      (owner m i = anchor m i ∧
        owner m (finRotate b.val i) = finRotate b.val (anchor m i)) ∨
      (owner m i = finRotate b.val (anchor m i) ∧
        owner m (finRotate b.val i) = anchor m i) := by
  native_decide

theorem owner_injective {b : ℕ} (hb : b ≤ 15) (m : CyclicMap b) :
    Function.Injective (owner m) :=
  (owner_index_check ⟨b, by omega⟩ m.reversed m.shift).1

theorem owner_edge {b : ℕ} (hb : b ≤ 15) (m : CyclicMap b) (i : Fin b) :
    (owner m i = anchor m i ∧
      owner m (finRotate b i) = finRotate b (anchor m i)) ∨
    (owner m i = finRotate b (anchor m i) ∧
      owner m (finRotate b i) = anchor m i) :=
  (owner_index_check ⟨b, by omega⟩ m.reversed m.shift).2 i

end PhysicalFrame

namespace StrictVoronoiCover
variable (D : StrictVoronoiCover)

def framedChart (m : CyclicMap D.B) : DiskCovering.N23.Lower.Classification.CyclicLift.Chart D.B (gapCap : ℝ) :=
  D.physicalChart.reindex m

def framedPoint (m : CyclicMap D.B) (p : Point) : Point :=
  m.frame D.physicalChart.naturalTurn (D.normalizePoint p)

def framedAnchor (m : CyclicMap D.B) (i : Fin D.B) : Point :=
  m.frame D.physicalChart.naturalTurn (D.physicalAnchor (DiskCovering.N23.Lower.Classification.PhysicalFrame.anchor m i))

def framedOwner (m : CyclicMap D.B) (i : Fin D.B) : Fin D.m :=
  D.boundary.owner (DiskCovering.N23.Lower.Classification.PhysicalFrame.owner m i)

theorem framedOwner_injective (m : CyclicMap D.B) : Function.Injective (D.framedOwner m) :=
  D.owner_injective.comp (DiskCovering.N23.Lower.Classification.PhysicalFrame.owner_injective D.boundary_le_fifteen m)

theorem framed_sqDist (m : CyclicMap D.B) (p q : Point) :
    sqDist (D.framedPoint m p) (D.framedPoint m q) = sqDist p q := by
  rw [framedPoint, framedPoint, m.frame_sqDist, D.normalize_sqDist]

theorem framedAnchor_eq (m : CyclicMap D.B) (i : Fin D.B) :
    D.framedAnchor m i = (D.framedChart m).point i := by
  rw [framedChart, CyclicLift.Chart.reindex_point]
  rw [framedAnchor, D.physicalAnchor_eq]
  rfl

theorem framed_anchor_rods (m : CyclicMap D.B) (i : Fin D.B) :
    sqDist (D.framedAnchor m i) (D.framedPoint m (D.center (D.framedOwner m i))) ≤
      D.rho ^ 2 ∧
    sqDist (D.framedAnchor m i)
      (D.framedPoint m (D.center (D.framedOwner m (finRotate D.B i)))) ≤ D.rho ^ 2 := by
  have h := D.physical_anchor_rods (DiskCovering.N23.Lower.Classification.PhysicalFrame.anchor m i)
  rw [D.boundary.next_eq_finRotate] at h
  simp only [framedAnchor, framedPoint, framedOwner, m.frame_sqDist]
  rcases DiskCovering.N23.Lower.Classification.PhysicalFrame.owner_edge D.boundary_le_fifteen m i with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]; exact h
  · rw [ha, hb]; exact h.symm

theorem framed_face_rod (m : CyclicMap D.B) (f : D.Face) {i : Fin D.m}
    (hi : i ∈ f.val) :
    sqDist (D.framedPoint m (D.witness f)) (D.framedPoint m (D.center i)) ≤ D.rho ^ 2 := by
  rw [D.framed_sqDist]
  exact D.witness_rods f hi

end StrictVoronoiCover
end
end DiskCovering.N23.Lower.Classification
