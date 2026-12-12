module

public import DiskCovering.N20.Lower.Classification.OrderedRealization

@[expose] public section

/-! The actual prepared covering, with only proved cardinality casts,
supplies an ordered realization of its complete physical face network.
Normalization subtracts the first SWITCH turn, namely `turns 1`.
-/

namespace DiskCovering.N20.Lower.Classification.LiteralTransport.Actual
open Geometry.Basic (Rotation)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.AngularGeometry Residual.Forest
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
noncomputable section

variable {R : ℝ} (D : DiskCovering.N20.Lower.Classification.Data R)

def ownerIndex {n : ℕ} (hB : D.cycle.count=n+1) (i : Fin (n+1)) : Fin D.cycle.count :=
  Fin.cast hB.symm i

theorem ownerIndex_next {n : ℕ} (hB : D.cycle.count=n+1) (i : Fin (n+1)) :
    ownerIndex D hB (finRotate (n+1) i)=D.cycle.next (ownerIndex D hB i) := by
  apply Fin.ext
  change (finRotate (n+1) i).val=(i.val+1)%D.cycle.count
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hB]

def networkAt {n : ℕ} (h20 : D.prepared.m=20) (hB : D.cycle.count=n+1) :
    Network 20 (n+1) D.prepared.toPreparedCover.faces.card where
  owner i := Fin.cast h20 (D.cycle.owner (ownerIndex D hB i))
  face f j := Fin.cast h20 ((faceIndex D f).labels j)

private theorem center_cast_back (h20 : D.prepared.m=20) (i : Fin D.prepared.m) :
    Fin.cast h20.symm (Fin.cast h20 i)=i := by
  apply Fin.ext
  rfl

def realizationAt {n : ℕ} (h20 : D.prepared.m=20) (hB : D.cycle.count=n+1) :
    Realization (networkAt D h20 hB) D.workingRadius where
  center i := D.prepared.center (Fin.cast h20.symm i)
  anchor i := D.anchor (ownerIndex D hB i)
  witness f := D.faceWitness (faceIndex D f)
  unit_anchor i := D.anchor_unit (ownerIndex D hB i)
  left_rod := by
    intro i
    change sqDist (D.anchor (ownerIndex D hB i))
      (D.prepared.center (Fin.cast h20.symm
        (Fin.cast h20 (D.cycle.owner (ownerIndex D hB i))))) ≤ D.workingRadius^2
    rw [center_cast_back]
    exact (D.anchor_rods (ownerIndex D hB i)).1
  right_rod := by
    intro i
    change sqDist (D.anchor (ownerIndex D hB i))
      (D.prepared.center (Fin.cast h20.symm
        (Fin.cast h20 (D.cycle.owner (ownerIndex D hB (finRotate (n+1) i)))))) ≤ D.workingRadius^2
    rw [center_cast_back,ownerIndex_next]
    exact (D.anchor_rods (ownerIndex D hB i)).2
  face_rod := by
    intro f j
    change sqDist (D.faceWitness (faceIndex D f))
      (D.prepared.center (Fin.cast h20.symm (Fin.cast h20 ((faceIndex D f).labels j)))) ≤
        D.workingRadius^2
    rw [center_cast_back]
    exact D.faceWitness_rods (faceIndex D f) ((faceIndex D f).labels_mem j)

theorem realizationAt_covers {n : ℕ} (h20 : D.prepared.m=20) (hB : D.cycle.count=n+1) :
    covers 20 (realizationAt D h20 hB).center D.workingRadius := by
  refine ⟨D.workingRadius_pos.le,?_⟩
  intro p hp
  obtain ⟨i,hi⟩ := D.prepared.cover.2 p hp
  refine ⟨Fin.cast h20 i,?_⟩
  change sqDist p (D.prepared.center (Fin.cast h20.symm (Fin.cast h20 i))) ≤ D.workingRadius^2
  rwa [center_cast_back]

theorem realizationAt_anchor {n : ℕ} (h20 : D.prepared.m=20)
    (hB : D.cycle.count=n+1) (i : Fin (n+1)) :
    (realizationAt D h20 hB).anchor i=boundaryPoint (cycleTurns D.cycle n hB i.succ) := by
  change boundaryPoint (D.cycle.turns (ownerIndex D hB i).succ)=
    boundaryPoint (D.cycle.turns (Fin.cast (by omega : n+2=D.cycle.count+1) i.succ))
  congr 2

def initialRotation {n : ℕ} (hB : D.cycle.count=n+1) : Rotation :=
  turnRotation (cycleTurns D.cycle n hB (0 : Fin (n+1)).succ)

def orderedRealizationAt {n : ℕ} (hRU : R ≤ radiusUpper)
    (h20 : D.prepared.m=20) (hB : D.cycle.count=n+1) :
    OrderedRealization (networkAt D h20 hB) D.workingRadius where
  realization := (realizationAt D h20 hB).rotate (initialRotation D hB)
  angles := anglesOfTurns (cycleTurns D.cycle n hB)
  ordered := actual_cycle_ordered D.cycle D.prepared.normalizedCover
    (D.below_ceiling.trans_le hRU) hB
  anchors := by
    intro i
    change (initialRotation D hB).apply ((realizationAt D h20 hB).anchor i)=_
    rw [realizationAt_anchor]
    exact normalized_turns (cycleTurns D.cycle n hB) i

@[simp] theorem orderedRealizationAt_center {n : ℕ} (hRU : R ≤ radiusUpper)
    (h20 : D.prepared.m=20) (hB : D.cycle.count=n+1) (i : Fin 20) :
    (orderedRealizationAt D hRU h20 hB).realization.center i=
      (initialRotation D hB).apply (D.prepared.center (Fin.cast h20.symm i)) := rfl

@[simp] theorem orderedRealizationAt_witness {n : ℕ} (hRU : R ≤ radiusUpper)
    (h20 : D.prepared.m=20) (hB : D.cycle.count=n+1)
    (f : Fin D.prepared.toPreparedCover.faces.card) :
    (orderedRealizationAt D hRU h20 hB).realization.witness f=
      (initialRotation D hB).apply (D.faceWitness (faceIndex D f)) := rfl

end
end DiskCovering.N20.Lower.Classification.LiteralTransport.Actual
