module

public import DiskCovering.N25.Lower.Classification.Annulus.LocalFilling

@[expose] public section

/-! In a quadrilateral or a pentagon a compatible triangulation is a fan.
Every boundary edge has a third vertex in the polygon by local filling.
In a pentagon without a fan the diagonal edges form a matching and their
ear triangles can cover at most four of the five boundary edges. -/

namespace DiskCovering.N25.Lower.Classification.Annulus.SmallPolygon
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def step {n : Nat} (i : Fin n) (k : Nat) : Fin n := ⟨(i.val+k)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def bitEdge {n : Nat} (d : Fin n → Bool) (i j : Fin n) : Bool :=
  decide (j=step i 1 ∨ i=step j 1 ∨ (j=step i 2 ∧ d i=true) ∨ (i=step j 2 ∧ d j=true))

def Third {n : Nat} (d : Fin n → Bool) : Prop :=
  ∀ i,∃ j,bitEdge d i j=true ∧ bitEdge d (step i 1) j=true

def Fan {n : Nat} (d : Fin n → Bool) : Prop :=
  ∃ i,∀ j,j≠i → bitEdge d i j=true

instance {n : Nat} (d : Fin n → Bool) : Decidable (Third d) := by
  dsimp only [Third]; infer_instance
instance {n : Nat} (d : Fin n → Bool) : Decidable (Fan d) := by
  dsimp only [Fan]; infer_instance

def DistanceCover (n : Nat) : Prop :=
  ∀ i j : Fin n, i≠j → j=step i 1 ∨ i=step j 1 ∨ j=step i 2 ∨ i=step j 2

instance (n : Nat) : Decidable (DistanceCover n) := by
  dsimp only [DistanceCover]; infer_instance

theorem quadrilateral : DistanceCover 4 ∧ ∀ d : Fin 4 → Bool,Third d → Fan d := by decide +kernel
theorem pentagon : DistanceCover 5 ∧ ∀ d : Fin 5 → Bool,Third d → Fan d := by decide +kernel

theorem next_eq {n : Nat} (i : Fin n) : step i 1=finRotate n i := by
  apply Fin.ext
  simp only [step,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_mk]

variable {ρ : ℝ} (C : Prepared25 ρ) {n : Nat} (V : Fin n ↪ Fin C.m)
variable (sides : ∀ i, VoronoiAdjacent C.center (V i) (V (finRotate n i)))

/- A genuine hub of a compatible triangulation, with every radius an original edge. -/
include sides in
theorem actual (size : n=4 ∨ n=5) (full : C.centralBlock=interiorSites C.center)
    (outer : ∀ i, V i∈unitBoundaryCells C.center ∨ V (finRotate n i)∈unitBoundaryCells C.center)
    (D : Data C.center C.centralBlock) (t : Fin D.size) (remote : D.support t∉DiskCovering.N25.Lower.Classification.Annulus.LocalFilling.vertices C V) :
    ∃ i,∀ j,j≠i → VoronoiAdjacent C.center (V i) (V j) := by
  classical
  obtain ⟨dist,fan,period⟩ : DistanceCover n ∧ (∀ d : Fin n → Bool,Third d → Fan d) ∧
      ∀ i : Fin n,finRotate n (finRotate n i)≠i := by
    rcases size with rfl|rfl
    · exact ⟨quadrilateral.1,quadrilateral.2,by decide +kernel⟩
    · exact ⟨pentagon.1,pentagon.2,by decide +kernel⟩
  let adj := fun i j => VoronoiAdjacent C.center (V i) (V j)
  let d := fun i => decide (adj i (step i 2))
  have one (i : Fin n) : adj i (step i 1) := by rw [next_eq]; exact sides i
  have encode (i j : Fin n) : bitEdge d i j=true ↔ adj i j := by
    rw [bitEdge,decide_eq_true_eq]
    constructor
    · rintro (rfl|rfl|⟨rfl,h⟩|⟨rfl,h⟩)
      · exact one i
      · exact (one j).symm
      · exact of_decide_eq_true h
      · exact (show adj j (step j 2) from of_decide_eq_true h).symm
    · intro h
      rcases dist i j (fun e => h.1 (congrArg V e)) with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl ⟨e,decide_eq_true (e ▸ h)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨e,decide_eq_true (e ▸ h.symm)⟩))
  obtain ⟨i,hi⟩ := fan d (by
    intro x
    obtain ⟨j,h,k⟩ := DiskCovering.N25.Lower.Classification.Annulus.LocalFilling.third C V sides full outer D t remote period x
    exact ⟨j,(encode _ _).mpr h,(encode _ _).mpr (by rwa [next_eq])⟩)
  exact ⟨i,fun j hj => (encode i j).mp (hi j hj)⟩

end DiskCovering.N25.Lower.Classification.Annulus.SmallPolygon
