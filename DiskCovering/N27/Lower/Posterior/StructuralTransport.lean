module

public import DiskCovering.N27.Lower.PhaseClosure.SourceGraphTransport

@[expose] public section

namespace DiskCovering.N27.Posterior.StructuralTransport

open Residual Residual.SourcePathDomain Residual.SourceGraphTransport

abbrev Arm := Hub × Nat

/-- Source order and the original full/positive weights determine this array once. -/
def active (d : Data) : List Arm :=
  (d.geometry.rods.zipIdx.filter fun p =>
    decide (d.positiveScope = false ∨ 0 < d.weights.getD p.2 0)).map Prod.fst

theorem required_mem (d : Data) (e : d.Rod) (he : d.Required e) :
    d.geometry.rods.get e ∈ active d := by
  have hm : (d.geometry.rods.get e, e.val) ∈ d.geometry.rods.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by
      rw [List.get_eq_getElem, List.getElem?_eq_getElem e.isLt])
  apply List.mem_map.mpr
  exact ⟨(d.geometry.rods.get e, e.val), List.mem_filter.mpr ⟨hm, decide_eq_true he⟩, rfl⟩

variable {n m : Nat} {d : Data} {g : Target (n+1) m}
  {frame : Exact.CyclicAngleTransport.Data (n+1)}

def armCheck (t : Certificate d g frame) : Arm → Bool
  | (.face f, v) => decide ((t.face f).Valid g ∧ (t.face f).Contains (t.center v))
  | (.anchor a, v) => if h : a < n+1 then
      decide (t.center v = g.owner (frame.anchor ⟨a,h⟩) ∨
        t.center v = g.owner (Cyclic.next (frame.anchor ⟨a,h⟩)))
    else false

@[noinline] def gate (t : Certificate d g frame) (arms : List Arm) : Bool :=
  decide (d.geometry.B = n+1) && arms.all (armCheck t)

theorem checked (t : Certificate d g frame) {arms : List Arm}
    (rows : arms = active d) (h : gate t arms = true) : t.check = true := by
  have both := Bool.and_eq_true_iff.mp h
  apply decide_eq_true
  refine ⟨of_decide_eq_true both.1, ?_⟩
  intro e he
  have hm := required_mem d e he
  rw [← rows] at hm
  have ht := List.all_eq_true.mp both.2 _ hm
  rcases hp : d.geometry.rods.get e with ⟨hub,v⟩
  rw [hp] at ht
  cases hub with
  | face f => simpa only [Certificate.ArmValid, hp] using of_decide_eq_true ht
  | anchor a =>
      simp only [Certificate.ArmValid, hp]
      by_cases ha : a < n+1
      · exact ⟨⟨a,ha⟩, rfl, of_decide_eq_true (by simpa only [armCheck, dite_eq_left ha] using ht)⟩
      · simp [armCheck, ha] at ht

end DiskCovering.N27.Posterior.StructuralTransport
