module

public import DiskCovering.N29.Lower.Residual.Bridge.RealBank

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank
open DiskCovering.N29.Lower.Classification
open scoped Classical
noncomputable section

def signed (i : Id) := ref i<0
instance (i : Id) : Decidable (signed i) := by unfold signed;infer_instance
def sameOrbit (g h : Run→ℕ) := g=h ∨ g=reflected h

def plainRow (i : Id) : Bool := if signed i then true else
  let g := wordAt i
  checkedSingleReplay i && (matchesBounded g false && matchesBounded (reflected g) true)

def allPlain := (List.finRange 8204).all plainRow

def plainSlice (width block : Nat) : Bool :=
  (List.range width).all fun j =>
    if h : width*block+j < 8204 then plainRow ⟨width*block+j,h⟩ else true

theorem first_of_slices (verified : ∀ block : Fin 16, plainSlice 16 block.val = true) :
    plainSlice 256 0 = true := by
  apply List.all_eq_true.mpr
  intro j mem
  have below := List.mem_range.mp mem
  have covers := List.all_eq_true.mp (verified ⟨j/16,by omega⟩)
    (j%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have idx : 16*(j/16)+j%16 = j := by omega
  simpa only [Nat.mul_zero, Nat.zero_add, idx] using covers

theorem all_of_slices (verified : ∀ block : Fin 33, plainSlice 256 block.val = true) :
    allPlain = true := by
  apply List.all_eq_true.mpr
  intro i _
  have bound : i.val/256 < 33 := by omega
  have covers := List.all_eq_true.mp (verified ⟨i.val/256,bound⟩)
    (i.val%256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have idx : 256 * (i.val / 256) + i.val % 256 = i.val := by omega
  simpa only [idx, i.isLt, dite_true, Fin.eta] using covers

theorem uncaptured {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {x : Fin n} {g : Run→ℕ} (all : allPlain=true) (R : Physical D x g) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) :
    ∀ i : Id,sameOrbit g (wordAt i) → signed i := by
  intro i orbit
  by_contra plain
  have result := List.all_eq_true.mp all i (List.mem_finRange i)
  have combine : checked i=true ∧ «matches» (wordAt i) false=true ∧ «matches» (reflected (wordAt i)) true=true := by
    simpa [plainRow,plain,Bool.and_eq_true, ←checked_eq_single_replay, ←matches_eq_bounded] using result
  rcases orbit with direct|reverse
  · subst g
    obtain ⟨B⟩ := charge_placement R false combine.2.1
    exact exclude B i rfl combine.1 hr hu
  · subst g
    obtain ⟨B⟩ := charge_placement R true combine.2.2
    have twice : sourceFor (reflected (wordAt i)) true=wordAt i := by
      funext j
      exact congrArg (wordAt i) ((by decide : ∀ j : Run,flipRun (flipRun j)=j) j)
    exact exclude B i twice combine.1 hr hu

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank
