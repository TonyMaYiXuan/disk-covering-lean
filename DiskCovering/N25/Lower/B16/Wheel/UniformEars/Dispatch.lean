module

public import DiskCovering.N25.Lower.B16.Wheel.UniformEars.Block000

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.UniformEars
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.N25.Lower.B16.Wheel.Frame DiskCovering.N25.Lower.B16.Wheel.Shapes DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase

def chordRow (i : Fin 16) : Entry :=
  Block000.rows.get ⟨i.val,by rw [Block000.block_sound.2.1]; exact i.isLt⟩

theorem chord_checked (i : Fin 16) : (chordRow i).check=true :=
  List.all_eq_true.mp Block000.block_sound.2.2 _ (List.get_mem _ _)

def target (slot : Nat) : Shape :=
  if e : slot<13 then mode (EnergyBlocks.Energy.source (finalSource ⟨slot,e⟩))
  else if p : slot<29 then mode (pathHeader (chordRow ⟨slot-13,by omega⟩).mask)
  else fun _ => 0

def «matches» (mask : Fin 256) (code : Nat) : Bool :=
  decide (code/16≤29) && Finset.univ.checkAll (fun i : Fin 8 =>
    decide (target (code/16) i=DiskCovering.N25.Lower.B16.Wheel.Frame.step (DiskCovering.N25.Lower.B16.Wheel.Dispatch.orient code) (bits mask.val) i))

def check (codes : Array Nat) : Bool :=
  Finset.univ.checkAll (fun i : Fin 256 => «matches» i (codes.getD i.val 10000))

theorem reduce {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)
    (A : Ordered C hB) (T : CatalogPlacement C hB) (wheel : T.row=21)
    (flat : ∀i,A.steps i=2) (codes : Array Nat) (ok : check codes=true) : UniformTwoSteps C hB := by
  let s := digit C hB A
  let b := encode s
  let k := codes.getD b.val 10000
  let v := k/16
  let m := DiskCovering.N25.Lower.B16.Wheel.Dispatch.orient k
  have tested : «matches» b k=true := (Finset.checkAll_eq_true _ _).mp ok b (Finset.mem_univ _)
  obtain ⟨_,witness⟩ := Bool.and_eq_true_iff.mp tested
  have transport : target v=DiskCovering.N25.Lower.B16.Wheel.Frame.step m s := by
    funext i
    have h : target v i=bits b.val (rim m i) :=
      of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp witness i (Finset.mem_univ _))
    exact h.trans (bit_correct s (digit_lt C hB A) (rim m i))
  by_cases e : v<13
  · exact False.elim (by_energy C hB A T wheel flat m ⟨v,e⟩
      (by simpa only [target,dite_eq_left e] using transport))
  by_cases p : v<29
  · let i : Fin 16 := ⟨v-13,by omega⟩
    exact False.elim (by_paths C hB A T wheel flat m (chordRow i) (chord_checked i)
      (by simpa only [target,dite_eq_right e,dite_eq_left p,i] using transport))
  · apply candidate C hB A T wheel flat
    have inj : Function.Injective (rim m) := by
      intro x y he
      have ev := congrArg Fin.val he
      have := m.shift.isLt
      have := x.isLt
      have := y.isLt
      apply Fin.ext
      cases re : m.reversed <;> simp [rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,re] at ev <;> omega
    intro i
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
    have atJ := (congrFun transport j).symm
    change digit C hB A (rim m j) = target v j at atJ
    simpa only [target,dite_eq_right e,dite_eq_right p] using atJ

end DiskCovering.N25.Lower.B16.Wheel.UniformEars
