module

public import DiskCovering.N29.Lower.B16.SingleEarMatrixGrid
public import DiskCovering.N29.Lower.B16.Ear.ElevenData
meta import DiskCovering.N29.Lower.B16.SingleEarMatrixGrid
meta import DiskCovering.N29.Lower.B16.Ear.ElevenData

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (η)
open Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B17.Classification.SeventeenEleven.Domain
open DiskCovering.N29.Lower.Classification.AnnularPrice (Price)
abbrev Bin:=Fin 384
def node (k : ℕ) : ℚ := B18.Classification.Eighteen.Chord.q-1+(k:ℚ)^2/384^2
def cell (i : Bin) : Bounds := ⟨node i.val,node (i.val+1)⟩
def level (k : ℕ) (i : Bin) : ℚ := (levels[384*k+i.val]?.getD 0:ℚ)/denominator
def threshold (b : Bool) (i j : Bin) : ℚ :=
  if b then (minimal:ℚ)/denominator-level 7 i-level 7 j else
    (List.range 7).foldl (fun n k=>max n (max (level (k+1) i-level k j) (level (k+1) j-level k i))) (-200)
def test (b : Bool) (i j : Bin) := DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.run (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.bonus b) ⟨η,DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope,threshold b i j⟩ (cell i) (cell j) ⟨0,1⟩ 40
def statePrice : ℚ := (minimal:ℚ)/denominator
theorem floors : ∀ i : Bin,level 0 i=0 := by native_decide
theorem delta : ∀ (k : Fin 7) (i j : Bin),level (k.val+1) i-level k.val j≤threshold false i j ∧
    level (k.val+1) j-level k.val i≤threshold false i j := by
  intro k i j
  have mem : k.val∈List.range 7 := List.mem_range.mpr k.isLt
  let f:=fun t:ℕ=>max (level (t+1) i-level t j) (level (t+1) j-level t i)
  have above (l : List ℕ) (a : ℚ) : a≤l.foldl (fun n t=>max n (f t)) a := by
    induction l generalizing a with
    | nil => exact le_rfl
    | cons u r ih => exact (le_max_left _ _).trans (ih _)
  have inc (l : List ℕ) (a : ℚ) (m : k.val∈l) : f k.val≤l.foldl (fun n t=>max n (f t)) a := by
    induction l generalizing a with
    | nil => simp at m
    | cons u r ih =>
      rcases List.mem_cons.mp m with same|later
      · rw [same];exact (le_max_right _ _).trans (above r _)
      · exact ih _ later
  exact ⟨(le_max_left _ _).trans (inc _ (-200) mem),(le_max_right _ _).trans (inc _ (-200) mem)⟩
theorem budget : 13*(13/10:ℚ)+11*unit<statePrice+2*(DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope+η)*(3141592/1000000:ℚ) := by
  norm_num [unit,η,DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope,statePrice,minimal,denominator]

noncomputable section
theorem cover {x : ℝ} (h : Contains ownerRange x) : ∃ i : Bin,Contains (cell i) x := by
  by_contra absent
  have no (i : Bin) : ¬Contains (cell i) x := fun h'=>absent ⟨i,h'⟩
  have base : (node 0:ℝ)≤x := by simpa [node,ownerRange] using h.1
  have stop : x≤(node 384:ℝ) := h.2.trans (by norm_num [node,ownerRange,far,B18.Classification.Eighteen.Chord.q])
  have pass (k : ℕ) : k<384 → (node (k+1):ℝ)<x := by
    induction k with
    | zero => intro _;by_contra! bad;exact no 0 ⟨base,bad⟩
    | succ k ih => intro hk;by_contra! bad;exact no ⟨k+1,hk⟩ ⟨(ih (by omega)).le,bad⟩
  exact (pass 383 (by decide)).not_ge stop
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven
