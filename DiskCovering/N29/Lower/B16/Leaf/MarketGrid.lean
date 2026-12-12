module

public import DiskCovering.N29.Lower.B16.Leaf.MarketCheck
public import DiskCovering.N29.Lower.B16.Leaf.MarketData
public import DiskCovering.N29.Lower.B16.SingleEarMatrixGrid
meta import DiskCovering.N29.Lower.B16.Leaf.MarketCheck
meta import DiskCovering.N29.Lower.B16.Leaf.MarketData
meta import DiskCovering.N29.Lower.B16.SingleEarMatrixGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market
open Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
abbrev Bin := DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.Bin
abbrev cell := DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.cell
def stage (g : Bool) (k:ℕ) (i:Bin) : ℚ := (((if g then levels3 else levels2)[144*k+i.val]?.getD 0:ℤ):ℚ)/1000000
def minimum (g : Bool) : ℚ := ((if g then minimal3 else minimal2:ℤ):ℚ)/1000000
def last (g : Bool) : ℕ := if g then 6 else 7
def threshold (g jump : Bool) (i j : Bin) : ℚ :=
  if jump then minimum g-stage g 7 i-stage g (last g) j else
    (List.range 7).foldl (fun n k=>max n (max (stage g (k+1) i-stage g k j) (stage g (k+1) j-stage g k i))) (-200)
def check (g jump : Bool) (i j : Bin) :=
  if jump then run g (threshold g true i j) (cell i) (cell j) ⟨0,3/2⟩ 44
  else DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.run 0 (rule g (threshold g false i j)) (cell i) (cell j) ⟨0,1⟩ 44
theorem bottom : ∀ (g:Bool) (i:Bin),stage g 0 i=0 := by native_decide
theorem delta (g:Bool) : ∀ (k : Fin 7) (i j : Bin),stage g (k.val+1) i-stage g k.val j≤threshold g false i j ∧
    stage g (k.val+1) j-stage g k.val i≤threshold g false i j := by
  intro k i j
  have mem : k.val∈List.range 7 := List.mem_range.mpr k.isLt
  let f:=fun t:ℕ=>max (stage g (t+1) i-stage g t j) (stage g (t+1) j-stage g t i)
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
def leastShell (g : Bool) : ℚ := if g then 10 else 11
theorem arithmetic (g:Bool) : (22-leastShell g)*(13/10)+leastShell g*DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.unit g<
    minimum g+2*(slope g+DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g)*(3141592/1000000) := by
  cases g <;> norm_num [leastShell,minimum,minimal2,minimal3,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.unit,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate,slope]
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market
