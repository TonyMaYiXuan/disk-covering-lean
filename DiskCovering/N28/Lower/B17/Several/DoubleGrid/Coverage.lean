module

public import DiskCovering.N28.Lower.B17.Several.DoubleGrid.Transitions
meta import DiskCovering.N28.Lower.B17.Several.DoubleGrid.Transitions

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.DoubleGrid.Double
open DiskCovering.N28.Lower.B17.OneEar (Cell Angle r R S t next lowerBox upperBox legFee)
open B16.OwnerCaps.Radial.Grid (read num upperA)
open Minimality.ThreeFan (L)
open DiskCovering.N28.Lower.B17.RadialArc (edge)

def input (b : Box) (i j : Cell) : Prop:=
    0≤arg b 3 ∧ arg b 3≤r i ∧ R i≤arg b 4 ∧ 0≤arg b 5 ∧ arg b 5≤r j ∧ R j≤arg b 6 ∧
    arg b 3*arg b 5≤2*slope ∧ S i+S j+45538/100000≤arg b 7 ∧
    ∀ k : Fin 5,W (k.val+3) i-V (k.val+3) j≤arg b 8
instance (b : Box) (i j : Cell) : Decidable (input b i j):=by unfold input;infer_instance
private def value (table : Array Int) (index : Nat) : ℤ :=
  table[index]?.getD 0

private theorem scaled_le (u v : ℤ) :
    (u:ℚ)/10^6 ≤ (v:ℚ)/10^6 ↔ u ≤ v := by
  rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 10^6), Int.cast_le]
private theorem scaled_nonneg (u : ℤ) :
    0 ≤ (u:ℚ)/10^6 ↔ 0 ≤ u := by
  simpa only [Int.cast_zero, zero_div] using scaled_le 0 u
private theorem product_le (l k : ℤ) :
    (l:ℚ)/10^6*((k:ℚ)/10^6) ≤ 2*slope ↔ l*k ≤ 21800000000000 := by
  have identity : (l:ℚ)/10^6*((k:ℚ)/10^6) =
      ((l*k:ℤ):ℚ)/(10^12) := by push_cast; ring
  rw [identity, div_le_iff₀ (by norm_num : (0 : ℚ) < 10^12)]
  norm_num [slope]
  exact_mod_cast (Iff.rfl : l*k ≤ 21800000000000 ↔ l*k ≤ 21800000000000)
private theorem window_le (x y v : ℤ) :
    (x:ℚ)/10^6+(y:ℚ)/10^6+45538/100000 ≤ (v:ℚ)/10^6 ↔ x+y+455380 ≤ v := by
  have h : (x:ℚ)/10^6+(y:ℚ)/10^6+45538/100000 =
      ((x+y+455380:ℤ):ℚ)/10^6 := by push_cast; ring
  rw [h, scaled_le]
private theorem amount_le (w v q : ℤ) :
    (w:ℚ)/10^6-(v:ℚ)/10^6 ≤ (q:ℚ)/10^6 ↔ w-v ≤ q := by
  have h : (w:ℚ)/10^6-(v:ℚ)/10^6 = ((w-v:ℤ):ℚ)/10^6 := by push_cast; ring
  rw [h, scaled_le]

private def boxInput (rects radii angles paths jumps : Array Int) (b : Box) (i j : Cell) : Bool :=
  let l := value rects (9*b.val+3)
  let h := value rects (9*b.val+4)
  let k := value rects (9*b.val+5)
  let g := value rects (9*b.val+6)
  let cap := value rects (9*b.val+7)
  let quote := value rects (9*b.val+8)
  decide (0≤l ∧ l≤value radii (2*i.val) ∧ value radii (2*i.val+1)≤h ∧
    0≤k ∧ k≤value radii (2*j.val) ∧ value radii (2*j.val+1)≤g ∧
    l*k≤21800000000000 ∧ value angles i.val+value angles j.val+455380≤cap) &&
  (List.finRange 5).all fun n =>
    decide (value jumps (1024*((n.val+3)-3)+i.val)-value paths (1024*(n.val+3)+j.val)≤quote)

private theorem box_input_iff (b : Box) (i j : Cell) :
    boxInput rectData DiskCovering.N28.Lower.B17.OneEar.radii DiskCovering.N28.Lower.B17.OneEar.angles pathData jumpData b i j = true ↔ input b i j := by
  simp only [boxInput, Bool.and_eq_true_iff, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  simp only [input, arg, r, R, S, W, V, num, value, scaled_le, scaled_nonneg,
    product_le, window_le, amount_le, and_assoc]

private theorem cover : ∀ i j : Cell,
    boxInput rectData DiskCovering.N28.Lower.B17.OneEar.radii DiskCovering.N28.Lower.B17.OneEar.angles pathData jumpData (box i j) i j = true := by
  native_decide

theorem enclosure (i j : Cell) : input (box i j) i j :=
  (box_input_iff (box i j) i j).mp (cover i j)


theorem mid : ∀i : Cell,S i≤22769/100000:=by native_decide

end DiskCovering.N28.Lower.B17.Several.DoubleGrid.Double
