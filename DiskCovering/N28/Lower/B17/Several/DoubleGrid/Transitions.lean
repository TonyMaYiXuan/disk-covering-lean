module

public import DiskCovering.N28.Lower.B17.OneEar.PathCertificate
public import DiskCovering.N28.Lower.B17.Several.Walk
public import DiskCovering.N28.Lower.B17.Several.DoubleData
meta import DiskCovering.N28.Lower.B17.OneEar.PathCertificate
meta import DiskCovering.N28.Lower.B17.Several.Walk
meta import DiskCovering.N28.Lower.B17.Several.DoubleData

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.DoubleGrid.Double
open DiskCovering.N28.Lower.B17.OneEar (Cell Angle r R S t next lowerBox upperBox legFee)
open B16.OwnerCaps.Radial.Grid (read num upperA)
open Minimality.ThreeFan (L)
open DiskCovering.N28.Lower.B17.RadialArc (edge)
abbrev Box:=Fin DiskCovering.N28.Lower.B17.Several.DoubleData.size
abbrev Length:=Fin 7
def slope : ℚ:=109/10
def pathData:=read DiskCovering.N28.Lower.B17.Several.DoubleData.paths
def jumpData:=read DiskCovering.N28.Lower.B17.Several.DoubleData.jumps
def laneData:=read DiskCovering.N28.Lower.B17.Several.DoubleData.ordinary
def rectData:=read DiskCovering.N28.Lower.B17.Several.DoubleData.rectangles
def indexData:=read DiskCovering.N28.Lower.B17.Several.DoubleData.directory
attribute [irreducible] pathData jumpData laneData rectData indexData
def V (n : Nat) (i : Cell):=num pathData (1024*n+i.val)
def W (n : Nat) (i : Cell):=num jumpData (1024*(n-3)+i.val)
def left (l : Length):=(13-l.val)/2
def right (l : Length):=(14-l.val)/2
def X (l : Length) (n : Nat) (i : Cell):=if n=0 then W (left l) i
    else num laneData (1024*(l.val*(l.val-1)/2+(n-1))+i.val)
def arg (b : Box) (j : Nat):=num rectData (9*b.val+j)
def slot (b : Box) (j : Nat):=(rectData[9*b.val+j]?.getD (-1)).toNat
def box (i j : Cell):Box:=@Fin.ofNat DiskCovering.N28.Lower.B17.Several.DoubleData.size ⟨by decide⟩
   (indexData[DiskCovering.N28.Lower.B17.Several.DoubleData.side*(i.val/DiskCovering.N28.Lower.B17.Several.DoubleData.unit)+(j.val/DiskCovering.N28.Lower.B17.Several.DoubleData.unit)]?.getD (-1)).toNat
def need (l : Length) : ℚ:=if l=0 then 47/100 else 0

theorem zero : ∀ i : Cell,V 0 i=0 :=by native_decide
theorem halves (l : Length) :
    3≤left l ∧ left l≤7 ∧ 3≤right l ∧ right l≤7 ∧ l.val+left l+right l=13:=by fin_cases l <;>decide
/-- A single exact ordinary edge is shared by all 28 Bellman inequalities
on this pair of physical endpoint cells. -/
def transitions (i j : Cell):Bool:=
  let e:=edge slope i j
  decide (∀ n : Fin 7,V (n.val+1) i≤e+V n.val j) &&
  (List.finRange 7).all (fun l=>decide (∀ n:Fin l.val,X l (n.val+1) i≤e+X l n.val j))
private def Xnum (jumps lanes : Array Int) (l : Length) (n : Nat) (i : Cell) : ℤ :=
  if n=0 then OneEar.PathCertificate.numerator jumps (left l-3) i
  else OneEar.PathCertificate.numerator lanes (l.val*(l.val-1)/2+(n-1)) i

private theorem Xnum_eq (l : Length) (n : Nat) (i : Cell) :
    (Xnum jumpData laneData l n i : ℚ)/10^6 = X l n i := by
  by_cases h : n=0 <;> simp [Xnum, X, W, num, OneEar.PathCertificate.numerator, h, Nat.mul_comm]

private def priceFloor (e : ℚ) : ℤ := Int.floor (e*10^6)

private theorem price_diff_iff (e : ℚ) (u v : ℤ) :
    u-v ≤ priceFloor e ↔ (u:ℚ)/10^6 ≤ e+(v:ℚ)/10^6 := by
  rw [priceFloor, Int.le_floor, Int.cast_sub]
  constructor <;> intro h <;> linarith only [h]

private def fastPair (paths jumps lanes : Array Int) (floor : ℤ) (i j : Cell) : Bool :=
  (List.finRange 7).all (fun n => decide
    (OneEar.PathCertificate.numerator paths (n.val+1) i-OneEar.PathCertificate.numerator paths n.val j ≤ floor)) &&
  (List.finRange 7).all (fun l => (List.finRange l.val).all (fun n => decide
    (Xnum jumps lanes l (n.val+1) i-Xnum jumps lanes l n.val j ≤ floor)))

private theorem fast_pair_eq (i j : Cell) :
    fastPair pathData jumpData laneData (priceFloor (edge slope i j)) i j = transitions i j := by
  apply Bool.eq_iff_iff.mpr
  simp only [fastPair, transitions, Bool.and_eq_true_iff, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq, price_diff_iff, Xnum_eq]
  simp only [V, num, OneEar.PathCertificate.numerator, Nat.mul_comm]

private theorem edge_symmetric (i j : Cell) : edge slope i j = edge slope j i := by
  have w : DiskCovering.N28.Lower.B17.OneEar.width i j = DiskCovering.N28.Lower.B17.OneEar.width j i := add_comm _ _
  have d : DiskCovering.N28.Lower.B17.OneEar.distance i j = DiskCovering.N28.Lower.B17.OneEar.distance j i := max_comm _ _
  have g : DiskCovering.N28.Lower.B17.OneEar.gap i j = DiskCovering.N28.Lower.B17.OneEar.gap j i := by
    unfold DiskCovering.N28.Lower.B17.OneEar.gap
    rw [w,d]
    ring
  have tag : DiskCovering.N28.Lower.B17.OneEar.tangent i j = DiskCovering.N28.Lower.B17.OneEar.tangent j i := by
    apply Fin.ext
    change min 149 ((50 * DiskCovering.N28.Lower.B17.OneEar.gap i j + 1/2).floor.toNat - 1) =
      min 149 ((50 * DiskCovering.N28.Lower.B17.OneEar.gap j i + 1/2).floor.toNat - 1)
    rw [g]
  unfold edge B18.K8.EightShell.Price.edgeBox
  rw [w,tag,max_comm (R i-r j),mul_comm (r i) (r j)]
  ring_nf

private def checkPair (paths jumps lanes : Array Int) (i j : Cell) : Bool :=
  if i ≤ j then
    let bound := priceFloor (edge slope i j)
    fastPair paths jumps lanes bound i j && fastPair paths jumps lanes bound j i
  else true

@[noinline] private def verifyPairs (paths jumps lanes : Array Int) : Bool :=
  (List.finRange 1024).all fun i => (List.finRange 1024).all fun j => checkPair paths jumps lanes i j

private theorem pairsPassed : verifyPairs pathData jumpData laneData = true := by native_decide

private theorem checked_at (i j : Cell) : transitions i j=true := by
  have passed (x y : Cell) : checkPair pathData jumpData laneData x y = true :=
    List.all_eq_true.mp (List.all_eq_true.mp pairsPassed x (List.mem_finRange x)) y (List.mem_finRange y)
  rw [← fast_pair_eq]
  rcases le_total i j with h | h
  · have both := passed i j
    simp only [checkPair, ite_eq_left h, Bool.and_eq_true_iff] at both
    exact both.1
  · have both := passed j i
    simp only [checkPair, ite_eq_left h, Bool.and_eq_true_iff] at both
    rw [edge_symmetric i j]
    exact both.2

theorem advance (n : Fin 7) (i j : Cell) : V (n.val+1) i≤edge slope i j+V n.val j:=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (checked_at i j)).1) n
theorem short (l : Length) (n : Fin l.val) (i j : Cell) : X l (n.val+1) i≤edge slope i j+X l n.val j:=
  (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked_at i j)).2 l (List.mem_finRange _))) n
theorem total (l : Length) :
    ∀ i : Cell,35*upperA-need l < X l l.val i+W (right l) i+2*(3141592/10^6)*slope :=by
  revert l; native_decide

end DiskCovering.N28.Lower.B17.Several.DoubleGrid.Double
