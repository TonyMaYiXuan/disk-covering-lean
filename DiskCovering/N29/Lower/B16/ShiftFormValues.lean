module

public import DiskCovering.N29.Lower.B16.ShiftForms

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.Price
open DiskCovering.N29.Lower.Classification (cycleNext)
open Geometry.Basic (cross dot sqNorm vadd vsub)
open Geometry.Rod (orient)
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators
noncomputable section

theorem norm_value (z : Node→Point) (a : Node) : Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value z (nrm a)=sqNorm (z a) := by
  simp only [nrm,bil,Bool.false_eq_true,ite_false,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value]
  dsimp [dot,sqNorm];ring

theorem pair_value (z : Node→Point) (l t : Pair) (b : Bool) : Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value z (pair l t b)=
    (if b then cross else dot) (vsub (z l.1) (z l.2)) (vsub (z t.1) (z t.2)) := by
  cases b <;> simp [pair,bil,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,vsub,cross,dot] <;> ring

theorem zero_value {p : Pose} {h o : O→Point} {s : Shell→Point} {r : ℝ}
    (Z : Placed p h o s r) (j : Fin 2) (b c imag : Bool) :
    Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value Z.z (pair (leftPair j b) (rightPair j c) imag)=0 := by
  have l : vsub (Z.z (leftPair j b).1) (Z.z (leftPair j b).2)=lhs Z.z j b := by cases b <;> rfl
  have t : vsub (Z.z (rightPair j c).1) (Z.z (rightPair j c).2)=rhs Z.z j c := by cases c <;> rfl
  rw [pair_value,l,t]
  cases imag
  · exact (Z.zero j b c).1
  · exact (Z.zero j b c).2

theorem poly_value {m : ℕ} [NeZero m] (z : Node→Point) (f : Fin m→Node) :
    Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value z (poly f)=∑ i,cross (z (f i)) (z (f (i+1)))/2 := by
  simp only [poly,value_all,value_weight,bil,ite_true,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem tri_value (z : Node→Point) (a b c : Node) : Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value z (triangle a b c)=
    Geometry.Rod.orient (z a) (z b) (z c)/2 := by
  simp [triangle,bil,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Geometry.Rod.orient,cross,vsub]
  ring

theorem net_value (z : Node→Point) : Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value z remnant=net z := by
  simp only [remnant,value_append,value_weight,poly_value,value_all,tri_value,Rat.cast_neg,Rat.cast_one]
  unfold net outerArea sooMass
  ring

theorem across_value (z : Node→Point) (i : O) : Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value z (acrossRow i)=
    DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine (z (anchorN i)) (z (apexN i)) (z (centerO i)) (z (centerO (i+1)))+
    (49/10)*sqDist (z (anchorN i)) (z (centerO i)) := by
  simp [acrossRow,sq,pair_value,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine,vsub,vadd,dot,sqDist,sqNorm]
  ring

theorem wind_value (z : Node→Point) : Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value z winding=DiskCovering.N29.Lower.B16.Classification.SixteenWind.form (z∘anchorN) := by
  have two : ∀ i : O,cycleNext (cycleNext i)=i+2 := by decide
  unfold DiskCovering.N29.Lower.B16.Classification.SixteenWind.form winding
  simp only [value_all,value_append,value_weight,norm_value,bil,Bool.false_eq_true,ite_false,ite_true,
    value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Function.comp_apply,two]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

def Valid (z : Node→Point) (t : Row) : Prop :=
  if equality t then Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value z (row t)=(budget t:ℝ) else Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value z (row t)≤(budget t:ℝ)

theorem valid {p : Pose} {h o : O→Point} {s : Shell→Point} {r : ℝ} (Z : Placed p h o s r)
    (P : Paid Z.z r) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : ∀ t : Row,Valid Z.z t := by
  have small := pow_le_pow_left₀ hr hu 2
  have A : 0≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ) := by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
  intro t
  cases t with
  | leg e => simpa [Valid,equality,row,budget,sq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value] using (Z.rods e).trans small
  | unit i => simpa [Valid,equality,row,budget,norm_value] using Z.order.unit_length i
  | zero j b c imag => simpa [Valid,equality,row,budget] using zero_value Z j b c imag
  | outer =>
    have bound:=P.whole.trans (mul_le_mul_of_nonneg_left small (show 0≤40*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ) by positivity))
    simpa [Valid,equality,row,budget,poly_value,outerArea] using bound
  | shell =>
    have bound:=P.innerHi.trans (mul_le_mul_of_nonneg_left small (show 0≤13*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ) by positivity))
    simpa [Valid,equality,row,budget,poly_value,shellMass,shellPoly,Function.comp_def] using bound
  | net =>
    have bound:=P.remaining.trans (mul_le_mul_of_nonneg_left small (show 0≤24*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ) by positivity))
    simpa [Valid,equality,row,budget,net_value] using bound
  | negNet =>
    simpa [Valid,equality,row,budget,net_value,neg_mul] using neg_le_neg P.floor
  | ownerLo i => simpa [Valid,equality,row,budget,norm_value] using neg_le_neg (P.radial.outer i)
  | shellLo j => simpa [Valid,equality,row,budget,norm_value] using neg_le_neg (P.radial.shell j)
  | moment => simpa [Valid,equality,row,budget,norm_value,neg_div,OwnerMoment] using neg_le_neg P.moment
  | affine i =>
    have bound := (P.sides i).trans (mul_le_mul_of_nonneg_left small (by norm_num : 0≤(59/10:ℝ)))
    simpa [Valid,equality,row,budget,across_value] using bound
  | crossSum =>
    simpa [Valid,equality,row,budget,sq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,show (16:ℝ)*9=144 by norm_num] using P.radial.total
  | negShell => simpa [Valid,equality,row,budget,poly_value,shellMass,shellPoly,Function.comp_def] using neg_le_neg P.innerLo
  | wind => simpa [Valid,equality,row,budget,wind_value] using ordered_wind Z.order

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.Price
