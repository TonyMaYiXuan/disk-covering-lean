module

public import DiskCovering.N29.Lower.B16.ShiftWinding
public import DiskCovering.N29.Lower.Residual.Twelve.AreaForm

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.Price
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Fin.NatCast
abbrev E := Terms 74
abbrev Pair := Node×Node

def sq (a b : Node) : E := atom (.sq a b)
def bil (imag : Bool) (a b : Node) : E := if imag then atom (.determinant a b) else atom (.scalar a b)
def nrm (a : Node) : E := bil false a a
def pair (l t : Pair) (imag : Bool) : E :=
  bil imag l.1 t.1 ++ weight (-1) (bil imag l.1 t.2) ++ weight (-1) (bil imag l.2 t.1) ++ bil imag l.2 t.2
def leftPair (h : Fin 2) (b : Bool) : Pair :=
  if b then (siteN (zSite h),centerS (moving.get h+1)) else (siteN (ySite h),centerO (after h))
def rightPair (h : Fin 2) (b : Bool) : Pair :=
  if b then (siteN (zSite h),centerS (moving.get h)) else (siteN (ySite h),centerO (after h+1))
def poly {m : ℕ} [NeZero m] (f : Fin m→Node) : E := all fun i => weight (1/2) (bil true (f i) (f (i+1)))
def triangle (a b c : Node) : E := weight (1/2) (bil true a b++bil true b c++bil true c a)
def remnant : E := poly centerO++weight (-1) (all fun i => triangle (centerO i) (centerO (i+1)) (apexN i))
def acrossRow (i : O) : E :=
  let a:=anchorN i
  let b:=centerO i
  let u:=apexN i
  let t:=centerO (i+1)
  sq a b++sq u t++weight 2 (pair (a,b) (u,t) false)++weight (49/10) (sq a b)
def winding : E := all fun i : O =>
  weight DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal (nrm (anchorN i))++
  weight (2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart) (bil false (anchorN i) (anchorN (i+2)))++
  weight (-2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart) (bil true (anchorN i) (anchorN (i+2)))

inductive Row where
  | leg (i : Fin 113) | unit (i : O) | zero (h : Fin 2) (l t imag : Bool)
  | outer | shell | net | negNet | ownerLo (i : O) | shellLo (j : Shell)
  | moment | affine (i : O) | crossSum | negShell | wind

def row : Row→E
  | .leg i => sq (leg.get i).1 (leg.get i).2
  | .unit i => nrm (anchorN i)
  | .zero h l t b => pair (leftPair h l) (rightPair h t) b
  | .outer => poly centerO
  | .shell => poly centerS
  | .net => remnant
  | .negNet => weight (-1) remnant
  | .ownerLo i => weight (-1) (nrm (centerO i))
  | .shellLo j => weight (-1) (nrm (centerS j))
  | .moment => weight (-1) (all fun i => nrm (centerO i))
  | .affine i => acrossRow i
  | .crossSum => all fun i => sq (anchorN i) (apexN i)
  | .negShell => weight (-1) (poly centerS)
  | .wind => winding

def budget : Row→ℚ
  | .leg _ => Root.cap^2
  | .unit _ => 1
  | .outer => 40*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap*Root.cap^2
  | .shell => 13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap*Root.cap^2
  | .net => 24*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap*Root.cap^2
  | .negNet => -DiskCovering.N29.Lower.B16.Classification.SixteenNet.target*Root.cap^2
  | .ownerLo _ => -(1-Root.cap)^2
  | .shellLo _ => -(1-3*Root.cap)^2
  | .moment => -248/DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q^2
  | .affine _ => (59/10)*Root.cap^2
  | .crossSum => 144*Root.cap^2
  | _ => 0

def equality : Row→Bool | .unit _ | .zero .. => true | _ => false

def constraint (i : Fin 66) : Row :=
  if i.val<16 then .zero ((i.val/8:ℕ):Fin 2) (i.val/4%2==1) (i.val/2%2==1) (i.val%2==1)
  else if i.val=16 then .outer else if i.val=17 then .shell else if i.val=18 then .net
  else if i.val=19 then .negNet else if i.val<36 then .ownerLo ((i.val-20:ℕ):O)
  else if i.val<47 then .shellLo ((i.val-36:ℕ):Shell) else if i.val=47 then .moment
  else if i.val<64 then .affine ((i.val-48:ℕ):O) else if i.val=64 then .crossSum else .negShell

abbrev Id := Fin 196
def source (i : Id) : Row :=
  if h : i.val<113 then .leg ⟨i.val,h⟩ else if i.val<129 then .unit ((i.val-113:ℕ):O)
  else if h : i.val<195 then constraint ⟨i.val-129,by omega⟩ else .wind

def rodWeights := (Exact.Certificate.PackedData.decode originalRodPrices).getD #[]
def anchorWeights := (Exact.Certificate.PackedData.decode originalAnchorPrices).getD #[]
def constraintWeights := (Exact.Certificate.PackedData.decode originalConstraintPrices).getD #[]
def weightAt (i : Id) : ℤ :=
  if i.val<113 then rodWeights.getD i.val 0 else if i.val<129 then anchorWeights.getD (i.val-113) 0
  else if i.val<195 then constraintWeights.getD (i.val-129) 0 else denominator

def totalForm : E := all fun i : Id => weight (weightAt i:ℚ) (row (source i))
def spent := ∑ i : Id,(weightAt i:ℚ)*budget (source i)
def costs := decide (rodWeights.size=113 ∧ anchorWeights.size=16 ∧ constraintWeights.size=66 ∧
  (∀ i : Id,equality (source i)=false → 0≤weightAt i) ∧ spent<0)
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.Price
