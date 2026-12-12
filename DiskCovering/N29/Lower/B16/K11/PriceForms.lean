module

public import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel
public import DiskCovering.N29.Lower.B16.K11.AreaPhysical
public import DiskCovering.N29.Lower.B16.K11.OuterCosts
meta import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel
meta import DiskCovering.N29.Lower.B16.K11.AreaPhysical
meta import DiskCovering.N29.Lower.B16.K11.OuterCosts

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Fin.NatCast
open scoped Classical BigOperators
noncomputable section
abbrev Slot:=Fin 169
def pp (i : Id) :=(polynomial i).getD default
def fee (i : Id) (j : Slot) :=(pp i).prices.getD j.val 0
def mass (i : Id) :=let tab:=(pp i).prices;∑ j : Slot,tab.getD j.val 0
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem first_fee : ∀ i : Id,(polynomial i).isSome=true → 0<fee i 0 :=by native_decide
theorem valid_fees (i : Id) (live : (polynomial i).isSome=true) : 0<mass i :=by
  exact (first_fee i live).trans_le (Finset.single_le_sum (f:=fee i) (fun _ _=>Nat.zero_le _) (Finset.mem_univ 0))

def pair (a b c d : Node) : R:=xy a c++weight (-1) (xy a d)++weight (-1) (xy b c)++xy b d
def across (w : S→Nat) (j : O) : R:=
  let a:=anchor j;let b:=own j;let c:=apex w j;let d:=own (j+1)
  sq a b++sq c d++weight 2 (pair a b c d)++weight (49/10) (sq a b)
def tariff (w : S→Nat) (j : O) (h : ℚ) : R:=
  sq (anchor j) (apex w j)++weight (1+1/(2*h)) (sq (own j) (own (j+1)))
inductive Tag where
  | leg (i : Fin 113)
  | inner | outer | outside | mean
  | side (j : O) (second : Bool)
  | affine (j : O)
  | central (k : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Port)
def tag (t : Slot) : Tag:=
  if h:t.val<113 then .leg ⟨t.val,h⟩ else if t.val=113 then .inner else if t.val=114 then .outer else if t.val=115 then .outside else if t.val=116 then .mean
  else if t.val<165 then let k:=t.val-117;let j:O:=(k/3:Nat)
    if k%3=2 then .affine j else .side j (decide (k%3=1))
  else .central (t.val-165:Nat)
def scale (w : S→Nat) : Tag→ℚ
  | .leg _=>1
  | .inner=>13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
  | .outer=>outerCap
  | .outside=>outerCap-floor w
  | .mean=>16*(647/125)
  | .side _ flag=>let h:ℚ:=if flag then 13/20 else 2/5;5+2*h+2/h
  | .affine _=>59/10
  | .central p=>DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.den p
def row (w : S→Nat) : Tag→R
  | .leg e=>sq (ends w e).1 (ends w e).2
  | .inner=>poly inn
  | .outer=>poly own
  | .outside=>poly own++weight (-1) (poly inn)
  | .mean=>all fun j=>sq (anchor j) (apex w j)
  | .side j flag=>tariff w j (if flag then 13/20 else 2/5)
  | .affine j=>across w j
  | .central p=>centralForm p
def normalized (w : S→Nat) (t : Slot) : R:=weight (1/scale w (tag t)) (row w (tag t))
def wallet (i : Id) : R:=let tab:=(pp i).prices;let w:=g i;all fun t : Slot=>weight (tab.getD t.val 0) (normalized w t)
def form (i : Id) : R:=weight (1/(mass i:ℚ)) (wallet i)
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price
