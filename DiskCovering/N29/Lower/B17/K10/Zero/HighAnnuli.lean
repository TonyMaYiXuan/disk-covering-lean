module

public import DiskCovering.N29.Lower.B17.K10.Zero.HighAnnulusData
meta import DiskCovering.N29.Lower.B17.K10.Zero.HighAnnulusData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus
open Geometry.Basic (dot)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver Residual.Receiver00 Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse (R sq xy det poly pair own sh oa)
open DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows (Pay EqCode Kind Node Shell q scale)
open scoped Classical BigOperators
noncomputable section
variable {r : ℝ}
def code (a : Array Nat) (j : Fin 420) := a.getD j.val 1-1
def credit (a : Array Nat) (j : Pay) : Nat:=code a (Fin.castAdd 88 j)/2
def signed (a : Array Nat) (s : EqCode) : Int:=
  let u:=code a (Fin.natAdd 332 s)
  if u%2=0 then ((u/2:Nat):Int) else -((u/2:Nat):Int)-1
def allocation (w : Nat) :=(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.decode 420 w).toArray
def form (g : Shell→Nat) (a : Array Nat) (row : Kind→R) : R:=
  weight (-scale) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.ringCharge++
  all (fun t : Pay=>let w:ℚ:=credit a t;weight w (row (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.kind t))++weight (-1) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.discount (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.kind t) w))++
  all (fun j : EqCode=>weight (signed a j) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.tailForm g j))++xy DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.aux DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.aux
def bill (a : Array Nat) (cost : Kind→ℚ) : ℚ:=
  (∑ t : Pay,(credit a t:ℚ)*cost (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.kind t))+(∑ j : EqCode,(signed a j:ℚ)*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.tailCost j)
theorem charge {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (Z : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Placement _ U)
    (a : Array Nat) (row : Kind→R) (cost : Kind→ℚ) (sites : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.SiteCosts U) (dirs : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.Prices U)
    (terms : ∀ k,value Z.z (row k)≤(cost k:ℝ)) :
    value Z.z (form (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) a row)≤(bill a cost:ℝ)-(scale:ℝ)*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.chargedFloor:ℝ):=by
  have hAt (j : Slot) : Z.z (oa j)=U.points j.val:=Z.hands j
  have hc:Z.z∘oa=fun j=>U.points j.val:=funext hAt
  have base:value Z.z DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.ringCharge=Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.charge (fun j=>U.points j.val):=by
    simp only [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.ringCharge,value_append,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly_eval,hc,value_all,value_weight,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,hAt,
      DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.charge,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    ring
  have single (t : Pay) : (credit a t:ℝ)*value Z.z (row (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.kind t))-value Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.discount (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.kind t) (credit a t))≤
      (credit a t:ℝ)*(cost (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.kind t):ℝ):=by
    have bound:=mul_le_mul_of_nonneg_left (terms (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.kind t)) (Nat.cast_nonneg (credit a t) : (0:ℝ)≤credit a t)
    linarith only [bound,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.discount_nonnegative Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.kind t) (credit a t)]
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>single t)
  have lower:=mul_le_mul_of_nonneg_left dirs.base (show 0≤(scale:ℝ) by norm_num [scale])
  simp only [form,value_append,value_weight,value_all,value_one,xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Z.auxiliary,Rat.cast_intCast,Rat.cast_natCast,
    Rat.cast_neg,Rat.cast_one,neg_one_mul,←sub_eq_add_neg,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.tail_pay U Z sites,base,bill,Rat.cast_add,Rat.cast_sum,Rat.cast_mul]
  have zero:dot (0,0) (0,0)=0:=by norm_num [dot]
  rw [zero,add_zero];linarith only [total,lower]

def target : ℚ:=51/2
def cost (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (m : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) (k : Kind) : ℚ:=match k with
  | .area j=>if j=3 then -(target-10*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top)*q^2 else if j=5 then -target*q^2 else DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.cost i m k
  | _=>DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.cost i m k
theorem complement_floor {g : Shell → Nat} {U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r}
    (h : (51/2:ℝ)<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.complement U) :
    (target:ℝ)*(q:ℝ)^2<DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.complement U:=by
  have slack : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*((target:ℝ)*(q:ℝ)^2)<51/2:=by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q,target,q,Root.cap]
  exact (mul_lt_mul_iff_right₀ (show 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2 by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q])).mp (slack.trans h)
theorem basis {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (Z : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Placement _ U) (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Budget U)
    (hr : 0≤r) (cap : r≤(q:ℝ)) (lower : (target:ℝ)*(q:ℝ)^2<DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.complement U)
    (aud : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.audit (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds)=true) (k : Kind) :
    let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
    value Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.form i m k)≤(cost i m k:ℝ):=by
  let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
  change value Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.form i m k)≤(cost i m k:ℝ)
  have old:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.basis_bill U Z P hr cap aud k
  cases k with
  | area j=>
    have sh:Z.z∘DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sh=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U:=funext (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.names Z).2
    have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.seam_cap U t)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at sum
    have sq:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr cap 2) (show 0≤10*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:ℝ) by norm_num [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top])
    have net:=lower;dsimp only [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.complement] at net
    fin_cases j
    all_goals try exact old
    · change value Z.z (weight (-1) (poly DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sh))≤(((-(target-10*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top))*q^2:ℚ):ℝ)
      simp only [value_weight,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly_eval,sh,Rat.cast_neg,Rat.cast_one,neg_one_mul,
        Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
      linarith only [sum,sq,net]
    · change value Z.z (weight (-1) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.crossover (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)))≤(((-target)*q^2:ℚ):ℝ)
      simp only [value_weight,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.cross_eval (i:=i) Z,Rat.cast_mul,Rat.cast_pow,
        Rat.cast_neg,Rat.cast_one,neg_one_mul]
      linarith only [lower]
  | _=>exact old
def check (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (a : Array Nat) :=
  let g:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i;let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short g) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
  decide (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.named g ∧ bill a (cost i m)<scale*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.chargedFloor) &&
    (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.audit m && B15.Classification.OriginalHermitian.check (form g a (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.form i m)))
theorem fails {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Budget U)
    (hr : 0≤r) (cap : r≤(q:ℝ)) (lower : (target:ℝ)*(q:ℝ)^2<DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.complement U) (a : Array Nat) :
    check i a=false:=by
  cases h:check i a with
  | false=>rfl
  | true=>
    let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
    change (decide (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.named (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) ∧
      bill a (cost i m)<scale*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.chargedFloor) &&
      (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.audit m && B15.Classification.OriginalHermitian.check (form (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) a (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.form i m))))=true at h
    obtain ⟨basic,rest⟩:=Bool.and_eq_true_iff.mp h
    have prices : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.named (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) ∧
      bill a (cost i m)<scale*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.chargedFloor := of_decide_eq_true basic
    obtain ⟨named,strict⟩:=prices
    obtain ⟨aud,matrix⟩:=Bool.and_eq_true_iff.mp rest
    obtain ⟨Z⟩:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.place U named
    have b:=charge U Z a (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.form i m) (cost i m) P.sites P.directions (basis U Z P hr cap lower aud)
    have positive:=B15.Classification.OriginalHermitian.nonnegative matrix Z.z
    have cash : (bill a (cost i m):ℝ)<(scale:ℝ)*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.chargedFloor:ℝ):=by exact_mod_cast strict
    linarith only [positive,b,cash]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (checked raw)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators Fin.NatCast
abbrev Row:=Fin 853
def wordAt (j : Row) : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id := (sourceIds.getD j.val 0 : Nat)
def index (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) :=sourceIds.toList.idxOf i.val
def recorded (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) :=decide (index i<853)
def position (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) : Row:=(index i:Nat)
def weight (j : Row) : Array Nat :=
  let step := sourceWeights.getD j.val 0
  Array.ofFn fun k : Fin 420 =>
    if k.val < 332 then 2 * (sourceCredits.getD (j.val * 332 + k.val) 0 * step) + 1
    else
      let s := sourceSigneds.getD (j.val * 88 + (k.val - 332)) 0 * (step : Int)
      (if s ≥ 0 then 2 * s.toNat else 2 * (-s - 1).toNat + 1) + 1
theorem directory : sourceIds.size=853 ∧ sourceWeights.size=853 ∧
    (∀ j : Row,(wordAt j).val=sourceIds.getD j.val 0 ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate (wordAt j)=4 ∧ position (wordAt j)=j ∧ recorded (wordAt j)=true) ∧
    (∀ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,recorded i=true→wordAt (position i)=i) ∧
    ((List.finRange 6197).filter (fun i=>decide (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=4) && !recorded i)).length=296 :=by native_decide
def check (j : Row) :=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.check (wordAt j) (weight j)
def rows := DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.rangeTest check
def complete := rows 0 853 && DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.ports 0 1884
def ticket (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (j : Row) :=(List.finRange 4).all (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked c) && check j
theorem paid (h : complete=true) (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (j : Row) : ticket c j=true:=by
  obtain ⟨w,p⟩:=Bool.and_eq_true_iff.mp h;apply Bool.and_eq_true_iff.mpr;constructor
  · apply List.all_eq_true.mpr;intro k _;rw [←DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.port_eq c k]
    exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range p ⟨Nat.zero_le _,(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.portIndex c k).isLt⟩
  · exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range w (j:=j) ⟨Nat.zero_le _,j.isLt⟩
noncomputable section
theorem physical {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} {r : ℝ} {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (id : g=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) (j : Row) (same : wordAt j=i) (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell)
    (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (hr : 0≤r) (cap : r≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.q:ℝ)) (sites : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.SiteCosts U) (crossed : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.Paid U)
    (a : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Costs U i) (mm : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.Charges U) (dir : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.Prices U)
    (lo : (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.target:ℝ)*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.q:ℝ)^2<DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.complement U)
    (strong : (51/2:ℝ)<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.complement U)
    (port : ∀ k,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked c k=true→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2) : ticket c j=false:=by
  subst i;subst g;unfold ticket
  cases paid:(List.finRange 4).all (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked c) with
  | false=>rfl
  | true=>
    simp only [Bool.true_and];apply DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.fails U _ hr cap (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.complement_floor strong)
    exact ⟨sites,crossed,a,mm,dir,lo,fun k=>port k (List.all_eq_true.mp paid k (List.mem_finRange k))⟩
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
structure Received (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17) (cover : covers n d r)
    extends DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.Received D Q hb cover where
  original_rows : (origins D hb).card=0 →
    let C:=toReceived.toCoordinates
    ∃ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,∃ p : Central.Classification.SeventeenCentral.Catalog.Pose,∃ s b,width C.cumulative p=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i ∧
      (∀ j,width C.cumulative C.pose j=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i (perm s b j)) ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.dispatch C i ∧
      (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i≤1→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.fixed i=false) ∧ (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=2→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.ticket C.key i=false) ∧
      (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=3→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.ticket C.key i=false) ∧ (recorded i=true→ticket C.key (position i)=false) ∧
      (complete=true→ recorded i=false) ∧
      ∃ U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.SourceCosts U C.key
theorem original (D : PhysicalDiagram d mark r) (cap : r≤(Root.cap:ℝ)) (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.Received D Q hb cover)) :
    Nonempty (Received D Q hb cover):=by
  obtain ⟨V⟩:=stock;refine ⟨⟨V,?_⟩⟩;intro none
  obtain ⟨i,p,s,b,e,w,src,early,common,joint,U,crossed,loc,area,mom,dir,sites,lo,ports⟩:=V.toDelivered.toGraded.toJointRows.original_direct none
  obtain ⟨fees,_⟩:=V.toDelivered.true_grade none p U loc
  have fail (g:recorded i=true):=physical e (position i) (directory.2.2.2.1 i g) _ U cover.1 cap sites crossed area mom dir lo fees.whole_lower ports
  refine ⟨i,p,s,b,e,w,src,early,common,fun k=>(joint k).2.2,fail,?_,U,loc,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.source_cost fees⟩
  intro done;cases g:recorded i with
  | false=>rfl
  | true=>exfalso; exact Bool.false_ne_true ((fail g).symm.trans (paid done _ (position i)))
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli
