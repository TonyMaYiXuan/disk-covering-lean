module

public import DiskCovering.N30.Lower.B18.Fans.Three.WitnessCell
public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanDecision
open DiskCovering.Geometry.Basic (length)
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile K9.Shell.Ears.TwoEars.Fan TwoEars.Fan DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanBounds DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanCell DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitnessCell

inductive Choice where
  | divide (rad : Bool) (left right : Choice)
  | foot
  | rod
  | angular
  | witness (height : Nat)
  deriving Inhabited

def parse (tokens : Array Nat) : ℕ→Nat→Option (Choice×Nat)
  | 0,_=>none
  | depth+1,i=>do
    let v←tokens[i]?
    if v≤1 then
      let (l,j)←parse tokens depth (i+1)
      let (r,k)←parse tokens depth j
      return (.divide (v==0) l r,k)
    else match v with
      | 2=>return (.foot,i+1)
      | 3=>return (.rod,i+1)
      | 4=>return (.angular,i+1)
      | h=>return (.witness (h-5),i+1)

def decode (p : Exact.Certificate.CompactStream.Payload) : Option (List Nat) := p.decode.map (fun a => a.toList.map Int.toNat)
def whole (tokens : List Nat) : Option Choice:=do
  let (t,n)←parse tokens.toArray 40 0
  if n=tokens.length then return t else none

def shallow:=DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles.build 9 0 6.2832
def fine:=DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles.build 12 0 6.2832
def domain (B : Box):=decide (0≤B.l ∧ |mid B.p B.q|≤7 ∧ |mid (B.p/2) (B.q/2)|≤7)
def ordinaryRate : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨7.59,4.553,1/2⟩
def highRate : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨8.1,5.19,0.55⟩

def accepted (t₀ : Classification.B17Profile.Switch.SeventeenProfile.Tariff) : Choice→Box→Bool
  | .divide r l t,B=>accepted t₀ l (B.left r) && accepted t₀ t (B.right r)
  | .foot,B=>decide (2*DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanBounds.foot B.u+0.88<B.p)
  | .rod,B=>domain B && decide (2<(quot t₀ B).a)
  | .angular,B=>let v:=quot t₀ B;domain B && DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles.test t₀.angle v.a v.A v.H v.N shallow
  | .witness y,B=>
    let v:=quot t₀ B
    let h:=(y:ℚ)/(DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles.scale:ℚ)
    domain B && DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitnessCell.rejects B v h && DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles.test t₀.angle v.a v.A h v.N fine

def verifiedAt (t₀ : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (tokens : List Nat) := (whole tokens).any (fun t=>accepted t₀ t origin)
abbrev verified := verifiedAt ordinaryRate

noncomputable section
variable {g d θ : ℝ} (T : DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanLocated.Geometry g d θ)

theorem sound (t₀ : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (m0 : 0≤t₀.m) (p0 : 0≤t₀.angle) (t : Choice) (B : Box) (dom : Encloses B g d) (ok : accepted t₀ t B=true) :
    (t₀.m:ℝ)*d-t₀.b≤g^2*Real.sin d/2-(T.a*T.h+(t₀.angle:ℝ)*θ):=by
  induction t generalizing B with
  | divide r l t lh rh=>
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp ok
    cases r
    · rcases le_total d (mid B.p B.q:ℝ) with h|h
      · exact lh (B.left false) ⟨dom.gl,dom.gu,dom.dl,h⟩ left
      · exact rh (B.right false) ⟨dom.gl,dom.gu,h,dom.du⟩ right
    · rcases le_total g (mid B.l B.u:ℝ) with h|h
      · exact lh (B.left true) ⟨dom.gl,h,dom.dl,dom.du⟩ left
      · exact rh (B.right true) ⟨h,dom.gu,dom.dl,dom.du⟩ right
  | foot=>
    have price : 2*(DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanBounds.foot B.u:ℝ)+0.88<(B.p:ℝ):=by
      have h : ((2*DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanBounds.foot B.u+0.88:ℚ):ℝ)<(B.p:ℝ):=Rat.cast_lt.mpr (of_decide_eq_true ok)
      push_cast at h; norm_num at h ⊢; linarith only [h]
    obtain ⟨e,j,k,ep,jp,kp,bill⟩:=T.middle_foot
    linarith only [price,bill,dom.dl,DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanBounds.toe ep dom.gu,jp.2.1,kp.2.1]
  | rod=>
    obtain ⟨valid,no⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨b,s,h⟩:=of_decide_eq_true valid
    have data:=bounded T t₀ m0 dom b s h
    have twice : (2:ℝ)<((quot t₀ B).a:ℝ):=by exact_mod_cast (of_decide_eq_true no)
    nlinarith only [data.low,T.feet.2,sq_nonneg T.h,
      mul_pos (by linarith only [twice,data.low] : 0<T.a-2) (by linarith only [T.a0] : 0<T.a+2)]
  | angular=>
    obtain ⟨valid,yes⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨b,s,h⟩:=of_decide_eq_true valid
    have a:=bounded T t₀ m0 dom b s h
    have pay:=DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles.sound p0 T.turns a.nonneg a.low a.high a.hmax a.hpos T.shell.1 T.shell.2 9 yes
    linarith only [a.budget,pay]
  | witness y=>
    obtain ⟨both,angle⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨valid,no⟩:=Bool.and_eq_true_iff.mp both
    obtain ⟨b,s,h⟩:=of_decide_eq_true valid
    have a:=bounded T t₀ m0 dom b s h
    let threshold:=(y:ℚ)/(DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles.scale:ℚ)
    rcases le_total T.h (threshold:ℝ) with low|high
    · have pay:=DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles.sound p0 T.turns a.nonneg a.low a.high low (by dsimp [threshold,DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles.scale];positivity) T.shell.1 T.shell.2 12 angle
      linarith only [a.budget,pay]
    · exact (rejects_sound T dom a high no).elim

theorem originalAt (t₀ : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (m0 : 0≤t₀.m) (p0 : 0≤t₀.angle) {tokens : List Nat} (ok : verifiedAt t₀ tokens=true) :
    (t₀.m:ℝ)*d-t₀.b≤g^2*Real.sin d/2-(T.a*T.h+(t₀.angle:ℝ)*θ):=by
  unfold verifiedAt at ok
  cases h:whole tokens with
  | none=>simp [h] at ok
  | some tree=>
    simp only [h,Option.any_some] at ok
    exact sound T t₀ m0 p0 tree origin ⟨by simpa [origin] using T.radial.1,T.radial.2,by simpa [origin] using T.gap.1.le,
      by simpa [origin] using T.gap.2⟩ ok

theorem original {tokens : List Nat} (ok : verified tokens=true) :
    7.59*d-4.553≤g^2*Real.sin d/2-(T.a*T.h+θ/2):=by
  have h:=originalAt T ordinaryRate (by norm_num [ordinaryRate]) (by norm_num [ordinaryRate]) ok
  norm_num [ordinaryRate] at h ⊢
  linarith only [h]

end
end DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanDecision
