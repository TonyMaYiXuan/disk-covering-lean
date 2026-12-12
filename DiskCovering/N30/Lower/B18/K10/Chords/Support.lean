module

public import DiskCovering.N30.Lower.B18.K10.Chords.Axes
public import DiskCovering.N30.Lower.B18.Planar.Phases.Tree

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Chords.B18Actual.TenChordSupport
open DiskCovering.Energy Energy.Graph Energy.Graph.RoundedSchurAngles DiskCovering.N30.Lower.B18.K10.Chords.B18Actual.TenChordAxes
structure Offer where
  left : Nat
  right : Nat
  site : Int
  deriving Inhabited
def lo (p : Offer) : ℚ:=(p.left:ℚ)/1000
def hi (p : Offer) : ℚ:=(p.right:ℚ)/1000
def slope (s : Int) := slopes.getD (s+250).toNat (0,0)
def height (j : Nat) := (cells.getD j default).height
def atEnd (s : Int) (j : Nat) :=1000*height j-(slope s).2*j
def offset (p : Offer) :=
  let edge:=min (atEnd p.site p.left) (atEnd p.site p.right)
  if (p.left:Int)<p.site ∧ p.site<(p.right:Int) then min edge (atEnd p.site p.site.toNat) else edge
def tangent (p : Offer) := max p.left (min p.site.toNat (min 250 p.right))
def line (p : Offer) : Planar.Phases.B18Actual.PhaseLines.Line:=⟨(p.left:Int)*1000,(p.right:Int)*1000,(slope p.site).1,offset p*1000,
  tangent p,max p.left 250,p.right⟩
def mixed (p : Offer) : Piece:=⟨atTick (tangent p),atTick (max p.left 250),atTick p.right⟩
def boundary : Piece:=⟨atTick 750,atTick 750,atTick 750⟩
def valid (p : Offer) :=
  let m:=Planar.Phases.B18Actual.PhaseLines.m (line p);let b:=Planar.Phases.B18Actual.PhaseLines.b (line p)
  decide (p.left≤p.right ∧ p.right≤750) &&
    Planar.Phases.B18Actual.PhaseLines.quick .first m b (lo p) (min (hi p) (1/4)) (mixed p) &&
    Planar.Phases.B18Actual.PhaseLines.quick .middle m b (max (lo p) (1/4)) (min (hi p) (3/4)) (mixed p) &&
    Planar.Phases.B18Actual.PhaseLines.quick .last m b (max (lo p) (3/4)) (hi p) boundary

private theorem supported_pieces (m b l h : ℚ) (q₁ q₂ q₃ : Piece)
    (rangeQ : 0 ≤ l ∧ l ≤ h ∧ h ≤ 1)
    (q1t : q₁.tangent.check = true) (q1l : q₁.left.check = true) (q1r : q₁.right.check = true)
    (q2t : q₂.tangent.check = true) (q2l : q₂.left.check = true) (q2r : q₂.right.check = true)
    (q3t : q₃.tangent.check = true) (q3l : q₃.left.check = true) (q3r : q₃.right.check = true)
    (first : Planar.Phases.B18Actual.PhaseLines.quick .first m b l (min h (1/4)) q₁ = true)
    (middle : Planar.Phases.B18Actual.PhaseLines.quick .middle m b (max l (1/4)) (min h (3/4)) q₂ = true)
    (last : Planar.Phases.B18Actual.PhaseLines.quick .last m b (max l (3/4)) h q₃ = true)
    (x : ℝ) (low : (l : ℝ) ≤ x) (upper : x ≤ (h : ℝ)) :
    (m : ℝ) * x + (b : ℝ) ≤ energy 1 x := by
  have raw (r : Region) (x y : ℚ) (q : Piece) (qt : q.tangent.check=true) (ql : q.left.check=true)
      (qr : q.right.check=true) (ok : Planar.Phases.B18Actual.PhaseLines.quick r m b x y q=true) : checkPiece r 1 m b x y q=true:=by
    simpa only [Planar.Phases.B18Actual.PhaseLines.quick,checkPiece,qt,ql,qr,Bool.true_and] using ok
  have exacts : check 1 m b l h ⟨q₁,q₂,q₃⟩ = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true rangeQ, raw .first _ _ _ q1t q1l q1r first⟩,
      raw .middle _ _ _ q2t q2l q2r middle⟩,
      raw .last _ _ _ q3t q3l q3r last⟩
  simpa using Energy.Graph.RoundedSchurAngles.sound 1 m b l h ⟨q₁,q₂,q₃⟩ exacts ⟨low, upper⟩

theorem supported (p : Offer) (verified : valid p=true) : Planar.Phases.B18Actual.PhaseTree.Supported (line p):=by
  obtain ⟨head,last⟩:=Bool.and_eq_true_iff.mp verified
  obtain ⟨head,middle⟩:=Bool.and_eq_true_iff.mp head
  obtain ⟨range,first⟩:=Bool.and_eq_true_iff.mp head
  obtain ⟨asc,high⟩:=of_decide_eq_true range
  have chk (j : Nat) (h : j≤750) : (atTick j).check=true:=sampled ⟨j,by omega⟩
  have t : (mixed p).tangent.check=true:=chk _ (by unfold tangent;omega)
  have l : (mixed p).left.check=true:=chk _ (by omega)
  have h : (mixed p).right.check=true:=chk _ high
  have m : (atTick 750).check=true:=chk _ le_rfl
  have rangeQ : 0≤lo p ∧ lo p≤hi p ∧ hi p≤1:=by
    have orderR:(p.left:ℚ)≤(p.right:ℚ):=by exact_mod_cast asc
    have upperR:(p.right:ℚ)≤750:=by exact_mod_cast high
    dsimp [lo,hi]
    constructor
    · positivity
    constructor <;> linarith only [orderR,upperR]
  intro x low upper
  apply supported_pieces (Planar.Phases.B18Actual.PhaseLines.m (line p)) (Planar.Phases.B18Actual.PhaseLines.b (line p)) (lo p) (hi p)
    (mixed p) (mixed p) boundary rangeQ t l h t l h m m m first middle last x
  · convert low using 1; simp [lo,Planar.Phases.B18Actual.PhaseLines.tick,line]; ring
  · convert upper using 1; simp [hi,Planar.Phases.B18Actual.PhaseLines.tick,line]; ring

def closest (target : Int) : Nat→Nat→Nat→Nat
  | 0,l,_=>l
  | n+1,l,h=>if h≤l then l else
    let mid:=(l+h)/2
    if (slopes.getD mid (0,0)).1<target then closest target n (mid+1) h else closest target n l mid

def sites (l h : Nat) : List Int :=
  let sec:=max (-250) (min 250 (((closest ((height h-height l)*1000/max 1 ((h:Int)-l)) 10 0 501):Int)-250))
  let fold:=fun v:Nat=>if v≤250 then (v:Int) else 500-(v:Int)
  [max (-250) (min 250 sec),max (-250) (min 250 (sec-1)),max (-250) (min 250 (sec+1)),
    fold l,fold ((3*l+h)/4),fold ((l+h)/2),fold ((l+3*h)/4),fold h]
def value (p : Offer) (j : Int) :=(slope p.site).1*j+offset p*1000
def propose (l h : Nat) (cur : Int) :=
  (sites l h).foldl (fun p s=>let n:Offer:=⟨l,h,s⟩
    if value p cur<value n cur then n else p) (⟨l,h,0⟩:Offer)
end DiskCovering.N30.Lower.B18.K10.Chords.B18Actual.TenChordSupport
