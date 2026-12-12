module

public import DiskCovering.N30.Lower.B18.Planar.Phases.Bounds
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.RodResponse

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseLines

open DiskCovering.Energy Energy.Graph Energy.Graph.RoundedSchurAngles DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseBounds Four.B18Actual.FourAngle Four.B18Actual.FourCircle
open scoped BigOperators

structure Line where
  lo : Int
  hi : Int
  slope : Int
  intercept : Int
  tangent : Nat
  left : Nat
  right : Nat
  deriving Inhabited

def tick (s : Int) : ℚ := s/1000000
def m (q : Line) : ℚ := q.slope/10^12
def b (q : Line) : ℚ := q.intercept/10^18
def atSample (v : Four.B18Actual.FourData.Sample) : Sample :=
  ⟨(v.tick:ℚ)/1000000,⟨(v.sinLo:ℚ)/10^14,(v.sinHi:ℚ)/10^14⟩,
    ⟨(v.cosLo:ℚ)/10^14,(v.cosHi:ℚ)/10^14⟩⟩

def quick (r : Region) (s base lo hi : ℚ) (p : Piece) : Bool :=
  if hi<lo then true else
    decide (r.lo≤lo ∧ lo≤hi ∧ hi≤r.hi) &&
    if convexSign r 1 then decide (lo≤p.tangent.argument ∧ p.tangent.argument≤hi ∧
      base≤(valueBounds 1 p.tangent).lo-s*p.tangent.argument+tangentPayment 1 s lo hi p.tangent)
    else decide (p.left.argument=lo ∧ p.right.argument=hi ∧
      s*lo+base≤(valueBounds 1 p.left).lo ∧ s*hi+base≤(valueBounds 1 p.right).lo)

def fast (data : Array Four.B18Actual.FourData.Sample) (q : Line) :=
  let part:Piece:=⟨atSample (data.getD q.tangent default),atSample (data.getD q.left default),
    atSample (data.getD q.right default)⟩
  let lo:=tick q.lo
  let hi:=tick q.hi
  decide (q.tangent<data.size ∧ q.left<data.size ∧ q.right<data.size ∧ 0≤lo ∧ lo≤hi ∧ hi≤1) &&
    ((quick .first (m q) (b q) lo (min hi (1/4)) part &&
      quick .middle (m q) (b q) (max lo (1/4)) (min hi (3/4)) part) &&
      quick .last (m q) (b q) (max lo (3/4)) hi part)

private theorem piece (r : Region) (s a lo hi : ℚ) (p : Piece)
    (t : p.tangent.check=true) (l : p.left.check=true) (h : p.right.check=true)
    (ok : quick r s a lo hi p=true) : checkPiece r 1 s a lo hi p=true := by
  simpa only [quick,checkPiece,t,l,h,Bool.true_and] using ok

theorem supported (data : Array Four.B18Actual.FourData.Sample) (samples : ∀i : Fin data.size,(atSample data[i]).check=true)
    (q : Line) (ok : fast data q=true) (t : ℝ) (within : (tick q.lo:ℝ)≤t ∧ t≤(tick q.hi:ℝ)) :
    (m q:ℝ)*t+(b q:ℝ)≤Energy.Graph.RoundedSchurAngles.energy 1 t := by
  obtain ⟨range,check⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨ht,hl,hr,good⟩:=of_decide_eq_true range
  let get:=fun i=>atSample (data.getD i default)
  have yes (i : Nat) (h : i<data.size) : (get i).check=true:= by
    simpa [get,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem h] using samples ⟨i,h⟩
  let p:Piece:=⟨get q.tangent,get q.left,get q.right⟩
  obtain ⟨first,last⟩:=Bool.and_eq_true_iff.mp check
  obtain ⟨a,c⟩:=Bool.and_eq_true_iff.mp first
  rw [←Rat.cast_one]
  apply Energy.Graph.RoundedSchurAngles.sound 1 (m q) (b q) (tick q.lo) (tick q.hi) ⟨p,p,p⟩ _ within
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true good,piece .first _ _ _ _ p (yes _ ht) (yes _ hl) (yes _ hr) a⟩,
      piece .middle _ _ _ _ p (yes _ ht) (yes _ hl) (yes _ hr) c⟩,
    piece .last _ _ _ _ p (yes _ ht) (yes _ hl) (yes _ hr) last⟩

def side (s : Window) (q : ℚ) := if 0≤q then tick s.hi else tick s.lo

def slopeSum {n : Nat} (a : Fin n→Chord) (q : Fin n→ℚ) (j : Fin 18) :=
  ∑i,q i*Four.B18Actual.FourAngle.useGap (a i).val j

theorem slope_account {n : Nat} (a : Fin n→Chord) (q : Fin n→ℚ) (x : Fin 18→ℝ) :
    (∑j,(slopeSum a q j:ℝ)*gaps x j)=∑i,(q i:ℝ)*time x (a i) := by
  simp only [slopeSum,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [time,Four.B18Actual.FourAngle.angle,Finset.mul_sum,mul_assoc]

def kPrice (g : Fin 153→Nat) (q : Fin 153→Line) (a : Chord) : ℚ := (g a:ℚ)*m (q a)

def interceptSum (g : Fin 153→Nat) (q : Fin 153→Line) : ℚ := ∑a,(g a:ℚ)*b (q a)
def correction {n : Nat} (c : Fin n→Window) (p : Fin n→ℚ) : ℚ := ∑i,p i*side (c i) (p i)

def coefficients {n : Nat} (g : Fin 153→Nat) (q : Fin 153→Line) (c : Fin n→Window) (p : Fin n→ℚ)
    (j : Fin 18) := slopeSum id (kPrice g q) j + slopeSum (fun i=>(c i).arc) p j

def floor {n : Nat} (g : Fin 153→Nat) (q : Fin 153→Line) (c : Fin n→Window) (p : Fin n→ℚ) (t : ℚ) :=
  interceptSum g q - correction c p + t + gapCap*∑j,min 0 (coefficients g q c p j-t)

private theorem paid_cut (x : Fin 18→ℝ) (w : Window) (p : ℚ) (ok : holds x w) :
    (p:ℝ)*time x w.arc≤(p:ℝ)*(side w p:ℝ) := by
  rcases ok with ⟨l,h⟩
  by_cases sign : 0≤p
  · rw [side,ite_eq_left sign]
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast sign)
    dsimp [tick];push_cast;linarith only [h]
  · rw [side,ite_eq_right sign]
    apply mul_le_mul_of_nonpos_left _ (by exact_mod_cast (le_of_not_ge sign))
    dsimp [tick];push_cast;linarith only [l]

theorem lower {n : Nat} (g : Fin 153→Nat) (q : Fin 153→Line) (c : Fin n→Window) (p : Fin n→ℚ)
    (t : ℚ) (x : Fin 18→ℝ) (applies : ∀i,holds x (c i)) (hg : ∀i,0≤gaps x i)
    (hG : ∀i,gaps x i≤(gapCap:ℝ))
    (affine : ∀a,0<g a → (m (q a):ℝ)*time x a+(b (q a):ℝ)≤Energy.Graph.RoundedSchurAngles.energy 1 (time x a)) :
    (floor g q c p t:ℝ)≤∑a,(g a:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time x a) := by
  have supports (a : Chord) : (kPrice g q a:ℝ)*time x a + (g a:ℝ)*(b (q a):ℝ)≤
      (g a:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time x a):=by
    by_cases z : g a=0
    · simp [kPrice,z]
    · have h:=mul_le_mul_of_nonneg_left (affine a (Nat.pos_of_ne_zero z)) (Nat.cast_nonneg (α:=ℝ) (g a))
      simpa only [kPrice,Rat.cast_mul,Rat.cast_natCast,mul_add,mul_assoc] using h
  have leds:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>supports a)
  rw [Finset.sum_add_distrib] at leds
  change (∑i, (kPrice g q i:ℝ)*time x (id i))+_≤_ at leds
  rw [←slope_account id (kPrice g q) x] at leds
  have cuts:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>paid_cut x (c i) (p i) (applies i))
  rw [←slope_account (fun i=>(c i).arc) p x] at cuts
  have low:=Classification.UnifiedKernels.RodResponse.threshold_lower (gaps x) (fun j=>(coefficients g q c p j:ℝ))
    (gapCap:ℝ) (t:ℝ) hg hG (total_gaps x)
  have joint : (∑j,(coefficients g q c p j:ℝ)*gaps x j)=
      (∑j,(slopeSum id (kPrice g q) j:ℝ)*gaps x j)+
      (∑j,(slopeSum (fun i=>(c i).arc) p j:ℝ)*gaps x j):=by
    simp only [coefficients,Rat.cast_add,add_mul,Finset.sum_add_distrib]
  rw [joint] at low
  unfold floor interceptSum correction
  push_cast
  linarith only [low,cuts,leds]

end DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseLines
