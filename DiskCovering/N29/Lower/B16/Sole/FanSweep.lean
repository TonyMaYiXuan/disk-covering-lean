module

public import Mathlib.Data.Vector.Basic
public import DiskCovering.N29.Lower.B16.Sole.MovingCaps
public import DiskCovering.N29.Lower.B16.Sole.FanPolarBox

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving
open DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve

/-- In the five previously paid places the geometry is supplied by checked.
Every other original index is evaluated by the rational two-variable tree. -/
def outstanding (k : Kind) (i : Fin 420) := decide (i≠0 ∧ i≠sample ∧ (k=.shell → i≠29))
def entireCurve (k : Kind) :=
  decide (∀ i : Fin 420,outstanding k i=true → check k i 48=true)

end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep.Search
abbrev Seed := ℕ×ℕ
def ordinary : Vector (Array Seed) 4 := #v[Array.empty,#[(0,0),(645,65),(683,65),(659,65),(664,65),(653,65),(644,65),(637,65),(637,65),(625,65),(625,65),(615,65),(610,65),(600,65),(590,65),(600,59),(599,55),(602,50),(606,46),(616,39),(624,34),(632,28),(640,22),(640,20),(633,20),(626,20),(619,20),(612,20),(606,20),(598,20),(593,19),(586,19),(580,19),(576,18),(569,18),(563,18),(557,17),(552,17),(543,17),(537,17),(531,17),(523,17),(517,17),(510,17),(500,18),(491,20),(487,19),(299,60),(285,61),(268,63),(255,64),(244,64),(232,65),(223,65),(211,65),(202,65),(190,65),(180,65),(170,65),(161,65),(151,65),(141,65),(132,65),(124,65),(115,65),(105,65),(95,65),(86,65),(78,65),(68,65),(58,65),(50,65),(39,65),(29,65),(19,65),(8,65),(0,65),(0,65),(0,65)],
  #[(0,0),(562,65),(560,65),(563,65),(569,65),(556,65),(563,65),(552,65),(551,65),(548,65),(542,65),(543,65),(541,65),(537,65),(530,65),(530,64),(538,58),(543,55),(545,54),(544,50),(551,47),(561,42),(565,40),(574,34),(582,30),(593,26),(597,23),(606,19),(616,15),(611,14),(607,13),(603,12),(599,11),(593,10),(590,9),(583,9),(577,8),(574,6),(567,6),(563,5),(556,5),(553,3),(546,3),(540,3),(536,1),(532,0),(521,0),(333,47),(304,51),(283,54),(266,55),(250,54),(238,57),(224,56),(213,56),(202,55),(192,53),(182,57),(171,58),(161,61),(151,63),(141,65),(134,64),(124,65),(115,65),(105,65),(95,65),(86,65),(78,65),(68,65),(58,65),(50,65),(39,65),(29,65),(19,65),(8,65),(0,64),(0,55),(0,47)],
  #[(0,0),(395,65),(401,65),(408,65),(384,65),(393,65),(407,65),(399,65),(412,65),(401,64),(397,58),(401,60),(391,55),(395,54),(398,49),(402,48),(402,46),(396,42),(391,39),(408,39),(402,33),(397,30),(411,29),(398,22),(406,24),(391,20),(406,16),(422,14),(433,14),(398,11),(403,2),(417,2),(419,0),(434,0),(433,0),(433,0),(427,0),(427,0),(418,0),(397,0),(397,0),(378,0),(360,0),(322,0),(290,0),(395,0),(352,0),(289,0),(275,0),(292,0),(243,0),(245,0),(251,0),(218,0),(232,0),(198,0),(214,0),(156,0),(133,0),(134,0),(108,0),(109,0),(86,0),(59,0),(16,0),(59,0),(22,0),(22,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]]
def extraRates : Vector (Array Seed) 4 := #v[Array.empty,#[(0,0),(699,65),(692,65),(730,65),(677,65),(704,65),(698,65),(703,65),(686,65),(664,65),(677,65),(692,65),(689,65),(665,65),(673,65),(669,65),(661,65),(656,65),(649,65),(639,65),(635,65),(629,65),(627,65),(621,65),(618,65),(614,65),(614,65),(608,65),(606,65),(604,65),(599,65),(596,65),(593,65),(593,63),(598,61),(592,61),(596,58),(599,55),(601,53),(606,50),(603,49),(607,46),(611,44),(615,41),(613,40),(618,37),(622,34),(627,31),(627,30),(632,27),(637,25),(639,22),(644,20),(641,20),(638,20),(634,20),(631,20),(628,20),(625,20),(622,20),(619,20),(616,20),(613,20),(610,20),(607,20),(604,20),(602,20),(598,20),(595,20),(593,20),(590,20),(588,19),(585,19),(583,19),(580,19),(577,19),(576,18),(574,18),(571,18),(568,18),(566,18),(563,17),(560,18),(557,18),(554,17),(552,17),(549,17),(546,17),(543,17),(540,17),(538,17),(535,17),(531,17),(528,17),(526,17),(522,17),(519,17),(516,17),(513,17),(509,17),(506,17),(502,18),(500,18),(496,18),(492,19),(488,20),(484,21),(347,53),(331,56),(323,57),(310,59),(304,59),(298,60),(290,61),(281,62),(274,62),(266,63),(264,63),(258,63),(256,63),(250,64),(245,64),(241,64),(235,64),(231,64),(226,65),(222,64),(216,65),(212,65),(207,65),(203,65),(198,65),(194,65),(190,65),(186,65),(182,65),(179,65),(175,65),(171,65),(167,65),(163,65),(160,65),(156,65),(153,65),(148,65),(145,65),(141,65),(137,65),(134,65),(130,65),(127,65),(123,65),(119,65),(115,65),(111,65),(108,65),(104,65),(100,65),(97,65),(93,65),(89,65),(85,65),(82,65),(78,65),(74,65),(70,65),(66,65),(62,65),(58,65),(54,65),(50,65),(45,65),(41,65),(37,65),(32,65),(28,65),(23,65),(19,65),(14,65),(9,65),(5,65)],
  #[(0,0),(41,65),(59,65),(75,65),(95,65),(337,65),(443,65),(468,65),(500,65),(526,65),(532,65),(521,65),(515,65),(509,65),(552,65),(555,65),(553,65),(562,65),(565,65),(567,65),(568,65),(568,65),(565,65),(566,65),(566,65),(561,65),(567,65),(562,65),(557,65),(556,65),(552,65),(558,64),(558,62),(554,62),(550,62),(550,60),(548,58),(544,59),(543,57),(545,56),(548,54),(550,53),(554,51),(557,49),(560,48),(563,46),(565,44),(560,44),(561,43),(569,41),(571,39),(569,38),(570,37),(575,34),(575,34),(578,32),(583,30),(588,28),(588,27),(592,25),(599,22),(607,20),(607,19),(610,18),(619,15),(616,15),(614,14),(612,14),(611,13),(609,13),(606,13),(604,12),(602,12),(600,11),(598,11),(596,10),(594,10),(591,10),(589,9),(586,10),(583,10),(582,9),(579,9),(578,8),(574,8),(571,8),(569,8),(568,7),(566,7),(563,7),(560,6),(559,6),(556,6),(554,5),(551,5),(549,5),(546,5),(544,4),(541,4),(539,4),(537,3),(535,3),(532,3),(529,3),(529,2),(530,1),(527,0),(336,52),(323,54),(315,54),(306,58),(301,59),(295,61),(288,61),(281,62),(277,63),(271,63),(267,63),(261,63),(258,62),(252,62),(248,62),(243,61),(238,63),(235,62),(229,62),(225,62),(220,61),(216,60),(211,60),(208,61),(204,61),(199,62),(196,64),(192,65),(188,65),(184,65),(179,65),(176,65),(173,65),(168,65),(165,65),(161,65),(158,65),(154,65),(150,65),(146,65),(143,65),(139,65),(135,65),(132,65),(128,65),(125,65),(120,65),(117,65),(113,65),(109,65),(106,65),(102,65),(98,65),(95,65),(91,65),(87,65),(83,65),(80,65),(76,65),(72,65),(68,65),(64,65),(60,65),(56,65),(52,65),(47,65),(43,65),(39,65),(34,65),(30,65),(25,65),(21,65),(16,65),(11,65)],Array.empty]
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep.Search
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep
open Exact.Interval DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff Geometry.Circle.HarmonicCapTree

structure Rates where
  lam : ℚ
  nu : ℚ
  mid : ℚ
deriving DecidableEq, Repr

def priceAngle (w : Rates) (U : Bounds) (d : ℚ) :=
  w.lam*upperAngle (handCos U)+w.nu*upperAngle (d/2)
def midLeaf (w : Rates) (S U : Bounds) :=
  decide (2<DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.separation S U ∨ priceAngle w U (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.separation S U)≤w.mid)
def midRun (w : Rates) (S U : Bounds) : Nat → Bool
  | 0=>midLeaf w S U
  | h+1=>midLeaf w S U || (midRun w S (leftHalf U) h && midRun w S (rightHalf U) h)

def feeOK (g : Fin 4) (S U : Bounds) (v M : ℚ) : Bool :=
  decide (∀ k : Fin 5,let p:=prices.get k;p.steps.get g=true → ∀ i : Fin 4,p.arities.get i=true →
    2*v+2*((g.val-1:ℕ):ℚ)*M+DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.markCost p S+DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.portCost p i U≤price (p.positive.get g))

def leaf (w : Rates) (g : Fin 4) (S U A : Bounds) : Bool :=
  decide (legal A ∧ 0<U.lo) && (decide ((squared S U A).hi<(squared S U A).lo) ||
    (rootOK S U A && feeOK g S U (absUpper (valueBox w.lam w.nu S U A)+priceAngle w U (lengths S U A).lo) w.mid))

def run (w : Rates) (g : Fin 4) (S U A : Bounds) : Nat → Bool
  | 0=>leaf w g S U A
  | h+1=>leaf w g S U A ||
    (if U.hi-U.lo<3*(A.hi-A.lo)
     then run w g S U (leftHalf A) h && run w g S U (rightHalf A) h
     else run w g S (leftHalf U) A h && run w g S (rightHalf U) A h)

theorem angle_price {w : Rates} (lp : 0≤w.lam) (np : 0≤w.nu) {s R u v : ℝ} (real : allowedRadii s R u v)
    {U : Bounds} (hu : Contains U u) (up : 0<U.lo) {d : ℚ} (edge : (d:ℝ)≤v) :
    (w.lam:ℝ)*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice.beta R u+(w.nu:ℝ)*alpha v≤(priceAngle w U d:ℝ) := by
  have a:=upper_angle (hand_cos real.1 real.2.2.1 hu up)
  have b:=upper_angle (c:=d/2) (x:=v/2) (by push_cast;linarith)
  unfold priceAngle;push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left a (by exact_mod_cast lp)) (mul_le_mul_of_nonneg_left b (by exact_mod_cast np))

theorem middle_checked {w : Rates} (lp : 0≤w.lam) (np : 0≤w.nu) {s R u v : ℝ}
    (real : allowedRadii s R u v) {S U : Bounds} (hs : Contains S s) (hu : Contains U u) (pos : 0<U.lo)
    (h : ℕ) (ok : midRun w S U h=true) :
    (w.lam:ℝ)*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice.beta R u+(w.nu:ℝ)*alpha v≤(w.mid:ℝ) := by
  have «local» {U : Bounds} (hu : Contains U u) (pos : 0<U.lo) (ok : midLeaf w S U=true) :
      (w.lam:ℝ)*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice.beta R u+(w.nu:ℝ)*alpha v≤(w.mid:ℝ):=by
    have mp:=real.2.2.2.2.2.1
    have gap:=_root_.abs_le.mp real.2.2.2.2.1
    have leq : (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.separation S U:ℝ)≤v:=by
      unfold DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.separation;push_cast;exact max_le mp (max_le (by linarith only [gap.2,hu.1,hs.2]) (by linarith only [gap.1,hu.2,hs.1]))
    rcases of_decide_eq_true ok with empty|fee
    · have big : (2:ℝ)<(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.separation S U:ℝ):=by exact_mod_cast empty
      linarith only [big,leq,real.2.2.2.2.2.2]
    · exact (angle_price lp np real hu pos leq).trans (by exact_mod_cast fee)
  induction h generalizing U with
  | zero=>exact «local» hu pos ok
  | succ h ih=>
    rcases Bool.or_eq_true_iff.mp ok with done_|more
    · exact «local» hu pos done_
    obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp more
    rcases midpoint_cases hu with ll|rr
    · exact ih ll pos l
    · have hO : U.lo≤U.hi:=Rat.cast_le.mp (hu.1.trans hu.2)
      apply ih rr _ r;dsimp [rightHalf,Geometry.Circle.HarmonicCapTree.midpoint];linarith only [pos,hO]

theorem coupon {g : Fin 4} {S U : Bounds} {s u : ℝ} (hs : Contains S s) (hu : Contains U u)
    {v M : ℚ} {X : ℝ} (x : X≤(v:ℝ)) (done_ : feeOK g S U v M=true)
    (k : Fin 5) (active : (prices.get k).steps.get g=true) (i : Fin 4) (arity : (prices.get k).arities.get i=true) :
    let p:=prices.get k;2*X+2*((g.val-1:ℕ):ℝ)*(M:ℝ)+markedBill p s+receiverBill p i u≤(price (p.positive.get g):ℝ) := by
  let p:=prices.get k
  have paid : 2*(v:ℝ)+2*((g.val-1:ℕ):ℝ)*(M:ℝ)+(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.markCost p S:ℝ)+(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.portCost p i U:ℝ)≤(price (p.positive.get g):ℝ):=by
    exact_mod_cast (of_decide_eq_true done_) k active i arity
  have c:=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.costs hs hu k i
  change _≤(price (p.positive.get g):ℝ);linarith only [x,paid,c.1,c.2]

theorem end_checked {w : Rates} {g : Fin 4} (lp : 0≤w.lam) (np : 0≤w.nu) {s R u v a b : ℝ}
    (real : allowedRadii s R u v) (sp : 0≤s) (sc : Scalar s u v a b) {S U A : Bounds}
    (hs : Contains S s) (hu : Contains U u) (ha : Contains A a) (h : Nat) (ck : run w g S U A h=true)
    (k : Fin 5) (active : (prices.get k).steps.get g=true) (i : Fin 4) (arity : (prices.get k).arities.get i=true) :
    let p:=prices.get k;2*(|endpointValue (w.lam:ℝ) (w.nu:ℝ) s u a b|+(w.lam:ℝ)*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice.beta R u+(w.nu:ℝ)*alpha v)+
    2*((g.val-1:ℕ):ℝ)*(w.mid:ℝ)+markedBill p s+receiverBill p i u≤(price (p.positive.get g):ℝ) := by
  let X:=|endpointValue (w.lam:ℝ) (w.nu:ℝ) s u a b|+(w.lam:ℝ)*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice.beta R u+(w.nu:ℝ)*alpha v
  let p:=prices.get k
  have «local» {U A : Bounds} (hu : Contains U u) (ha : Contains A a) (ok : leaf w g S U A=true) :
      2*X+2*((g.val-1:ℕ):ℝ)*(w.mid:ℝ)+markedBill p s+receiverBill p i u≤(price (p.positive.get g):ℝ):=by
    obtain ⟨signs,accepted⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨ar,upos⟩:=of_decide_eq_true signs
    rcases Bool.or_eq_true_iff.mp accepted with blank|ok
    · have m:=square_mem hs hu ha ar sc
      have ne : (squared S U A).lo≤(squared S U A).hi:=Rat.cast_le.mp (m.1.trans m.2)
      exact (not_lt_of_ge ne (of_decide_eq_true blank)).elim
    obtain ⟨root,fee⟩:=Bool.and_eq_true_iff.mp ok
    have pos : 0≤u:=((by exact_mod_cast upos : (0:ℝ)<U.lo).trans_le hu.1).le
    have maxval:=absUpper_sound (value_mem w.lam w.nu hs hu ha ar sp pos sc root)
    have angles:=angle_price lp np real hu upos (length_mem hs hu ha ar sc root).1
    apply coupon hs hu _ fee k active i arity
    dsimp [X];push_cast;linarith only [maxval,angles]
  induction h generalizing U A with
  | zero=>exact «local» hu ha ck
  | succ h ih=>
    rcases Bool.or_eq_true_iff.mp ck with done_|more
    · exact «local» hu ha done_
    split at more
    · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp more
      rcases midpoint_cases ha with ll|rr
      · exact ih hu ll l
      · exact ih hu rr r
    · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp more
      rcases midpoint_cases hu with ll|rr
      · exact ih ll ha l
      · exact ih rr ha r

def checkStrip (w : Rates) (g : Fin 4) (S : Bounds) (depth midDepth : ℕ) :=
  (decide (0≤w.lam ∧ 0≤w.nu ∧ 0≤S.lo) && midRun w S DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.ownerRange midDepth) &&
    run w g S DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.ownerRange DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.angleRange depth

theorem strip_checked {w : Rates} {g : Fin 4} {S : Bounds} {ds dm : ℕ} (ok : checkStrip w g S ds dm=true)
    {s : ℝ} (hs : Contains S s) : StripPrice g s := by
  obtain ⟨h,e⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨signs,m⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨lp,np,sl⟩:=of_decide_eq_true signs
  have ur {R u v : ℝ} (geo : allowedRadii s R u v) : Contains DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.ownerRange u:=
    ⟨by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.ownerRange] using geo.2.1,by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.ownerRange] using geo.2.2.1.trans geo.2.2.2.1⟩
  refine ⟨w.lam,w.nu,w.mid,by exact_mod_cast lp,by exact_mod_cast np,?_,?_⟩
  · intro R u v geo;exact middle_checked lp np geo hs (ur geo) (by norm_num [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.ownerRange,q]) dm m
  intro R u v a b geo sc k
  dsimp only
  intro active i arity
  exact end_checked lp np geo ((by exact_mod_cast sl : (0:ℝ)≤S.lo).trans hs.1) sc hs (ur geo)
    (show Contains DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.angleRange a by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.angleRange,Contains] using sc.outer) ds e k active i arity

namespace FastSweep

@[no_expose] def indexFast (k : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.Kind) (y : ℚ) : Fin 420 :=
  let L := DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left k
  let D := DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.right k - L
  let z := 420 * (y - L) / D
  if z.num ≤ 0 then ⟨0, by decide⟩
  else
    let m := (z.num / (z.den : Int)).toNat
    if h : m < 420 then ⟨m, h⟩ else ⟨419, by decide⟩

@[no_expose] def ceilingFast (k : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.Kind) (y : ℚ) : ℚ :=
  if DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.right k < y then 0 else DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.price k (indexFast k y)

private theorem indexFast_eq (k : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.Kind) (y : ℚ) :
    indexFast k y = DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.index k y := by
  have hD : 0 < DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.right k - DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left k := by
    cases k <;> norm_num [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left, DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.right, DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius, q, DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.E]
  have hknot : ∀ n : ℕ, DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot k n ≤ y ↔
      (n : ℚ) ≤ 420 * (y - DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left k) / (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.right k - DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left k) := by
    intro n
    unfold DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot
    rw [le_div_iff₀ hD]
    constructor <;> intro h <;> linarith
  let z := 420 * (y - DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left k) / (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.right k - DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left k)
  change (if z.num ≤ 0 then ⟨0, by decide⟩
    else let m := (z.num / (z.den : Int)).toNat
         if h : m < 420 then ⟨m, h⟩ else ⟨419, by decide⟩) = DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.index k y
  unfold DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.index
  ext
  by_cases hz : z.num ≤ 0
  · rw [ite_eq_left hz]
    dsimp only
    symm
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by omega, fun h0 => absurd rfl h0, fun n hn _ => ?_⟩
    rw [hknot]
    change ¬((n : ℚ) ≤ z)
    have hzd : (0 : ℚ) < (z.den : ℚ) := by exact_mod_cast z.den_pos
    have hz0 : z ≤ 0 := by
      rw [← z.num_div_den]
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hz) hzd.le
    have hn0 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    linarith
  · rw [ite_eq_right hz]
    dsimp only
    have hzpos : 0 < z.num := Int.lt_of_not_ge hz
    have hzd : 0 < (z.den : Int) := by exact_mod_cast z.den_pos
    have hqnonneg : 0 ≤ z.num / (z.den : Int) := Int.ediv_nonneg hzpos.le hzd.le
    let m := (z.num / (z.den : Int)).toNat
    have hm_int : (m : Int) = z.num / (z.den : Int) := Int.toNat_of_nonneg hqnonneg
    have hkm : ∀ n : ℕ, DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot k n ≤ y ↔ n ≤ m := by
      intro n
      rw [hknot]
      change (n : ℚ) ≤ z ↔ n ≤ m
      rw [← z.num_div_den, le_div_iff₀ (by exact_mod_cast z.den_pos)]
      have hmul : (n : ℚ) * (z.den : ℚ) ≤ (z.num : ℚ) ↔ (n : Int) * (z.den : Int) ≤ z.num := by
        exact_mod_cast Iff.rfl
      rw [hmul, ← Int.le_ediv_iff_mul_le hzd, ← hm_int]
      exact_mod_cast Iff.rfl
    split_ifs with hm
    · dsimp only
      symm
      rw [Nat.findGreatest_eq_iff]
      refine ⟨by omega, fun _ => (hkm m).mpr le_rfl, fun n hn _ => ?_⟩
      rw [hkm]; omega
    · dsimp only
      symm
      rw [Nat.findGreatest_eq_iff]
      refine ⟨by omega, fun _ => (hkm 419).mpr (by omega), fun n hn h419 => by omega⟩

private theorem ceilingFast_eq (k : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.Kind) (y : ℚ) :
    ceilingFast k y = DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.ceiling k y := by
  unfold ceilingFast DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.ceiling
  rw [indexFast_eq]

@[no_expose] def markCostFast (p : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.Price) (mShell : ℚ) : ℚ :=
  max 0 (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price p.mass * mShell - DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price p.tag)

@[no_expose] def portCostFast (p : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.Price) (i : Fin 4) (mProv rc : ℚ) : ℚ :=
  (i.val : ℚ) * rc + DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.proxy.get i) * mProv - DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.receiver.get i)

@[no_expose] def baseBudgets (g : Fin 4) (S : Bounds) (M : ℚ) : List (Fin 5 × ℚ) :=
  let mShell := ceilingFast .shell S.lo
  let gTerm := 2 * ((g.val - 1 : ℕ) : ℚ) * M
  (List.finRange 5).filterMap fun k =>
    let p := DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k
    if p.steps.get g then
      some (k, DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.positive.get g) - gTerm - markCostFast p mShell)
    else none

@[no_expose] def collectBounds (baseM : List (Fin 5 × ℚ)) (U : Bounds) : List ℚ :=
  let mProv := ceilingFast .provider U.lo
  let u2 := U.lo - 2
  baseM.flatMap fun (k, bnd) =>
    let p := DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k
    let rc := rationalCredit p u2
    (List.finRange 4).filterMap fun i =>
      if p.arities.get i then some ((bnd - portCostFast p i mProv rc) / 2) else none

@[no_expose] def minOpt : List ℚ → Option ℚ
  | [] => none
  | x :: xs => some (xs.foldl min x)

@[no_expose] def maxVOf (baseM : List (Fin 5 × ℚ)) (U : Bounds) : Option ℚ :=
  minOpt (collectBounds baseM U)

private theorem le_foldl_min_iff (v acc : ℚ) (xs : List ℚ) :
    v ≤ xs.foldl min acc ↔ v ≤ acc ∧ ∀ x ∈ xs, v ≤ x := by
  induction xs generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, le_min_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem minOpt_eq (xs : List ℚ) (v : ℚ) :
    (match minOpt xs with | none => true | some m => decide (v ≤ m)) = decide (∀ x ∈ xs, v ≤ x) := by
  cases xs with
  | nil => simp [minOpt]
  | cons hd tl =>
    simp only [minOpt, le_foldl_min_iff, List.mem_cons, forall_eq_or_imp]

private theorem feeOK_eq_maxV (g : Fin 4) (S U : Bounds) (v M : ℚ) :
    (match maxVOf (baseBudgets g S M) U with | none => true | some m => decide (v ≤ m)) =
    feeOK g S U v M := by
  rw [maxVOf, minOpt_eq, feeOK]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  simp only [collectBounds, baseBudgets, List.mem_flatMap, List.mem_filterMap,
    List.mem_finRange, true_and]
  constructor
  · intro h k hstep i harity
    let bnd := DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price ((DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k).positive.get g) -
        2 * ((g.val - 1 : ℕ) : ℚ) * M - markCostFast (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k) (ceilingFast .shell S.lo)
    let xval := (bnd - portCostFast (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k) i (ceilingFast .provider U.lo)
        (rationalCredit (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k) (U.lo - 2))) / 2
    have hx := h xval ⟨⟨k, bnd⟩, ⟨k, by simp [hstep, bnd]⟩, ⟨i, by simp [harity, xval]⟩⟩
    dsimp only [bnd, xval] at hx
    have hm : markCostFast (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k) (ceilingFast .shell S.lo) =
        DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.markCost (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k) S := by
      unfold markCostFast DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.markCost
      rw [ceilingFast_eq]
    have hp : portCostFast (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k) i (ceilingFast .provider U.lo)
        (rationalCredit (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k) (U.lo - 2)) =
        DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.portCost (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k) i U := by
      unfold portCostFast DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.portCost
      rw [ceilingFast_eq]
    rw [hm, hp] at hx
    linarith
  · rintro h x ⟨⟨k, bnd⟩, ⟨k', hifk⟩, i, hifi⟩
    dsimp only at hifk hifi
    split_ifs at hifk with hstep
    obtain ⟨hk_eq, hbnd⟩ := Prod.mk.inj (Option.some.inj hifk)
    split_ifs at hifi with harity
    obtain rfl := Option.some.inj hifi
    rw [← hk_eq] at harity ⊢
    have hki := h k' hstep i harity
    have hm : markCostFast (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k') (ceilingFast .shell S.lo) =
        DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.markCost (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k') S := by
      unfold markCostFast DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.markCost
      rw [ceilingFast_eq]
    have hp : portCostFast (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k') i (ceilingFast .provider U.lo)
        (rationalCredit (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k') (U.lo - 2)) =
        DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.portCost (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.prices.get k') i U := by
      unfold portCostFast DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.portCost
      rw [ceilingFast_eq]
    rw [← hbnd, hm, hp]
    linarith

@[no_expose] def leafFast (w : Rates) (S U A : Bounds) (maxV : Option ℚ) (handU : ℚ) : Bool :=
  if decide (legal A ∧ 0 < U.lo) then
    let cosA : Bounds := ⟨(Exact.Interval.RationalTrig.cosRadianBounds A.hi).1, (Exact.Interval.RationalTrig.cosRadianBounds A.lo).2⟩
    let su := mulBounds S U
    let sides := mulBounds su (subBounds (pointBounds 1) cosA)
    let diff : Bounds := ⟨(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.separation S U)^2, (absUpper (subBounds U S))^2⟩
    let d := addBounds diff (scaleBounds sides 2)
    let sq : Bounds := ⟨max 0 d.lo, min 4 d.hi⟩
    if decide (sq.hi < sq.lo) then true
    else
      let len : Bounds := ⟨lowerRoot sq.lo, min 2 (lowerRoot sq.hi + 1/rootScale)⟩
      if decide (CheckSqrt sq len) then
        let K := 213/20 - w.lam
        let mA := (A.lo + A.hi)/2
        let hA := (A.hi - A.lo)/2
        let pSU := scaleBounds su (1/2)
        let sinM := Exact.Interval.RationalTrig.sinRadianBounds mA
        let cosM := Exact.Interval.RationalTrig.cosRadianBounds mA
        let cen := subBounds (pointBounds (K * mA)) (mulBounds pSU ⟨sinM.1, sinM.2⟩)
        let deriv := subBounds (pointBounds K) (mulBounds pSU ⟨cosM.1, cosM.2⟩)
        let err := absUpper deriv * hA + pSU.hi * hA^2 / 2
        let cent := addBounds cen ⟨-err, err⟩
        let ax := subBounds (mulBounds U cosA) S
        let ac := armCos ax len
        let invC := inverseCos ac
        let vbox := addBounds cent (scaleBounds invC (13/20 - w.nu))
        let ang := handU + (if w.nu == 0 then 0 else w.nu * upperAngle (len.lo / 2))
        let v := absUpper vbox + ang
        match maxV with | none => true | some m => decide (v ≤ m)
      else false
  else false

private theorem leafFast_eq (w : Rates) (g : Fin 4) (S U A : Bounds) :
    leafFast w S U A (maxVOf (baseBudgets g S w.mid) U)
      (if w.lam == 0 then 0 else w.lam * upperAngle (handCos U)) =
    leaf w g S U A := by
  unfold leafFast leaf
  cases hleg : decide (legal A ∧ 0 < U.lo) with
  | false => rfl
  | true =>
    dsimp only
    have hsq : (let cosA : Bounds := ⟨(Exact.Interval.RationalTrig.cosRadianBounds A.hi).1, (Exact.Interval.RationalTrig.cosRadianBounds A.lo).2⟩
        let su := mulBounds S U
        let sides := mulBounds su (subBounds (pointBounds 1) cosA)
        let diff : Bounds := ⟨(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.separation S U)^2, (absUpper (subBounds U S))^2⟩
        let d := addBounds diff (scaleBounds sides 2)
        (⟨max 0 d.lo, min 4 d.hi⟩ : Bounds)) = squared S U A := rfl
    cases hblank : decide ((squared S U A).hi < (squared S U A).lo) with
    | true =>
      change (if decide ((squared S U A).hi < (squared S U A).lo) then true else _) = _
      rw [hblank]; rfl
    | false =>
      change (if decide ((squared S U A).hi < (squared S U A).lo) then true else _) = _
      rw [hblank]
      have hroot : decide (CheckSqrt (squared S U A) (lengths S U A)) = rootOK S U A := rfl
      cases hr : rootOK S U A with
      | false =>
        change (if decide (CheckSqrt (squared S U A) (lengths S U A)) then _ else false) = false
        rw [hroot, hr]; rfl
      | true =>
        change (if decide (CheckSqrt (squared S U A) (lengths S U A)) then _ else false) = _
        rw [hroot, hr]
        rw [feeOK_eq_maxV]
        have hlam : (if w.lam == 0 then 0 else w.lam * upperAngle (handCos U)) =
            w.lam * upperAngle (handCos U) := by
          by_cases h0 : w.lam = 0 <;> simp [h0]
        have hnu : (if w.nu == 0 then 0 else w.nu * upperAngle ((lengths S U A).lo / 2)) =
            w.nu * upperAngle ((lengths S U A).lo / 2) := by
          by_cases h0 : w.nu = 0 <;> simp [h0]
        change feeOK g S U (absUpper (valueBox w.lam w.nu S U A) +
            ((if w.lam == 0 then 0 else w.lam * upperAngle (handCos U)) +
             (if w.nu == 0 then 0 else w.nu * upperAngle ((lengths S U A).lo / 2)))) w.mid =
          feeOK g S U (absUpper (valueBox w.lam w.nu S U A) + priceAngle w U (lengths S U A).lo) w.mid
        rw [hlam, hnu]
        rfl

@[no_expose] def runFast (w : Rates) (S U A : Bounds) (baseM : List (Fin 5 × ℚ))
    (maxV : Option ℚ) (handU : ℚ) : Nat → Bool
  | 0 => leafFast w S U A maxV handU
  | h + 1 =>
    leafFast w S U A maxV handU ||
    (if U.hi - U.lo < 3 * (A.hi - A.lo)
     then runFast w S U (leftHalf A) baseM maxV handU h &&
          runFast w S U (rightHalf A) baseM maxV handU h
     else
       let U1 := leftHalf U
       let U2 := rightHalf U
       let hu1 := if w.lam == 0 then 0 else w.lam * upperAngle (handCos U1)
       let hu2 := if w.lam == 0 then 0 else w.lam * upperAngle (handCos U2)
       runFast w S U1 A baseM (maxVOf baseM U1) hu1 h &&
       runFast w S U2 A baseM (maxVOf baseM U2) hu2 h)

private theorem runFast_eq (w : Rates) (g : Fin 4) (S U A : Bounds) (fuel : Nat) :
    runFast w S U A (baseBudgets g S w.mid) (maxVOf (baseBudgets g S w.mid) U)
      (if w.lam == 0 then 0 else w.lam * upperAngle (handCos U)) fuel =
    run w g S U A fuel := by
  induction fuel generalizing U A with
  | zero => exact leafFast_eq w g S U A
  | succ h ih =>
    unfold runFast run
    rw [leafFast_eq]
    congr 1
    by_cases hcond : U.hi - U.lo < 3 * (A.hi - A.lo)
    · simp only [hcond, ↓reduceIte]
      congr 1 <;> exact ih U _
    · simp only [hcond, ↓reduceIte]
      congr 1 <;> exact ih _ A

@[no_expose] def midLeafFast (w : Rates) (S U : Bounds) : Bool :=
  let d := DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.separation S U
  if 2 < d then true
  else
    let a1 := if w.lam == 0 then 0 else w.lam * upperAngle (handCos U)
    let a2 := if w.nu == 0 then 0 else w.nu * upperAngle (d / 2)
    decide (a1 + a2 ≤ w.mid)

private theorem midLeafFast_eq (w : Rates) (S U : Bounds) :
    midLeafFast w S U = midLeaf w S U := by
  unfold midLeafFast midLeaf priceAngle
  by_cases hd : 2 < DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.separation S U
  · simp [hd]
  · simp only [hd, ↓reduceIte, false_or]
    have hlam : (if w.lam == 0 then 0 else w.lam * upperAngle (handCos U)) =
        w.lam * upperAngle (handCos U) := by
      by_cases h0 : w.lam = 0 <;> simp [h0]
    have hnu : (if w.nu == 0 then 0 else w.nu * upperAngle (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.separation S U / 2)) =
        w.nu * upperAngle (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.separation S U / 2) := by
      by_cases h0 : w.nu = 0 <;> simp [h0]
    rw [hlam, hnu]

@[no_expose] def midRunFast (w : Rates) (S U : Bounds) : Nat → Bool
  | 0 => midLeafFast w S U
  | h + 1 => midLeafFast w S U || (midRunFast w S (leftHalf U) h && midRunFast w S (rightHalf U) h)

private theorem midRunFast_eq (w : Rates) (S U : Bounds) (h : Nat) :
    midRunFast w S U h = midRun w S U h := by
  induction h generalizing U with
  | zero => exact midLeafFast_eq w S U
  | succ k ih =>
    unfold midRunFast midRun
    rw [midLeafFast_eq, ih, ih]

@[no_expose] def checkStripFast (w : Rates) (g : Fin 4) (S : Bounds) (depth midDepth : ℕ) : Bool :=
  (decide (0 ≤ w.lam ∧ 0 ≤ w.nu ∧ 0 ≤ S.lo) && midRunFast w S DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.ownerRange midDepth) &&
  (let baseM := baseBudgets g S w.mid
   let mv := maxVOf baseM DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.ownerRange
   let hu := if w.lam == 0 then 0 else w.lam * upperAngle (handCos DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.ownerRange)
   runFast w S DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.ownerRange DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.angleRange baseM mv hu depth)

@[csimp] theorem checkStrip_eq_fast : checkStrip = checkStripFast := by
  funext w g S depth midDepth
  unfold checkStrip checkStripFast
  dsimp only
  rw [midRunFast_eq, runFast_eq]

end FastSweep

end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep
def mixedStrip : Exact.Interval.Bounds:=⟨3960923/2000000,79427/40000⟩
def mixedRates : Rates:=⟨397/100,29/50,465523/500000⟩
def midDepth : ℕ:=12
def endDepth : ℕ:=10
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep
open Exact.Interval DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan

/-- Leaves name one rational price and the depths of its two independent
checked searches. A split always covers both halves of the same shell radius. -/
inductive ProofTree where
  | leaf (w : Rates) (endpointDepth middleDepth : ℕ)
  | split (left right : ProofTree)
deriving Repr

def test (g : Fin 4) (S : Bounds) : ProofTree→Bool
  | .leaf w ds dm=>checkStrip w g S ds dm
  | .split a b=>test g (leftHalf S) a && test g (rightHalf S) b

theorem test_sound {g : Fin 4} (tree : ProofTree) {S : Bounds} {s : ℝ} (hs : Contains S s) (ok : test g S tree=true) :
    StripPrice g s := by
  induction tree generalizing S with
  | leaf w ds dm=>exact strip_checked ok hs
  | split a b ih jh=>
    obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp ok
    rcases midpoint_cases hs with h|h
    · exact ih h l
    · exact jh h r

/-- Exact floor division used by the 650 original shell-radius cells. -/
def knot (i : ℕ) : ℚ := ((15112500+(49000000-15112500)*i/650:ℕ):ℚ)/10000000
def rawCell (i : Fin 650) : Bounds := ⟨knot i.val,knot (i.val+1)⟩
def needed (g : Fin 4) (i : Fin 650) : Bounds :=
  ⟨max (knot i.val) (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell 0).hi,min (knot (i.val+1)) (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.floor g)⟩
def active (g : Fin 4) (i : Fin 650) := (needed g i).lo≤(needed g i).hi
instance (g i) : Decidable (active g i):=by unfold active;infer_instance

theorem cells (g : Fin 4) {s : ℝ} (l : (q:ℝ)-3≤s) (h : s<(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.floor g:ℝ))
    (first : ¬Contains (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell 0) s) : ∃ i : Fin 650,Contains (needed g i) s := by
  have f : ((DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell 0).lo:ℝ)≤s:=by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius] using l
  have after : ((DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell 0).hi:ℝ)<s:=lt_of_not_ge (fun small=>first ⟨f,small⟩)
  have top : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.floor g≤49/10:=by fin_cases g <;> norm_num [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.floor]
  have lh : ((knot 0):ℝ)≤s:=by norm_num [knot,q] at l ⊢;exact l
  have rh : s ≤ (knot (649 + 1) : ℝ) := by
    rw [show knot (649 + 1) = (49 / 10 : ℚ) by norm_num [knot]]
    exact h.le.trans (Rat.cast_le.mpr top)
  obtain ⟨i,li,ri⟩:=B17.Fan.B17Unit22.FanProduct.bin (fun k=>(knot k:ℝ)) s (n:=649) lh rh
  refine ⟨i,?_,?_⟩
  · dsimp [needed];push_cast;exact max_le li after.le
  · dsimp [needed];push_cast;exact le_min ri h.le

def Unpaid : Prop := ∀ (g : Fin 4),g≠0 → ∀ i : Fin 650,active g i → ∃ t : ProofTree,test g (needed g i) t=true

theorem below (bank : Unpaid) : Below := by
  intro g gn s lo hi first
  obtain ⟨i,inside⟩:=cells g lo hi first
  have act : active g i:=Rat.cast_le.mp (inside.1.trans inside.2)
  obtain ⟨t,pass⟩:=bank g gn i act
  exact test_sound t inside pass

end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep
