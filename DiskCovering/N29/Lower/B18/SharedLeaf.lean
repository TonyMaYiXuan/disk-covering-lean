module

public import DiskCovering.N29.Lower.B18.SharedMoving
public import DiskCovering.N29.Lower.B18.SharedWindow
public import DiskCovering.N29.Lower.Classification.NativeIntervalBridge
public import Std.Data.HashMap.Basic
meta import DiskCovering.N29.Lower.B18.SharedMoving
meta import DiskCovering.N29.Lower.B18.SharedWindow
meta import DiskCovering.N29.Lower.Classification.NativeIntervalBridge
meta import Std.Data.HashMap.Basic

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Shared
open Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqDist_eq sqNorm vsub)
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators Classical

def kind (left right : Bool) : Fin 3 := ⟨(if left then 0 else 1)+(if right then 0 else 1),
  by cases left <;> cases right <;> decide⟩
def costRows (S : Bounds) := Vector.ofFn (fun i : Fin 17 => angleRow S (radii i))
def fixedCheck (S : Bounds) := decide (∀ i,((costRows S).get i).check S (radii i)=true)
def fixedPay (p : Prices) (S : Bounds) := ∑ i,p.weight i*((costRows S).get i).upper
def endpointPay (p : Prices) (flag : Bool) (S : Bounds) := fixedPay p S+(if flag then p.lam*priceCurve S.lo else 0)
def linear (p : Prices) (j : Fin 3) := p.g-p.premium j
def fixedFee (p : Prices) (l r : Bool) (S T V : Bounds) (j : Fin 3) :=
  (endpointPay p l S+endpointPay p r T)/2+
  (fixedPay p V+p.premium j*(2*DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.coneProposal V)-p.outer)/DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult j
def forwardArea (p : Prices) (S T : Bounds) := p.eta/2*(S.lo*T.lo)
def backwardArea (p : Prices) (S T : Bounds) := p.eta/2*(S.hi*T.hi)
def localPrice (p : Prices) (l r : Bool) (S T V : Bounds) (j : Fin 3) :=
  let d := commonWindow (l && r) S T V
  fixedFee p l r S T V j+max (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.forwardPrice d (forwardArea p S T) (linear p j))
    (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.backwardPrice d (backwardArea p S T) (linear p j))
def acceptEdge (p : Prices) (l r : Bool) (S T V : Bounds) :=
  ((((fixedCheck S && fixedCheck T) && fixedCheck V) && Exact.Interval.InverseTrigUpper.asinCheck (2/V.lo) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.coneProposal V)) &&
    windowTest (l && r) S T V) &&
  decide (0<S.lo ∧ 0<T.lo ∧ 0<V.lo ∧ 0≤commonWindow (l && r) S T V ∧ commonWindow (l && r) S T V≤1 ∧
    ∀ j,localPrice p l r S T V j≤p.limit (kind l r))

@[no_expose] def checkRows (S : Bounds) (rows : Vector AngleRow 17) : Bool :=
  decide (∀ i, (rows.get i).check S (radii i) = true)

@[no_expose] def payRows (p : Prices) (rows : Vector AngleRow 17) : ℚ :=
  ∑ i, p.weight i * (rows.get i).upper

@[no_expose] def acceptEdgeWith (p : Prices) (l r : Bool) (S T V : Bounds)
    (rS rT rV : Vector AngleRow 17) (pS pT pV : ℚ) : Bool :=
  if !(decide (0 < S.lo ∧ 0 < T.lo ∧ 0 < V.lo)) then false
  else
    let d := commonWindow (l && r) S T V
    if !(decide (0 ≤ d ∧ d ≤ 1)) then false
    else
      let eS := pS + (if l then p.lam * priceCurve S.lo else 0)
      let eT := pT + (if r then p.lam * priceCurve T.lo else 0)
      let halfET := (eS + eT) / 2
      let coneV := DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.coneProposal V
      let fa := forwardArea p S T
      let ba := backwardArea p S T
      let lim := p.limit (kind l r)
      let okPrice := decide (∀ j : Fin 3,
        halfET + (pV + p.premium j * (2 * coneV) - p.outer) / DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult j +
          max (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.forwardPrice d fa (linear p j)) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.backwardPrice d ba (linear p j)) ≤ lim)
      if !okPrice then false
      else
        ((((checkRows S rS && checkRows T rT) && checkRows V rV) &&
          Exact.Interval.InverseTrigUpper.asinCheck (2 / V.lo) coneV) &&
          windowTest (l && r) S T V)

theorem acceptEdgeWith_eq (p : Prices) (l r : Bool) (S T V : Bounds) :
    acceptEdgeWith p l r S T V (costRows S) (costRows T) (costRows V)
      (payRows p (costRows S)) (payRows p (costRows T)) (payRows p (costRows V)) =
    acceptEdge p l r S T V := by
  apply Bool.eq_iff_iff.mpr
  unfold acceptEdgeWith acceptEdge checkRows payRows fixedCheck localPrice fixedFee endpointPay fixedPay
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases h1 : 0 < S.lo ∧ 0 < T.lo ∧ 0 < V.lo
  · simp only [decide_eq_true h1, Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases h2 : 0 ≤ commonWindow (l && r) S T V ∧ commonWindow (l && r) S T V ≤ 1
    · simp only [decide_eq_true h2, Bool.not_true, Bool.false_eq_true, ite_false]
      by_cases h3 : ∀ j : Fin 3,
          (∑ i, p.weight i * ((costRows S).get i).upper + (if l = true then p.lam * priceCurve S.lo else 0) +
            (∑ i, p.weight i * ((costRows T).get i).upper + (if r = true then p.lam * priceCurve T.lo else 0))) / 2 +
          (∑ i, p.weight i * ((costRows V).get i).upper + p.premium j * (2 * DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.coneProposal V) - p.outer) / DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult j +
          max (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.forwardPrice (commonWindow (l && r) S T V) (forwardArea p S T) (linear p j))
              (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.backwardPrice (commonWindow (l && r) S T V) (backwardArea p S T) (linear p j)) ≤ p.limit (kind l r)
      · simp only [decide_eq_true h3, Bool.not_true, Bool.false_eq_true, ite_false,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun h => ⟨h, h1.1, h1.2.1, h1.2.2, h2.1, h2.2, h3⟩, fun h => h.1⟩
      · simp only [decide_eq_false h3, Bool.not_false, ite_true, Bool.false_eq_true, false_iff]
        intro hall; exact h3 hall.2.2.2.2.2.2
    · simp only [decide_eq_false h2, Bool.not_false, ite_true, Bool.false_eq_true, false_iff]
      intro hall; exact h2 ⟨hall.2.2.2.2.1, hall.2.2.2.2.2.1⟩
  · simp only [decide_eq_false h1, Bool.not_false, ite_true, Bool.false_eq_true, false_iff]
    intro hall; exact h1 ⟨hall.2.1, hall.2.2.1, hall.2.2.2.1⟩

noncomputable section

def charge (p : Prices) (l r : Bool) (s t v δ : ℝ) (j : Fin 3) :=
  (markedMass p (l=true) s+markedMass p (r=true) t)/2+
    (mass p v+(p.premium j:ℝ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.cone v-(p.outer:ℝ))/(DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult j:ℝ)+
    ((p.g:ℝ)-(p.premium j:ℝ))*δ-(p.eta:ℝ)/2*(s*t)*Real.sin δ

theorem fixed_sound {j : Fin 6} {S : Bounds} {s : ℝ} (ok : fixedCheck S=true) (hs : Contains S s) :
    mass (rows j) s≤(fixedPay (rows j) S:ℝ) := by
  have tests : ∀ i,((costRows S).get i).check S (radii i)=true := of_decide_eq_true ok
  obtain ⟨_,_,_,_,_,weight,_⟩ := valid.2.2 j
  simp only [mass,fixedPay,Rat.cast_sum,Rat.cast_mul]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (((costRows S).get i).sound (tests i) hs)
    (by exact_mod_cast weight i))

private theorem endpoint_sound {j : Fin 6} (f : Bool) {S : Bounds} {s : ℝ} (ok : fixedCheck S=true) (hs : Contains S s) :
    markedMass (rows j) (f=true) s≤(endpointPay (rows j) f S:ℝ) := by
  obtain ⟨_,_,_,_,lp,_⟩ := valid.2.2 j
  have h := fixed_sound (j:=j) ok hs
  cases f with
  | false => simpa [markedMass,endpointPay] using h
  | true =>
    have s := curve_antitone hs.1
    rw [←curve_cast] at s
    simpa only [markedMass,endpointPay,ite_true,Rat.cast_add,Rat.cast_mul] using
      add_le_add h (mul_le_mul_of_nonneg_left s (show 0≤((rows j).lam:ℝ) by exact_mod_cast lp.le))

theorem price_sound (row : Fin 6) (l r : Bool) {S T V : Bounds} {s t v δ : ℝ}
    (H : Scalar s t v δ (l && r)) (hs : Contains S s) (ht : Contains T t) (hv : Contains V v)
    (ok : acceptEdge (rows row) l r S T V=true) (j : Fin 3) :
    charge (rows row) l r s t v δ j≤((rows row).limit (kind l r):ℝ) := by
  let p := rows row
  let d := commonWindow (l && r) S T V
  obtain ⟨checks,raw⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hm,win⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨hm,asin⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨hm,hmv⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨hms,hmt⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨s0,t0,v0,d0,d1,pay⟩ := of_decide_eq_true raw
  obtain ⟨_,_,_,_,_,_,_,eta,_,ks,_⟩ := valid.2.2 row
  have E : 0≤(p.eta:ℝ)/2 := by
    have e : 0<(p.eta:ℝ) := by exact_mod_cast eta
    exact div_nonneg e.le (by norm_num)
  have K : 0≤(p.premium j:ℝ) := by exact_mod_cast ks j
  have m0 : 0<(DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult j:ℝ) := by unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult; positivity
  have sd : 0<(S.lo:ℝ) := by exact_mod_cast s0
  have td : 0<(T.lo:ℝ) := by exact_mod_cast t0
  have vd : 0<(V.lo:ℝ) := by exact_mod_cast v0
  have cone := Exact.Interval.InverseTrigUpper.asin_sound asin (x:=2/v) (by push_cast; exact div_le_div_of_nonneg_left (by norm_num) vd hv.1)
  have fees : (markedMass p (l=true) s+markedMass p (r=true) t)/2+
      (mass p v+(p.premium j:ℝ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.cone v-(p.outer:ℝ))/(DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult j:ℝ)≤(fixedFee p l r S T V j:ℝ) := by
    unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.cone fixedFee; push_cast
    apply add_le_add (by linarith only [endpoint_sound (j:=row) l hms hs,endpoint_sound (j:=row) r hmt ht])
    apply div_le_div_of_nonneg_right _ m0.le
    linarith only [fixed_sound (j:=row) hmv hv,mul_le_mul_of_nonneg_left
      (show 2*Real.arcsin (2/v)≤2*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.coneProposal V:ℝ) by linarith) K]
  have L : (forwardArea p S T:ℝ)≤(p.eta:ℝ)/2*(s*t) := by
    unfold forwardArea; push_cast
    exact mul_le_mul_of_nonneg_left (mul_le_mul hs.1 ht.1 td.le (sd.le.trans hs.1)) E
  have U : (p.eta:ℝ)/2*(s*t)≤(backwardArea p S T:ℝ) := by
    unfold backwardArea; push_cast
    exact mul_le_mul_of_nonneg_left (mul_le_mul hs.2 ht.2 (td.le.trans ht.1) (sd.le.trans (hs.1.trans hs.2))) E
  have l0 : 0≤(forwardArea p S T:ℝ) := by unfold forwardArea; push_cast; exact mul_nonneg E (mul_nonneg sd.le td.le)
  have u0 : 0≤(backwardArea p S T:ℝ) := (mul_nonneg E (mul_nonneg (sd.le.trans hs.1) (td.le.trans ht.1))).trans U
  have lim : (localPrice p l r S T V j:ℝ)≤(p.limit (kind l r):ℝ) := by exact_mod_cast pay j
  have dv := window_sound H hs ht hv win
  change |δ|≤(d:ℝ) at dv
  have lift : (linear p j:ℝ)=(p.g:ℝ)-(p.premium j:ℝ) := by simp [linear]
  have dt : (d:ℝ)≤1 := by exact_mod_cast d1
  apply le_trans _ lim
  unfold localPrice charge; push_cast
  change _≤(fixedFee p l r S T V j:ℝ)+max (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.forwardPrice d (forwardArea p S T) (linear p j):ℝ)
    (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.backwardPrice d (backwardArea p S T) (linear p j):ℝ)
  rcases le_total 0 δ with pos|neg
  · have x := (le_abs_self _).trans dv
    have h := DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.forward d (forwardArea p S T) (linear p j) l0 ⟨d0,d1⟩ ⟨pos,x⟩
    have sn := Real.sin_nonneg_of_nonneg_of_le_pi pos (by linarith [Real.pi_gt_three])
    rw [lift] at h
    nlinarith only [fees,h,mul_le_mul_of_nonneg_right L sn,le_max_left
      (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.forwardPrice d (forwardArea p S T) (linear p j):ℝ) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.backwardPrice d (backwardArea p S T) (linear p j):ℝ)]
  · have x : -δ≤(d:ℝ) := by simpa only [abs_of_nonpos neg] using dv
    have h := DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.backward d (backwardArea p S T) (linear p j) u0 ⟨d0,d1⟩ ⟨neg_nonneg.mpr neg,x⟩
    have sn := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr neg) (by linarith [Real.pi_gt_three])
    have prod := mul_le_mul_of_nonneg_right U sn
    rw [Real.sin_neg] at prod h
    rw [lift] at h
    nlinarith only [fees,h,prod,le_max_right
      (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.forwardPrice d (forwardArea p S T) (linear p j):ℝ) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.backwardPrice d (backwardArea p S T) (linear p j):ℝ)]

end

section

open DiskCovering.N29.Lower.Classification

private def lSC : Int := 268435456
private def lSCNat : Nat := 268435456
private def lSTEP : Int := 524288

private theorem lSC_pos : (0 : ℝ) < (lSC : ℝ) := by norm_num [lSC]
private theorem lSTEP_pos : (0 : ℝ) < (lSTEP : ℝ) := by norm_num [lSTEP]

@[inline] private def divFloor (n d : Int) : Int := Int.ediv n d
@[inline] private def divCeil (n d : Int) : Int := - Int.ediv (-n) d
@[inline] private def divFloorSC (n : Int) : Int := Int.ediv n lSC
@[inline] private def divCeilSC (n : Int) : Int := - Int.ediv (-n) lSC

private def ofQFloor (x : Lower.NativeKernel.Q) : Int := divFloor (x.num * lSC) (x.den : Int)
private def ofQCeil (x : Lower.NativeKernel.Q) : Int := divCeil (x.num * lSC) (x.den : Int)
private def ofRatFloor (x : ℚ) : Int := divFloor (x.num * lSC) (x.den : Int)
private def ofRatCeil (x : ℚ) : Int := divCeil (x.num * lSC) (x.den : Int)

private theorem divFloor_le {n d : Int} (hd : 0 < d) :
    (divFloor n d : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdR]
  have h1 : d * Int.ediv n d + Int.emod n d = n := Int.mul_ediv_add_emod n d
  have h2 : 0 ≤ Int.emod n d := Int.emod_nonneg n hd.ne'
  have hi : Int.ediv n d * d ≤ n := by linarith
  exact_mod_cast hi

private theorem lt_divFloor_add {n d : Int} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) < (divFloor n d : ℝ) + 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_lt_iff₀ hdR]
  have h1 : d * Int.ediv n d + Int.emod n d = n := Int.mul_ediv_add_emod n d
  have h2 : Int.emod n d < d := Int.emod_lt_of_pos n hd
  have hi : n < (Int.ediv n d + 1) * d := by nlinarith only [h1, h2]
  exact_mod_cast hi

private theorem le_divCeil {n d : Int} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (divCeil n d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  have h1 : d * Int.ediv (-n) d + Int.emod (-n) d = -n := Int.mul_ediv_add_emod (-n) d
  have h2 : 0 ≤ Int.emod (-n) d := Int.emod_nonneg (-n) hd.ne'
  have hi : n ≤ (- Int.ediv (-n) d) * d := by linarith
  exact_mod_cast hi

private theorem divCeil_sub_lt {n d : Int} (hd : 0 < d) :
    (divCeil n d : ℝ) - 1 < (n : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [lt_div_iff₀ hdR]
  have h1 : d * Int.ediv (-n) d + Int.emod (-n) d = -n := Int.mul_ediv_add_emod (-n) d
  have h2 : Int.emod (-n) d < d := Int.emod_lt_of_pos (-n) hd
  have hi : (- Int.ediv (-n) d - 1) * d < n := by nlinarith only [h1, h2]
  exact_mod_cast hi

private theorem divFloorSC_le (n : Int) :
    (divFloorSC n : ℝ) ≤ (n : ℝ) / (lSC : ℝ) := divFloor_le (by decide)

private theorem lt_divFloorSC_add (n : Int) :
    (n : ℝ) / (lSC : ℝ) < (divFloorSC n : ℝ) + 1 := lt_divFloor_add (by decide)

private theorem le_divCeilSC (n : Int) :
    (n : ℝ) / (lSC : ℝ) ≤ (divCeilSC n : ℝ) := le_divCeil (by decide)

private theorem divCeilSC_sub_lt (n : Int) :
    (divCeilSC n : ℝ) - 1 < (n : ℝ) / (lSC : ℝ) := divCeil_sub_lt (by decide)

private theorem mid_half_err {a b : Int} {x : ℝ}
    (ha : (a : ℝ) / (lSC : ℝ) ≤ x) (hb : x ≤ (b : ℝ) / (lSC : ℝ)) :
    let m := divFloor (a + b) 2
    |x - (m : ℝ) / (lSC : ℝ)| ≤ ((max (m - a) (b - m) : Int) : ℝ) / (lSC : ℝ) := by
  intro m; rw [_root_.abs_le]
  have h1 : (m : ℝ) - a ≤ ((max (m - a) (b - m) : Int) : ℝ) := by
    exact_mod_cast le_max_left (m - a) (b - m)
  have h2 : (b : ℝ) - m ≤ ((max (m - a) (b - m) : Int) : ℝ) := by
    exact_mod_cast le_max_right (m - a) (b - m)
  have hd1 := div_le_div_of_nonneg_right h1 lSC_pos.le
  have hd2 := div_le_div_of_nonneg_right h2 lSC_pos.le
  rw [sub_div] at hd1 hd2
  constructor <;> linarith

private theorem ofQFloor_le {x : Lower.NativeKernel.Q} (hx : 0 < x.den) :
    (ofQFloor x : ℝ) / (lSC : ℝ) ≤ (NativeBridge.toRat x : ℝ) := by
  have hx' : (0 : Int) < (x.den : Int) := by exact_mod_cast hx
  have h := divFloor_le (n := x.num * lSC) hx'
  rw [div_le_iff₀ lSC_pos]
  calc
    (ofQFloor x : ℝ) ≤ ((x.num * lSC : Int) : ℝ) / ((x.den : Int) : ℝ) := h
    _ = ((NativeBridge.toRat x : ℚ) : ℝ) * (lSC : ℝ) := by
      unfold NativeBridge.toRat; push_cast; ring

private theorem lt_ofQFloor_add {x : Lower.NativeKernel.Q} (hx : 0 < x.den) :
    (NativeBridge.toRat x : ℝ) < ((ofQFloor x : ℝ) + 1) / (lSC : ℝ) := by
  have hx' : (0 : Int) < (x.den : Int) := by exact_mod_cast hx
  have h := lt_divFloor_add (n := x.num * lSC) hx'
  rw [lt_div_iff₀ lSC_pos]
  calc
    ((NativeBridge.toRat x : ℚ) : ℝ) * (lSC : ℝ) = ((x.num * lSC : Int) : ℝ) / ((x.den : Int) : ℝ) := by
      unfold NativeBridge.toRat; push_cast; ring
    _ < (ofQFloor x : ℝ) + 1 := h

private theorem le_ofQCeil {x : Lower.NativeKernel.Q} (hx : 0 < x.den) :
    (NativeBridge.toRat x : ℝ) ≤ (ofQCeil x : ℝ) / (lSC : ℝ) := by
  have hx' : (0 : Int) < (x.den : Int) := by exact_mod_cast hx
  have h := le_divCeil (n := x.num * lSC) hx'
  rw [le_div_iff₀ lSC_pos]
  calc
    ((NativeBridge.toRat x : ℚ) : ℝ) * (lSC : ℝ) = ((x.num * lSC : Int) : ℝ) / ((x.den : Int) : ℝ) := by
      unfold NativeBridge.toRat; push_cast; ring
    _ ≤ (ofQCeil x : ℝ) := h

private theorem ofRatFloor_le (x : ℚ) :
    (ofRatFloor x : ℝ) / (lSC : ℝ) ≤ (x : ℝ) := by
  have hx' : (0 : Int) < (x.den : Int) := by exact_mod_cast x.pos
  have h := divFloor_le (n := x.num * lSC) hx'
  rw [div_le_iff₀ lSC_pos]
  have hq : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
      congrArg ((↑) : ℚ → ℝ) (Rat.num_div_den x).symm
  rw [hq]
  calc
    (ofRatFloor x : ℝ) ≤ ((x.num * lSC : Int) : ℝ) / ((x.den : Int) : ℝ) := h
    _ = (x.num : ℝ) / (x.den : ℝ) * (lSC : ℝ) := by push_cast; ring

private theorem le_ofRatCeil (x : ℚ) :
    (x : ℝ) ≤ (ofRatCeil x : ℝ) / (lSC : ℝ) := by
  have hx' : (0 : Int) < (x.den : Int) := by exact_mod_cast x.pos
  have h := le_divCeil (n := x.num * lSC) hx'
  rw [le_div_iff₀ lSC_pos]
  have hq : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
      congrArg ((↑) : ℚ → ℝ) (Rat.num_div_den x).symm
  rw [hq]
  calc
    (x.num : ℝ) / (x.den : ℝ) * (lSC : ℝ) = ((x.num * lSC : Int) : ℝ) / ((x.den : Int) : ℝ) := by
      push_cast; ring
    _ ≤ (ofRatCeil x : ℝ) := h

private structure TrigEntry where
  th : Int
  sLo : Int
  sHi : Int
  cLo : Int
  cHi : Int
  deriving Inhabited

private def trigEntry (i : Fin 807) : TrigEntry :=
  let th : Lower.NativeKernel.Q := Lower.NativeKernel.Q.mkNorm i.val 512
  let sb := Lower.NativeKernel.Trig.sinRadianBounds th
  let cb := Lower.NativeKernel.Trig.cosRadianBounds th
  ⟨(i.val : Int) * lSTEP, ofQFloor sb.1, ofQCeil sb.2, ofQFloor cb.1, ofQCeil cb.2⟩

@[no_expose] private def trigTable : Vector TrigEntry 807 := Vector.ofFn trigEntry

@[inline] private def trigAt (i : Nat) : TrigEntry :=
  if h : i < 807 then trigTable[i] else default

private theorem trigAt_eq (i : Nat) (hi : i < 807) :
    trigAt i = trigEntry ⟨i, hi⟩ := by
  unfold trigAt
  simp only [hi, ↓reduceDIte]
  dsimp only [trigTable]
  exact Vector.getElem_ofFn (h := hi)

private theorem trigTable_sound (i : Nat) (hi : i < 807) :
    let e := trigAt i
    let th : ℝ := ((i : ℚ) / 512 : ℝ)
    (e.th : ℝ) / (lSC : ℝ) = th ∧
    (e.sLo : ℝ) / (lSC : ℝ) ≤ Real.sin th ∧ Real.sin th ≤ (e.sHi : ℝ) / (lSC : ℝ) ∧
    (e.cLo : ℝ) / (lSC : ℝ) ≤ Real.cos th ∧ Real.cos th ≤ (e.cHi : ℝ) / (lSC : ℝ) := by
  rw [trigAt_eq i hi]
  dsimp only [trigEntry]
  set qth : Lower.NativeKernel.Q := Lower.NativeKernel.Q.mkNorm (i : Int) 512
  have hden : 0 < qth.den := NativeBridge.mkNorm_den_pos (i : Int) 512
  have hq : NativeBridge.toRat qth = (i : ℚ) / 512 :=
    NativeBridge.toRat_mkNorm (i : Int) 512 (by decide)
  have hrange : |NativeBridge.toRat qth| ≤ 7 := by
    rw [hq, abs_of_nonneg (by positivity)]
    have hiQ : (i : ℚ) ≤ 806 := by exact_mod_cast Nat.le_of_lt_succ hi
    linarith
  have hsbV := NativeIntervalBridge.sinRadianBounds_valid qth
  have hcbV := NativeIntervalBridge.cosRadianBounds_valid qth
  have hsb := NativeIntervalBridge.toRat_sinRadianBounds hden
  have hcb := NativeIntervalBridge.toRat_cosRadianBounds hden
  have hse := Exact.Interval.RationalTrig.sinRadian_enclosed (NativeBridge.toRat qth) hrange
  have hce := Exact.Interval.RationalTrig.cosRadian_enclosed (NativeBridge.toRat qth) hrange
  rw [hq] at hsb hcb hse hce
  have hs1 : (NativeBridge.toRat (Lower.NativeKernel.Trig.sinRadianBounds qth).1 : ℝ) ≤
      Real.sin ((i : ℚ) / 512 : ℝ) := by
    have := congrArg (fun p : ℚ × ℚ => ((p.1 : ℚ) : ℝ)) hsb
    dsimp only at this
    rw [this]; exact_mod_cast hse.1
  have hs2 : Real.sin ((i : ℚ) / 512 : ℝ) ≤
      (NativeBridge.toRat (Lower.NativeKernel.Trig.sinRadianBounds qth).2 : ℝ) := by
    have := congrArg (fun p : ℚ × ℚ => ((p.2 : ℚ) : ℝ)) hsb
    dsimp only at this
    rw [this]; exact_mod_cast hse.2
  have hc1 : (NativeBridge.toRat (Lower.NativeKernel.Trig.cosRadianBounds qth).1 : ℝ) ≤
      Real.cos ((i : ℚ) / 512 : ℝ) := by
    have := congrArg (fun p : ℚ × ℚ => ((p.1 : ℚ) : ℝ)) hcb
    dsimp only at this
    rw [this]; exact_mod_cast hce.1
  have hc2 : Real.cos ((i : ℚ) / 512 : ℝ) ≤
      (NativeBridge.toRat (Lower.NativeKernel.Trig.cosRadianBounds qth).2 : ℝ) := by
    have := congrArg (fun p : ℚ × ℚ => ((p.2 : ℚ) : ℝ)) hcb
    dsimp only at this
    rw [this]; exact_mod_cast hce.2
  refine ⟨?_, (ofQFloor_le hsbV.1).trans hs1, hs2.trans (le_ofQCeil hsbV.2),
    (ofQFloor_le hcbV.1).trans hc1, hc2.trans (le_ofQCeil hcbV.2)⟩
  push_cast
  norm_num [lSTEP, lSC]
  ring

@[no_expose] private def findCosIdx (u : Int) : Nat :=
  Id.run do
    let mut lo := 0
    let mut hi := 806
    while lo < hi do
      let mid := (lo + hi + 1) / 2
      if u ≤ (trigAt mid).cLo then lo := mid
      else hi := mid - 1
    return lo

@[no_expose] private def findCosHiIdx (u : Int) : Nat :=
  Id.run do
    let mut lo := 0
    let mut hi := 806
    while lo < hi do
      let mid := (lo + hi) / 2
      if (trigAt mid).cHi ≤ u then hi := mid
      else lo := mid + 1
    return lo

@[inline] private def iAbs (x : Int) : Int := if x < 0 then -x else x

private theorem abs_cast_eq_iAbs (x : Int) : |(x : ℝ)| = (iAbs x : ℝ) := by
  unfold iAbs
  split_ifs with h
  · rw [Int.cast_neg]; exact abs_of_neg (by exact_mod_cast h)
  · exact abs_of_nonneg (by exact_mod_cast (not_lt.mp h))

private theorem iAbs_nonneg (x : Int) : 0 ≤ (iAbs x : ℝ) := by
  rw [← abs_cast_eq_iAbs]; exact abs_nonneg _

structure Aff where
  c : Int
  gs : Int
  gt : Int
  gv : Int
  err : Int
  lo : Int
  hi : Int
  ok : Bool := true
  deriving Inhabited

private def DeltaOk (hs ht hv : Int) (ds dt dv : ℝ) : Prop :=
  0 ≤ hs ∧ 0 ≤ ht ∧ 0 ≤ hv ∧
  |ds| ≤ (hs : ℝ) / (lSC : ℝ) ∧
  |dt| ≤ (ht : ℝ) / (lSC : ℝ) ∧
  |dv| ≤ (hv : ℝ) / (lSC : ℝ)

private def Aff.Holds (a : Aff) (ds dt dv val : ℝ) : Prop :=
  a.ok = true →
    (a.lo : ℝ) / (lSC : ℝ) ≤ val ∧ val ≤ (a.hi : ℝ) / (lSC : ℝ) ∧
    |val - ((a.c : ℝ) / (lSC : ℝ) + ((a.gs : ℝ) / (lSC : ℝ)) * ds +
      ((a.gt : ℝ) / (lSC : ℝ)) * dt + ((a.gv : ℝ) / (lSC : ℝ)) * dv)| ≤ (a.err : ℝ) / (lSC : ℝ)

@[inline] private def aConst (v : Int) : Aff := ⟨v, 0, 0, 0, 0, v, v, true⟩

private theorem aConst_holds (v : Int) (ds dt dv : ℝ) :
    (aConst v).Holds ds dt dv ((v : ℝ) / (lSC : ℝ)) := by
  intro _
  refine ⟨le_rfl, le_rfl, ?_⟩
  simp [aConst]

@[inline] private def aConstQ (q : Lower.NativeKernel.Q) : Aff :=
  let fl := ofQFloor q; let ch := ofQCeil q
  ⟨fl, 0, 0, 0, ch - fl, fl, ch, true⟩

private theorem aConstQ_holds {q : Lower.NativeKernel.Q} (hq : 0 < q.den) (ds dt dv : ℝ) :
    (aConstQ q).Holds ds dt dv (NativeBridge.toRat q : ℝ) := by
  intro _
  have h1 := ofQFloor_le hq
  have h2 := le_ofQCeil hq
  refine ⟨h1, h2, ?_⟩
  dsimp [aConstQ]
  simp only [Int.cast_zero, zero_div, zero_mul, add_zero, Int.cast_sub]
  rw [abs_of_nonneg (sub_nonneg.mpr h1), sub_div]
  linarith

@[inline] private def aBox (lo hi : Int) : Aff :=
  let m := divFloor (lo + hi) 2
  ⟨m, 0, 0, 0, max (m - lo) (hi - m), lo, hi, true⟩

private theorem aBox_holds {lo hi : Int} {ds dt dv val : ℝ}
    (hlo : (lo : ℝ) / (lSC : ℝ) ≤ val) (hhi : val ≤ (hi : ℝ) / (lSC : ℝ)) :
    (aBox lo hi).Holds ds dt dv val := by
  intro _
  refine ⟨hlo, hhi, ?_⟩
  dsimp [aBox]
  simp only [Int.cast_zero, zero_div, zero_mul, add_zero]
  exact mid_half_err hlo hhi

@[inline] private def aRangeDev (a : Aff) (hs ht hv : Int) : Int :=
  a.err + divCeilSC (iAbs a.gs * hs + iAbs a.gt * ht + iAbs a.gv * hv)
@[inline] private def aRangeMax (a : Aff) (hs ht hv : Int) : Int :=
  a.c + aRangeDev a hs ht hv
@[inline] private def aRangeMin (a : Aff) (hs ht hv : Int) : Int :=
  a.c - aRangeDev a hs ht hv

private theorem aRangeDev_bound {a : Aff} {hs ht hv : Int} {ds dt dv val : ℝ}
    (hd : DeltaOk hs ht hv ds dt dv) (ha : a.Holds ds dt dv val) (hok : a.ok = true) :
    |val - (a.c : ℝ) / (lSC : ℝ)| ≤ (aRangeDev a hs ht hv : ℝ) / (lSC : ℝ) := by
  obtain ⟨_, _, _, hds, hdt, hdv⟩ := hd
  obtain ⟨_, _, herr⟩ := ha hok
  have h1 : |val - (a.c : ℝ) / (lSC : ℝ)| ≤
      |val - ((a.c : ℝ) / (lSC : ℝ) + ((a.gs : ℝ) / (lSC : ℝ)) * ds +
        ((a.gt : ℝ) / (lSC : ℝ)) * dt + ((a.gv : ℝ) / (lSC : ℝ)) * dv)| +
      |((a.gs : ℝ) / (lSC : ℝ)) * ds + ((a.gt : ℝ) / (lSC : ℝ)) * dt + ((a.gv : ℝ) / (lSC : ℝ)) * dv| := by
    have heq : val - (a.c : ℝ) / (lSC : ℝ) =
        (val - ((a.c : ℝ) / (lSC : ℝ) + ((a.gs : ℝ) / (lSC : ℝ)) * ds +
          ((a.gt : ℝ) / (lSC : ℝ)) * dt + ((a.gv : ℝ) / (lSC : ℝ)) * dv)) +
        (((a.gs : ℝ) / (lSC : ℝ)) * ds + ((a.gt : ℝ) / (lSC : ℝ)) * dt + ((a.gv : ℝ) / (lSC : ℝ)) * dv) := by ring
    rw [heq]; exact abs_add_le _ _
  have hlin : |((a.gs : ℝ) / (lSC : ℝ)) * ds + ((a.gt : ℝ) / (lSC : ℝ)) * dt + ((a.gv : ℝ) / (lSC : ℝ)) * dv| ≤
      (divCeilSC (iAbs a.gs * hs + iAbs a.gt * ht + iAbs a.gv * hv) : ℝ) / (lSC : ℝ) := by
    have hsum : |((a.gs : ℝ) / (lSC : ℝ)) * ds + ((a.gt : ℝ) / (lSC : ℝ)) * dt + ((a.gv : ℝ) / (lSC : ℝ)) * dv| ≤
        |(a.gs : ℝ) / (lSC : ℝ)| * |ds| + |(a.gt : ℝ) / (lSC : ℝ)| * |dt| + |(a.gv : ℝ) / (lSC : ℝ)| * |dv| := by
      calc _ ≤ |((a.gs : ℝ) / (lSC : ℝ)) * ds + ((a.gt : ℝ) / (lSC : ℝ)) * dt| + |((a.gv : ℝ) / (lSC : ℝ)) * dv| := abs_add_le _ _
        _ ≤ (|((a.gs : ℝ) / (lSC : ℝ)) * ds| + |((a.gt : ℝ) / (lSC : ℝ)) * dt|) + |((a.gv : ℝ) / (lSC : ℝ)) * dv| := by
            gcongr; exact abs_add_le _ _
        _ = _ := by simp only [abs_mul]
    have hmul : |(a.gs : ℝ) / (lSC : ℝ)| * |ds| + |(a.gt : ℝ) / (lSC : ℝ)| * |dt| + |(a.gv : ℝ) / (lSC : ℝ)| * |dv| ≤
        ((iAbs a.gs * hs + iAbs a.gt * ht + iAbs a.gv * hv : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) := by
      rw [abs_div, abs_div, abs_div, abs_of_pos lSC_pos, abs_cast_eq_iAbs, abs_cast_eq_iAbs, abs_cast_eq_iAbs]
      have hs1 := mul_le_mul_of_nonneg_left hds (div_nonneg (iAbs_nonneg a.gs) lSC_pos.le)
      have ht1 := mul_le_mul_of_nonneg_left hdt (div_nonneg (iAbs_nonneg a.gt) lSC_pos.le)
      have hv1 := mul_le_mul_of_nonneg_left hdv (div_nonneg (iAbs_nonneg a.gv) lSC_pos.le)
      calc _ ≤ (iAbs a.gs : ℝ) / lSC * (hs / lSC) + (iAbs a.gt : ℝ) / lSC * (ht / lSC) +
              (iAbs a.gv : ℝ) / lSC * (hv / lSC) := add_le_add (add_le_add hs1 ht1) hv1
        _ = _ := by push_cast; ring
    have hceil := le_divCeilSC (iAbs a.gs * hs + iAbs a.gt * ht + iAbs a.gv * hv)
    have hceil' := div_le_div_of_nonneg_right hceil lSC_pos.le
    rw [div_div] at hceil'
    exact hsum.trans (hmul.trans hceil')
  dsimp [aRangeDev]; push_cast; rw [add_div]; linarith

private theorem le_aRangeMax {a : Aff} {hs ht hv : Int} {ds dt dv val : ℝ}
    (hd : DeltaOk hs ht hv ds dt dv) (ha : a.Holds ds dt dv val) (hok : a.ok = true) :
    val ≤ (aRangeMax a hs ht hv : ℝ) / (lSC : ℝ) := by
  have h := (_root_.abs_le.mp (aRangeDev_bound hd ha hok)).2
  dsimp [aRangeMax]; push_cast; rw [add_div]; linarith

@[inline] private def aTight (a : Aff) (hs ht hv : Int) : Aff :=
  let d := aRangeDev a hs ht hv
  { a with lo := max a.lo (a.c - d), hi := min a.hi (a.c + d) }

private theorem aTight_holds {a : Aff} {hs ht hv : Int} {ds dt dv val : ℝ}
    (hd : DeltaOk hs ht hv ds dt dv) (ha : a.Holds ds dt dv val) :
    (aTight a hs ht hv).Holds ds dt dv val := by
  intro hok
  have hok' : a.ok = true := hok
  obtain ⟨hlo, hhi, herr⟩ := ha hok'
  have hb := _root_.abs_le.mp (aRangeDev_bound hd ha hok')
  dsimp [aTight]
  refine ⟨?_, ?_, herr⟩
  · apply le_trans _ (le_refl _)
    rcases max_choice a.lo (a.c - aRangeDev a hs ht hv) with h | h
    · rw [h]; exact hlo
    · rw [h]; push_cast; rw [sub_div]; linarith
  · rcases min_choice a.hi (a.c + aRangeDev a hs ht hv) with h | h
    · rw [h]; exact hhi
    · rw [h]; push_cast; rw [add_div]; linarith

@[inline] private def aAdd (a b : Aff) : Aff :=
  ⟨a.c + b.c, a.gs + b.gs, a.gt + b.gt, a.gv + b.gv, a.err + b.err, a.lo + b.lo, a.hi + b.hi, a.ok && b.ok⟩

private theorem aAdd_holds {a b : Aff} {ds dt dv va vb : ℝ}
    (ha : a.Holds ds dt dv va) (hb : b.Holds ds dt dv vb) :
    (aAdd a b).Holds ds dt dv (va + vb) := by
  intro hok
  obtain ⟨hoka, hokb⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨ha1, ha2, ha3⟩ := ha hoka
  obtain ⟨hb1, hb2, hb3⟩ := hb hokb
  dsimp [aAdd]; push_cast; rw [add_div, add_div]
  refine ⟨by linarith, by linarith, ?_⟩
  have heq : va + vb - (((a.c + b.c : ℝ) / lSC) + ((a.gs + b.gs : ℝ) / lSC) * ds +
      ((a.gt + b.gt : ℝ) / lSC) * dt + ((a.gv + b.gv : ℝ) / lSC) * dv) =
      (va - ((a.c : ℝ) / lSC + ((a.gs : ℝ) / lSC) * ds + ((a.gt : ℝ) / lSC) * dt + ((a.gv : ℝ) / lSC) * dv)) +
      (vb - ((b.c : ℝ) / lSC + ((b.gs : ℝ) / lSC) * ds + ((b.gt : ℝ) / lSC) * dt + ((b.gv : ℝ) / lSC) * dv)) := by ring
  rw [heq, add_div]
  exact (abs_add_le _ _).trans (add_le_add ha3 hb3)

@[inline] private def aSub (a b : Aff) : Aff :=
  ⟨a.c - b.c, a.gs - b.gs, a.gt - b.gt, a.gv - b.gv, a.err + b.err, a.lo - b.hi, a.hi - b.lo, a.ok && b.ok⟩

private theorem aSub_holds {a b : Aff} {ds dt dv va vb : ℝ}
    (ha : a.Holds ds dt dv va) (hb : b.Holds ds dt dv vb) :
    (aSub a b).Holds ds dt dv (va - vb) := by
  intro hok
  obtain ⟨hoka, hokb⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨ha1, ha2, ha3⟩ := ha hoka
  obtain ⟨hb1, hb2, hb3⟩ := hb hokb
  dsimp [aSub]; push_cast; rw [sub_div, sub_div]
  refine ⟨by linarith, by linarith, ?_⟩
  have heq : va - vb - (((a.c - b.c : ℝ) / lSC) + ((a.gs - b.gs : ℝ) / lSC) * ds +
      ((a.gt - b.gt : ℝ) / lSC) * dt + ((a.gv - b.gv : ℝ) / lSC) * dv) =
      (va - ((a.c : ℝ) / lSC + ((a.gs : ℝ) / lSC) * ds + ((a.gt : ℝ) / lSC) * dt + ((a.gv : ℝ) / lSC) * dv)) +
      (-(vb - ((b.c : ℝ) / lSC + ((b.gs : ℝ) / lSC) * ds + ((b.gt : ℝ) / lSC) * dt + ((b.gv : ℝ) / lSC) * dv))) := by ring
  rw [heq, add_div]
  calc _ ≤ |va - ((a.c : ℝ) / lSC + ((a.gs : ℝ) / lSC) * ds + ((a.gt : ℝ) / lSC) * dt + ((a.gv : ℝ) / lSC) * dv)| +
          |-(vb - ((b.c : ℝ) / lSC + ((b.gs : ℝ) / lSC) * ds + ((b.gt : ℝ) / lSC) * dt + ((b.gv : ℝ) / lSC) * dv))| := abs_add_le _ _
    _ ≤ (a.err : ℝ) / lSC + (b.err : ℝ) / lSC := by rw [abs_neg]; exact add_le_add ha3 hb3

private theorem truncation_sum_bound {gs_ex gt_ex gv_ex : ℝ} {gs gt gv hs ht hv hSum : Int}
    {ds dt dv : ℝ} (hd : DeltaOk hs ht hv ds dt dv)
    (hh : ((hs + ht + hv : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ))
    (hgs : (gs : ℝ) ≤ gs_ex ∧ gs_ex ≤ (gs : ℝ) + 1)
    (hgt : (gt : ℝ) ≤ gt_ex ∧ gt_ex ≤ (gt : ℝ) + 1)
    (hgv : (gv : ℝ) ≤ gv_ex ∧ gv_ex ≤ (gv : ℝ) + 1) :
    |((gs_ex - (gs : ℝ)) / (lSC : ℝ)) * ds + ((gt_ex - (gt : ℝ)) / (lSC : ℝ)) * dt +
      ((gv_ex - (gv : ℝ)) / (lSC : ℝ)) * dv| ≤ (hSum : ℝ) / (lSC : ℝ) := by
  obtain ⟨_, _, _, hds, hdt, hdv⟩ := hd
  have b1 : |gs_ex - (gs : ℝ)| ≤ 1 := _root_.abs_le.mpr ⟨by linarith, by linarith⟩
  have b2 : |gt_ex - (gt : ℝ)| ≤ 1 := _root_.abs_le.mpr ⟨by linarith, by linarith⟩
  have b3 : |gv_ex - (gv : ℝ)| ≤ 1 := _root_.abs_le.mpr ⟨by linarith, by linarith⟩
  calc _ ≤ |(gs_ex - (gs : ℝ)) / lSC * ds| + |(gt_ex - (gt : ℝ)) / lSC * dt| + |(gv_ex - (gv : ℝ)) / lSC * dv| := by
        calc _ ≤ |((gs_ex - (gs : ℝ)) / lSC) * ds + ((gt_ex - (gt : ℝ)) / lSC) * dt| +
                |((gv_ex - (gv : ℝ)) / lSC) * dv| := abs_add_le _ _
          _ ≤ _ := by gcongr; exact abs_add_le _ _
    _ = |gs_ex - (gs : ℝ)| / lSC * |ds| + |gt_ex - (gt : ℝ)| / lSC * |dt| + |gv_ex - (gv : ℝ)| / lSC * |dv| := by
        simp only [abs_mul, abs_div, abs_of_pos lSC_pos]
    _ ≤ (1 : ℝ) / lSC * (hs / lSC) + (1 : ℝ) / lSC * (ht / lSC) + (1 : ℝ) / lSC * (hv / lSC) := by
        have m1 := mul_le_mul (div_le_div_of_nonneg_right b1 lSC_pos.le) hds (abs_nonneg _) (div_nonneg zero_le_one lSC_pos.le)
        have m2 := mul_le_mul (div_le_div_of_nonneg_right b2 lSC_pos.le) hdt (abs_nonneg _) (div_nonneg zero_le_one lSC_pos.le)
        have m3 := mul_le_mul (div_le_div_of_nonneg_right b3 lSC_pos.le) hdv (abs_nonneg _) (div_nonneg zero_le_one lSC_pos.le)
        exact add_le_add (add_le_add m1 m2) m3
    _ = (((hs + ht + hv : Int) : ℝ) / lSC) / lSC := by push_cast; ring
    _ ≤ (hSum : ℝ) / lSC := div_le_div_of_nonneg_right hh lSC_pos.le

@[inline] private def aScaleQ (a : Aff) (k : Lower.NativeKernel.Q) (hSum : Int) : Aff :=
  let d := (k.den : Int)
  let c' := divFloor (a.c * k.num) d
  let gs' := divFloor (a.gs * k.num) d
  let gt' := divFloor (a.gt * k.num) d
  let gv' := divFloor (a.gv * k.num) d
  let e' := 1 + hSum + divCeil (iAbs k.num * a.err) d
  let (lo', hi') :=
    if 0 ≤ k.num then
      (divFloor (a.lo * k.num) d, divCeil (a.hi * k.num) d)
    else
      (divFloor (a.hi * k.num) d, divCeil (a.lo * k.num) d)
  ⟨c', gs', gt', gv', e', lo', hi', a.ok && decide (0 < k.den)⟩

private theorem aScaleQ_holds {a : Aff} {k : Lower.NativeKernel.Q} {hs ht hv hSum : Int}
    {ds dt dv val : ℝ} (hd : DeltaOk hs ht hv ds dt dv)
    (hh : ((hs + ht + hv : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ))
    (ha : a.Holds ds dt dv val) :
    (aScaleQ a k hSum).Holds ds dt dv ((NativeBridge.toRat k : ℝ) * val) := by
  intro hok
  obtain ⟨hoka, hkd⟩ := Bool.and_eq_true_iff.mp hok
  have hkpos : 0 < k.den := of_decide_eq_true hkd
  have hdInt : (0 : Int) < (k.den : Int) := by exact_mod_cast hkpos
  have hdR : (0 : ℝ) < (k.den : ℝ) := by exact_mod_cast hkpos
  obtain ⟨hlo, hhi, herr⟩ := ha hoka
  have hkR : (NativeBridge.toRat k : ℝ) = (k.num : ℝ) / (k.den : ℝ) := by
    unfold NativeBridge.toRat; push_cast; rfl
  dsimp [aScaleQ]
  refine ⟨?_, ?_, ?_⟩
  · split_ifs with hk0
    · have hkn : 0 ≤ (k.num : ℝ) := by exact_mod_cast hk0
      have hkf : 0 ≤ (NativeBridge.toRat k : ℝ) := by rw [hkR]; exact div_nonneg hkn hdR.le
      calc (divFloor (a.lo * k.num) ((k.den : Int)) : ℝ) / lSC
          ≤ (((a.lo * k.num : Int) : ℝ) / (k.den : ℝ)) / lSC :=
            div_le_div_of_nonneg_right (by simpa using divFloor_le hdInt (n := a.lo * k.num)) lSC_pos.le
        _ = (NativeBridge.toRat k : ℝ) * ((a.lo : ℝ) / lSC) := by rw [hkR]; push_cast; ring
        _ ≤ (NativeBridge.toRat k : ℝ) * val := mul_le_mul_of_nonneg_left hlo hkf
    · have hkn : (k.num : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hk0).le
      have hkf : (NativeBridge.toRat k : ℝ) ≤ 0 := by rw [hkR]; exact div_nonpos_of_nonpos_of_nonneg hkn hdR.le
      calc (divFloor (a.hi * k.num) ((k.den : Int)) : ℝ) / lSC
          ≤ (((a.hi * k.num : Int) : ℝ) / (k.den : ℝ)) / lSC :=
            div_le_div_of_nonneg_right (by simpa using divFloor_le hdInt (n := a.hi * k.num)) lSC_pos.le
        _ = (NativeBridge.toRat k : ℝ) * ((a.hi : ℝ) / lSC) := by rw [hkR]; push_cast; ring
        _ ≤ (NativeBridge.toRat k : ℝ) * val := mul_le_mul_of_nonpos_left hhi hkf
  · split_ifs with hk0
    · have hkn : 0 ≤ (k.num : ℝ) := by exact_mod_cast hk0
      have hkf : 0 ≤ (NativeBridge.toRat k : ℝ) := by rw [hkR]; exact div_nonneg hkn hdR.le
      calc (NativeBridge.toRat k : ℝ) * val
          ≤ (NativeBridge.toRat k : ℝ) * ((a.hi : ℝ) / lSC) := mul_le_mul_of_nonneg_left hhi hkf
        _ = (((a.hi * k.num : Int) : ℝ) / (k.den : ℝ)) / lSC := by rw [hkR]; push_cast; ring
        _ ≤ (divCeil (a.hi * k.num) ((k.den : Int)) : ℝ) / lSC :=
            div_le_div_of_nonneg_right (by simpa using le_divCeil hdInt (n := a.hi * k.num)) lSC_pos.le
    · have hkn : (k.num : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hk0).le
      have hkf : (NativeBridge.toRat k : ℝ) ≤ 0 := by rw [hkR]; exact div_nonpos_of_nonpos_of_nonneg hkn hdR.le
      calc (NativeBridge.toRat k : ℝ) * val
          ≤ (NativeBridge.toRat k : ℝ) * ((a.lo : ℝ) / lSC) := mul_le_mul_of_nonpos_left hlo hkf
        _ = (((a.lo * k.num : Int) : ℝ) / (k.den : ℝ)) / lSC := by rw [hkR]; push_cast; ring
        _ ≤ (divCeil (a.lo * k.num) ((k.den : Int)) : ℝ) / lSC :=
            div_le_div_of_nonneg_right (by simpa using le_divCeil hdInt (n := a.lo * k.num)) lSC_pos.le
  · set c_ex := (a.c : ℝ) * (k.num : ℝ) / (k.den : ℝ)
    set gs_ex := (a.gs : ℝ) * (k.num : ℝ) / (k.den : ℝ)
    set gt_ex := (a.gt : ℝ) * (k.num : ℝ) / (k.den : ℝ)
    set gv_ex := (a.gv : ℝ) * (k.num : ℝ) / (k.den : ℝ)
    set rem := val - ((a.c : ℝ) / lSC + ((a.gs : ℝ) / lSC) * ds + ((a.gt : ℝ) / lSC) * dt + ((a.gv : ℝ) / lSC) * dv)
    have hsplit : (NativeBridge.toRat k : ℝ) * val -
        ((divFloor (a.c * k.num) ((k.den : Int)) : ℝ) / lSC +
         ((divFloor (a.gs * k.num) ((k.den : Int)) : ℝ) / lSC) * ds +
         ((divFloor (a.gt * k.num) ((k.den : Int)) : ℝ) / lSC) * dt +
         ((divFloor (a.gv * k.num) ((k.den : Int)) : ℝ) / lSC) * dv) =
        (c_ex - divFloor (a.c * k.num) ((k.den : Int))) / lSC +
        (((gs_ex - divFloor (a.gs * k.num) ((k.den : Int))) / lSC) * ds +
         ((gt_ex - divFloor (a.gt * k.num) ((k.den : Int))) / lSC) * dt +
         ((gv_ex - divFloor (a.gv * k.num) ((k.den : Int))) / lSC) * dv) +
        (NativeBridge.toRat k : ℝ) * rem := by
      rw [hkR]; dsimp [c_ex, gs_ex, gt_ex, gv_ex, rem]; ring
    rw [hsplit]
    have hc_b : |(c_ex - divFloor (a.c * k.num) ((k.den : Int))) / lSC| ≤ (1 : ℝ) / lSC := by
      rw [abs_div, abs_of_pos lSC_pos]
      apply div_le_div_of_nonneg_right _ lSC_pos.le
      have f1 := divFloor_le hdInt (n := a.c * k.num)
      have f2 := lt_divFloor_add hdInt (n := a.c * k.num)
      push_cast at f1 f2
      exact _root_.abs_le.mpr ⟨by linarith, by linarith⟩
    have ht_b := truncation_sum_bound hd hh
      ⟨by simpa [gs_ex] using divFloor_le hdInt (n := a.gs * k.num),
       by simpa [gs_ex] using (lt_divFloor_add hdInt (n := a.gs * k.num)).le⟩
      ⟨by simpa [gt_ex] using divFloor_le hdInt (n := a.gt * k.num),
       by simpa [gt_ex] using (lt_divFloor_add hdInt (n := a.gt * k.num)).le⟩
      ⟨by simpa [gv_ex] using divFloor_le hdInt (n := a.gv * k.num),
       by simpa [gv_ex] using (lt_divFloor_add hdInt (n := a.gv * k.num)).le⟩
    have hr_b : |(NativeBridge.toRat k : ℝ) * rem| ≤
        (divCeil (iAbs k.num * a.err) ((k.den : Int)) : ℝ) / lSC := by
      rw [abs_mul, hkR, abs_div, abs_of_pos hdR, abs_cast_eq_iAbs]
      have m1 := mul_le_mul_of_nonneg_left herr (div_nonneg (iAbs_nonneg k.num) hdR.le)
      have hce := le_divCeil hdInt (n := iAbs k.num * a.err)
      push_cast at hce
      calc (iAbs k.num : ℝ) / (k.den : ℝ) * |rem|
          ≤ (iAbs k.num : ℝ) / (k.den : ℝ) * ((a.err : ℝ) / lSC) := m1
        _ = ((iAbs k.num : ℝ) * (a.err : ℝ) / (k.den : ℝ)) / lSC := by ring
        _ ≤ (divCeil (iAbs k.num * a.err) ((k.den : Int)) : ℝ) / lSC :=
            div_le_div_of_nonneg_right hce lSC_pos.le
    push_cast
    rw [add_div, add_div]
    calc _ ≤ |(c_ex - divFloor (a.c * k.num) ((k.den : Int))) / lSC +
              (((gs_ex - divFloor (a.gs * k.num) ((k.den : Int))) / lSC) * ds +
               ((gt_ex - divFloor (a.gt * k.num) ((k.den : Int))) / lSC) * dt +
               ((gv_ex - divFloor (a.gv * k.num) ((k.den : Int))) / lSC) * dv)| +
            |(NativeBridge.toRat k : ℝ) * rem| := abs_add_le _ _
      _ ≤ (|(c_ex - divFloor (a.c * k.num) ((k.den : Int))) / lSC| +
            |((gs_ex - divFloor (a.gs * k.num) ((k.den : Int))) / lSC) * ds +
             ((gt_ex - divFloor (a.gt * k.num) ((k.den : Int))) / lSC) * dt +
             ((gv_ex - divFloor (a.gv * k.num) ((k.den : Int))) / lSC) * dv|) +
            |(NativeBridge.toRat k : ℝ) * rem| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := add_le_add (add_le_add hc_b ht_b) hr_b

@[no_expose] private def aMul (a b : Aff) (hs ht hv hSum : Int) : Aff :=
  let a := aTight a hs ht hv; let b := aTight b hs ht hv
  let da := aRangeDev a hs ht hv
  let db := aRangeDev b hs ht hv
  let p1 := a.lo * b.lo; let p2 := a.lo * b.hi; let p3 := a.hi * b.lo; let p4 := a.hi * b.hi
  let plo := divFloorSC (min (min p1 p2) (min p3 p4))
  let phi := divCeilSC (max (max p1 p2) (max p3 p4))
  let c' := divFloorSC (a.c * b.c)
  let gs' := divFloorSC (b.c * a.gs + a.c * b.gs)
  let gt' := divFloorSC (b.c * a.gt + a.c * b.gt)
  let gv' := divFloorSC (b.c * a.gv + a.c * b.gv)
  let e' := 1 + hSum + divCeilSC (iAbs b.c * a.err + iAbs a.c * b.err + da * db)
  aTight ⟨c', gs', gt', gv', e', plo, phi, a.ok && b.ok⟩ hs ht hv

private theorem mul_box_min_max {a0 a1 b0 b1 x y : ℝ}
    (hx : a0 ≤ x ∧ x ≤ a1) (hy : b0 ≤ y ∧ y ≤ b1) :
    min (min (a0 * b0) (a0 * b1)) (min (a1 * b0) (a1 * b1)) ≤ x * y ∧
    x * y ≤ max (max (a0 * b0) (a0 * b1)) (max (a1 * b0) (a1 * b1)) := by
  have hx' : min (a0 * y) (a1 * y) ≤ x * y ∧ x * y ≤ max (a0 * y) (a1 * y) := by
    rcases le_total 0 y with hy0 | hy0
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hy0),
        (mul_le_mul_of_nonneg_right hx.2 hy0).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 hy0),
        (mul_le_mul_of_nonpos_right hx.1 hy0).trans (le_max_left _ _)⟩
  have h0 : min (a0 * b0) (a0 * b1) ≤ a0 * y ∧ a0 * y ≤ max (a0 * b0) (a0 * b1) := by
    rcases le_total 0 a0 with ha0 | ha0
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 ha0),
        (mul_le_mul_of_nonneg_left hy.2 ha0).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 ha0),
        (mul_le_mul_of_nonpos_left hy.1 ha0).trans (le_max_left _ _)⟩
  have h1 : min (a1 * b0) (a1 * b1) ≤ a1 * y ∧ a1 * y ≤ max (a1 * b0) (a1 * b1) := by
    rcases le_total 0 a1 with ha1 | ha1
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 ha1),
        (mul_le_mul_of_nonneg_left hy.2 ha1).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 ha1),
        (mul_le_mul_of_nonpos_left hy.1 ha1).trans (le_max_left _ _)⟩
  constructor
  · exact le_trans (min_le_min h0.1 h1.1) hx'.1
  · exact le_trans hx'.2 (max_le_max h0.2 h1.2)

private theorem aMul_holds {a b : Aff} {hs ht hv hSum : Int} {ds dt dv va vb : ℝ}
    (hd : DeltaOk hs ht hv ds dt dv)
    (hh : ((hs + ht + hv : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ))
    (ha : a.Holds ds dt dv va) (hb : b.Holds ds dt dv vb) :
    (aMul a b hs ht hv hSum).Holds ds dt dv (va * vb) := by
  intro hok
  dsimp [aMul]
  apply aTight_holds hd _ hok
  intro hok'
  obtain ⟨hoka, hokb⟩ := Bool.and_eq_true_iff.mp hok'
  set at' := aTight a hs ht hv
  set bt' := aTight b hs ht hv
  have ha' : at'.Holds ds dt dv va := aTight_holds hd ha
  have hb' : bt'.Holds ds dt dv vb := aTight_holds hd hb
  have hoka' : at'.ok = true := hoka
  have hokb' : bt'.ok = true := hokb
  obtain ⟨alo, ahi, haerr⟩ := ha' hoka'
  obtain ⟨blo, bhi, hberr⟩ := hb' hokb'
  have hbox := mul_box_min_max
    (x := va * lSC) (y := vb * lSC)
    ⟨(div_le_iff₀ lSC_pos).mp alo, (le_div_iff₀ lSC_pos).mp ahi⟩
    ⟨(div_le_iff₀ lSC_pos).mp blo, (le_div_iff₀ lSC_pos).mp bhi⟩
  have hda := aRangeDev_bound hd ha' hoka'
  have hdb := aRangeDev_bound hd hb' hokb'
  refine ⟨?_, ?_, ?_⟩
  · have hm : ((min (min (at'.lo * bt'.lo) (at'.lo * bt'.hi))
        (min (at'.hi * bt'.lo) (at'.hi * bt'.hi)) : Int) : ℝ) / (lSC : ℝ) / (lSC : ℝ) ≤ va * vb := by
      have h1 : ((min (min (at'.lo * bt'.lo) (at'.lo * bt'.hi))
          (min (at'.hi * bt'.lo) (at'.hi * bt'.hi)) : Int) : ℝ) ≤ (va * lSC) * (vb * lSC) := by
        push_cast; exact hbox.1
      have h2 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 lSC_pos.le) lSC_pos.le
      calc _ ≤ (va * lSC) * (vb * lSC) / lSC / lSC := h2
        _ = va * vb := by field_simp [lSC_pos.ne']
    have hdf := div_le_div_of_nonneg_right
      (divFloorSC_le (min (min (at'.lo * bt'.lo) (at'.lo * bt'.hi)) (min (at'.hi * bt'.lo) (at'.hi * bt'.hi))))
      lSC_pos.le
    exact hdf.trans hm
  · have hm : va * vb ≤ ((max (max (at'.lo * bt'.lo) (at'.lo * bt'.hi))
        (max (at'.hi * bt'.lo) (at'.hi * bt'.hi)) : Int) : ℝ) / (lSC : ℝ) / (lSC : ℝ) := by
      have h1 : (va * lSC) * (vb * lSC) ≤ ((max (max (at'.lo * bt'.lo) (at'.lo * bt'.hi))
          (max (at'.hi * bt'.lo) (at'.hi * bt'.hi)) : Int) : ℝ) := by
        push_cast; exact hbox.2
      have h2 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 lSC_pos.le) lSC_pos.le
      calc va * vb = (va * lSC) * (vb * lSC) / lSC / lSC := by field_simp [lSC_pos.ne']
        _ ≤ _ := h2
    have hdc := div_le_div_of_nonneg_right
      (le_divCeilSC (max (max (at'.lo * bt'.lo) (at'.lo * bt'.hi)) (max (at'.hi * bt'.lo) (at'.hi * bt'.hi))))
      lSC_pos.le
    exact hm.trans hdc
  · set la := ((at'.gs : ℝ) / lSC) * ds + ((at'.gt : ℝ) / lSC) * dt + ((at'.gv : ℝ) / lSC) * dv
    set lb := ((bt'.gs : ℝ) / lSC) * ds + ((bt'.gt : ℝ) / lSC) * dt + ((bt'.gv : ℝ) / lSC) * dv
    set ea := va - ((at'.c : ℝ) / lSC + la)
    set eb := vb - ((bt'.c : ℝ) / lSC + lb)
    have hva : va = (at'.c : ℝ) / lSC + la + ea := by dsimp [ea]; ring
    have hvb : vb = (bt'.c : ℝ) / lSC + lb + eb := by dsimp [eb]; ring
    set da := aRangeDev at' hs ht hv
    set db := aRangeDev bt' hs ht hv
    set c_ex := ((at'.c * bt'.c : Int) : ℝ) / lSC
    set gs_ex := ((bt'.c * at'.gs + at'.c * bt'.gs : Int) : ℝ) / lSC
    set gt_ex := ((bt'.c * at'.gt + at'.c * bt'.gt : Int) : ℝ) / lSC
    set gv_ex := ((bt'.c * at'.gv + at'.c * bt'.gv : Int) : ℝ) / lSC
    have hsplit : va * vb - ((divFloorSC (at'.c * bt'.c) : ℝ) / lSC +
        ((divFloorSC (bt'.c * at'.gs + at'.c * bt'.gs) : ℝ) / lSC) * ds +
        ((divFloorSC (bt'.c * at'.gt + at'.c * bt'.gt) : ℝ) / lSC) * dt +
        ((divFloorSC (bt'.c * at'.gv + at'.c * bt'.gv) : ℝ) / lSC) * dv) =
        (c_ex - divFloorSC (at'.c * bt'.c)) / lSC +
        (((gs_ex - divFloorSC (bt'.c * at'.gs + at'.c * bt'.gs)) / lSC) * ds +
         ((gt_ex - divFloorSC (bt'.c * at'.gt + at'.c * bt'.gt)) / lSC) * dt +
         ((gv_ex - divFloorSC (bt'.c * at'.gv + at'.c * bt'.gv)) / lSC) * dv) +
        (((bt'.c : ℝ) / lSC) * ea + ((at'.c : ℝ) / lSC) * eb + (la + ea) * (lb + eb)) := by
      rw [hva, hvb]
      dsimp [c_ex, gs_ex, gt_ex, gv_ex, la, lb]
      push_cast; ring
    rw [hsplit]
    have hc_b : |(c_ex - divFloorSC (at'.c * bt'.c)) / lSC| ≤ (1 : ℝ) / lSC := by
      rw [abs_div, abs_of_pos lSC_pos]
      apply div_le_div_of_nonneg_right _ lSC_pos.le
      have f1 := divFloorSC_le (at'.c * bt'.c)
      have f2 := lt_divFloorSC_add (at'.c * bt'.c)
      dsimp [c_ex]
      exact _root_.abs_le.mpr ⟨by linarith, by linarith⟩
    have ht_b := truncation_sum_bound (gs_ex := gs_ex) (gt_ex := gt_ex) (gv_ex := gv_ex) hd hh
      ⟨divFloorSC_le (bt'.c * at'.gs + at'.c * bt'.gs),
       (lt_divFloorSC_add (bt'.c * at'.gs + at'.c * bt'.gs)).le⟩
      ⟨divFloorSC_le (bt'.c * at'.gt + at'.c * bt'.gt),
       (lt_divFloorSC_add (bt'.c * at'.gt + at'.c * bt'.gt)).le⟩
      ⟨divFloorSC_le (bt'.c * at'.gv + at'.c * bt'.gv),
       (lt_divFloorSC_add (bt'.c * at'.gv + at'.c * bt'.gv)).le⟩
    have hrem1 : |((bt'.c : ℝ) / lSC) * ea| ≤ ((iAbs bt'.c * at'.err : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) := by
      rw [abs_mul, abs_div, abs_of_pos lSC_pos, abs_cast_eq_iAbs]
      have haerr' : |ea| ≤ (at'.err : ℝ) / lSC := by
        dsimp [ea, la]; simpa only [add_assoc] using haerr
      have h := mul_le_mul_of_nonneg_left haerr' (div_nonneg (iAbs_nonneg bt'.c) lSC_pos.le)
      calc _ ≤ (iAbs bt'.c : ℝ) / lSC * ((at'.err : ℝ) / lSC) := h
        _ = _ := by push_cast; ring
    have hrem2 : |((at'.c : ℝ) / lSC) * eb| ≤ ((iAbs at'.c * bt'.err : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) := by
      rw [abs_mul, abs_div, abs_of_pos lSC_pos, abs_cast_eq_iAbs]
      have hberr' : |eb| ≤ (bt'.err : ℝ) / lSC := by
        dsimp [eb, lb]; simpa only [add_assoc] using hberr
      have h := mul_le_mul_of_nonneg_left hberr' (div_nonneg (iAbs_nonneg at'.c) lSC_pos.le)
      calc _ ≤ (iAbs at'.c : ℝ) / lSC * ((bt'.err : ℝ) / lSC) := h
        _ = _ := by push_cast; ring
    have hrem3 : |(la + ea) * (lb + eb)| ≤ ((da * db : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) := by
      have hlae : la + ea = va - (at'.c : ℝ) / lSC := by dsimp [ea]; ring
      have hlbe : lb + eb = vb - (bt'.c : ℝ) / lSC := by dsimp [eb]; ring
      rw [hlae, hlbe, abs_mul]
      have hmul := mul_le_mul hda hdb (abs_nonneg _) ((abs_nonneg _).trans hda)
      calc _ ≤ ((da : ℝ) / lSC) * ((db : ℝ) / lSC) := hmul
        _ = _ := by push_cast; ring
    have hce : ((iAbs bt'.c * at'.err : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) +
        ((iAbs at'.c * bt'.err : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) +
        ((da * db : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) ≤
        (divCeilSC (iAbs bt'.c * at'.err + iAbs at'.c * bt'.err + da * db) : ℝ) / lSC := by
      have h := div_le_div_of_nonneg_right
        (le_divCeilSC (iAbs bt'.c * at'.err + iAbs at'.c * bt'.err + da * db)) lSC_pos.le
      rw [div_div] at h
      push_cast at h ⊢
      linarith [add_div ((iAbs bt'.c : ℝ) * at'.err + (iAbs at'.c : ℝ) * bt'.err) ((da : ℝ) * db) (lSC * lSC),
        add_div ((iAbs bt'.c : ℝ) * at'.err) ((iAbs at'.c : ℝ) * bt'.err) (lSC * lSC)]
    push_cast
    rw [add_div, add_div]
    have hsum3 : |((bt'.c : ℝ) / lSC) * ea + ((at'.c : ℝ) / lSC) * eb + (la + ea) * (lb + eb)| ≤
        (divCeilSC (iAbs bt'.c * at'.err + iAbs at'.c * bt'.err + da * db) : ℝ) / lSC := by
      calc _ ≤ |((bt'.c : ℝ) / lSC) * ea + ((at'.c : ℝ) / lSC) * eb| + |(la + ea) * (lb + eb)| := abs_add_le _ _
        _ ≤ (|((bt'.c : ℝ) / lSC) * ea| + |((at'.c : ℝ) / lSC) * eb|) + |(la + ea) * (lb + eb)| := by gcongr; exact abs_add_le _ _
        _ ≤ _ := (add_le_add (add_le_add hrem1 hrem2) hrem3).trans hce
    calc _ ≤ _ + |((bt'.c : ℝ) / lSC) * ea + ((at'.c : ℝ) / lSC) * eb + (la + ea) * (lb + eb)| := abs_add_le _ _
      _ ≤ (|((c_ex - divFloorSC (at'.c * bt'.c)) / lSC)| +
            |((gs_ex - divFloorSC (bt'.c * at'.gs + at'.c * bt'.gs)) / lSC) * ds +
             ((gt_ex - divFloorSC (bt'.c * at'.gt + at'.c * bt'.gt)) / lSC) * dt +
             ((gv_ex - divFloorSC (bt'.c * at'.gv + at'.c * bt'.gv)) / lSC) * dv|) +
            |((bt'.c : ℝ) / lSC) * ea + ((at'.c : ℝ) / lSC) * eb + (la + ea) * (lb + eb)| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := add_le_add (add_le_add hc_b ht_b) hsum3

@[no_expose] private def aRecip (b : Aff) (hs ht hv hSum : Int) : Aff :=
  let b := aTight b hs ht hv
  if !b.ok || b.lo ≤ 0 || b.hi < b.lo || b.c ≤ 0 then { aBox 0 (1000 * lSC) with ok := false } else
  let cLo := min b.lo b.c
  let cHi := max b.hi b.c
  let sc3 := lSC * lSC * lSC
  let dlo := - divCeil sc3 (cLo * cLo)
  let dhi := - divFloor sc3 (cHi * cHi)
  let dm := divFloor (dlo + dhi) 2
  let dd := max (dm - dlo) (dhi - dm)
  let db := aRangeDev b hs ht hv
  let c' := divFloor (lSC * lSC) b.c
  let gs' := divFloorSC (dm * b.gs)
  let gt' := divFloorSC (dm * b.gt)
  let gv' := divFloorSC (dm * b.gv)
  let e' := 1 + hSum + divCeilSC (iAbs dm * b.err + dd * db)
  let lo' := divFloor (lSC * lSC) b.hi
  let hi' := divCeil (lSC * lSC) b.lo
  aTight ⟨c', gs', gt', gv', e', lo', hi', true⟩ hs ht hv

private theorem aRecip_holds {b : Aff} {hs ht hv hSum : Int} {ds dt dv val : ℝ}
    (hd : DeltaOk hs ht hv ds dt dv)
    (hh : ((hs + ht + hv : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ))
    (hb : b.Holds ds dt dv val) :
    (aRecip b hs ht hv hSum).Holds ds dt dv (1 / val) := by
  intro hok
  dsimp [aRecip] at hok ⊢
  set bt := aTight b hs ht hv
  by_cases hbad : !bt.ok || bt.lo ≤ 0 || bt.hi < bt.lo || bt.c ≤ 0
  · simp [hbad] at hok
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hpass : (!bt.ok || bt.lo ≤ 0 || bt.hi < bt.lo || bt.c ≤ 0) = false := Bool.eq_false_iff.mpr hbad
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, not_lt, not_le] at hpass
  rcases hpass with ⟨⟨⟨hokt, hlo_pos⟩, hlo_hi⟩, hc_pos⟩
  have hloPos : 0 < bt.lo := hlo_pos
  have hcPos : 0 < bt.c := hc_pos
  have hhiPos : 0 < bt.hi := hloPos.trans_le hlo_hi
  have hb' : bt.Holds ds dt dv val := aTight_holds hd hb
  obtain ⟨hlo, hhi, hberr⟩ := hb' hokt
  have hvalPos : 0 < val := lt_of_lt_of_le (div_pos (by exact_mod_cast hloPos) lSC_pos) hlo
  apply aTight_holds hd _ hok
  intro _
  have hcLoPos : 0 < min bt.lo bt.c := lt_min hloPos hcPos
  have hcHiPos : 0 < max bt.hi bt.c := lt_max_of_lt_left hhiPos
  have hcLoSq : 0 < min bt.lo bt.c * min bt.lo bt.c := mul_pos hcLoPos hcLoPos
  have hcHiSq : 0 < max bt.hi bt.c * max bt.hi bt.c := mul_pos hcHiPos hcHiPos
  refine ⟨?_, ?_, ?_⟩
  · have h1 := divFloor_le (n := lSC * lSC) hhiPos
    have h2 : ((lSC * lSC : Int) : ℝ) / (bt.hi : ℝ) / lSC = 1 / ((bt.hi : ℝ) / lSC) := by
      push_cast; field_simp [lSC_pos.ne', (show (bt.hi : ℝ) ≠ 0 by exact_mod_cast hhiPos.ne')]
    calc (divFloor (lSC * lSC) bt.hi : ℝ) / lSC
        ≤ (((lSC * lSC : Int) : ℝ) / (bt.hi : ℝ)) / lSC := div_le_div_of_nonneg_right h1 lSC_pos.le
      _ = 1 / ((bt.hi : ℝ) / lSC) := h2
      _ ≤ 1 / val := one_div_le_one_div_of_le hvalPos hhi
  · have h1 := le_divCeil (n := lSC * lSC) hloPos
    have h2 : ((lSC * lSC : Int) : ℝ) / (bt.lo : ℝ) / lSC = 1 / ((bt.lo : ℝ) / lSC) := by
      push_cast; field_simp [lSC_pos.ne', (show (bt.lo : ℝ) ≠ 0 by exact_mod_cast hloPos.ne')]
    calc 1 / val
        ≤ 1 / ((bt.lo : ℝ) / lSC) := one_div_le_one_div_of_le (div_pos (by exact_mod_cast hloPos) lSC_pos) hlo
      _ = (((lSC * lSC : Int) : ℝ) / (bt.lo : ℝ)) / lSC := h2.symm
      _ ≤ (divCeil (lSC * lSC) bt.lo : ℝ) / lSC := div_le_div_of_nonneg_right h1 lSC_pos.le
  · set cLo := min bt.lo bt.c
    set cHi := max bt.hi bt.c
    set sc3 := lSC * lSC * lSC
    set dlo := - divCeil sc3 (cLo * cLo)
    set dhi := - divFloor sc3 (cHi * cHi)
    set dm := divFloor (dlo + dhi) 2
    set dd := max (dm - dlo) (dhi - dm)
    set db := aRangeDev bt hs ht hv
    have hdb := aRangeDev_bound hd hb' hokt
    have hcPosR : 0 < (bt.c : ℝ) / lSC := div_pos (by exact_mod_cast hcPos) lSC_pos
    have hslope_eq : 1 / val - 1 / ((bt.c : ℝ) / lSC) =
        (- (1 / (((bt.c : ℝ) / lSC) * val))) * (val - (bt.c : ℝ) / lSC) := by
      field_simp [hvalPos.ne', hcPosR.ne', lSC_pos.ne']; ring
    have hcLoR : (cLo : ℝ) / lSC ≤ (bt.c : ℝ) / lSC ∧ (cLo : ℝ) / lSC ≤ val :=
      ⟨div_le_div_of_nonneg_right (by exact_mod_cast min_le_right bt.lo bt.c) lSC_pos.le,
       (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left bt.lo bt.c) lSC_pos.le).trans hlo⟩
    have hcHiR : (bt.c : ℝ) / lSC ≤ (cHi : ℝ) / lSC ∧ val ≤ (cHi : ℝ) / lSC :=
      ⟨div_le_div_of_nonneg_right (by exact_mod_cast le_max_right bt.hi bt.c) lSC_pos.le,
       hhi.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left bt.hi bt.c) lSC_pos.le)⟩
    have hcLoPosR : 0 < (cLo : ℝ) / lSC := div_pos (by exact_mod_cast hcLoPos) lSC_pos
    have hprod_lo : ((cLo : ℝ) / lSC) * ((cLo : ℝ) / lSC) ≤ ((bt.c : ℝ) / lSC) * val :=
      mul_le_mul hcLoR.1 hcLoR.2 hcLoPosR.le hcPosR.le
    have hprod_hi : ((bt.c : ℝ) / lSC) * val ≤ ((cHi : ℝ) / lSC) * ((cHi : ℝ) / lSC) :=
      mul_le_mul hcHiR.1 hcHiR.2 hvalPos.le (div_nonneg (by exact_mod_cast hcHiPos.le) lSC_pos.le)
    have hdlo_le : (dlo : ℝ) / lSC ≤ - (1 / (((bt.c : ℝ) / lSC) * val)) := by
      have hc1 := le_divCeil (n := sc3) hcLoSq
      have hrecip : 1 / (((bt.c : ℝ) / lSC) * val) ≤ 1 / (((cLo : ℝ) / lSC) * ((cLo : ℝ) / lSC)) :=
        one_div_le_one_div_of_le (mul_pos hcLoPosR hcLoPosR) hprod_lo
      have heq : 1 / (((cLo : ℝ) / lSC) * ((cLo : ℝ) / lSC)) = ((sc3 : ℝ) / ((cLo * cLo : Int) : ℝ)) / lSC := by
        dsimp [sc3]; push_cast; field_simp [lSC_pos.ne', (show (cLo : ℝ) ≠ 0 by exact_mod_cast hcLoPos.ne')]
      dsimp [dlo]; push_cast; rw [neg_div]
      linarith [div_le_div_of_nonneg_right hc1 lSC_pos.le]
    have hdhi_ge : - (1 / (((bt.c : ℝ) / lSC) * val)) ≤ (dhi : ℝ) / lSC := by
      have hf1 := divFloor_le (n := sc3) hcHiSq
      have hrecip : 1 / (((cHi : ℝ) / lSC) * ((cHi : ℝ) / lSC)) ≤ 1 / (((bt.c : ℝ) / lSC) * val) :=
        one_div_le_one_div_of_le (mul_pos hcPosR hvalPos) hprod_hi
      have heq : 1 / (((cHi : ℝ) / lSC) * ((cHi : ℝ) / lSC)) = ((sc3 : ℝ) / ((cHi * cHi : Int) : ℝ)) / lSC := by
        dsimp [sc3]; push_cast; field_simp [lSC_pos.ne', (show (cHi : ℝ) ≠ 0 by exact_mod_cast hcHiPos.ne')]
      dsimp [dhi]; push_cast; rw [neg_div]
      linarith [div_le_div_of_nonneg_right hf1 lSC_pos.le]
    have hdm_b : |- (1 / (((bt.c : ℝ) / lSC) * val)) - (dm : ℝ) / lSC| ≤ (dd : ℝ) / lSC :=
      mid_half_err hdlo_le hdhi_ge
    set lb := ((bt.gs : ℝ) / lSC) * ds + ((bt.gt : ℝ) / lSC) * dt + ((bt.gv : ℝ) / lSC) * dv
    set eb := val - ((bt.c : ℝ) / lSC + lb)
    have hval_sub : val - (bt.c : ℝ) / lSC = lb + eb := by dsimp [eb]; ring
    set c_ex := ((lSC * lSC : Int) : ℝ) / (bt.c : ℝ)
    set gs_ex := ((dm * bt.gs : Int) : ℝ) / lSC
    set gt_ex := ((dm * bt.gt : Int) : ℝ) / lSC
    set gv_ex := ((dm * bt.gv : Int) : ℝ) / lSC
    have hc_eq : 1 / ((bt.c : ℝ) / lSC) = c_ex / lSC := by
      dsimp [c_ex]; push_cast; field_simp [lSC_pos.ne', (show (bt.c : ℝ) ≠ 0 by exact_mod_cast hcPos.ne')]
    have hsplit : 1 / val - ((divFloor (lSC * lSC) bt.c : ℝ) / lSC +
        ((divFloorSC (dm * bt.gs) : ℝ) / lSC) * ds +
        ((divFloorSC (dm * bt.gt) : ℝ) / lSC) * dt +
        ((divFloorSC (dm * bt.gv) : ℝ) / lSC) * dv) =
        (c_ex - divFloor (lSC * lSC) bt.c) / lSC +
        (((gs_ex - divFloorSC (dm * bt.gs)) / lSC) * ds +
         ((gt_ex - divFloorSC (dm * bt.gt)) / lSC) * dt +
         ((gv_ex - divFloorSC (dm * bt.gv)) / lSC) * dv) +
        (((dm : ℝ) / lSC) * eb +
         (- (1 / (((bt.c : ℝ) / lSC) * val)) - (dm : ℝ) / lSC) * (val - (bt.c : ℝ) / lSC)) := by
      have hid : 1 / val - 1 / ((bt.c : ℝ) / lSC) =
          (- (1 / (((bt.c : ℝ) / lSC) * val))) * (lb + eb) := by
        rw [hslope_eq, hval_sub]
      rw [← sub_add_cancel (1 / val) (1 / ((bt.c : ℝ) / lSC)), hslope_eq, hc_eq]
      have hsub : (- (1 / (((bt.c : ℝ) / lSC) * val))) * (val - (bt.c : ℝ) / lSC) =
          ((dm : ℝ) / lSC) * (lb + eb) +
          (- (1 / (((bt.c : ℝ) / lSC) * val)) - (dm : ℝ) / lSC) * (val - (bt.c : ℝ) / lSC) := by
        rw [← hval_sub]; ring
      rw [hsub]
      dsimp [gs_ex, gt_ex, gv_ex, lb]
      push_cast; ring
    rw [hsplit]
    have hc_b : |(c_ex - divFloor (lSC * lSC) bt.c) / lSC| ≤ (1 : ℝ) / lSC := by
      rw [abs_div, abs_of_pos lSC_pos]
      apply div_le_div_of_nonneg_right _ lSC_pos.le
      have f1 := divFloor_le (n := lSC * lSC) hcPos
      have f2 := lt_divFloor_add (n := lSC * lSC) hcPos
      dsimp [c_ex]
      exact _root_.abs_le.mpr ⟨by linarith, by linarith⟩
    have ht_b := truncation_sum_bound (gs_ex := gs_ex) (gt_ex := gt_ex) (gv_ex := gv_ex) hd hh
      ⟨divFloorSC_le (dm * bt.gs),
       (lt_divFloorSC_add (dm * bt.gs)).le⟩
      ⟨divFloorSC_le (dm * bt.gt),
       (lt_divFloorSC_add (dm * bt.gt)).le⟩
      ⟨divFloorSC_le (dm * bt.gv),
       (lt_divFloorSC_add (dm * bt.gv)).le⟩
    have hrem1 : |((dm : ℝ) / lSC) * eb| ≤ ((iAbs dm * bt.err : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) := by
      rw [abs_mul, abs_div, abs_of_pos lSC_pos, abs_cast_eq_iAbs]
      have hberr' : |eb| ≤ (bt.err : ℝ) / lSC := by
        dsimp [eb, lb]; simpa only [add_assoc] using hberr
      have h := mul_le_mul_of_nonneg_left hberr' (div_nonneg (iAbs_nonneg dm) lSC_pos.le)
      calc _ ≤ (iAbs dm : ℝ) / lSC * ((bt.err : ℝ) / lSC) := h
        _ = _ := by push_cast; ring
    have hrem2 : |(- (1 / (((bt.c : ℝ) / lSC) * val)) - (dm : ℝ) / lSC) * (val - (bt.c : ℝ) / lSC)| ≤
        ((dd * db : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) := by
      rw [abs_mul]
      have h := mul_le_mul hdm_b hdb (abs_nonneg _) ((abs_nonneg _).trans hdm_b)
      calc _ ≤ ((dd : ℝ) / lSC) * ((db : ℝ) / lSC) := h
        _ = _ := by push_cast; ring
    have hce : ((iAbs dm * bt.err : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) +
        ((dd * db : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) ≤
        (divCeilSC (iAbs dm * bt.err + dd * db) : ℝ) / lSC := by
      have h := div_le_div_of_nonneg_right (le_divCeilSC (iAbs dm * bt.err + dd * db)) lSC_pos.le
      rw [div_div] at h
      push_cast at h ⊢
      linarith [add_div ((iAbs dm : ℝ) * bt.err) ((dd : ℝ) * db) (lSC * lSC)]
    have hsum2 : |((dm : ℝ) / lSC) * eb +
        (- (1 / (((bt.c : ℝ) / lSC) * val)) - (dm : ℝ) / lSC) * (val - (bt.c : ℝ) / lSC)| ≤
        (divCeilSC (iAbs dm * bt.err + dd * db) : ℝ) / lSC := by
      calc _ ≤ |((dm : ℝ) / lSC) * eb| + _ := abs_add_le _ _
        _ ≤ _ := (add_le_add hrem1 hrem2).trans hce
    push_cast; rw [add_div, add_div]
    calc _ ≤ _ + |((dm : ℝ) / lSC) * eb +
              (- (1 / (((bt.c : ℝ) / lSC) * val)) - (dm : ℝ) / lSC) * (val - (bt.c : ℝ) / lSC)| := abs_add_le _ _
      _ ≤ (|((c_ex - divFloor (lSC * lSC) bt.c) / lSC)| +
            |((gs_ex - divFloorSC (dm * bt.gs)) / lSC) * ds +
             ((gt_ex - divFloorSC (dm * bt.gt)) / lSC) * dt +
             ((gv_ex - divFloorSC (dm * bt.gv)) / lSC) * dv|) + _ := by gcongr; exact abs_add_le _ _
      _ ≤ _ := add_le_add (add_le_add hc_b ht_b) hsum2

@[no_expose] private def acosBoundsTbl (u : Int) : Int × Int :=
  if lSC ≤ u then (0, 0)
  else if (trigAt 2).cHi < u then (0, (trigAt 2).th)
  else if u < (trigAt 806).cHi then (0, 4 * lSC)
  else
    let k := findCosIdx u
    let k2 := min 806 (k + 2)
    let e0 := trigAt k
    let e2 := trigAt k2
    let sMax := if k2 ≤ 804 then e2.sHi else lSC
    let sMin := min e0.sLo e2.sLo
    if e0.cLo < u || u < e2.cHi || sMin ≤ 0 || sMax ≤ 0 || e2.th < e0.th || 806 < k then
      (0, 4 * lSC)
    else
      let numLo := max 0 (e0.cLo - u)
      let numHi := max 0 (e0.cHi - u)
      let alo := e0.th + divFloor (numLo * lSC) sMax
      let ahi := e0.th + divCeil (numHi * lSC) sMin
      (max e0.th alo, min e2.th ahi)

private theorem acosBoundsTbl_sound (u : Int) :
    let p := acosBoundsTbl u
    (p.1 : ℝ) / (lSC : ℝ) ≤ Real.arccos ((u : ℝ) / (lSC : ℝ)) ∧
    Real.arccos ((u : ℝ) / (lSC : ℝ)) ≤ (p.2 : ℝ) / (lSC : ℝ) := by
  unfold acosBoundsTbl
  split_ifs with h1 h2 h3
  · have hu : 1 ≤ (u : ℝ) / lSC := (one_le_div lSC_pos).mpr (by exact_mod_cast h1)
    rw [Real.arccos_of_one_le hu]
    simp
  · obtain ⟨hth, _, _, _, hc2⟩ := trigTable_sound 2 (by decide)
    have hlt : Real.cos ((2 : ℚ) / 512 : ℝ) < (u : ℝ) / lSC :=
      hc2.trans_lt (div_lt_div_of_pos_right (by exact_mod_cast h2) lSC_pos)
    have hpi : ((2 : ℚ) / 512 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    refine ⟨by simp only [Int.cast_zero, zero_div]; exact Real.arccos_nonneg _, ?_⟩
    rw [hth]
    calc Real.arccos ((u : ℝ) / lSC)
        ≤ Real.arccos (Real.cos ((2 : ℚ) / 512 : ℝ)) := Real.arccos_le_arccos hlt.le
      _ = ((2 : ℚ) / 512 : ℝ) := Real.arccos_cos (by positivity) hpi
  · refine ⟨by simp only [Int.cast_zero, zero_div]; exact Real.arccos_nonneg _,
      (Real.arccos_le_pi _).trans (by
        dsimp only; rw [Int.cast_mul, Int.cast_ofNat, mul_div_cancel_right₀ _ lSC_pos.ne']
        linarith [Real.pi_lt_d4])⟩
  · push Not at h1 h2 h3
    set k := findCosIdx u
    set k2 := min 806 (k + 2)
    set e0 := trigAt k
    set e2 := trigAt k2
    set sMax := if k2 ≤ 804 then e2.sHi else lSC
    set sMin := min e0.sLo e2.sLo
    set p : Int × Int :=
      if e0.cLo < u || u < e2.cHi || sMin ≤ 0 || sMax ≤ 0 || e2.th < e0.th || 806 < k then
        (0, 4 * lSC)
      else
        (max e0.th (e0.th + divFloor (max 0 (e0.cLo - u) * lSC) sMax),
         min e2.th (e0.th + divCeil (max 0 (e0.cHi - u) * lSC) sMin))
    show (p.1 : ℝ) / lSC ≤ Real.arccos ((u : ℝ) / lSC) ∧ Real.arccos ((u : ℝ) / lSC) ≤ (p.2 : ℝ) / lSC
    by_cases hbad : e0.cLo < u || u < e2.cHi || sMin ≤ 0 || sMax ≤ 0 || e2.th < e0.th || 806 < k
    · simp only [p, hbad, ↓reduceIte]
      refine ⟨by simp only [Int.cast_zero, zero_div]; exact Real.arccos_nonneg _,
        (Real.arccos_le_pi _).trans (by
          rw [Int.cast_mul, Int.cast_ofNat, mul_div_cancel_right₀ _ lSC_pos.ne']
          linarith [Real.pi_lt_d4])⟩
    · have hpass : (e0.cLo < u || u < e2.cHi || sMin ≤ 0 || sMax ≤ 0 || e2.th < e0.th || 806 < k) = false :=
        Bool.eq_false_iff.mpr hbad
      have hp_eq : p = (max e0.th (e0.th + divFloor (max 0 (e0.cLo - u) * lSC) sMax),
          min e2.th (e0.th + divCeil (max 0 (e0.cHi - u) * lSC) sMin)) := by
        dsimp [p]; simp only [hpass, Bool.false_eq_true, ↓reduceIte]
      rw [hp_eq]
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le] at hpass
      rcases hpass with ⟨⟨⟨⟨⟨hc0u, huc2⟩, hsMin_pos⟩, hsMax_pos⟩, hth_le⟩, hk_le⟩
      have hk_lt : k < 807 := Nat.lt_succ_of_le hk_le
      have hk2_lt : k2 < 807 := Nat.lt_succ_of_le (min_le_left 806 (k + 2))
      obtain ⟨hth0, hs0_lo, hs0_hi, hc0_lo, hc0_hi⟩ := trigTable_sound k hk_lt
      obtain ⟨hth2, hs2_lo, hs2_hi, hc2_lo, hc2_hi⟩ := trigTable_sound k2 hk2_lt
      set th0 : ℝ := ((k : ℚ) / 512 : ℝ)
      set th2 : ℝ := ((k2 : ℚ) / 512 : ℝ)
      set x := Real.arccos ((u : ℝ) / lSC)
      have hth0_nonneg : 0 ≤ th0 := by dsimp [th0]; positivity
      have hth2_nonneg : 0 ≤ th2 := by dsimp [th2]; positivity
      have hk2_le806 : ((k2 : ℚ) : ℝ) ≤ 806 := by exact_mod_cast (min_le_left 806 (k + 2))
      have hth2_pi : th2 ≤ Real.pi := by
        dsimp [th2]; linarith [hk2_le806, Real.pi_gt_three]
      have hth0_le2 : th0 ≤ th2 := by rw [← hth0, ← hth2]; exact div_le_div_of_nonneg_right (by exact_mod_cast hth_le) lSC_pos.le
      have hth0_pi : th0 ≤ Real.pi := hth0_le2.trans hth2_pi
      have hcos_le : (u : ℝ) / lSC ≤ Real.cos th0 :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hc0u) lSC_pos.le).trans hc0_lo
      have hle_cos : Real.cos th2 ≤ (u : ℝ) / lSC :=
        hc2_hi.trans (div_le_div_of_nonneg_right (by exact_mod_cast huc2) lSC_pos.le)
      have hth0_le_x : th0 ≤ x := by
        simpa [x, Real.arccos_cos hth0_nonneg hth0_pi] using Real.arccos_le_arccos hcos_le
      have hx_le_th2 : x ≤ th2 := by
        simpa [x, Real.arccos_cos hth2_nonneg hth2_pi] using Real.arccos_le_arccos hle_cos
      have hu_mem : -1 ≤ (u : ℝ) / lSC ∧ (u : ℝ) / lSC ≤ 1 :=
        ⟨(Real.neg_one_le_cos th2).trans hle_cos, hcos_le.trans (Real.cos_le_one th0)⟩
      have hcos_x : Real.cos x = (u : ℝ) / lSC := Real.cos_arccos hu_mem.1 hu_mem.2
      have h_mvt : (x - th0) * ((sMin : ℝ) / lSC) ≤ ((max (0 : Int) (e0.cHi - u) : Int) : ℝ) / lSC ∧
          ((max (0 : Int) (e0.cLo - u) : Int) : ℝ) / lSC ≤ (x - th0) * ((sMax : ℝ) / lSC) := by
        have hnumLo_eq : max 0 (e0.cLo - u) = e0.cLo - u := max_eq_right (Int.sub_nonneg.mpr hc0u)
        have hnumLo_le : ((max (0 : Int) (e0.cLo - u) : Int) : ℝ) / lSC ≤ Real.cos th0 - (u : ℝ) / lSC := by
          rw [hnumLo_eq]; push_cast; rw [sub_div]; linarith
        have hnumHi_ge : Real.cos th0 - (u : ℝ) / lSC ≤ ((max (0 : Int) (e0.cHi - u) : Int) : ℝ) / lSC := by
          have h1 : Real.cos th0 - (u : ℝ) / lSC ≤ ((e0.cHi - u : Int) : ℝ) / lSC := by push_cast; rw [sub_div]; linarith
          exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 0 (e0.cHi - u)) lSC_pos.le)
        rcases eq_or_lt_of_le hth0_le_x with htx | htx
        · simp only [← htx, sub_self, zero_mul]
          have hcos_eq : Real.cos th0 = (u : ℝ) / lSC := by rw [htx]; exact hcos_x
          have hc_eq : (e0.cLo : ℝ) / lSC ≤ (u : ℝ) / lSC := by linarith
          have hc_int : e0.cLo ≤ u := Int.cast_le.mp ((div_le_div_iff_of_pos_right lSC_pos).mp hc_eq)
          have hzl : max 0 (e0.cLo - u) = 0 := by omega
          have h0 : (0 : ℝ) ≤ ((max (0 : Int) (e0.cHi - u) : Int) : ℝ) := by
            exact_mod_cast le_max_left (0 : Int) (e0.cHi - u)
          rw [hzl]
          exact ⟨div_nonneg h0 lSC_pos.le, by simp only [Int.cast_zero, zero_div, le_refl]⟩
        · obtain ⟨ξ, ⟨hξ0, hξx⟩, hderiv⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t) htx
            Real.continuous_cos.continuousOn (fun t _ => Real.hasDerivAt_cos t)
          have hslope : (x - th0) * Real.sin ξ = Real.cos th0 - (u : ℝ) / lSC := by
            rw [hcos_x] at hderiv
            have hne : (x - th0) ≠ 0 := (sub_pos.mpr htx).ne'
            field_simp [hne] at hderiv
            linarith
          have hξ_pi : 0 ≤ ξ ∧ ξ ≤ Real.pi := ⟨hth0_nonneg.trans hξ0.le, hξx.le.trans (hx_le_th2.trans hth2_pi)⟩
          have hsin_min : (sMin : ℝ) / lSC ≤ Real.sin ξ := by
            have hth2_gt : th0 < th2 := htx.trans_le hx_le_th2
            set w := (ξ - th0) / (th2 - th0)
            have hw0 : 0 ≤ w := div_nonneg (sub_pos.mpr hξ0).le (sub_pos.mpr hth2_gt).le
            have hw1 : w ≤ 1 := (div_le_one (sub_pos.mpr hth2_gt)).mpr (by linarith [hx_le_th2])
            have hconc := Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2 ⟨hth0_nonneg, hth0_pi⟩ ⟨hth2_nonneg, hth2_pi⟩
              (sub_nonneg.mpr hw1) hw0 (sub_add_cancel 1 w)
            have hcomb : (1 - w) • th0 + w • th2 = ξ := by
              change (1 - w) * th0 + w * th2 = ξ
              dsimp [w]; field_simp [(sub_pos.mpr hth2_gt).ne']; ring
            rw [hcomb] at hconc
            have hm1 : (sMin : ℝ) / lSC ≤ Real.sin th0 :=
              (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left e0.sLo e2.sLo) lSC_pos.le).trans hs0_lo
            have hm2 : (sMin : ℝ) / lSC ≤ Real.sin th2 :=
              (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right e0.sLo e2.sLo) lSC_pos.le).trans hs2_lo
            have hcomb2 : (sMin : ℝ) / lSC ≤ (1 - w) • Real.sin th0 + w • Real.sin th2 := by
              change (sMin : ℝ) / lSC ≤ (1 - w) * Real.sin th0 + w * Real.sin th2
              have h1 : (1 - w) * ((sMin : ℝ) / lSC) ≤ (1 - w) * Real.sin th0 :=
                mul_le_mul_of_nonneg_left hm1 (sub_nonneg.mpr hw1)
              have h2 : w * ((sMin : ℝ) / lSC) ≤ w * Real.sin th2 :=
                mul_le_mul_of_nonneg_left hm2 hw0
              calc (sMin : ℝ) / lSC
                  = (1 - w) * ((sMin : ℝ) / lSC) + w * ((sMin : ℝ) / lSC) := by ring
                _ ≤ (1 - w) * Real.sin th0 + w * Real.sin th2 := add_le_add h1 h2
            exact hcomb2.trans hconc
          have hsin_max : Real.sin ξ ≤ (sMax : ℝ) / lSC := by
            dsimp [sMax]
            split_ifs with hk2_804
            · have hk2_pi2 : th2 ≤ Real.pi / 2 := by
                have : ((k2 : ℚ) : ℝ) ≤ 804 := by exact_mod_cast hk2_804
                dsimp [th2]; linarith [Real.pi_gt_d4]
              exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hξ_pi.1, Real.pi_pos])
                hk2_pi2 (hξx.le.trans hx_le_th2)).trans hs2_hi
            · simpa [div_self lSC_pos.ne'] using Real.sin_le_one ξ
          have hlo_sin := mul_le_mul_of_nonneg_left hsin_min (sub_pos.mpr htx).le
          have hhi_sin := mul_le_mul_of_nonneg_left hsin_max (sub_pos.mpr htx).le
          rw [hslope] at hlo_sin hhi_sin
          exact ⟨hlo_sin.trans hnumHi_ge, hnumLo_le.trans hhi_sin⟩
      constructor
      · rcases max_choice e0.th (e0.th + divFloor (max 0 (e0.cLo - u) * lSC) sMax) with h | h
        · rw [h, hth0]; exact hth0_le_x
        · rw [h]; push_cast; rw [add_div, hth0]
          have hf := divFloor_le (n := max 0 (e0.cLo - u) * lSC) hsMax_pos
          have hf' := div_le_div_of_nonneg_right hf lSC_pos.le
          have hsM : 0 < (sMax : ℝ) / lSC := div_pos (by exact_mod_cast hsMax_pos) lSC_pos
          have h2 : (divFloor (max 0 (e0.cLo - u) * lSC) sMax : ℝ) / lSC ≤ x - th0 := by
            calc _ ≤ ((max (0 : Int) (e0.cLo - u) * lSC : Int) : ℝ) / (sMax : ℝ) / lSC := hf'
              _ = (((max (0 : Int) (e0.cLo - u) : Int) : ℝ) / lSC) / ((sMax : ℝ) / lSC) := by
                  push_cast; field_simp [lSC_pos.ne', (show (sMax : ℝ) ≠ 0 by exact_mod_cast hsMax_pos.ne')]
              _ ≤ x - th0 := (div_le_iff₀ hsM).mpr h_mvt.2
          linarith
      · rcases min_choice e2.th (e0.th + divCeil (max 0 (e0.cHi - u) * lSC) sMin) with h | h
        · rw [h, hth2]; exact hx_le_th2
        · rw [h]; push_cast; rw [add_div, hth0]
          have hc := le_divCeil (n := max 0 (e0.cHi - u) * lSC) hsMin_pos
          have hc' := div_le_div_of_nonneg_right hc lSC_pos.le
          have hsm : 0 < (sMin : ℝ) / lSC := div_pos (by exact_mod_cast hsMin_pos) lSC_pos
          have h2 : x - th0 ≤ (divCeil (max 0 (e0.cHi - u) * lSC) sMin : ℝ) / lSC := by
            calc x - th0 ≤ (((max (0 : Int) (e0.cHi - u) : Int) : ℝ) / lSC) / ((sMin : ℝ) / lSC) := (le_div_iff₀ hsm).mpr h_mvt.1
              _ = ((max (0 : Int) (e0.cHi - u) * lSC : Int) : ℝ) / (sMin : ℝ) / lSC := by
                  push_cast; field_simp [lSC_pos.ne', (show (sMin : ℝ) ≠ 0 by exact_mod_cast hsMin_pos.ne')]
              _ ≤ _ := hc'
          linarith

@[no_expose] private def aAcosTbl (u : Aff) (hs ht hv hSum : Int) : Aff :=
  let u := aTight u hs ht hv
  if !u.ok || u.hi < u.lo then { aBox 0 (4 * lSC) with ok := false }
  else if lSC ≤ u.lo then aConst 0
  else
    let (alo, _) := acosBoundsTbl u.hi
    let (_, bhi) := acosBoundsTbl u.lo
    let uMin := min u.lo u.c
    let uMax := max u.hi u.c
    let kLo := findCosIdx uMax
    let kHi := findCosHiIdx uMin
    if !(1 ≤ kLo && kHi ≤ 804 && kLo ≤ kHi &&
        (trigAt kHi).cHi ≤ uMin && uMax ≤ (trigAt kLo).cLo &&
        0 < (trigAt kLo).sLo && (trigAt kLo).sLo ≤ (trigAt kHi).sHi) then
      aBox alo bhi
    else
      let sLo := (trigAt kLo).sLo
      let sHi := (trigAt kHi).sHi
      let sc2 := lSC * lSC
      let dlo := - divCeil sc2 sLo
      let dhi := - divFloor sc2 sHi
      let dm := divFloor (dlo + dhi) 2
      let dd := max (dm - dlo) (dhi - dm)
      let (cm0, ce0) := acosBoundsTbl u.c
      let c0 := divFloor (cm0 + ce0) 2
      let ec0 := max (c0 - cm0) (ce0 - c0)
      let du := aRangeDev u hs ht hv
      let gs' := divFloorSC (dm * u.gs)
      let gt' := divFloorSC (dm * u.gt)
      let gv' := divFloorSC (dm * u.gv)
      let e' := ec0 + hSum + divCeilSC (iAbs dm * u.err + dd * du)
      aTight ⟨c0, gs', gt', gv', e', alo, bhi, true⟩ hs ht hv

private theorem mvt_slope {f f' : ℝ → ℝ} {lo hi dlo dhi x c : ℝ}
    (_hlo_hi : lo ≤ hi) (hdlo_dhi : dlo ≤ dhi)
    (hx : lo ≤ x ∧ x ≤ hi) (hc : lo ≤ c ∧ c ≤ hi)
    (hcont : ContinuousOn f (Set.Icc lo hi))
    (hderiv : ∀ ξ, lo < ξ → ξ < hi → HasDerivAt f (f' ξ) ξ ∧ dlo ≤ f' ξ ∧ f' ξ ≤ dhi) :
    ∃ m, dlo ≤ m ∧ m ≤ dhi ∧ f x - f c = m * (x - c) := by
  rcases lt_trichotomy c x with hcx | rfl | hxc
  · obtain ⟨ξ, ⟨hξ1, hξ2⟩, hder⟩ := exists_hasDerivAt_eq_slope f f' hcx
      (hcont.mono (Set.Icc_subset_Icc hc.1 hx.2))
      (fun t ht => (hderiv t (hc.1.trans_lt ht.1) (lt_of_lt_of_le ht.2 hx.2)).1)
    obtain ⟨_, hm1, hm2⟩ := hderiv ξ (hc.1.trans_lt hξ1) (lt_of_lt_of_le hξ2 hx.2)
    refine ⟨f' ξ, hm1, hm2, ?_⟩
    have hne : x - c ≠ 0 := (sub_pos.mpr hcx).ne'
    field_simp [hne] at hder
    linarith
  · exact ⟨dlo, le_rfl, hdlo_dhi, by simp⟩
  · obtain ⟨ξ, ⟨hξ1, hξ2⟩, hder⟩ := exists_hasDerivAt_eq_slope f f' hxc
      (hcont.mono (Set.Icc_subset_Icc hx.1 hc.2))
      (fun t ht => (hderiv t (hx.1.trans_lt ht.1) (lt_of_lt_of_le ht.2 hc.2)).1)
    obtain ⟨_, hm1, hm2⟩ := hderiv ξ (hx.1.trans_lt hξ1) (lt_of_lt_of_le hξ2 hc.2)
    refine ⟨f' ξ, hm1, hm2, ?_⟩
    have hne : c - x ≠ 0 := (sub_pos.mpr hxc).ne'
    field_simp [hne] at hder
    linarith

private theorem aff_mvt_err {u : Aff} {hs ht hv hSum dlo dhi c0 ec0 : Int}
    {ds dt dv val y0 y1 m : ℝ}
    (hd : DeltaOk hs ht hv ds dt dv)
    (hh : ((hs + ht + hv : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ))
    (hu : u.Holds ds dt dv val) (hok : u.ok = true)
    (hy0 : |y0 - (c0 : ℝ) / (lSC : ℝ)| ≤ (ec0 : ℝ) / (lSC : ℝ))
    (hm_lo : (dlo : ℝ) / (lSC : ℝ) ≤ m) (hm_hi : m ≤ (dhi : ℝ) / (lSC : ℝ))
    (hlin : y1 - y0 = m * (val - (u.c : ℝ) / (lSC : ℝ))) :
    let dm := divFloor (dlo + dhi) 2
    let dd := max (dm - dlo) (dhi - dm)
    let du := aRangeDev u hs ht hv
    let gs' := divFloorSC (dm * u.gs)
    let gt' := divFloorSC (dm * u.gt)
    let gv' := divFloorSC (dm * u.gv)
    let e' := ec0 + hSum + divCeilSC (iAbs dm * u.err + dd * du)
    |y1 - ((c0 : ℝ) / (lSC : ℝ) + ((gs' : ℝ) / (lSC : ℝ)) * ds +
      ((gt' : ℝ) / (lSC : ℝ)) * dt + ((gv' : ℝ) / (lSC : ℝ)) * dv)| ≤ (e' : ℝ) / (lSC : ℝ) := by
  intro dm dd du gs' gt' gv' e'
  obtain ⟨_, _, huerr⟩ := hu hok
  have hdu := aRangeDev_bound hd hu hok
  have hdm_b : |m - (dm : ℝ) / lSC| ≤ (dd : ℝ) / lSC :=
    mid_half_err hm_lo hm_hi
  set lu := ((u.gs : ℝ) / lSC) * ds + ((u.gt : ℝ) / lSC) * dt + ((u.gv : ℝ) / lSC) * dv
  set eu := val - ((u.c : ℝ) / lSC + lu)
  have hval_sub : val - (u.c : ℝ) / lSC = lu + eu := by dsimp [eu]; ring
  set gs_ex := ((dm * u.gs : Int) : ℝ) / lSC
  set gt_ex := ((dm * u.gt : Int) : ℝ) / lSC
  set gv_ex := ((dm * u.gv : Int) : ℝ) / lSC
  have hsplit : y1 - ((c0 : ℝ) / lSC + ((gs' : ℝ) / lSC) * ds + ((gt' : ℝ) / lSC) * dt + ((gv' : ℝ) / lSC) * dv) =
      (y0 - (c0 : ℝ) / lSC) +
      (((gs_ex - (gs' : ℝ)) / lSC) * ds + ((gt_ex - (gt' : ℝ)) / lSC) * dt + ((gv_ex - (gv' : ℝ)) / lSC) * dv) +
      (((dm : ℝ) / lSC) * eu + (m - (dm : ℝ) / lSC) * (val - (u.c : ℝ) / lSC)) := by
    rw [← sub_add_cancel y1 y0, hlin]
    have hmul_sub : m * (val - (u.c : ℝ) / lSC) =
        ((dm : ℝ) / lSC) * (lu + eu) + (m - (dm : ℝ) / lSC) * (val - (u.c : ℝ) / lSC) := by
      rw [← hval_sub]; ring
    rw [hmul_sub]
    dsimp [gs_ex, gt_ex, gv_ex, lu]; push_cast; ring
  rw [hsplit]
  have ht_b := truncation_sum_bound (gs_ex := gs_ex) (gt_ex := gt_ex) (gv_ex := gv_ex) hd hh
    ⟨divFloorSC_le (dm * u.gs), (lt_divFloorSC_add (dm * u.gs)).le⟩
    ⟨divFloorSC_le (dm * u.gt), (lt_divFloorSC_add (dm * u.gt)).le⟩
    ⟨divFloorSC_le (dm * u.gv), (lt_divFloorSC_add (dm * u.gv)).le⟩
  have hrem1 : |((dm : ℝ) / lSC) * eu| ≤ ((iAbs dm * u.err : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) := by
    rw [abs_mul, abs_div, abs_of_pos lSC_pos, abs_cast_eq_iAbs]
    have huerr' : |eu| ≤ (u.err : ℝ) / lSC := by
      dsimp [eu, lu]; simpa only [add_assoc] using huerr
    have h := mul_le_mul_of_nonneg_left huerr' (div_nonneg (iAbs_nonneg dm) lSC_pos.le)
    calc _ ≤ (iAbs dm : ℝ) / lSC * ((u.err : ℝ) / lSC) := h
      _ = _ := by push_cast; ring
  have hrem2 : |(m - (dm : ℝ) / lSC) * (val - (u.c : ℝ) / lSC)| ≤ ((dd * du : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) := by
    rw [abs_mul]
    have h := mul_le_mul hdm_b hdu (abs_nonneg _) ((abs_nonneg _).trans hdm_b)
    calc _ ≤ ((dd : ℝ) / lSC) * ((du : ℝ) / lSC) := h
      _ = _ := by push_cast; ring
  have hce : ((iAbs dm * u.err : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) +
      ((dd * du : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) ≤
      (divCeilSC (iAbs dm * u.err + dd * du) : ℝ) / lSC := by
    have h := div_le_div_of_nonneg_right (le_divCeilSC (iAbs dm * u.err + dd * du)) lSC_pos.le
    rw [div_div] at h
    push_cast at h ⊢
    linarith [add_div ((iAbs dm : ℝ) * u.err) ((dd : ℝ) * du) (lSC * lSC)]
  have hsum2 : |((dm : ℝ) / lSC) * eu + (m - (dm : ℝ) / lSC) * (val - (u.c : ℝ) / lSC)| ≤
      (divCeilSC (iAbs dm * u.err + dd * du) : ℝ) / lSC := by
    calc _ ≤ |((dm : ℝ) / lSC) * eu| + _ := abs_add_le _ _
      _ ≤ _ := (add_le_add hrem1 hrem2).trans hce
  dsimp [e']; push_cast; rw [add_div, add_div]
  calc _ ≤ _ + |((dm : ℝ) / lSC) * eu + (m - (dm : ℝ) / lSC) * (val - (u.c : ℝ) / lSC)| := abs_add_le _ _
    _ ≤ (|y0 - (c0 : ℝ) / lSC| +
          |((gs_ex - (gs' : ℝ)) / lSC) * ds + ((gt_ex - (gt' : ℝ)) / lSC) * dt + ((gv_ex - (gv' : ℝ)) / lSC) * dv|) +
          |((dm : ℝ) / lSC) * eu + (m - (dm : ℝ) / lSC) * (val - (u.c : ℝ) / lSC)| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := add_le_add (add_le_add hy0 ht_b) hsum2

private theorem aAcosTbl_holds {u : Aff} {hs ht hv hSum : Int} {ds dt dv val : ℝ}
    (hd : DeltaOk hs ht hv ds dt dv)
    (hh : ((hs + ht + hv : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ))
    (hu : u.Holds ds dt dv val) :
    (aAcosTbl u hs ht hv hSum).Holds ds dt dv (Real.arccos val) := by
  intro hok
  dsimp [aAcosTbl] at hok ⊢
  set ut := aTight u hs ht hv
  by_cases hbad : !ut.ok || ut.hi < ut.lo
  · simp [hbad] at hok
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hpass : (!ut.ok || ut.hi < ut.lo) = false := Bool.eq_false_iff.mpr hbad
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, not_lt] at hpass
  rcases hpass with ⟨hokt, _⟩
  have hu' : ut.Holds ds dt dv val := aTight_holds hd hu
  obtain ⟨hlo, hhi, _⟩ := hu' hokt
  by_cases hsc : lSC ≤ ut.lo
  · simp only [hsc, ↓reduceIte]
    have h1 : 1 ≤ val := ((one_le_div lSC_pos).mpr (by exact_mod_cast hsc)).trans hlo
    rw [Real.arccos_of_one_le h1]
    simpa only [Int.cast_zero, zero_div] using aConst_holds 0 ds dt dv rfl
  simp only [hsc, ↓reduceIte] at hok ⊢
  have halo := (acosBoundsTbl_sound ut.hi).1
  have hbhi := (acosBoundsTbl_sound ut.lo).2
  have halo' : ((acosBoundsTbl ut.hi).1 : ℝ) / lSC ≤ Real.arccos val :=
    halo.trans (Real.arccos_le_arccos hhi)
  have hbhi' : Real.arccos val ≤ ((acosBoundsTbl ut.lo).2 : ℝ) / lSC :=
    (Real.arccos_le_arccos hlo).trans hbhi
  set uMin := min ut.lo ut.c
  set uMax := max ut.hi ut.c
  set kLo := findCosIdx uMax
  set kHi := findCosHiIdx uMin
  by_cases hguard : !(1 ≤ kLo && kHi ≤ 804 && kLo ≤ kHi &&
      (trigAt kHi).cHi ≤ uMin && uMax ≤ (trigAt kLo).cLo &&
      0 < (trigAt kLo).sLo && (trigAt kLo).sLo ≤ (trigAt kHi).sHi)
  · simp only [hguard, ↓reduceIte]
    exact aBox_holds halo' hbhi' rfl
  simp only [hguard, Bool.false_eq_true, ↓reduceIte]
  have hgp : (1 ≤ kLo && kHi ≤ 804 && kLo ≤ kHi &&
      (trigAt kHi).cHi ≤ uMin && uMax ≤ (trigAt kLo).cLo &&
      0 < (trigAt kLo).sLo && (trigAt kLo).sLo ≤ (trigAt kHi).sHi) = true :=
    Bool.eq_true_of_not_eq_false (fun h => hguard (by simp [h]))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgp
  rcases hgp with ⟨⟨⟨⟨⟨⟨hkLo_ge1, hkHi_le804⟩, hkLo_le_kHi⟩, hcHi_le⟩, hle_cLo⟩, hsLo_pos⟩, hsLo_le_sHi⟩
  apply aTight_holds hd _ rfl
  intro _
  have hkLo_lt : kLo < 807 := by omega
  have hkHi_lt : kHi < 807 := by omega
  obtain ⟨_, hsL_lo, _, hcL_lo, _⟩ := trigTable_sound kLo hkLo_lt
  obtain ⟨_, _, hsH_hi, _, hcH_hi⟩ := trigTable_sound kHi hkHi_lt
  set sLo := (trigAt kLo).sLo
  set sHi := (trigAt kHi).sHi
  set sc2 := lSC * lSC
  set dlo := - divCeil sc2 sLo
  set dhi := - divFloor sc2 sHi
  have hsHi_pos : 0 < sHi := hsLo_pos.trans_le hsLo_le_sHi
  set thL : ℝ := ((kLo : ℚ) / 512 : ℝ)
  set thH : ℝ := ((kHi : ℚ) / 512 : ℝ)
  have hthL_pos : 0 < thL := by
    dsimp [thL]; have : (1 : ℝ) ≤ ((kLo : ℚ) : ℝ) := by exact_mod_cast hkLo_ge1
    linarith
  have hthH_pi2 : thH < Real.pi / 2 := by
    dsimp [thH]; have : ((kHi : ℚ) : ℝ) ≤ 804 := by exact_mod_cast hkHi_le804
    linarith [Real.pi_gt_d4]
  have hthL_le_H : thL ≤ thH := by
    dsimp [thL, thH]; have : ((kLo : ℚ) : ℝ) ≤ ((kHi : ℚ) : ℝ) := by exact_mod_cast hkLo_le_kHi
    linarith
  have hcosH_pos : 0 < Real.cos thH := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hthL_pos, hthL_le_H, Real.pi_pos], hthH_pi2⟩
  have hcosL_lt1 : Real.cos thL < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hthL_pos.le, hthL_le_H.trans (hthH_pi2.le.trans (by linarith [Real.pi_pos]))⟩ hthL_pos
  have huMin_gt : 0 < (uMin : ℝ) / lSC :=
    hcosH_pos.trans_le (hcH_hi.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcHi_le) lSC_pos.le))
  have huMax_lt : (uMax : ℝ) / lSC < 1 :=
    ((div_le_div_of_nonneg_right (by exact_mod_cast hle_cLo) lSC_pos.le).trans hcL_lo).trans_lt hcosL_lt1
  have huMin_val : (uMin : ℝ) / lSC ≤ val :=
    (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left ut.lo ut.c) lSC_pos.le).trans hlo
  have hval_uMax : val ≤ (uMax : ℝ) / lSC :=
    hhi.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left ut.hi ut.c) lSC_pos.le)
  have huMin_c : (uMin : ℝ) / lSC ≤ (ut.c : ℝ) / lSC :=
    div_le_div_of_nonneg_right (by exact_mod_cast min_le_right ut.lo ut.c) lSC_pos.le
  have hc_uMax : (ut.c : ℝ) / lSC ≤ (uMax : ℝ) / lSC :=
    div_le_div_of_nonneg_right (by exact_mod_cast le_max_right ut.hi ut.c) lSC_pos.le
  have huMin_le_uMax : (uMin : ℝ) / lSC ≤ (uMax : ℝ) / lSC := huMin_val.trans hval_uMax
  have hdlo_dhi : dlo ≤ dhi := by
    have hlo_div : (dlo : ℝ) / lSC ≤ - (1 / ((sLo : ℝ) / lSC)) := by
      have hce := div_le_div_of_nonneg_right (le_divCeil (n := sc2) hsLo_pos) lSC_pos.le
      have heq : ((sc2 : ℝ) / (sLo : ℝ)) / lSC = 1 / ((sLo : ℝ) / lSC) := by
        dsimp [sc2]; push_cast; field_simp [lSC_pos.ne', (show (sLo : ℝ) ≠ 0 by exact_mod_cast hsLo_pos.ne')]
      dsimp [dlo]; push_cast; rw [neg_div]; linarith
    have hhi_div : - (1 / ((sHi : ℝ) / lSC)) ≤ (dhi : ℝ) / lSC := by
      have hf := div_le_div_of_nonneg_right (divFloor_le (n := sc2) hsHi_pos) lSC_pos.le
      have heq : ((sc2 : ℝ) / (sHi : ℝ)) / lSC = 1 / ((sHi : ℝ) / lSC) := by
        dsimp [sc2]; push_cast; field_simp [lSC_pos.ne', (show (sHi : ℝ) ≠ 0 by exact_mod_cast hsHi_pos.ne')]
      dsimp [dhi]; push_cast; rw [neg_div]; linarith
    have hsLoR : 0 < (sLo : ℝ) / lSC := div_pos (by exact_mod_cast hsLo_pos) lSC_pos
    have hcmp : - (1 / ((sLo : ℝ) / lSC)) ≤ - (1 / ((sHi : ℝ) / lSC)) :=
      neg_le_neg (one_div_le_one_div_of_le hsLoR (div_le_div_of_nonneg_right (by exact_mod_cast hsLo_le_sHi) lSC_pos.le))
    exact Int.cast_le.mp ((div_le_div_iff_of_pos_right lSC_pos).mp (hlo_div.trans (hcmp.trans hhi_div)))
  obtain ⟨m, hm_lo, hm_hi, hlin⟩ := mvt_slope
    (lo := (uMin : ℝ) / lSC) (hi := (uMax : ℝ) / lSC)
    (dlo := (dlo : ℝ) / lSC) (dhi := (dhi : ℝ) / lSC)
    (f := Real.arccos) (f' := fun ξ => -1 / Real.sqrt (1 - ξ ^ 2))
    huMin_le_uMax (div_le_div_of_nonneg_right (by exact_mod_cast hdlo_dhi) lSC_pos.le)
    ⟨huMin_val, hval_uMax⟩ ⟨huMin_c, hc_uMax⟩
    Real.continuous_arccos.continuousOn (fun ξ hξ0 hξ1 => by
      have hξ_pos : 0 < ξ := huMin_gt.trans hξ0
      have hξ_lt1 : ξ < 1 := hξ1.trans huMax_lt
      have hax : thL ≤ Real.arccos ξ ∧ Real.arccos ξ ≤ thH := by
        have h1 : Real.cos thH ≤ ξ := hcH_hi.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hcHi_le) lSC_pos.le).trans hξ0.le)
        have h2 : ξ ≤ Real.cos thL := hξ1.le.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hle_cLo) lSC_pos.le).trans hcL_lo)
        have hthL_pi : thL ≤ Real.pi := hthL_le_H.trans (hthH_pi2.le.trans (by linarith [Real.pi_pos]))
        have hthH_pi : thH ≤ Real.pi := hthH_pi2.le.trans (by linarith [Real.pi_pos])
        exact ⟨by simpa [Real.arccos_cos hthL_pos.le hthL_pi] using Real.arccos_le_arccos h2,
          by simpa [Real.arccos_cos (hthL_pos.le.trans hthL_le_H) hthH_pi] using Real.arccos_le_arccos h1⟩
      have hsin_eq : Real.sqrt (1 - ξ ^ 2) = Real.sin (Real.arccos ξ) := (Real.sin_arccos ξ).symm
      have hs_lo : (sLo : ℝ) / lSC ≤ Real.sqrt (1 - ξ ^ 2) := by
        rw [hsin_eq]; exact hsL_lo.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hthL_pos, Real.pi_pos]) (hax.2.trans hthH_pi2.le) hax.1)
      have hs_hi : Real.sqrt (1 - ξ ^ 2) ≤ (sHi : ℝ) / lSC := by
        rw [hsin_eq]; exact (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hthL_pos, hax.1, Real.pi_pos]) hthH_pi2.le hax.2).trans hsH_hi
      have hsLoR : 0 < (sLo : ℝ) / lSC := div_pos (by exact_mod_cast hsLo_pos) lSC_pos
      have hsPos : 0 < Real.sqrt (1 - ξ ^ 2) := hsLoR.trans_le hs_lo
      have hle_div : 1 / ((sHi : ℝ) / lSC) ≤ 1 / Real.sqrt (1 - ξ ^ 2) := one_div_le_one_div_of_le hsPos hs_hi
      have hdiv_le : 1 / Real.sqrt (1 - ξ ^ 2) ≤ 1 / ((sLo : ℝ) / lSC) := one_div_le_one_div_of_le hsLoR hs_lo
      refine ⟨(Real.hasDerivAt_arccos (by linarith) (by linarith)).congr_deriv (by ring), ?_, ?_⟩
      · have hce := div_le_div_of_nonneg_right (le_divCeil (n := sc2) hsLo_pos) lSC_pos.le
        have heq : ((sc2 : ℝ) / (sLo : ℝ)) / lSC = 1 / ((sLo : ℝ) / lSC) := by
          dsimp [sc2]; push_cast; field_simp [lSC_pos.ne', (show (sLo : ℝ) ≠ 0 by exact_mod_cast hsLo_pos.ne')]
        dsimp [dlo]; push_cast; simp only [neg_div]; linarith
      · have hf := div_le_div_of_nonneg_right (divFloor_le (n := sc2) hsHi_pos) lSC_pos.le
        have heq : ((sc2 : ℝ) / (sHi : ℝ)) / lSC = 1 / ((sHi : ℝ) / lSC) := by
          dsimp [sc2]; push_cast; field_simp [lSC_pos.ne', (show (sHi : ℝ) ≠ 0 by exact_mod_cast hsHi_pos.ne')]
        dsimp [dhi]; push_cast; simp only [neg_div]
        exact neg_le_neg ((hf.trans_eq heq).trans hle_div))
  set p := acosBoundsTbl ut.c
  set c0 := divFloor (p.1 + p.2) 2
  set ec0 := max (c0 - p.1) (p.2 - c0)
  have hc0_b : |Real.arccos ((ut.c : ℝ) / lSC) - (c0 : ℝ) / lSC| ≤ (ec0 : ℝ) / lSC :=
    have hpc := acosBoundsTbl_sound ut.c
    mid_half_err hpc.1 hpc.2
  exact ⟨halo', hbhi', aff_mvt_err hd hh hu' hokt hc0_b hm_lo hm_hi hlin⟩

@[no_expose] private def sinBoundsTbl (x : Int) : Int × Int :=
  let x := max (0 : Int) (min (trigAt 805).th x)
  let k := min 805 (Int.toNat (Int.ediv x lSTEP))
  let e0 := trigAt k
  let e1 := trigAt (k + 1)
  let dx := x - e0.th
  if k ≤ 805 && e0.th ≤ x && x ≤ e1.th then
    (e0.sLo + divFloorSC (dx * e1.cLo), e0.sHi + divCeilSC (dx * e0.cHi))
  else
    (-lSC, lSC)

private theorem sinBoundsTbl_sound {x : Int}
    (hx0 : 0 ≤ x) (hx1 : x ≤ (trigAt 805).th) :
    let p := sinBoundsTbl x
    (p.1 : ℝ) / (lSC : ℝ) ≤ Real.sin ((x : ℝ) / (lSC : ℝ)) ∧
    Real.sin ((x : ℝ) / (lSC : ℝ)) ≤ (p.2 : ℝ) / (lSC : ℝ) := by
  unfold sinBoundsTbl
  have hx_eq : max (0 : Int) (min (trigAt 805).th x) = x := by
    rw [min_eq_right hx1, max_eq_right hx0]
  rw [hx_eq]
  set k := min 805 (Int.toNat (Int.ediv x lSTEP))
  set e0 := trigAt k
  set e1 := trigAt (k + 1)
  dsimp only
  split_ifs with hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hk_le, he0_le⟩, hle_e1⟩
    have hk_lt : k < 807 := by omega
    have hk1_lt : k + 1 < 807 := by omega
    obtain ⟨hth0, hs0_lo, hs0_hi, hc0_lo, hc0_hi⟩ := trigTable_sound k hk_lt
    obtain ⟨hth1, _, _, hc1_lo, _⟩ := trigTable_sound (k + 1) hk1_lt
    set th0 : ℝ := ((k : ℚ) / 512 : ℝ)
    set th1 : ℝ := (((k + 1 : Nat) : ℚ) / 512 : ℝ)
    have hth0_nonneg : 0 ≤ th0 := by dsimp [th0]; positivity
    have hth1_pi : th1 ≤ Real.pi := by
      dsimp [th1]; push_cast
      have : (k : ℝ) ≤ 805 := by exact_mod_cast hk_le
      linarith [Real.pi_gt_three]
    have hth0_le_x : th0 ≤ (x : ℝ) / lSC := by rw [← hth0]; exact div_le_div_of_nonneg_right (by exact_mod_cast he0_le) lSC_pos.le
    have hx_le_th1 : (x : ℝ) / lSC ≤ th1 := by rw [← hth1]; exact div_le_div_of_nonneg_right (by exact_mod_cast hle_e1) lSC_pos.le
    have hdx_nonneg : 0 ≤ (x : ℝ) / lSC - th0 := sub_nonneg.mpr hth0_le_x
    have hmvt : ∃ c : ℝ, (e1.cLo : ℝ) / lSC ≤ c ∧ c ≤ (e0.cHi : ℝ) / lSC ∧
        Real.sin ((x : ℝ) / lSC) - Real.sin th0 = c * ((x : ℝ) / lSC - th0) := by
      rcases eq_or_lt_of_le hth0_le_x with hxt | hxt
      · simp only [← hxt, sub_self, mul_zero]; exact ⟨(e1.cLo : ℝ) / lSC, le_rfl,
          hc1_lo.trans ((Real.cos_le_cos_of_nonneg_of_le_pi hth0_nonneg hth1_pi (by dsimp [th0, th1]; push_cast; linarith)).trans hc0_hi), trivial⟩
      · obtain ⟨ξ, ⟨hξ0, hξx⟩, hder⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hxt
          Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
        have hξ_pi : 0 ≤ ξ ∧ ξ ≤ Real.pi := ⟨hth0_nonneg.trans hξ0.le, hξx.le.trans (hx_le_th1.trans hth1_pi)⟩
        have hc_lo : (e1.cLo : ℝ) / lSC ≤ Real.cos ξ :=
          hc1_lo.trans (Real.cos_le_cos_of_nonneg_of_le_pi hξ_pi.1 hth1_pi (hξx.le.trans hx_le_th1))
        have hc_hi : Real.cos ξ ≤ (e0.cHi : ℝ) / lSC :=
          (Real.cos_le_cos_of_nonneg_of_le_pi hth0_nonneg hξ_pi.2 hξ0.le).trans hc0_hi
        refine ⟨Real.cos ξ, hc_lo, hc_hi, ?_⟩
        have hne : (x : ℝ) / lSC - th0 ≠ 0 := (sub_pos.mpr hxt).ne'
        field_simp [hne] at hder
        linarith
    obtain ⟨c, hc_lo, hc_hi, hsin_eq⟩ := hmvt
    have hmul_lo := mul_le_mul_of_nonneg_right hc_lo hdx_nonneg
    have hmul_hi := mul_le_mul_of_nonneg_right hc_hi hdx_nonneg
    have hf := div_le_div_of_nonneg_right (divFloorSC_le ((x - e0.th) * e1.cLo)) lSC_pos.le
    have hc := div_le_div_of_nonneg_right (le_divCeilSC ((x - e0.th) * e0.cHi)) lSC_pos.le
    have hdx_eq : ((x - e0.th : Int) : ℝ) / lSC = (x : ℝ) / lSC - th0 := by
      rw [← hth0]; push_cast; ring
    have hp1 : ((e1.cLo : ℝ) / lSC) * ((x : ℝ) / lSC - th0) =
        (((x - e0.th) * e1.cLo : Int) : ℝ) / lSC / lSC := by
      rw [← hdx_eq]; push_cast; ring
    have hp2 : ((e0.cHi : ℝ) / lSC) * ((x : ℝ) / lSC - th0) =
        (((x - e0.th) * e0.cHi : Int) : ℝ) / lSC / lSC := by
      rw [← hdx_eq]; push_cast; ring
    constructor <;> push_cast <;> rw [add_div]
    · linarith
    · linarith
  · push_cast; rw [neg_div, div_self lSC_pos.ne']
    exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

@[no_expose] private def aSinTbl (u : Aff) (hs ht hv hSum : Int) : Aff :=
  let u := aTight u hs ht hv
  if !u.ok || u.hi < u.lo || u.lo < 0 || u.c < 0 || (trigAt 804).th < u.hi || (trigAt 804).th < u.c then
    { aBox (-lSC) lSC with ok := false }
  else
    let uMin := min u.lo u.c
    let uMax := max u.hi u.c
    let kLo := min 804 (Int.toNat (Int.ediv uMin lSTEP))
    let kHi := min 805 (Int.toNat (Int.ediv uMax lSTEP) + 1)
    if !(kLo ≤ 804 && kHi ≤ 805 && (trigAt kLo).th ≤ uMin && uMax ≤ (trigAt kHi).th) then
      { aBox (-lSC) lSC with ok := false }
    else
      let dlo := (trigAt kHi).cLo
      let dhi := (trigAt kLo).cHi
      let dm := divFloor (dlo + dhi) 2
      let dd := max (dm - dlo) (dhi - dm)
      let (slo, shi) := sinBoundsTbl u.c
      let s0 := divFloor (slo + shi) 2
      let es0 := max (s0 - slo) (shi - s0)
      let du := aRangeDev u hs ht hv
      let gs' := divFloorSC (dm * u.gs)
      let gt' := divFloorSC (dm * u.gt)
      let gv' := divFloorSC (dm * u.gv)
      let e' := es0 + hSum + divCeilSC (iAbs dm * u.err + dd * du)
      let (fl, _) := sinBoundsTbl u.lo
      let (_, fh) := sinBoundsTbl u.hi
      aTight ⟨s0, gs', gt', gv', e', max (0 : Int) fl, min lSC fh, true⟩ hs ht hv

private theorem aSinTbl_holds {u : Aff} {hs ht hv hSum : Int} {ds dt dv val : ℝ}
    (hd : DeltaOk hs ht hv ds dt dv)
    (hh : ((hs + ht + hv : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ))
    (hu : u.Holds ds dt dv val) :
    (aSinTbl u hs ht hv hSum).Holds ds dt dv (Real.sin val) := by
  intro hok
  dsimp [aSinTbl] at hok ⊢
  set ut := aTight u hs ht hv
  by_cases hbad : !ut.ok || ut.hi < ut.lo || ut.lo < 0 || ut.c < 0 ||
      (trigAt 804).th < ut.hi || (trigAt 804).th < ut.c
  · simp [hbad] at hok
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hpass : (!ut.ok || ut.hi < ut.lo || ut.lo < 0 || ut.c < 0 ||
      (trigAt 804).th < ut.hi || (trigAt 804).th < ut.c) = false := Bool.eq_false_iff.mpr hbad
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, not_lt] at hpass
  rcases hpass with ⟨⟨⟨⟨⟨hokt, hlo_hi⟩, hlo_0⟩, hc_0⟩, hhi_804⟩, hc_804⟩
  set uMin := min ut.lo ut.c
  set uMax := max ut.hi ut.c
  set kLo := min 804 (Int.toNat (Int.ediv uMin lSTEP))
  set kHi := min 805 (Int.toNat (Int.ediv uMax lSTEP) + 1)
  by_cases hguard : !(kLo ≤ 804 && kHi ≤ 805 && (trigAt kLo).th ≤ uMin && uMax ≤ (trigAt kHi).th)
  · simp [hguard] at hok
  simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hgp : (kLo ≤ 804 && kHi ≤ 805 && (trigAt kLo).th ≤ uMin && uMax ≤ (trigAt kHi).th) = true :=
    Bool.eq_true_of_not_eq_false (fun h => hguard (by simp [h]))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgp
  rcases hgp with ⟨⟨⟨hkLo_le, hkHi_le⟩, hth_uMin⟩, huMax_th⟩
  have hu' : ut.Holds ds dt dv val := aTight_holds hd hu
  obtain ⟨hlo, hhi, _⟩ := hu' hokt
  apply aTight_holds hd _ rfl
  intro _
  have hkLo_lt : kLo < 807 := by omega
  have hkHi_lt : kHi < 807 := by omega
  obtain ⟨hthL, _, _, _, hcL_hi⟩ := trigTable_sound kLo hkLo_lt
  obtain ⟨hthH, _, _, hcH_lo, _⟩ := trigTable_sound kHi hkHi_lt
  obtain ⟨hth804, _, _, _, _⟩ := trigTable_sound 804 (by decide)
  obtain ⟨hth805, _, _, _, _⟩ := trigTable_sound 805 (by decide)
  have h804_le_805 : (trigAt 804).th ≤ (trigAt 805).th := by
    have h1 : ((trigAt 804).th : ℝ) / lSC ≤ ((trigAt 805).th : ℝ) / lSC := by
      rw [hth804, hth805]; norm_num
    exact Int.cast_le.mp ((div_le_div_iff_of_pos_right lSC_pos).mp h1)
  have hlo_805 : ut.lo ≤ (trigAt 805).th := hlo_hi.trans (hhi_804.trans h804_le_805)
  have hhi_805 : ut.hi ≤ (trigAt 805).th := hhi_804.trans h804_le_805
  have hc_805 : ut.c ≤ (trigAt 805).th := hc_804.trans h804_le_805
  have hlo_sin := (sinBoundsTbl_sound hlo_0 hlo_805).1
  have hhi_sin := (sinBoundsTbl_sound (hlo_0.trans hlo_hi) hhi_805).2
  have hc_sin := sinBoundsTbl_sound hc_0 hc_805
  have h0_lo : 0 ≤ (ut.lo : ℝ) / lSC := div_nonneg (by exact_mod_cast hlo_0) lSC_pos.le
  have hhi_pi2 : (ut.hi : ℝ) / lSC ≤ Real.pi / 2 := by
    have h1 : (ut.hi : ℝ) / lSC ≤ ((trigAt 804).th : ℝ) / lSC :=
      div_le_div_of_nonneg_right (by exact_mod_cast hhi_804) lSC_pos.le
    rw [hth804] at h1
    linarith [Real.pi_gt_d4]
  have hval_lo : ((max (0 : Int) (sinBoundsTbl ut.lo).1 : Int) : ℝ) / lSC ≤ Real.sin val := by
    rcases max_choice (0 : Int) (sinBoundsTbl ut.lo).1 with h | h
    · rw [h]; simp only [Int.cast_zero, zero_div]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (h0_lo.trans hlo) (hhi.trans (hhi_pi2.trans (by linarith [Real.pi_pos])))
    · rw [h]
      exact hlo_sin.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [h0_lo, Real.pi_pos]) (hhi.trans hhi_pi2) hlo)
  have hval_hi : Real.sin val ≤ ((min lSC (sinBoundsTbl ut.hi).2 : Int) : ℝ) / lSC := by
    rcases min_choice lSC (sinBoundsTbl ut.hi).2 with h | h
    · rw [h, div_self lSC_pos.ne']; exact Real.sin_le_one val
    · rw [h]
      exact (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [h0_lo, hlo, Real.pi_pos]) hhi_pi2 hhi).trans hhi_sin
  set dlo := (trigAt kHi).cLo
  set dhi := (trigAt kLo).cHi
  set thL : ℝ := ((kLo : ℚ) / 512 : ℝ)
  set thH : ℝ := ((kHi : ℚ) / 512 : ℝ)
  have hthL_nonneg : 0 ≤ thL := by dsimp [thL]; positivity
  have hthH_pi : thH ≤ Real.pi := by
    dsimp [thH]; have : ((kHi : ℚ) : ℝ) ≤ 805 := by exact_mod_cast hkHi_le
    linarith [Real.pi_gt_three]
  have hthL_le_uMin : thL ≤ (uMin : ℝ) / lSC := by
    rw [← hthL]; exact div_le_div_of_nonneg_right (by exact_mod_cast hth_uMin) lSC_pos.le
  have huMax_le_thH : (uMax : ℝ) / lSC ≤ thH := by
    rw [← hthH]; exact div_le_div_of_nonneg_right (by exact_mod_cast huMax_th) lSC_pos.le
  have huMin_val : (uMin : ℝ) / lSC ≤ val :=
    (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left ut.lo ut.c) lSC_pos.le).trans hlo
  have hval_uMax : val ≤ (uMax : ℝ) / lSC :=
    hhi.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left ut.hi ut.c) lSC_pos.le)
  have huMin_c : (uMin : ℝ) / lSC ≤ (ut.c : ℝ) / lSC :=
    div_le_div_of_nonneg_right (by exact_mod_cast min_le_right ut.lo ut.c) lSC_pos.le
  have hc_uMax : (ut.c : ℝ) / lSC ≤ (uMax : ℝ) / lSC :=
    div_le_div_of_nonneg_right (by exact_mod_cast le_max_right ut.hi ut.c) lSC_pos.le
  have hdlo_dhi : dlo ≤ dhi := by
    have hcos_cmp : Real.cos thH ≤ Real.cos thL :=
      Real.cos_le_cos_of_nonneg_of_le_pi hthL_nonneg hthH_pi (hthL_le_uMin.trans ((huMin_val.trans hval_uMax).trans huMax_le_thH))
    exact Int.cast_le.mp ((div_le_div_iff_of_pos_right lSC_pos).mp (hcH_lo.trans (hcos_cmp.trans hcL_hi)))
  obtain ⟨m, hm_lo, hm_hi, hlin⟩ := mvt_slope
    (lo := (uMin : ℝ) / lSC) (hi := (uMax : ℝ) / lSC)
    (dlo := (dlo : ℝ) / lSC) (dhi := (dhi : ℝ) / lSC)
    (f := Real.sin) (f' := Real.cos)
    (huMin_val.trans hval_uMax) (div_le_div_of_nonneg_right (by exact_mod_cast hdlo_dhi) lSC_pos.le)
    ⟨huMin_val, hval_uMax⟩ ⟨huMin_c, hc_uMax⟩
    Real.continuous_sin.continuousOn (fun ξ hξ0 hξ1 => by
      have hξ_pi : 0 ≤ ξ ∧ ξ ≤ Real.pi :=
        ⟨hthL_nonneg.trans (hthL_le_uMin.trans hξ0.le), (hξ1.le.trans huMax_le_thH).trans hthH_pi⟩
      refine ⟨Real.hasDerivAt_sin ξ, ?_, ?_⟩
      · exact hcH_lo.trans (Real.cos_le_cos_of_nonneg_of_le_pi hξ_pi.1 hthH_pi (hξ1.le.trans huMax_le_thH))
      · exact (Real.cos_le_cos_of_nonneg_of_le_pi hthL_nonneg hξ_pi.2 (hthL_le_uMin.trans hξ0.le)).trans hcL_hi)
  set p := sinBoundsTbl ut.c
  set s0 := divFloor (p.1 + p.2) 2
  set es0 := max (s0 - p.1) (p.2 - s0)
  have hs0_b : |Real.sin ((ut.c : ℝ) / lSC) - (s0 : ℝ) / lSC| ≤ (es0 : ℝ) / lSC :=
    mid_half_err hc_sin.1 hc_sin.2
  exact ⟨hval_lo, hval_hi, aff_mvt_err hd hh hu' hokt hs0_b hm_lo hm_hi hlin⟩

/-! ### Part 2: 1D Axis Affine Memoization and Edge Acceptance -/

@[inline] private def ofRatQ (q : ℚ) : Lower.NativeKernel.Q := NativeBridge.ofRat q

private theorem ofRatQ_den (q : ℚ) : 0 < (ofRatQ q).den :=
  NativeBridge.ofRat_den_pos q

private theorem toRat_ofRatQ (q : ℚ) :
    (NativeBridge.toRat (ofRatQ q) : ℝ) = (q : ℝ) := by
  dsimp [ofRatQ]; rw [NativeBridge.toRat_ofRat]

@[no_expose] private def upperRoot (x : Lower.NativeKernel.Q) : Lower.NativeKernel.Q :=
  if x.num ≤ 0 then Lower.NativeKernel.Q.zero
  else Lower.NativeKernel.Q.mkNorm
    ((Lower.NativeKernel.Trig.lowerRootNat x.num x.den + 1 : Nat) : Int)
    Lower.NativeKernel.Trig.rootScale

private theorem upperRoot_den_pos (x : Lower.NativeKernel.Q) : 0 < (upperRoot x).den := by
  unfold upperRoot
  split_ifs
  · decide
  · exact NativeBridge.mkNorm_den_pos _ _

private structure QPrices where
  lam : Lower.NativeKernel.Q
  weight : Vector Lower.NativeKernel.Q 17
  g : Lower.NativeKernel.Q
  eta : Lower.NativeKernel.Q
  areaQ : Lower.NativeKernel.Q
  premium : Vector Lower.NativeKernel.Q 3
  linQ : Vector Lower.NativeKernel.Q 3
  outer : Lower.NativeKernel.Q
  limit : Vector Lower.NativeKernel.Q 3
  limFloor : Vector Int 3

private def mkQPrices (p : Prices) : QPrices :=
  let lim := Vector.ofFn (fun j : Fin 3 => ofRatQ (p.limit j))
  ⟨ofRatQ p.lam,
   Vector.ofFn (fun i : Fin 17 => ofRatQ (p.weight i)),
   ofRatQ p.g,
   ofRatQ p.eta,
   ofRatQ (p.eta / 2),
   Vector.ofFn (fun j : Fin 3 => ofRatQ (p.premium j)),
   Vector.ofFn (fun j : Fin 3 => ofRatQ (p.g - p.premium j)),
   ofRatQ p.outer,
   lim,
   Vector.ofFn (fun j : Fin 3 => ofQFloor (ofRatQ (p.limit j)))⟩

@[no_expose] private def qAllPrices : Vector QPrices 6 :=
  Vector.ofFn (fun r : Fin 6 => mkQPrices (rows r))

private theorem qAllPrices_get (r : Fin 6) : qAllPrices[r.val] = mkQPrices (rows r) := by
  dsimp only [qAllPrices]; exact Vector.getElem_ofFn r.isLt

private theorem mkQPrices_weight (p : Prices) (i : Fin 17) :
    (mkQPrices p).weight[i.val] = ofRatQ (p.weight i) := by
  dsimp only [mkQPrices]; exact Vector.getElem_ofFn i.isLt

private theorem mkQPrices_premium (p : Prices) (j : Fin 3) :
    (mkQPrices p).premium[j.val] = ofRatQ (p.premium j) := by
  dsimp only [mkQPrices]; exact Vector.getElem_ofFn j.isLt

private theorem mkQPrices_linQ (p : Prices) (j : Fin 3) :
    (mkQPrices p).linQ[j.val] = ofRatQ (p.g - p.premium j) := by
  dsimp only [mkQPrices]; exact Vector.getElem_ofFn j.isLt

private theorem mkQPrices_limFloor (p : Prices) (j : Fin 3) :
    (mkQPrices p).limFloor[j.val] = ofQFloor (ofRatQ (p.limit j)) := by
  dsimp only [mkQPrices]; exact Vector.getElem_ofFn j.isLt

@[no_expose] private def qRadiiInv2 : Vector Lower.NativeKernel.Q 17 :=
  Vector.ofFn (fun i : Fin 17 => ofRatQ (1 / (2 * radii i)))

@[no_expose] private def qRadiiCoeff : Vector Lower.NativeKernel.Q 17 :=
  Vector.ofFn (fun i : Fin 17 => ofRatQ (((radii i) ^ 2 - 1) / (2 * radii i)))

@[no_expose] private def qKnot : Vector Lower.NativeKernel.Q 43 :=
  Vector.ofFn (fun i : Fin 43 => ofRatQ (knot i))

@[no_expose] private def qKnotT : Vector Lower.NativeKernel.Q 42 :=
  Vector.ofFn (fun i : Fin 42 => ofRatQ (151 / 100 + (i.val : ℚ) / 50))

@[no_expose] private def qKnotSlope : Vector Lower.NativeKernel.Q 42 :=
  Vector.ofFn (fun i : Fin 42 => ofRatQ (-50 * drop i))

private theorem qRadiiInv2_get (i : Fin 17) :
    qRadiiInv2[i.val] = ofRatQ (1 / (2 * radii i)) := by
  dsimp only [qRadiiInv2]; exact Vector.getElem_ofFn i.isLt

private theorem qRadiiCoeff_get (i : Fin 17) :
    qRadiiCoeff[i.val] = ofRatQ (((radii i) ^ 2 - 1) / (2 * radii i)) := by
  dsimp only [qRadiiCoeff]; exact Vector.getElem_ofFn i.isLt

private theorem qKnot_get (i : Nat) (hi : i < 43) :
    qKnot[i] = ofRatQ (knot ⟨i, hi⟩) := by
  dsimp only [qKnot]; exact Vector.getElem_ofFn hi

private theorem qKnotT_get (i : Nat) (hi : i < 42) :
    qKnotT[i] = ofRatQ (151 / 100 + (i : ℚ) / 50) := by
  dsimp only [qKnotT]; exact Vector.getElem_ofFn hi

private theorem qKnotSlope_get (i : Nat) (hi : i < 42) :
    qKnotSlope[i] = ofRatQ (-50 * drop ⟨i, hi⟩) := by
  dsimp only [qKnotSlope]; exact Vector.getElem_ofFn hi

private def OnlyS (a : Aff) : Prop := a.gt = 0 ∧ a.gv = 0

private theorem onlyS_aConst (v : Int) : OnlyS (aConst v) := ⟨rfl, rfl⟩
private theorem onlyS_aConstQ (q : Lower.NativeKernel.Q) : OnlyS (aConstQ q) := ⟨rfl, rfl⟩
private theorem onlyS_aBox (lo hi : Int) : OnlyS (aBox lo hi) := ⟨rfl, rfl⟩

private theorem onlyS_aTight {a : Aff} (ha : OnlyS a) (hs ht hv : Int) :
    OnlyS (aTight a hs ht hv) := ha

private theorem onlyS_aAdd {a b : Aff} (ha : OnlyS a) (hb : OnlyS b) :
    OnlyS (aAdd a b) := by
  dsimp [OnlyS, aAdd]; rw [ha.1, ha.2, hb.1, hb.2]; exact ⟨rfl, rfl⟩

private theorem onlyS_aSub {a b : Aff} (ha : OnlyS a) (hb : OnlyS b) :
    OnlyS (aSub a b) := by
  dsimp [OnlyS, aSub]; rw [ha.1, ha.2, hb.1, hb.2]; exact ⟨rfl, rfl⟩

private theorem onlyS_aScaleQ {a : Aff} (ha : OnlyS a) (k : Lower.NativeKernel.Q) (hSum : Int) :
    OnlyS (aScaleQ a k hSum) := by
  dsimp [OnlyS, aScaleQ, divFloor]
  rw [ha.1, ha.2]; simp only [zero_mul]; exact ⟨Int.zero_ediv _, Int.zero_ediv _⟩

private theorem onlyS_aMul {a b : Aff} (ha : OnlyS a) (hb : OnlyS b) (hs ht hv hSum : Int) :
    OnlyS (aMul a b hs ht hv hSum) := by
  unfold aMul
  have ha' := onlyS_aTight ha hs ht hv
  have hb' := onlyS_aTight hb hs ht hv
  dsimp only
  apply onlyS_aTight
  dsimp [OnlyS, divFloorSC]
  rw [ha'.1, ha'.2, hb'.1, hb'.2]
  simp only [mul_zero, add_zero]
  exact ⟨Int.zero_ediv _, Int.zero_ediv _⟩

private theorem onlyS_aRecip {b : Aff} (hb : OnlyS b) (hs ht hv hSum : Int) :
    OnlyS (aRecip b hs ht hv hSum) := by
  unfold aRecip
  have hb' := onlyS_aTight hb hs ht hv
  dsimp only
  split_ifs
  · exact ⟨rfl, rfl⟩
  · apply onlyS_aTight
    dsimp [OnlyS, divFloorSC]
    rw [hb'.1, hb'.2]; simp only [mul_zero]
    exact ⟨Int.zero_ediv _, Int.zero_ediv _⟩

private theorem onlyS_aAcosTbl {u : Aff} (hu : OnlyS u) (hs ht hv hSum : Int) :
    OnlyS (aAcosTbl u hs ht hv hSum) := by
  unfold aAcosTbl
  have hu' := onlyS_aTight hu hs ht hv
  dsimp only
  split_ifs
  · exact ⟨rfl, rfl⟩
  · exact onlyS_aConst 0
  · exact onlyS_aBox _ _
  · apply onlyS_aTight
    dsimp [OnlyS, divFloorSC]
    rw [hu'.1, hu'.2]; simp only [mul_zero]
    exact ⟨Int.zero_ediv _, Int.zero_ediv _⟩

@[inline] private def embedT (a : Aff) : Aff := ⟨a.c, 0, a.gs, 0, a.err, a.lo, a.hi, a.ok⟩
@[inline] private def embedV (a : Aff) : Aff := ⟨a.c, 0, 0, a.gs, a.err, a.lo, a.hi, a.ok⟩

private theorem holds_toS {a : Aff} (hs : OnlyS a) {ds dt dv val : ℝ}
    (ha : a.Holds ds 0 0 val) : a.Holds ds dt dv val := by
  intro hok
  obtain ⟨h1, h2, h3⟩ := ha hok
  refine ⟨h1, h2, ?_⟩
  simpa [hs.1, hs.2] using h3

private theorem holds_toT {a : Aff} (hs : OnlyS a) {ds dt dv val : ℝ}
    (ha : a.Holds dt 0 0 val) : (embedT a).Holds ds dt dv val := by
  intro hok
  obtain ⟨h1, h2, h3⟩ := ha hok
  dsimp [embedT]
  refine ⟨h1, h2, ?_⟩
  simpa [hs.1, hs.2, mul_zero, zero_mul, add_zero] using h3

private theorem holds_toV {a : Aff} (hs : OnlyS a) {ds dt dv val : ℝ}
    (ha : a.Holds dv 0 0 val) : (embedV a).Holds ds dt dv val := by
  intro hok
  obtain ⟨h1, h2, h3⟩ := ha hok
  dsimp [embedV]
  refine ⟨h1, h2, ?_⟩
  simpa [hs.1, hs.2, mul_zero, zero_mul, add_zero] using h3

private theorem sum_drop_lt (m : Nat) (hm : m ≤ 42) :
    ∑ i : Fin 42, (if i.val < m then (drop i : ℝ) else 0) =
      (knot 0 : ℝ) - (knot ⟨m, by omega⟩ : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ 42 := Nat.le_of_succ_le hm
    have hlt : k < 42 := hm
    have ih' := ih hk
    have hsplit : ∑ i : Fin 42, (if i.val < k + 1 then (drop i : ℝ) else 0) =
        (∑ i : Fin 42, (if i.val < k then (drop i : ℝ) else 0)) + (drop ⟨k, hlt⟩ : ℝ) := by
      have hterm : ∀ i : Fin 42, (if i.val < k + 1 then (drop i : ℝ) else 0) =
          (if i.val < k then (drop i : ℝ) else 0) + (if i = ⟨k, hlt⟩ then (drop i : ℝ) else 0) := by
        intro i
        by_cases h1 : i.val < k
        · have hne : i ≠ ⟨k, hlt⟩ := fun h => by subst h; exact Nat.lt_irrefl k h1
          simp [h1, hne, show i.val < k + 1 by omega]
        · by_cases heq : i = ⟨k, hlt⟩
          · subst heq; simp
          · have hnk : i.val ≠ k := fun hv => heq (Fin.ext hv)
            have hgt : ¬ i.val < k + 1 := by omega
            simp [h1, heq, hgt]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit, ih']
    dsimp [drop]; push_cast; ring

private theorem moving_eq_left {t : ℝ} (ht : t ≤ 151 / 100) :
    moving t = (knot 0 : ℝ) := by
  unfold moving
  have hzero : ∀ i : Fin 42, ramp t i = 0 := by
    intro i; unfold ramp
    have : 50 * (t - 151 / 100) - (i.val : ℝ) ≤ 0 := by
      have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      linarith
    exact max_eq_left ((min_le_right (1 : ℝ) _).trans this)
  simp [hzero]

private theorem moving_eq_right {t : ℝ} (ht : 235 / 100 ≤ t) :
    moving t = (knot ⟨42, by decide⟩ : ℝ) := by
  unfold moving
  have hone : ∀ i : Fin 42, ramp t i = 1 := by
    intro i; unfold ramp
    have hi : (i.val : ℝ) ≤ 41 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have h1 : 1 ≤ 50 * (t - 151 / 100) - (i.val : ℝ) := by linarith
    rw [min_eq_left h1, max_eq_right zero_le_one]
  simp only [hone, mul_one]
  have h42 := sum_drop_lt 42 (le_rfl)
  have hall : ∀ i : Fin 42, (if i.val < 42 then (drop i : ℝ) else 0) = (drop i : ℝ) :=
    fun i => by simp [i.isLt]
  simp only [hall] at h42
  linarith

private theorem moving_eq_piece {k : Nat} (hk : k < 42) {t : ℝ}
    (ht0 : 151 / 100 + (k : ℝ) / 50 ≤ t)
    (ht1 : t ≤ 151 / 100 + ((k : ℝ) + 1) / 50) :
    moving t = (knot ⟨k, Nat.lt_succ_of_lt hk⟩ : ℝ) +
      (-50 * (drop ⟨k, hk⟩ : ℝ)) * (t - (151 / 100 + (k : ℝ) / 50)) := by
  unfold moving
  set kFin : Fin 42 := ⟨k, hk⟩
  have hterm : ∀ i : Fin 42, (drop i : ℝ) * ramp t i =
      (if i.val < k then (drop i : ℝ) else 0) +
      (if i = kFin then (drop kFin : ℝ) * (50 * (t - (151 / 100 + (k : ℝ) / 50))) else 0) := by
    intro i
    rcases lt_trichotomy i.val k with hlt | heq | hgt
    · have hne : i ≠ kFin := fun h => by subst h; exact Nat.lt_irrefl k hlt
      have hi1 : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      have hr : 1 ≤ 50 * (t - 151 / 100) - (i.val : ℝ) := by linarith
      unfold ramp; rw [min_eq_left hr, max_eq_right zero_le_one]
      simp [hlt, hne]
    · have hik : i = kFin := Fin.ext heq
      subst hik
      have h0 : 0 ≤ 50 * (t - 151 / 100) - (k : ℝ) := by linarith
      have h1 : 50 * (t - 151 / 100) - (k : ℝ) ≤ 1 := by linarith
      unfold ramp
      rw [min_eq_right h1, max_eq_right h0]
      dsimp [kFin]
      simp only [lt_self_iff_false, ↓reduceIte, zero_add]
      ring
    · have hne : i ≠ kFin := fun h => by subst h; exact Nat.lt_irrefl k hgt
      have hk1 : (k : ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
      have hr : 50 * (t - 151 / 100) - (i.val : ℝ) ≤ 0 := by linarith
      have hnlt : ¬ i.val < k := by omega
      unfold ramp
      rw [max_eq_left ((min_le_right (1 : ℝ) _).trans hr)]
      simp [hnlt, hne]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sum_drop_lt k hk.le]
  ring

@[no_expose] private def qPriceCurve (t : Lower.NativeKernel.Q) : Lower.NativeKernel.Q :=
  if Lower.NativeKernel.Q.le t ⟨151, 100⟩ then qKnot[0]'(by decide)
  else if Lower.NativeKernel.Q.le ⟨235, 100⟩ t then qKnot[42]'(by decide)
  else
    let u := Lower.NativeKernel.Q.mul ⟨50, 1⟩ (Lower.NativeKernel.Q.sub t ⟨151, 100⟩)
    let k := min 41 (Int.toNat (Lower.NativeKernel.Q.floor u))
    Lower.NativeKernel.Q.add (qKnot[k]'(by omega))
      (Lower.NativeKernel.Q.mul (qKnotSlope[k]'(by omega))
        (Lower.NativeKernel.Q.sub t (qKnotT[k]'(by omega))))

private theorem qPriceCurve_den_pos (t : Lower.NativeKernel.Q) : 0 < (qPriceCurve t).den := by
  unfold qPriceCurve
  split_ifs
  · rw [qKnot_get 0 (by decide)]; exact ofRatQ_den _
  · rw [qKnot_get 42 (by decide)]; exact ofRatQ_den _
  · exact NativeBridge.add_den_pos _ _

private theorem qPriceCurve_eq {t : Lower.NativeKernel.Q} (ht : 0 < t.den) :
    (NativeBridge.toRat (qPriceCurve t) : ℝ) = moving (NativeBridge.toRat t : ℝ) := by
  unfold qPriceCurve
  by_cases h1 : Lower.NativeKernel.Q.le t ⟨151, 100⟩ = true
  · simp only [h1, ↓reduceIte]
    rw [qKnot_get 0 (by decide), toRat_ofRatQ]
    have htle : (NativeBridge.toRat t : ℝ) ≤ 151 / 100 := by
      have hq := (NativeBridge.q_le_iff ht (by decide)).mp h1
      have hq' : (NativeBridge.toRat t : ℝ) ≤ (NativeBridge.toRat ⟨151, 100⟩ : ℝ) := by
        exact_mod_cast hq
      simpa [NativeBridge.toRat] using hq'
    exact (moving_eq_left htle).symm
  · have h1f : Lower.NativeKernel.Q.le t ⟨151, 100⟩ = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    have htgt : (151 : ℝ) / 100 < (NativeBridge.toRat t : ℝ) := by
      have hq : ¬ NativeBridge.toRat t ≤ NativeBridge.toRat ⟨151, 100⟩ :=
        mt (NativeBridge.q_le_iff ht (by decide)).mpr h1
      have hq' : (NativeBridge.toRat ⟨151, 100⟩ : ℝ) < (NativeBridge.toRat t : ℝ) := by
        exact_mod_cast lt_of_not_ge hq
      simpa [NativeBridge.toRat] using hq'
    by_cases h2 : Lower.NativeKernel.Q.le ⟨235, 100⟩ t = true
    · simp only [h2, ↓reduceIte]
      rw [qKnot_get 42 (by decide), toRat_ofRatQ]
      have htge : (235 : ℝ) / 100 ≤ (NativeBridge.toRat t : ℝ) := by
        have hq := (NativeBridge.q_le_iff (by decide) ht).mp h2
        have hq' : (NativeBridge.toRat ⟨235, 100⟩ : ℝ) ≤ (NativeBridge.toRat t : ℝ) := by
          exact_mod_cast hq
        simpa [NativeBridge.toRat] using hq'
      exact (moving_eq_right htge).symm
    · have h2f : Lower.NativeKernel.Q.le ⟨235, 100⟩ t = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte]
      have htlt : (NativeBridge.toRat t : ℝ) < 235 / 100 := by
        have hq : ¬ NativeBridge.toRat ⟨235, 100⟩ ≤ NativeBridge.toRat t :=
          mt (NativeBridge.q_le_iff (by decide) ht).mpr h2
        have hq' : (NativeBridge.toRat t : ℝ) < (NativeBridge.toRat ⟨235, 100⟩ : ℝ) := by
          exact_mod_cast lt_of_not_ge hq
        simpa [NativeBridge.toRat] using hq'
      set u := Lower.NativeKernel.Q.mul ⟨50, 1⟩ (Lower.NativeKernel.Q.sub t ⟨151, 100⟩)
      have hu_den : 0 < u.den := NativeBridge.mul_den_pos _ _
      have hu_eq : (NativeBridge.toRat u : ℝ) = 50 * ((NativeBridge.toRat t : ℝ) - 151 / 100) := by
        dsimp [u]
        rw [NativeBridge.toRat_mul (by decide) (NativeBridge.sub_den_pos _ _),
          NativeBridge.toRat_sub ht (by decide)]
        have h50 : (NativeBridge.toRat ⟨50, 1⟩ : ℚ) = 50 := by simp [NativeBridge.toRat]
        have h151 : (NativeBridge.toRat ⟨151, 100⟩ : ℚ) = 151 / 100 := by norm_num [NativeBridge.toRat]
        rw [Rat.cast_mul, Rat.cast_sub, h50, h151]
        norm_num
      have hu_pos : 0 < (NativeBridge.toRat u : ℝ) := by rw [hu_eq]; linarith
      have hu_lt : (NativeBridge.toRat u : ℝ) < 42 := by rw [hu_eq]; linarith
      have hfl : (Lower.NativeKernel.Q.floor u : Int) = ⌊NativeBridge.toRat u⌋ := by
        unfold Lower.NativeKernel.Q.floor NativeBridge.toRat
        have hud : (u.den == 0) = false := beq_false_of_ne hu_den.ne'
        simp only [hud, Bool.false_eq_true, ↓reduceIte]
        have hdR : (0 : ℚ) < (u.den : ℚ) := by exact_mod_cast hu_den
        have hdI : (0 : Int) < (u.den : Int) := by exact_mod_cast hu_den
        symm; rw [Int.floor_eq_iff]
        constructor
        · rw [le_div_iff₀ hdR]
          have hrem : (u.den : Int) * Int.fdiv u.num (u.den : Int) + Int.fmod u.num (u.den : Int) = u.num :=
            Int.mul_fdiv_add_fmod u.num (u.den : Int)
          have hmod0 : 0 ≤ Int.fmod u.num (u.den : Int) := Int.fmod_nonneg_of_pos u.num hdI
          exact_mod_cast (by linarith : Int.fdiv u.num (u.den : Int) * (u.den : Int) ≤ u.num)
        · rw [div_lt_iff₀ hdR]
          have hrem : (u.den : Int) * Int.fdiv u.num (u.den : Int) + Int.fmod u.num (u.den : Int) = u.num :=
            Int.mul_fdiv_add_fmod u.num (u.den : Int)
          have hmod : Int.fmod u.num (u.den : Int) < (u.den : Int) := Int.fmod_lt_of_pos u.num hdI
          have hhi : u.num < (Int.fdiv u.num (u.den : Int) + 1) * (u.den : Int) := by nlinarith
          exact_mod_cast hhi
      have hfl_nonneg : 0 ≤ Lower.NativeKernel.Q.floor u := by
        rw [hfl]
        have : (0 : ℚ) < NativeBridge.toRat u := by exact_mod_cast hu_pos
        exact Int.floor_nonneg.mpr this.le
      have hfl_lt42 : Lower.NativeKernel.Q.floor u < 42 := by
        rw [hfl]
        have : NativeBridge.toRat u < 42 := by exact_mod_cast hu_lt
        exact Int.floor_lt.mpr (by exact_mod_cast this)
      set k := min 41 (Int.toNat (Lower.NativeKernel.Q.floor u))
      have hk_eq : k = Int.toNat (Lower.NativeKernel.Q.floor u) := by
        dsimp [k]; omega
      have hk42 : k < 42 := by omega
      have hk_le : (k : ℝ) ≤ (NativeBridge.toRat u : ℝ) := by
        have hkZ : (k : Int) = ⌊NativeBridge.toRat u⌋ := by omega
        calc (k : ℝ) = ((⌊NativeBridge.toRat u⌋ : Int) : ℝ) := by exact_mod_cast hkZ
          _ ≤ (NativeBridge.toRat u : ℝ) := by exact_mod_cast Int.floor_le (NativeBridge.toRat u)
      have hk_lt1 : (NativeBridge.toRat u : ℝ) < (k : ℝ) + 1 := by
        have hkZ : (k : Int) = ⌊NativeBridge.toRat u⌋ := by omega
        calc (NativeBridge.toRat u : ℝ) < ((⌊NativeBridge.toRat u⌋ : Int) + 1 : ℝ) := by
              exact_mod_cast Int.lt_floor_add_one (NativeBridge.toRat u)
          _ = (k : ℝ) + 1 := by exact_mod_cast congrArg (fun z : Int => (z : ℝ) + 1) hkZ.symm
      have ht0 : 151 / 100 + (k : ℝ) / 50 ≤ (NativeBridge.toRat t : ℝ) := by linarith
      have ht1 : (NativeBridge.toRat t : ℝ) ≤ 151 / 100 + ((k : ℝ) + 1) / 50 := by linarith
      rw [moving_eq_piece hk42 ht0 ht1]
      rw [NativeBridge.toRat_add (by rw [qKnot_get k (by omega)]; exact ofRatQ_den _)
          (NativeBridge.mul_den_pos _ _),
        NativeBridge.toRat_mul (by rw [qKnotSlope_get k (by omega)]; exact ofRatQ_den _)
          (NativeBridge.sub_den_pos _ _),
        NativeBridge.toRat_sub ht (by rw [qKnotT_get k hk42]; exact ofRatQ_den _)]
      push_cast
      rw [qKnot_get k (by omega), qKnotSlope_get k (by omega), qKnotT_get k hk42,
        toRat_ofRatQ, toRat_ofRatQ, toRat_ofRatQ]
      push_cast; ring

@[no_expose] private def aPriceCurve (A : Aff) (hs ht hv hSum : Int) : Aff :=
  let A := aTight A hs ht hv
  if !A.ok || A.hi < A.lo then { aBox 0 lSC with ok := false }
  else if A.hi * 100 ≤ 151 * lSC then aConstQ (qKnot[0]'(by decide))
  else if 235 * lSC ≤ A.lo * 100 then aConstQ (qKnot[42]'(by decide))
  else
    let x := 50 * A.lo - 151 * (lSC / 2)
    let k := Int.toNat (Int.ediv (max 0 x) lSC)
    if h : k < 42 ∧ (k : Int) * lSC ≤ 50 * A.lo - 151 * (lSC / 2) ∧
        50 * A.hi - 151 * (lSC / 2) ≤ ((k + 1 : Nat) : Int) * lSC then
      aAdd (aConstQ (qKnot[k]'(by omega)))
        (aScaleQ (aSub A (aConstQ (qKnotT[k]'h.1))) (qKnotSlope[k]'h.1) hSum)
    else
      let fl := ofQFloor (qPriceCurve ⟨A.hi, lSCNat⟩)
      let ch := ofQCeil (qPriceCurve ⟨A.lo, lSCNat⟩)
      if fl ≤ ch then aBox fl ch else { aBox 0 lSC with ok := false }

private theorem onlyS_aPriceCurve {A : Aff} (hA : OnlyS A) (hs ht hv hSum : Int) :
    OnlyS (aPriceCurve A hs ht hv hSum) := by
  unfold aPriceCurve
  have hAt := onlyS_aTight hA hs ht hv
  dsimp only
  split_ifs
  · exact ⟨rfl, rfl⟩
  · exact onlyS_aConstQ _
  · exact onlyS_aConstQ _
  · exact onlyS_aAdd (onlyS_aConstQ _) (onlyS_aScaleQ (onlyS_aSub hAt (onlyS_aConstQ _)) _ _)
  · exact onlyS_aBox _ _
  · exact ⟨rfl, rfl⟩

private theorem aPriceCurve_holds {A : Aff} {hs ht hv hSum : Int} {ds dt dv val : ℝ}
    (hd : DeltaOk hs ht hv ds dt dv)
    (hh : ((hs + ht + hv : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ))
    (ha : A.Holds ds dt dv val) :
    (aPriceCurve A hs ht hv hSum).Holds ds dt dv (moving val) := by
  intro hok
  unfold aPriceCurve at hok ⊢
  dsimp only at hok ⊢
  set At := aTight A hs ht hv
  have ha' : At.Holds ds dt dv val := aTight_holds hd ha
  by_cases hbad : (!At.ok || At.hi < At.lo) = true
  · rw [ite_eq_left hbad] at hok
    exact absurd hok (by decide)
  rw [ite_eq_right hbad] at hok ⊢
  have hpass : (!At.ok || decide (At.hi < At.lo)) = false := Bool.eq_false_iff.mpr hbad
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, not_lt] at hpass
  obtain ⟨hlo, hhi, _⟩ := ha' hpass.1
  by_cases hL : At.hi * 100 ≤ 151 * lSC
  · rw [ite_eq_left hL]
    have hvL : val ≤ 151 / 100 := by
      have h1 : (At.hi : ℝ) * 100 ≤ 151 * lSC := by exact_mod_cast hL
      have : (At.hi : ℝ) / lSC ≤ 151 / 100 := by
        rw [div_le_iff₀ lSC_pos]; linarith
      exact hhi.trans this
    have hK0 : (NativeBridge.toRat qKnot[0] : ℝ) = (knot 0 : ℝ) := by
      have hk := qKnot_get 0 (by decide)
      have h0 : (⟨0, by decide⟩ : Fin 43) = 0 := rfl
      rw [hk, h0]; exact toRat_ofRatQ _
    rw [moving_eq_left hvL, ← hK0]
    exact aConstQ_holds (by rw [qKnot_get 0 (by decide)]; exact ofRatQ_den _) ds dt dv rfl
  rw [ite_eq_right hL] at hok ⊢
  by_cases hR : 235 * lSC ≤ At.lo * 100
  · rw [ite_eq_left hR]
    have hvR : 235 / 100 ≤ val := by
      have h1 : 235 * (lSC : ℝ) ≤ At.lo * 100 := by exact_mod_cast hR
      have : (235 : ℝ) / 100 ≤ At.lo / lSC := by
        rw [le_div_iff₀ lSC_pos]; linarith
      exact this.trans hlo
    have hK42 : (NativeBridge.toRat qKnot[42] : ℝ) = (knot ⟨42, by decide⟩ : ℝ) := by
      rw [qKnot_get 42 (by decide)]; exact toRat_ofRatQ _
    rw [moving_eq_right hvR, ← hK42]
    exact aConstQ_holds (by rw [qKnot_get 42 (by decide)]; exact ofRatQ_den _) ds dt dv rfl
  rw [ite_eq_right hR] at hok ⊢
  set k := Int.toNat (Int.ediv (max 0 (50 * At.lo - 151 * (lSC / 2))) lSC)
  split_ifs at hok ⊢ with hp hfc
  · have hk_eq : (k : Nat) = ((max 0 (50 * (aTight A hs ht hv).lo - 151 * (lSC / 2))).ediv lSC).toNat := rfl
    have hk42 : k < 42 := by simpa only [← hk_eq] using hp.1
    have hlo2 : (k : Int) * lSC ≤ 50 * At.lo - 151 * (lSC / 2) := by simpa only [← hk_eq] using hp.2.1
    have hhi2 : 50 * At.hi - 151 * (lSC / 2) ≤ ((k + 1 : Nat) : Int) * lSC := by simpa only [← hk_eq] using hp.2.2
    have hlSC2 : ((lSC / 2 : Int) : ℝ) = (lSC : ℝ) / 2 := by norm_num [lSC]
    have hloK : 151 / 100 + (k : ℝ) / 50 ≤ val := by
      have h1 : (k : ℝ) * lSC ≤ 50 * At.lo - 151 * ((lSC / 2 : Int) : ℝ) := by exact_mod_cast hlo2
      rw [hlSC2] at h1
      have h2 : 151 / 100 + (k : ℝ) / 50 ≤ (At.lo : ℝ) / lSC := by
        rw [le_div_iff₀ lSC_pos]; linarith
      exact h2.trans hlo
    have hhiK : val ≤ 151 / 100 + ((k : ℝ) + 1) / 50 := by
      have h1 : 50 * (At.hi : ℝ) - 151 * ((lSC / 2 : Int) : ℝ) ≤ (((k + 1 : Nat) : Int) : ℝ) * lSC := by
        exact_mod_cast hhi2
      rw [hlSC2] at h1
      push_cast at h1
      have h2 : (At.hi : ℝ) / lSC ≤ 151 / 100 + ((k : ℝ) + 1) / 50 := by
        rw [div_le_iff₀ lSC_pos]; linarith
      exact hhi.trans h2
    rw [moving_eq_piece hk42 hloK hhiK]
    have hK0 : (NativeBridge.toRat (qKnot[k]'(Nat.lt_succ_of_lt hk42)) : ℝ) =
        (knot ⟨k, Nat.lt_succ_of_lt hk42⟩ : ℝ) := by
      rw [qKnot_get k (Nat.lt_succ_of_lt hk42)]; exact toRat_ofRatQ _
    have hKT : (NativeBridge.toRat (qKnotT[k]'hk42) : ℝ) = 151 / 100 + (k : ℝ) / 50 := by
      rw [qKnotT_get k hk42, toRat_ofRatQ]; push_cast; ring
    have hKS : (NativeBridge.toRat (qKnotSlope[k]'hk42) : ℝ) = -50 * (drop ⟨k, hk42⟩ : ℝ) := by
      rw [qKnotSlope_get k hk42, toRat_ofRatQ]; push_cast; ring
    rw [← hK0, ← hKT, ← hKS]
    have dK0 : 0 < (qKnot[k]'(Nat.lt_succ_of_lt hk42)).den := by
      rw [qKnot_get k (Nat.lt_succ_of_lt hk42)]; exact ofRatQ_den _
    have dKT : 0 < (qKnotT[k]'hk42).den := by
      rw [qKnotT_get k hk42]; exact ofRatQ_den _
    have haC := aConstQ_holds dK0 ds dt dv
    have haT := aConstQ_holds dKT ds dt dv
    exact aAdd_holds haC (aScaleQ_holds hd hh (aSub_holds ha' haT)) hok
  · have hloQ : (NativeBridge.toRat ⟨At.lo, lSCNat⟩ : ℝ) = (At.lo : ℝ) / lSC := by
      unfold NativeBridge.toRat; norm_num [lSC, lSCNat]
    have hhiQ : (NativeBridge.toRat ⟨At.hi, lSCNat⟩ : ℝ) = (At.hi : ℝ) / lSC := by
      unfold NativeBridge.toRat; norm_num [lSC, lSCNat]
    have dlsc : 0 < lSCNat := by decide
    have hfl : (ofQFloor (qPriceCurve ⟨At.hi, lSCNat⟩) : ℝ) / lSC ≤ moving val := by
      calc (ofQFloor (qPriceCurve ⟨At.hi, lSCNat⟩) : ℝ) / lSC
          ≤ (NativeBridge.toRat (qPriceCurve ⟨At.hi, lSCNat⟩) : ℝ) := ofQFloor_le (qPriceCurve_den_pos _)
        _ = moving (NativeBridge.toRat ⟨At.hi, lSCNat⟩ : ℝ) := qPriceCurve_eq dlsc
        _ = moving ((At.hi : ℝ) / lSC) := by rw [hhiQ]
        _ ≤ moving val := curve_antitone hhi
    have hch : moving val ≤ (ofQCeil (qPriceCurve ⟨At.lo, lSCNat⟩) : ℝ) / lSC := by
      calc moving val
          ≤ moving ((At.lo : ℝ) / lSC) := curve_antitone hlo
        _ = moving (NativeBridge.toRat ⟨At.lo, lSCNat⟩ : ℝ) := by rw [hloQ]
        _ = (NativeBridge.toRat (qPriceCurve ⟨At.lo, lSCNat⟩) : ℝ) := (qPriceCurve_eq dlsc).symm
        _ ≤ (ofQCeil (qPriceCurve ⟨At.lo, lSCNat⟩) : ℝ) / lSC := le_ofQCeil (qPriceCurve_den_pos _)
    exact aBox_holds hfl hch rfl

@[no_expose] private def coneInvAff (m k : Nat) (u : Aff) (hs ht hv hSum : Int) : Aff :=
  let u := aTight u hs ht hv
  let kI : Int := (k : Nat)
  if !u.ok || u.hi < u.lo || u.lo ≤ kI * lSC || u.c ≤ kI * lSC || m == 0 || k == 0 then
    { aBox 0 (4 * lSC) with ok := false }
  else
    let uMin := min u.lo u.c
    let uMax := max u.hi u.c
    let qUmin : Lower.NativeKernel.Q := ⟨uMin, lSCNat⟩
    let qUmax : Lower.NativeKernel.Q := ⟨uMax, lSCNat⟩
    let qUc : Lower.NativeKernel.Q := ⟨u.c, lSCNat⟩
    let qUlo : Lower.NativeKernel.Q := ⟨u.lo, lSCNat⟩
    let qUhi : Lower.NativeKernel.Q := ⟨u.hi, lSCNat⟩
    let qK2 : Lower.NativeKernel.Q := ⟨kI * kI, 1⟩
    let arg1 := Lower.NativeKernel.Q.sub (Lower.NativeKernel.Q.sq qUmin) qK2
    let arg2 := Lower.NativeKernel.Q.sub (Lower.NativeKernel.Q.sq qUmax) qK2
    let argM := Lower.NativeKernel.Q.sub Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.div qK2 (Lower.NativeKernel.Q.sq qUc))
    let argLo := Lower.NativeKernel.Q.sub Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.div qK2 (Lower.NativeKernel.Q.sq qUlo))
    let argHi := Lower.NativeKernel.Q.sub Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.div qK2 (Lower.NativeKernel.Q.sq qUhi))
    let c1 := Lower.NativeKernel.Trig.lowerRoot arg1
    let c2 := upperRoot arg2
    let cmLo := Lower.NativeKernel.Trig.lowerRoot argM
    let cmHi := upperRoot argM
    let cLo := Lower.NativeKernel.Trig.lowerRoot argLo
    let cHi := upperRoot argHi
    let denLo := ofQFloor (Lower.NativeKernel.Q.mul qUmin c1)
    let denHi := ofQCeil (Lower.NativeKernel.Q.mul qUmax c2)
    let pLo := (acosBoundsTbl (ofQCeil cmHi)).1
    let pHi := (acosBoundsTbl (ofQFloor cmLo)).2
    let alo := (acosBoundsTbl (ofQCeil cHi)).1
    let bhi := (acosBoundsTbl (ofQFloor cLo)).2
    let mI : Int := (m : Nat)
    if !(Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero c1 && Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sq c1) arg1 &&
         Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero c2 && Lower.NativeKernel.Q.le arg2 (Lower.NativeKernel.Q.sq c2) &&
         Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero cmLo && Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sq cmLo) argM &&
         Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero cmHi && Lower.NativeKernel.Q.le argM (Lower.NativeKernel.Q.sq cmHi) &&
         Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero cLo && Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sq cLo) argLo &&
         Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero cHi && Lower.NativeKernel.Q.le argHi (Lower.NativeKernel.Q.sq cHi) &&
         0 < denLo && denLo ≤ denHi && pLo ≤ pHi && alo ≤ bhi) then
      { aBox 0 (4 * lSC) with ok := false }
    else
      let sc2m : Int := (m * k : Nat) * lSC * lSC
      let dlo := -divCeil sc2m denLo
      let dhi := -divFloor sc2m denHi
      let dm := divFloor (dlo + dhi) 2
      let dd := max (dm - dlo) (dhi - dm)
      let c0 := divFloor (mI * pLo + mI * pHi) 2
      let ec0 := max (c0 - mI * pLo) (mI * pHi - c0)
      let du := aRangeDev u hs ht hv
      let gs' := divFloorSC (dm * u.gs)
      let gt' := divFloorSC (dm * u.gt)
      let gv' := divFloorSC (dm * u.gv)
      let e' := ec0 + hSum + divCeilSC (iAbs dm * u.err + dd * du)
      aTight ⟨c0, gs', gt', gv', e', mI * alo, mI * bhi, true⟩ hs ht hv

private theorem onlyS_coneInvAff (m k : Nat) {u : Aff} (hu : OnlyS u) (hs ht hv hSum : Int) :
    OnlyS (coneInvAff m k u hs ht hv hSum) := by
  unfold coneInvAff
  have hu' := onlyS_aTight hu hs ht hv
  dsimp only
  split_ifs
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · apply onlyS_aTight
    dsimp [OnlyS, divFloorSC]
    rw [hu'.1, hu'.2]; simp only [mul_zero]; exact ⟨Int.zero_ediv _, Int.zero_ediv _⟩

private theorem arcsin_div_eq_arccos_sqrt {k x : ℝ} (hk : 0 ≤ k) (hx : k < x) :
    Real.arcsin (k / x) = Real.arccos (Real.sqrt (1 - (k / x) ^ 2)) := by
  have hxpos : 0 < x := hk.trans_lt hx
  have hdiv0 : 0 ≤ k / x := div_nonneg hk hxpos.le
  have hdiv1 : k / x ≤ 1 := (div_le_one hxpos).mpr hx.le
  have hcos : Real.cos (Real.arcsin (k / x)) = Real.sqrt (1 - (k / x) ^ 2) := Real.cos_arcsin _
  have h0 : 0 ≤ Real.arcsin (k / x) := Real.arcsin_nonneg.mpr hdiv0
  have hpi : Real.arcsin (k / x) ≤ Real.pi :=
    (Real.arcsin_le_pi_div_two (k / x)).trans (by linarith [Real.pi_pos])
  rw [← hcos, Real.arccos_cos h0 hpi]

private theorem sqrt_le_of_sq_le {c x : ℝ} (hc : 0 ≤ c) (h : c ^ 2 ≤ x) :
    c ≤ Real.sqrt x :=
  (Real.sqrt_sq hc).symm.trans_le (Real.sqrt_le_sqrt h)

private theorem le_sqrt_of_le_sq {c x : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) :
    Real.sqrt x ≤ c :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hc)

private theorem coneInvAff_holds (m k : Nat) {u : Aff} {hs ht hv hSum : Int} {ds dt dv val : ℝ}
    (hd : DeltaOk hs ht hv ds dt dv)
    (hh : ((hs + ht + hv : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ))
    (hu : u.Holds ds dt dv val) :
    (coneInvAff m k u hs ht hv hSum).Holds ds dt dv ((m : ℝ) * Real.arcsin ((k : ℝ) / val)) := by
  intro hok
  unfold coneInvAff at hok ⊢
  set ut := aTight u hs ht hv
  dsimp only at hok ⊢
  by_cases hbad1 : !ut.ok || ut.hi < ut.lo || ut.lo ≤ (k : Int) * lSC || ut.c ≤ (k : Int) * lSC || m == 0 || k == 0
  · simp [hbad1] at hok
  simp only [hbad1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hp1 : (!ut.ok || ut.hi < ut.lo || ut.lo ≤ (k : Int) * lSC || ut.c ≤ (k : Int) * lSC || m == 0 || k == 0) = false :=
    Bool.eq_false_iff.mpr hbad1
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, not_le] at hp1
  rcases hp1 with ⟨⟨⟨⟨⟨hokt, hlo_hi⟩, hk_lo⟩, hk_c⟩, hm_nz⟩, hk_nz⟩
  have hlo_le_hi : ut.lo ≤ ut.hi := not_lt.mp hlo_hi
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at hm_nz)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hk_nz)
  have hu' : ut.Holds ds dt dv val := aTight_holds hd hu
  obtain ⟨hlo, hhi, _⟩ := hu' hokt
  set uMin := min ut.lo ut.c
  set uMax := max ut.hi ut.c
  set qUmin : Lower.NativeKernel.Q := ⟨uMin, lSCNat⟩
  set qUmax : Lower.NativeKernel.Q := ⟨uMax, lSCNat⟩
  set qUc : Lower.NativeKernel.Q := ⟨ut.c, lSCNat⟩
  set qUlo : Lower.NativeKernel.Q := ⟨ut.lo, lSCNat⟩
  set qUhi : Lower.NativeKernel.Q := ⟨ut.hi, lSCNat⟩
  set qK2 : Lower.NativeKernel.Q := ⟨(k : Int) * (k : Int), 1⟩
  set arg1 := Lower.NativeKernel.Q.sub (Lower.NativeKernel.Q.sq qUmin) qK2
  set arg2 := Lower.NativeKernel.Q.sub (Lower.NativeKernel.Q.sq qUmax) qK2
  set argM := Lower.NativeKernel.Q.sub Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.div qK2 (Lower.NativeKernel.Q.sq qUc))
  set argLo := Lower.NativeKernel.Q.sub Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.div qK2 (Lower.NativeKernel.Q.sq qUlo))
  set argHi := Lower.NativeKernel.Q.sub Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.div qK2 (Lower.NativeKernel.Q.sq qUhi))
  set c1 := Lower.NativeKernel.Trig.lowerRoot arg1
  set c2 := upperRoot arg2
  set cmLo := Lower.NativeKernel.Trig.lowerRoot argM
  set cmHi := upperRoot argM
  set cLo := Lower.NativeKernel.Trig.lowerRoot argLo
  set cHi := upperRoot argHi
  set denLo := ofQFloor (Lower.NativeKernel.Q.mul qUmin c1)
  set denHi := ofQCeil (Lower.NativeKernel.Q.mul qUmax c2)
  set pLo := (acosBoundsTbl (ofQCeil cmHi)).1
  set pHi := (acosBoundsTbl (ofQFloor cmLo)).2
  set alo := (acosBoundsTbl (ofQCeil cHi)).1
  set bhi := (acosBoundsTbl (ofQFloor cLo)).2
  by_cases hbad2 : !(Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero c1 && Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sq c1) arg1 &&
      Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero c2 && Lower.NativeKernel.Q.le arg2 (Lower.NativeKernel.Q.sq c2) &&
      Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero cmLo && Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sq cmLo) argM &&
      Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero cmHi && Lower.NativeKernel.Q.le argM (Lower.NativeKernel.Q.sq cmHi) &&
      Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero cLo && Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sq cLo) argLo &&
      Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero cHi && Lower.NativeKernel.Q.le argHi (Lower.NativeKernel.Q.sq cHi) &&
      0 < denLo && denLo ≤ denHi && pLo ≤ pHi && alo ≤ bhi)
  · simp [hbad2] at hok
  simp only [hbad2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hp2 : (Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero c1 && Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sq c1) arg1 &&
      Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero c2 && Lower.NativeKernel.Q.le arg2 (Lower.NativeKernel.Q.sq c2) &&
      Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero cmLo && Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sq cmLo) argM &&
      Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero cmHi && Lower.NativeKernel.Q.le argM (Lower.NativeKernel.Q.sq cmHi) &&
      Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero cLo && Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sq cLo) argLo &&
      Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero cHi && Lower.NativeKernel.Q.le argHi (Lower.NativeKernel.Q.sq cHi) &&
      0 < denLo && denLo ≤ denHi && pLo ≤ pHi && alo ≤ bhi) = true :=
    Bool.eq_true_of_not_eq_false (fun h => hbad2 (by simp [h]))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
  rcases hp2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1_pos, hc1_le⟩, hc2_pos⟩, hc2_ge⟩, hcmLo_nn⟩, hcmLo_le⟩,
    hcmHi_nn⟩, hcmHi_ge⟩, hcLo_nn⟩, hcLo_le⟩, hcHi_nn⟩, hcHi_ge⟩, hdenLo_pos⟩, hdenLo_hi⟩, hp_le⟩, h_ab_le⟩
  apply aTight_holds hd _ rfl
  intro _
  have dQ0 : 0 < Lower.NativeKernel.Q.zero.den := by decide
  have dQ1 : 0 < Lower.NativeKernel.Q.one.den := by decide
  have dQum : 0 < qUmin.den := show 0 < lSCNat by decide
  have dQuM : 0 < qUmax.den := show 0 < lSCNat by decide
  have dQuc : 0 < qUc.den := show 0 < lSCNat by decide
  have dQulo : 0 < qUlo.den := show 0 < lSCNat by decide
  have dQuhi : 0 < qUhi.den := show 0 < lSCNat by decide
  have dQK2 : 0 < qK2.den := show 0 < (1 : Nat) by decide
  have dA1 : 0 < arg1.den := NativeBridge.sub_den_pos _ _
  have dA2 : 0 < arg2.den := NativeBridge.sub_den_pos _ _
  have dAM : 0 < argM.den := NativeBridge.sub_den_pos _ _
  have dALo : 0 < argLo.den := NativeBridge.sub_den_pos _ _
  have dAHi : 0 < argHi.den := NativeBridge.sub_den_pos _ _
  have dc1 : 0 < c1.den := NativeIntervalBridge.lowerRoot_den_pos _
  have dc2 : 0 < c2.den := upperRoot_den_pos _
  have dcmLo : 0 < cmLo.den := NativeIntervalBridge.lowerRoot_den_pos _
  have dcmHi : 0 < cmHi.den := upperRoot_den_pos _
  have dcLo : 0 < cLo.den := NativeIntervalBridge.lowerRoot_den_pos _
  have dcHi : 0 < cHi.den := upperRoot_den_pos _
  have q_toR : ∀ {z : Int}, (NativeBridge.toRat ⟨z, lSCNat⟩ : ℝ) = (z : ℝ) / (lSC : ℝ) := by
    intro z; unfold NativeBridge.toRat; norm_num [lSC, lSCNat]
  have qK2_toR : (NativeBridge.toRat qK2 : ℝ) = (k : ℝ) ^ 2 := by
    dsimp [qK2]; unfold NativeBridge.toRat; push_cast; ring
  have rQ_lt : ∀ {a b : Lower.NativeKernel.Q}, 0 < a.den → 0 < b.den →
      Lower.NativeKernel.Q.lt a b = true → (NativeBridge.toRat a : ℝ) < (NativeBridge.toRat b : ℝ) := by
    intro a b ha hb h; exact_mod_cast (NativeIntervalBridge.q_lt_iff ha hb).mp h
  have rQ_le : ∀ {a b : Lower.NativeKernel.Q}, 0 < a.den → 0 < b.den →
      Lower.NativeKernel.Q.le a b = true → (NativeBridge.toRat a : ℝ) ≤ (NativeBridge.toRat b : ℝ) := by
    intro a b ha hb h; exact_mod_cast (NativeBridge.q_le_iff ha hb).mp h
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_lt_lo : (k : ℝ) < (ut.lo : ℝ) / lSC := by
    rw [lt_div_iff₀ lSC_pos]; exact_mod_cast hk_lo
  have hk_lt_c : (k : ℝ) < (ut.c : ℝ) / lSC := by
    rw [lt_div_iff₀ lSC_pos]; exact_mod_cast hk_c
  have hk_lt_uMin : (k : ℝ) < (uMin : ℝ) / lSC := by
    dsimp [uMin]; rcases min_choice ut.lo ut.c with h | h <;> rw [h]
    · exact hk_lt_lo
    · exact hk_lt_c
  have hk_lt_val : (k : ℝ) < val := hk_lt_lo.trans_le hlo
  have huMin_val : (uMin : ℝ) / lSC ≤ val :=
    (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left ut.lo ut.c) lSC_pos.le).trans hlo
  have hval_uMax : val ≤ (uMax : ℝ) / lSC :=
    hhi.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left ut.hi ut.c) lSC_pos.le)
  have huMin_c : (uMin : ℝ) / lSC ≤ (ut.c : ℝ) / lSC :=
    div_le_div_of_nonneg_right (by exact_mod_cast min_le_right ut.lo ut.c) lSC_pos.le
  have hc_uMax : (ut.c : ℝ) / lSC ≤ (uMax : ℝ) / lSC :=
    div_le_div_of_nonneg_right (by exact_mod_cast le_max_right ut.hi ut.c) lSC_pos.le
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have root_lt_sq : ∀ {a q : Lower.NativeKernel.Q}, 0 < a.den → 0 < q.den →
      Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sq a) q = true →
      (NativeBridge.toRat a : ℝ) ^ 2 ≤ (NativeBridge.toRat q : ℝ) := by
    intro a q ha hq hle
    have := rQ_le (NativeIntervalBridge.sq_den_pos a) hq hle
    simpa [NativeIntervalBridge.toRat_sq ha] using this
  have sq_le_root : ∀ {a q : Lower.NativeKernel.Q}, 0 < a.den → 0 < q.den →
      Lower.NativeKernel.Q.le q (Lower.NativeKernel.Q.sq a) = true →
      (NativeBridge.toRat q : ℝ) ≤ (NativeBridge.toRat a : ℝ) ^ 2 := by
    intro a q ha hq hle
    have := rQ_le hq (NativeIntervalBridge.sq_den_pos a) hle
    simpa [NativeIntervalBridge.toRat_sq ha] using this
  have z_le_R : ∀ {a : Lower.NativeKernel.Q}, 0 < a.den →
      Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero a = true → (0 : ℝ) ≤ (NativeBridge.toRat a : ℝ) := by
    intro a ha hle; simpa [NativeBridge.toRat_zero] using rQ_le dQ0 ha hle
  have z_lt_R : ∀ {a : Lower.NativeKernel.Q}, 0 < a.den →
      Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero a = true → (0 : ℝ) < (NativeBridge.toRat a : ℝ) := by
    intro a ha hlt; simpa [NativeBridge.toRat_zero] using rQ_lt dQ0 ha hlt
  -- Box endpoints: `(m * alo : ℝ) / lSC ≤ m * arcsin(k / val) ≤ (m * bhi : ℝ) / lSC`
  have hbox_lo : (((m : Int) * alo : Int) : ℝ) / lSC ≤ (m : ℝ) * Real.arcsin ((k : ℝ) / val) := by
    have hsqrt_le_cHi : Real.sqrt (1 - ((k : ℝ) / val) ^ 2) ≤ (NativeBridge.toRat cHi : ℝ) := by
      apply le_sqrt_of_le_sq (z_le_R dcHi hcHi_nn)
      have harg := sq_le_root dcHi dAHi hcHi_ge
      have hAHi : (NativeBridge.toRat argHi : ℝ) = 1 - ((k : ℝ) / ((ut.hi : ℝ) / lSC)) ^ 2 := by
        dsimp [argHi]
        rw [NativeBridge.toRat_sub dQ1 (NativeIntervalBridge.div_den_pos _ _),
          NativeIntervalBridge.toRat_div dQK2 (NativeIntervalBridge.sq_den_pos qUhi),
          NativeBridge.toRat_one, NativeIntervalBridge.toRat_sq dQuhi]
        push_cast; rw [qK2_toR]; dsimp [qUhi]; rw [q_toR]; ring
      rw [hAHi] at harg
      have hk_hi : ((k : ℝ) / ((ut.hi : ℝ) / lSC)) ^ 2 ≤ ((k : ℝ) / val) ^ 2 := by
        have h1 : (k : ℝ) / ((ut.hi : ℝ) / lSC) ≤ (k : ℝ) / val :=
          div_le_div_of_nonneg_left hk_nonneg (hk_nonneg.trans_lt hk_lt_val) hhi
        exact pow_le_pow_left₀ (div_nonneg hk_nonneg (by linarith [hk_nonneg, hk_lt_val, hhi])) h1 2
      linarith
    have hofC := le_ofQCeil dcHi
    have hacos := (acosBoundsTbl_sound (ofQCeil cHi)).1
    have harc : (alo : ℝ) / lSC ≤ Real.arcsin ((k : ℝ) / val) := by
      rw [arcsin_div_eq_arccos_sqrt hk_nonneg hk_lt_val]
      exact hacos.trans (Real.arccos_le_arccos (hsqrt_le_cHi.trans hofC))
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left harc hm_nonneg
  have hbox_hi : (m : ℝ) * Real.arcsin ((k : ℝ) / val) ≤ (((m : Int) * bhi : Int) : ℝ) / lSC := by
    have hcLo_le_sqrt : (NativeBridge.toRat cLo : ℝ) ≤ Real.sqrt (1 - ((k : ℝ) / val) ^ 2) := by
      apply sqrt_le_of_sq_le (z_le_R dcLo hcLo_nn)
      have harg := root_lt_sq dcLo dALo hcLo_le
      have hALo : (NativeBridge.toRat argLo : ℝ) = 1 - ((k : ℝ) / ((ut.lo : ℝ) / lSC)) ^ 2 := by
        dsimp [argLo]
        rw [NativeBridge.toRat_sub dQ1 (NativeIntervalBridge.div_den_pos _ _),
          NativeIntervalBridge.toRat_div dQK2 (NativeIntervalBridge.sq_den_pos qUlo),
          NativeBridge.toRat_one, NativeIntervalBridge.toRat_sq dQulo]
        push_cast; rw [qK2_toR]; dsimp [qUlo]; rw [q_toR]; ring
      rw [hALo] at harg
      have hval_lo : ((k : ℝ) / val) ^ 2 ≤ ((k : ℝ) / ((ut.lo : ℝ) / lSC)) ^ 2 := by
        have h1 : (k : ℝ) / val ≤ (k : ℝ) / ((ut.lo : ℝ) / lSC) :=
          div_le_div_of_nonneg_left hk_nonneg (hk_nonneg.trans_lt hk_lt_lo) hlo
        exact pow_le_pow_left₀ (div_nonneg hk_nonneg (hk_nonneg.trans_lt hk_lt_val).le) h1 2
      linarith
    have hofF := ofQFloor_le dcLo
    have hacos := (acosBoundsTbl_sound (ofQFloor cLo)).2
    have harc : Real.arcsin ((k : ℝ) / val) ≤ (bhi : ℝ) / lSC := by
      rw [arcsin_div_eq_arccos_sqrt hk_nonneg hk_lt_val]
      exact (Real.arccos_le_arccos (hofF.trans hcLo_le_sqrt)).trans hacos
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left harc hm_nonneg
  -- MVT for `f(x) = m * Real.arcsin (k / x)` on `[uMin/lSC, uMax/lSC]`
  set sc2m : Int := (m * k : Nat) * lSC * lSC
  set dlo := -divCeil sc2m denLo
  set dhi := -divFloor sc2m denHi
  have hdlo_dhi : dlo ≤ dhi := by
    have hdenLoR : (0 : ℝ) < denLo := by exact_mod_cast hdenLo_pos
    have hdenHi_pos : 0 < denHi := hdenLo_pos.trans_le hdenLo_hi
    have hdenHiR : (denHi : ℝ) ≠ 0 := by exact_mod_cast hdenHi_pos.ne'
    have hlo_div : (dlo : ℝ) / lSC ≤ -((m : ℝ) * (k : ℝ) / ((denLo : ℝ) / lSC)) := by
      have hce := div_le_div_of_nonneg_right (le_divCeil (n := sc2m) hdenLo_pos) lSC_pos.le
      have heq : ((sc2m : ℝ) / (denLo : ℝ)) / lSC = (m : ℝ) * (k : ℝ) / ((denLo : ℝ) / lSC) := by
        dsimp [sc2m]; push_cast; field_simp [lSC_pos.ne', hdenLoR.ne']
      dsimp [dlo]; push_cast; simp only [neg_div]
      exact neg_le_neg (heq.symm.trans_le hce)
    have hhi_div : -((m : ℝ) * (k : ℝ) / ((denHi : ℝ) / lSC)) ≤ (dhi : ℝ) / lSC := by
      have hf := div_le_div_of_nonneg_right (divFloor_le (n := sc2m) hdenHi_pos) lSC_pos.le
      have heq : ((sc2m : ℝ) / (denHi : ℝ)) / lSC = (m : ℝ) * (k : ℝ) / ((denHi : ℝ) / lSC) := by
        dsimp [sc2m]; push_cast; field_simp [lSC_pos.ne', hdenHiR]
      dsimp [dhi]; push_cast; simp only [neg_div]
      exact neg_le_neg (hf.trans_eq heq)
    have hmk_nn : (0 : ℝ) ≤ (m : ℝ) * (k : ℝ) := mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg k)
    have hdenLo_div_pos : (0 : ℝ) < (denLo : ℝ) / lSC := div_pos hdenLoR lSC_pos
    have hcmp : -((m : ℝ) * (k : ℝ) / ((denLo : ℝ) / lSC)) ≤
        -((m : ℝ) * (k : ℝ) / ((denHi : ℝ) / lSC)) :=
      neg_le_neg (div_le_div_of_nonneg_left hmk_nn hdenLo_div_pos
        (div_le_div_of_nonneg_right (by exact_mod_cast hdenLo_hi) lSC_pos.le))
    exact Int.cast_le.mp ((div_le_div_iff_of_pos_right lSC_pos).mp (hlo_div.trans (hcmp.trans hhi_div)))
  have hcont : ContinuousOn (fun t => (m : ℝ) * Real.arcsin ((k : ℝ) / t))
      (Set.Icc ((uMin : ℝ) / lSC) ((uMax : ℝ) / lSC)) := by
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuous_arcsin.comp_continuousOn
    exact continuousOn_const.div continuousOn_id (fun t ht => by
      have : (k : ℝ) < t := hk_lt_uMin.trans_le ht.1
      exact (hk_nonneg.trans_lt this).ne')
  obtain ⟨slope, hslope_lo, hslope_hi, hlin⟩ := mvt_slope
    (lo := (uMin : ℝ) / lSC) (hi := (uMax : ℝ) / lSC)
    (dlo := (dlo : ℝ) / lSC) (dhi := (dhi : ℝ) / lSC)
    (f := fun t => (m : ℝ) * Real.arcsin ((k : ℝ) / t))
    (f' := fun ξ => -((m * k : Nat) : ℝ) / (ξ * Real.sqrt (ξ ^ 2 - (k : ℝ) ^ 2)))
    (huMin_val.trans hval_uMax) (div_le_div_of_nonneg_right (by exact_mod_cast hdlo_dhi) lSC_pos.le)
    ⟨huMin_val, hval_uMax⟩ ⟨huMin_c, hc_uMax⟩
    hcont (fun ξ hξ0 hξ1 => by
      have hξk : (k : ℝ) < ξ := hk_lt_uMin.trans hξ0
      have hξpos : 0 < ξ := hk_nonneg.trans_lt hξk
      have hξ2 : 0 < ξ ^ 2 - (k : ℝ) ^ 2 := by nlinarith [hk_nonneg, hξk]
      have hsq_pos : 0 < Real.sqrt (ξ ^ 2 - (k : ℝ) ^ 2) := Real.sqrt_pos.mpr hξ2
      have hdiv_pos : 0 < (k : ℝ) / ξ := div_pos (by exact_mod_cast hk_pos) hξpos
      have hdiv_lt1 : (k : ℝ) / ξ < 1 := (div_lt_one hξpos).mpr hξk
      have hder_div : HasDerivAt (fun t => (k : ℝ) / t) (-(k : ℝ) / (ξ ^ 2)) ξ := by
        simpa [div_eq_mul_inv, mul_neg] using ((hasDerivAt_inv hξpos.ne').const_mul (k : ℝ))
      have hder : HasDerivAt (fun t => (m : ℝ) * Real.arcsin ((k : ℝ) / t))
          (-((m * k : Nat) : ℝ) / (ξ * Real.sqrt (ξ ^ 2 - (k : ℝ) ^ 2))) ξ := by
        have hcomp := ((Real.hasDerivAt_arcsin (by linarith) (by linarith)).comp ξ hder_div).const_mul (m : ℝ)
        refine hcomp.congr_deriv ?_
        have hsqrt_div : Real.sqrt (1 - ((k : ℝ) / ξ) ^ 2) = Real.sqrt (ξ ^ 2 - (k : ℝ) ^ 2) / ξ := by
          have hid : 1 - ((k : ℝ) / ξ) ^ 2 = (ξ ^ 2 - (k : ℝ) ^ 2) / ξ ^ 2 := by
            field_simp [hξpos.ne']
          rw [hid, Real.sqrt_div hξ2.le, Real.sqrt_sq hξpos.le]
        rw [hsqrt_div]
        push_cast
        field_simp [hξpos.ne', hsq_pos.ne']
      have hc1_le_sqrt : (NativeBridge.toRat c1 : ℝ) ≤ Real.sqrt (ξ ^ 2 - (k : ℝ) ^ 2) := by
        apply sqrt_le_of_sq_le (z_lt_R dc1 hc1_pos).le
        have harg := root_lt_sq dc1 dA1 hc1_le
        have hA1 : (NativeBridge.toRat arg1 : ℝ) = ((uMin : ℝ) / lSC) ^ 2 - (k : ℝ) ^ 2 := by
          dsimp [arg1]
          rw [NativeBridge.toRat_sub (NativeIntervalBridge.sq_den_pos qUmin) dQK2,
            NativeIntervalBridge.toRat_sq dQum]
          push_cast; rw [qK2_toR]; dsimp [qUmin]; rw [q_toR]
        rw [hA1] at harg
        have : ((uMin : ℝ) / lSC) ^ 2 ≤ ξ ^ 2 := by
          have := mul_le_mul hξ0.le hξ0.le (hk_nonneg.trans_lt hk_lt_uMin).le hξpos.le
          simpa [sq] using this
        linarith
      have hsqrt_le_c2 : Real.sqrt (ξ ^ 2 - (k : ℝ) ^ 2) ≤ (NativeBridge.toRat c2 : ℝ) := by
        apply le_sqrt_of_le_sq (z_lt_R dc2 hc2_pos).le
        have harg := sq_le_root dc2 dA2 hc2_ge
        have hA2 : (NativeBridge.toRat arg2 : ℝ) = ((uMax : ℝ) / lSC) ^ 2 - (k : ℝ) ^ 2 := by
          dsimp [arg2]
          rw [NativeBridge.toRat_sub (NativeIntervalBridge.sq_den_pos qUmax) dQK2,
            NativeIntervalBridge.toRat_sq dQuM]
          push_cast; rw [qK2_toR]; dsimp [qUmax]; rw [q_toR]
        rw [hA2] at harg
        have : ξ ^ 2 ≤ ((uMax : ℝ) / lSC) ^ 2 := by
          have := mul_le_mul hξ1.le hξ1.le hξpos.le (hξpos.le.trans hξ1.le)
          simpa [sq] using this
        linarith
      have hdenLo_le : (denLo : ℝ) / lSC ≤ ξ * Real.sqrt (ξ ^ 2 - (k : ℝ) ^ 2) := by
        have hq := ofQFloor_le (NativeBridge.mul_den_pos qUmin c1)
        rw [NativeBridge.toRat_mul dQum dc1] at hq
        push_cast at hq
        rw [q_toR] at hq
        have huMin_pos : 0 < (uMin : ℝ) / lSC := hk_nonneg.trans_lt hk_lt_uMin
        have hm1 : ((uMin : ℝ) / lSC) * (NativeBridge.toRat c1 : ℝ) ≤ ξ * Real.sqrt (ξ ^ 2 - (k : ℝ) ^ 2) :=
          mul_le_mul hξ0.le hc1_le_sqrt (z_lt_R dc1 hc1_pos).le hξpos.le
        exact hq.trans hm1
      have hdenHi_ge : ξ * Real.sqrt (ξ ^ 2 - (k : ℝ) ^ 2) ≤ (denHi : ℝ) / lSC := by
        have hq := le_ofQCeil (NativeBridge.mul_den_pos qUmax c2)
        rw [NativeBridge.toRat_mul dQuM dc2] at hq
        push_cast at hq
        rw [q_toR] at hq
        have hm2 : ξ * Real.sqrt (ξ ^ 2 - (k : ℝ) ^ 2) ≤ ((uMax : ℝ) / lSC) * (NativeBridge.toRat c2 : ℝ) :=
          mul_le_mul hξ1.le hsqrt_le_c2 hsq_pos.le (hξpos.le.trans hξ1.le)
        exact hm2.trans hq
      have hdenLo_div_pos : (0 : ℝ) < (denLo : ℝ) / lSC := div_pos (by exact_mod_cast hdenLo_pos) lSC_pos
      have hdenHi_pos : 0 < denHi := hdenLo_pos.trans_le hdenLo_hi
      have hdenHi_div_pos : (0 : ℝ) < (denHi : ℝ) / lSC := div_pos (by exact_mod_cast hdenHi_pos) lSC_pos
      have hprod_pos : 0 < ξ * Real.sqrt (ξ ^ 2 - (k : ℝ) ^ 2) := mul_pos hξpos hsq_pos
      have hmk_nn : (0 : ℝ) ≤ (m : ℝ) * (k : ℝ) := mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg k)
      refine ⟨hder, ?_, ?_⟩
      · have hce := div_le_div_of_nonneg_right (le_divCeil (n := sc2m) hdenLo_pos) lSC_pos.le
        have heq : ((sc2m : ℝ) / (denLo : ℝ)) / lSC = (m : ℝ) * (k : ℝ) / ((denLo : ℝ) / lSC) := by
          dsimp [sc2m]; push_cast
          have hdenLoR : (denLo : ℝ) ≠ 0 := by exact_mod_cast hdenLo_pos.ne'
          field_simp [lSC_pos.ne', hdenLoR]
        have hle := div_le_div_of_nonneg_left hmk_nn hdenLo_div_pos hdenLo_le
        dsimp [dlo]; push_cast; simp only [neg_div]
        exact neg_le_neg (hle.trans (heq.symm.trans_le hce))
      · have hf := div_le_div_of_nonneg_right (divFloor_le (n := sc2m) hdenHi_pos) lSC_pos.le
        have heq : ((sc2m : ℝ) / (denHi : ℝ)) / lSC = (m : ℝ) * (k : ℝ) / ((denHi : ℝ) / lSC) := by
          dsimp [sc2m]; push_cast
          have hdenHiR : (denHi : ℝ) ≠ 0 := by exact_mod_cast hdenHi_pos.ne'
          field_simp [lSC_pos.ne', hdenHiR]
        have hle := div_le_div_of_nonneg_left hmk_nn hprod_pos hdenHi_ge
        dsimp [dhi]; push_cast; simp only [neg_div]
        exact neg_le_neg ((hf.trans_eq heq).trans hle))
  -- Midpoint error at `ut.c`:
  have hc0_b : |(m : ℝ) * Real.arcsin ((k : ℝ) / ((ut.c : ℝ) / lSC)) -
      (divFloor ((m : Int) * pLo + (m : Int) * pHi) 2 : ℝ) / lSC| ≤
      ((max (divFloor ((m : Int) * pLo + (m : Int) * pHi) 2 - (m : Int) * pLo)
        ((m : Int) * pHi - divFloor ((m : Int) * pLo + (m : Int) * pHi) 2) : Int) : ℝ) / lSC := by
    have hcmHi_ge_sqrt : Real.sqrt (1 - ((k : ℝ) / ((ut.c : ℝ) / lSC)) ^ 2) ≤ (NativeBridge.toRat cmHi : ℝ) := by
      apply le_sqrt_of_le_sq (z_le_R dcmHi hcmHi_nn)
      have harg := sq_le_root dcmHi dAM hcmHi_ge
      have hAM : (NativeBridge.toRat argM : ℝ) = 1 - ((k : ℝ) / ((ut.c : ℝ) / lSC)) ^ 2 := by
        dsimp [argM]
        rw [NativeBridge.toRat_sub dQ1 (NativeIntervalBridge.div_den_pos _ _),
          NativeIntervalBridge.toRat_div dQK2 (NativeIntervalBridge.sq_den_pos qUc),
          NativeBridge.toRat_one, NativeIntervalBridge.toRat_sq dQuc]
        push_cast; rw [qK2_toR]; dsimp [qUc]; rw [q_toR]; ring
      linarith
    have hcmLo_le_sqrt : (NativeBridge.toRat cmLo : ℝ) ≤ Real.sqrt (1 - ((k : ℝ) / ((ut.c : ℝ) / lSC)) ^ 2) := by
      apply sqrt_le_of_sq_le (z_le_R dcmLo hcmLo_nn)
      have harg := root_lt_sq dcmLo dAM hcmLo_le
      have hAM : (NativeBridge.toRat argM : ℝ) = 1 - ((k : ℝ) / ((ut.c : ℝ) / lSC)) ^ 2 := by
        dsimp [argM]
        rw [NativeBridge.toRat_sub dQ1 (NativeIntervalBridge.div_den_pos _ _),
          NativeIntervalBridge.toRat_div dQK2 (NativeIntervalBridge.sq_den_pos qUc),
          NativeBridge.toRat_one, NativeIntervalBridge.toRat_sq dQuc]
        push_cast; rw [qK2_toR]; dsimp [qUc]; rw [q_toR]; ring
      linarith
    have hmp_lo : (((m : Int) * pLo : Int) : ℝ) / lSC ≤
        (m : ℝ) * Real.arcsin ((k : ℝ) / ((ut.c : ℝ) / lSC)) := by
      rw [arcsin_div_eq_arccos_sqrt hk_nonneg hk_lt_c]
      have h1 := (acosBoundsTbl_sound (ofQCeil cmHi)).1.trans (Real.arccos_le_arccos (hcmHi_ge_sqrt.trans (le_ofQCeil dcmHi)))
      push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 hm_nonneg
    have hmp_hi : (m : ℝ) * Real.arcsin ((k : ℝ) / ((ut.c : ℝ) / lSC)) ≤
        (((m : Int) * pHi : Int) : ℝ) / lSC := by
      rw [arcsin_div_eq_arccos_sqrt hk_nonneg hk_lt_c]
      have h1 := (Real.arccos_le_arccos ((ofQFloor_le dcmLo).trans hcmLo_le_sqrt)).trans (acosBoundsTbl_sound (ofQFloor cmLo)).2
      push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 hm_nonneg
    exact mid_half_err hmp_lo hmp_hi
  exact ⟨hbox_lo, hbox_hi, aff_mvt_err hd hh hu' hokt hc0_b hslope_lo hslope_hi hlin⟩

@[inline] private def aAngle1D (x invX : Aff) (inv2R coeff : Lower.NativeKernel.Q)
    (hs ht hv hSum : Int) : Aff :=
  aAcosTbl (aAdd (aScaleQ x inv2R hSum) (aScaleQ invX coeff hSum)) hs ht hv hSum

private theorem onlyS_aAngle1D {x invX : Aff} (hx : OnlyS x) (hi : OnlyS invX)
    (inv2R coeff : Lower.NativeKernel.Q) (hs ht hv hSum : Int) :
    OnlyS (aAngle1D x invX inv2R coeff hs ht hv hSum) :=
  onlyS_aAcosTbl (onlyS_aAdd (onlyS_aScaleQ hx _ _) (onlyS_aScaleQ hi _ _)) hs ht hv hSum

private theorem angle1D_holds {x invX : Aff} {inv2R coeff : Lower.NativeKernel.Q}
    {hs ht hv hSum : Int} {ds dt dv a : ℝ}
    (hd : DeltaOk hs ht hv ds dt dv)
    (hh : ((hs + ht + hv : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ))
    (hx : x.Holds ds dt dv a) (hinv : invX.Holds ds dt dv (1 / a))
    {rVal : ℝ} (hr0 : 0 < rVal) (ha0 : 0 < a)
    (hInv2 : (NativeBridge.toRat inv2R : ℝ) = 1 / (2 * rVal))
    (hCoeff : (NativeBridge.toRat coeff : ℝ) = (rVal ^ 2 - 1) / (2 * rVal)) :
    (aAngle1D x invX inv2R coeff hs ht hv hSum).Holds ds dt dv
      (Real.arccos ((a ^ 2 + rVal ^ 2 - 1) / (2 * a * rVal))) := by
  have hid : (a ^ 2 + rVal ^ 2 - 1) / (2 * a * rVal) =
      (NativeBridge.toRat inv2R : ℝ) * a + (NativeBridge.toRat coeff : ℝ) * (1 / a) := by
    rw [hInv2, hCoeff]; field_simp [hr0.ne', ha0.ne']; ring
  rw [hid]
  exact aAcosTbl_holds hd hh (aAdd_holds (aScaleQ_holds hd hh hx) (aScaleQ_holds hd hh hinv))

private def sumMass (angles : Vector Aff 17) (w : Vector Lower.NativeKernel.Q 17)
    (hSum : Int) : Nat → Aff
  | 0 => aConst 0
  | n + 1 =>
    let prev := sumMass angles w hSum n
    if hn : n < 17 then
      let wi := w[n]'hn
      if wi.num == 0 then prev
      else aAdd prev (aScaleQ (angles[n]'hn) wi hSum)
    else prev

private theorem onlyS_sumMass (angles : Vector Aff 17) (hang : ∀ i : Fin 17, OnlyS (angles[i.val]))
    (w : Vector Lower.NativeKernel.Q 17) (hSum : Int) (nn : Nat) :
    OnlyS (sumMass angles w hSum nn) := by
  induction nn with
  | zero => exact onlyS_aConst 0
  | succ k ih =>
    unfold sumMass; dsimp only
    by_cases hk : k < 17
    · simp only [hk, ↓reduceDIte]
      split_ifs
      · exact ih
      · exact onlyS_aAdd ih (onlyS_aScaleQ (hang ⟨k, hk⟩) _ _)
    · simp only [hk, ↓reduceDIte]; exact ih

private theorem sumMass_holds (angles : Vector Aff 17) (w : Vector Lower.NativeKernel.Q 17)
    {p : Prices} (hw : ∀ i : Fin 17, w[i.val] = ofRatQ (p.weight i))
    {hs ht hv hSum : Int} {ds dt dv z : ℝ}
    (hd : DeltaOk hs ht hv ds dt dv)
    (hh : ((hs + ht + hv : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ))
    (hang : ∀ i : Fin 17, (angles[i.val]).Holds ds dt dv (beta (radii i) z))
    (n : Nat) (hn : n ≤ 17) :
    (sumMass angles w hSum n).Holds ds dt dv
      (∑ i : Fin 17, if i.val < n then (p.weight i : ℝ) * beta (radii i) z else 0) := by
  induction n with
  | zero =>
    simpa [sumMass] using aConst_holds 0 ds dt dv
  | succ k ih =>
    have hk : k < 17 := hn
    have ih' := ih hk.le
    unfold sumMass
    simp only [hk, ↓reduceDIte]
    have hsplit : (∑ i : Fin 17, if i.val < k + 1 then (p.weight i : ℝ) * beta (radii i) z else 0) =
        (∑ i : Fin 17, if i.val < k then (p.weight i : ℝ) * beta (radii i) z else 0) +
        (p.weight ⟨k, hk⟩ : ℝ) * beta (radii ⟨k, hk⟩) z := by
      have hterm : ∀ i : Fin 17,
          (if i.val < k + 1 then (p.weight i : ℝ) * beta (radii i) z else 0) =
          (if i.val < k then (p.weight i : ℝ) * beta (radii i) z else 0) +
          (if i = ⟨k, hk⟩ then (p.weight i : ℝ) * beta (radii i) z else 0) := by
        intro i
        by_cases h1 : i.val < k
        · have hne : i ≠ ⟨k, hk⟩ := fun h => by subst h; exact Nat.lt_irrefl k h1
          simp [h1, hne, show i.val < k + 1 by omega]
        · by_cases heq : i = ⟨k, hk⟩
          · subst heq; simp
          · have hnk : i.val ≠ k := fun hv => heq (Fin.ext hv)
            have hgt : ¬ i.val < k + 1 := by omega
            simp [h1, heq, hgt]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit]
    by_cases hnz : (w[k]).num = 0
    · have hbeq : ((w[k]).num == 0) = true := beq_iff_eq.mpr hnz
      simp only [hbeq, ↓reduceIte]
      have hpw : (p.weight ⟨k, hk⟩ : ℝ) = 0 := by
        have hw' := hw ⟨k, hk⟩
        have hq : NativeBridge.toRat (w[k]) = p.weight ⟨k, hk⟩ := by
          rw [hw']; exact NativeBridge.toRat_ofRat _
        have hr0 : NativeBridge.toRat (w[k]) = 0 := by
          unfold NativeBridge.toRat; simp [hnz]
        rw [hr0] at hq
        exact_mod_cast hq.symm
      rw [hpw, zero_mul, add_zero]
      exact ih'
    · have hbf : ((w[k]).num == 0) = false := beq_false_of_ne hnz
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hpw : (NativeBridge.toRat (w[k]) : ℝ) = (p.weight ⟨k, hk⟩ : ℝ) := by
        rw [hw ⟨k, hk⟩]; exact toRat_ofRatQ _
      rw [← hpw]
      exact aAdd_holds ih' (aScaleQ_holds hd hh (hang ⟨k, hk⟩))

structure AxisAff where
  bounds : Bounds
  qLo : Lower.NativeKernel.Q
  qHi : Lower.NativeKernel.Q
  x : Aff
  invX : Aff
  hs : Int
  hSum1 : Int
  masses : Vector Aff 6
  curve : Aff
  cone1 : Aff
  cone2 : Aff
  ok : Bool

@[no_expose] def mkAxisAff (B : Bounds) : AxisAff :=
  let loI := ofRatFloor B.lo
  let hiI := ofRatCeil B.hi
  let c := divFloor (loI + hiI) 2
  let hs := max (c - loI) (hiI - c)
  let hSum1 := divCeilSC hs
  let x : Aff := ⟨c, lSC, 0, 0, 0, loI, hiI, true⟩
  let qLo := ofRatQ B.lo
  let qHi := ofRatQ B.hi
  let ok := Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero qLo && Lower.NativeKernel.Q.le qLo qHi && decide (0 ≤ hs)
  if !ok then
    { bounds := B, qLo := qLo, qHi := qHi, x := { x with ok := false },
      invX := { aBox 0 lSC with ok := false }, hs := hs, hSum1 := hSum1,
      masses := Vector.ofFn (fun _ : Fin 6 => { aBox 0 lSC with ok := false }),
      curve := { aBox 0 lSC with ok := false },
      cone1 := { aBox 0 lSC with ok := false },
      cone2 := { aBox 0 lSC with ok := false },
      ok := false }
  else
    let invX := aRecip x hs 0 0 hSum1
    let angles : Vector Aff 17 := Vector.ofFn (fun i : Fin 17 =>
      aAngle1D x invX (qRadiiInv2[i.val]'i.isLt) (qRadiiCoeff[i.val]'i.isLt) hs 0 0 hSum1)
    let masses : Vector Aff 6 := Vector.ofFn (fun r : Fin 6 =>
      sumMass angles (qAllPrices[r.val]'r.isLt).weight hSum1 17)
    let curve := aPriceCurve x hs 0 0 hSum1
    let cone1 := coneInvAff 1 1 x hs 0 0 hSum1
    let cone2 := coneInvAff 2 2 x hs 0 0 hSum1
    { bounds := B, qLo := qLo, qHi := qHi, x := x, invX := invX, hs := hs, hSum1 := hSum1,
      masses := masses, curve := curve, cone1 := cone1, cone2 := cone2, ok := true }

private def AxisAffOk (ax : AxisAff) (B : Bounds) (z : ℝ) : Prop :=
  ax.bounds = B ∧
  0 < ax.qLo.den ∧ 0 < ax.qHi.den ∧
  (NativeBridge.toRat ax.qLo : ℝ) ≤ z ∧ z ≤ (NativeBridge.toRat ax.qHi : ℝ) ∧
  0 ≤ ax.hs ∧ |z - (ax.x.c : ℝ) / (lSC : ℝ)| ≤ (ax.hs : ℝ) / (lSC : ℝ) ∧
  ax.x.Holds (z - (ax.x.c : ℝ) / (lSC : ℝ)) 0 0 z ∧ OnlyS ax.x ∧
  ax.invX.Holds (z - (ax.x.c : ℝ) / (lSC : ℝ)) 0 0 (1 / z) ∧ OnlyS ax.invX ∧
  (∀ r : Fin 6, (ax.masses[r.val]).Holds (z - (ax.x.c : ℝ) / (lSC : ℝ)) 0 0 (mass (rows r) z) ∧
    OnlyS (ax.masses[r.val])) ∧
  ax.curve.Holds (z - (ax.x.c : ℝ) / (lSC : ℝ)) 0 0 (moving z) ∧ OnlyS ax.curve ∧
  ax.cone1.Holds (z - (ax.x.c : ℝ) / (lSC : ℝ)) 0 0 (Real.arcsin (1 / z)) ∧ OnlyS ax.cone1 ∧
  ax.cone2.Holds (z - (ax.x.c : ℝ) / (lSC : ℝ)) 0 0 (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.cone z) ∧ OnlyS ax.cone2

private theorem mkAxisAff_ok (B : Bounds) {z : ℝ} (hz : Contains B z)
    (hok : (mkAxisAff B).ok = true) : AxisAffOk (mkAxisAff B) B z := by
  dsimp [mkAxisAff] at hok ⊢
  set loI := ofRatFloor B.lo
  set hiI := ofRatCeil B.hi
  set c := divFloor (loI + hiI) 2
  set hs := max (c - loI) (hiI - c)
  set hSum1 := divCeilSC hs
  set x : Aff := ⟨c, lSC, 0, 0, 0, loI, hiI, true⟩
  set qLo := ofRatQ B.lo
  set qHi := ofRatQ B.hi
  set okb := Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero qLo && Lower.NativeKernel.Q.le qLo qHi && decide (0 ≤ hs)
  by_cases hbad : !okb
  · simp [hbad] at hok
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hpass : okb = true := by
    by_contra h
    have : okb = false := Bool.eq_false_iff.mpr h
    exact hbad (by simp [this])
  simp only [okb, Bool.and_eq_true, decide_eq_true_eq] at hpass
  rcases hpass with ⟨⟨hz_qLo, _⟩, hhs_nn⟩
  have dqLo : 0 < qLo.den := ofRatQ_den B.lo
  have dqHi : 0 < qHi.den := ofRatQ_den B.hi
  have hloR : (loI : ℝ) / lSC ≤ z := (ofRatFloor_le B.lo).trans hz.1
  have hhiR : z ≤ (hiI : ℝ) / lSC := hz.2.trans (le_ofRatCeil B.hi)
  have hqLoR : (NativeBridge.toRat qLo : ℝ) ≤ z := by rw [toRat_ofRatQ]; exact hz.1
  have hqHiR : z ≤ (NativeBridge.toRat qHi : ℝ) := by rw [toRat_ofRatQ]; exact hz.2
  have hB_pos : (0 : ℝ) < (B.lo : ℝ) := by
    have := (NativeIntervalBridge.q_lt_iff (by decide) dqLo).mp hz_qLo
    rw [← toRat_ofRatQ B.lo]; exact_mod_cast (by simpa [NativeBridge.toRat_zero] using this : (0 : ℚ) < NativeBridge.toRat qLo)
  have hz_pos : 0 < z := hB_pos.trans_le hz.1
  set dz := z - (c : ℝ) / (lSC : ℝ)
  have hdz : |dz| ≤ (hs : ℝ) / (lSC : ℝ) := by
    simpa [dz, hs, c] using mid_half_err hloR hhiR
  have hd : DeltaOk hs 0 0 dz 0 0 :=
    ⟨hhs_nn, le_rfl, le_rfl, hdz, by simp, by simp⟩
  have hh : ((hs + 0 + 0 : Int) : ℝ) / lSC ≤ (hSum1 : ℝ) := by
    simpa using le_divCeilSC hs
  have hxH : x.Holds dz 0 0 z := by
    intro _; refine ⟨hloR, hhiR, ?_⟩
    dsimp [x, dz]
    simp only [div_self lSC_pos.ne', Int.cast_zero, zero_div, zero_mul, add_zero, one_mul]
    rw [add_sub_cancel, sub_self, abs_zero]
  have hxS : OnlyS x := ⟨rfl, rfl⟩
  set invX := aRecip x hs 0 0 hSum1
  have hinvH : invX.Holds dz 0 0 (1 / z) := aRecip_holds hd hh hxH
  have hinvS : OnlyS invX := onlyS_aRecip hxS hs 0 0 hSum1
  set angles : Vector Aff 17 := Vector.ofFn (fun i : Fin 17 =>
    aAngle1D x invX (qRadiiInv2[i.val]'i.isLt) (qRadiiCoeff[i.val]'i.isLt) hs 0 0 hSum1)
  have hangH : ∀ i : Fin 17, (angles[i.val]).Holds dz 0 0 (beta (radii i) z) := by
    intro i
    dsimp only [angles]; rw [Vector.getElem_ofFn i.isLt]
    have hr0 : (0 : ℝ) < (radii i : ℝ) := by exact_mod_cast (by linarith [(valid.1 i).1] : (0 : ℚ) < radii i)
    have hbeta : beta (radii i) z = Real.arccos ((z ^ 2 + (radii i : ℝ) ^ 2 - 1) / (2 * z * (radii i : ℝ))) := by
      unfold DiskCovering.N29.Lower.Classification.TenInnerRadial.beta Geometry.Circle.CircleDiskCapacity.width
      rw [div_mul_cancel₀ _ Real.pi_ne_zero, one_pow]
    rw [hbeta]
    have hi2 := qRadiiInv2_get i
    have hcf := qRadiiCoeff_get i
    exact angle1D_holds hd hh hxH hinvH hr0 hz_pos
      (by rw [hi2, toRat_ofRatQ]; push_cast; ring)
      (by rw [hcf, toRat_ofRatQ]; push_cast; ring)
  have hangS : ∀ i : Fin 17, OnlyS (angles[i.val]) := by
    intro i; dsimp only [angles]; rw [Vector.getElem_ofFn i.isLt]
    exact onlyS_aAngle1D hxS hinvS _ _ _ _ _ _
  refine ⟨rfl, dqLo, dqHi, hqLoR, hqHiR, hhs_nn, hdz, hxH, hxS, hinvH, hinvS, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have hget : (Vector.ofFn (fun r : Fin 6 => sumMass angles (qAllPrices[r.val]'r.isLt).weight hSum1 17))[r.val] =
        sumMass angles (qAllPrices[r.val]).weight hSum1 17 := Vector.getElem_ofFn r.isLt
    rw [hget]
    refine ⟨?_, onlyS_sumMass angles hangS _ _ 17⟩
    have hm := sumMass_holds angles (qAllPrices[r.val]).weight
      (p := rows r) (fun i => by rw [qAllPrices_get r]; exact mkQPrices_weight (rows r) i)
      hd hh hangH 17 le_rfl
    have hall : (∑ i : Fin 17, if i.val < 17 then ((rows r).weight i : ℝ) * beta (radii i) z else 0) =
        mass (rows r) z := by
      unfold mass; exact Finset.sum_congr rfl (fun i _ => by simp [i.isLt])
    rwa [hall] at hm
  · exact aPriceCurve_holds hd hh hxH
  · exact onlyS_aPriceCurve hxS _ _ _ _
  · simpa using coneInvAff_holds 1 1 hd hh hxH
  · exact onlyS_coneInvAff 1 1 hxS _ _ _ _
  · simpa [DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.cone] using coneInvAff_holds 2 2 hd hh hxH
  · exact onlyS_coneInvAff 2 2 hxS _ _ _ _

private theorem angleW_id {a w1 w2 : ℝ} (ha : a ≠ 0) (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) :
    (a ^ 2 + w2 ^ 2 - 1) / (2 * a * w2) - (a ^ 2 + w1 ^ 2 - 1) / (2 * a * w1) =
      (w2 - w1) * (w1 * w2 - (a ^ 2 - 1)) / (2 * a * w1 * w2) := by
  field_simp [ha, hw1, hw2]; ring

@[no_expose] private def witnessSideAngle (x invX cone1 : Aff)
    (qBlo qBhi wLoQ wHiQ : Lower.NativeKernel.Q) (hs ht hv hSum : Int) : Aff :=
  let twoW := fun w : Lower.NativeKernel.Q => Lower.NativeKernel.Q.mul ⟨2, 1⟩ w
  let tryW := fun w : Lower.NativeKernel.Q =>
    if !Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero w then cone1
    else
      let tw := twoW w
      let inv2W := Lower.NativeKernel.Q.div Lower.NativeKernel.Q.one tw
      let coeff := Lower.NativeKernel.Q.div (Lower.NativeKernel.Q.sub (Lower.NativeKernel.Q.sq w) Lower.NativeKernel.Q.one) tw
      let cosA := aAdd (aScaleQ x inv2W hSum) (aScaleQ invX coeff hSum)
      if cosA.ok && 0 ≤ cosA.lo then
        let a := aAcosTbl cosA hs ht hv hSum
        if a.ok && (!cone1.ok || a.hi ≤ cone1.hi) then a else cone1
      else cone1
  if Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero wLoQ &&
      Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sub (Lower.NativeKernel.Q.sq qBhi) Lower.NativeKernel.Q.one) (Lower.NativeKernel.Q.sq wLoQ) then
    tryW wLoQ
  else if Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero qBlo && Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero wHiQ &&
      Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sq wHiQ) (Lower.NativeKernel.Q.sub (Lower.NativeKernel.Q.sq qBlo) Lower.NativeKernel.Q.one) then
    tryW wHiQ
  else cone1

private theorem witnessSideAngle_sound
    {x invX cone1 : Aff} {qBlo qBhi wLoQ wHiQ : Lower.NativeKernel.Q}
    {hs ht hv hSum : Int} {ds dt dv s wLen : ℝ} {p w : Point}
    (hd : DeltaOk hs ht hv ds dt dv)
    (hh : ((hs + ht + hv : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ))
    (hx : x.Holds ds dt dv s) (hinv : invX.Holds ds dt dv (1 / s))
    (hcone : cone1.Holds ds dt dv (Real.arcsin (1 / s)))
    (hb : 0 < qBlo.den ∧ 0 < qBhi.den ∧ 0 < wLoQ.den ∧ 0 < wHiQ.den)
    (hsB : (NativeBridge.toRat qBlo : ℝ) ≤ s ∧ s ≤ (NativeBridge.toRat qBhi : ℝ))
    (hs1 : 1 < s) (hw : 0 < wLen)
    (hwB : (NativeBridge.toRat wLoQ : ℝ) ≤ wLen ∧ wLen ≤ (NativeBridge.toRat wHiQ : ℝ))
    (hp : length p = s) (hww : length w = wLen) (hrod : sqDist p w ≤ 1)
    (hout : (witnessSideAngle x invX cone1 qBlo qBhi wLoQ wHiQ hs ht hv hSum).ok = true) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ Real.pi / 2 ∧
      length p * length w * Real.cos α ≤ dot p w ∧
      (witnessSideAngle x invX cone1 qBlo qBhi wLoQ wHiQ hs ht hv hSum).Holds ds dt dv α := by
  have hs_pos : 0 < s := by linarith
  have hrod_dot : (s ^ 2 + wLen ^ 2 - 1) / 2 ≤ dot p w := by
    rw [sqDist_eq, ← length_sq, ← length_sq, hp, hww] at hrod
    linarith
  have hratio_le1 : (s ^ 2 + wLen ^ 2 - 1) / (2 * s * wLen) ≤ dot p w / (s * wLen) := by
    apply (div_le_div_iff₀ (by positivity) (mul_pos hs_pos hw)).mpr
    linarith [mul_le_mul_of_nonneg_right hrod_dot (by positivity : 0 ≤ 2 * (s * wLen))]
  have hcs : dot p w / (s * wLen) ≤ 1 := by
    rw [div_le_one (mul_pos hs_pos hw)]
    have hgr := Geometry.Basic.VectorAngle.gram p w
    rw [hp, hww] at hgr
    calc dot p w = s * wLen * Real.cos (Geometry.Basic.VectorAngle.angle p w) := hgr
      _ ≤ s * wLen * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) (mul_pos hs_pos hw).le
      _ = s * wLen := mul_one _
  have hcone_ok : cone1.ok = true → ∃ α, 0 ≤ α ∧ α ≤ Real.pi / 2 ∧
      length p * length w * Real.cos α ≤ dot p w ∧ cone1.Holds ds dt dv α := by
    intro hck
    refine ⟨Real.arcsin (1 / s), Real.arcsin_nonneg.mpr (by positivity),
      Real.arcsin_le_pi_div_two _, ?_, hcone⟩
    rw [Real.cos_arcsin, hp, hww]
    have h1s : 1 - (1 / s) ^ 2 = (s ^ 2 - 1) / s ^ 2 := by field_simp [hs_pos.ne']
    have hsq_nonneg : 0 ≤ (wLen - s * Real.sqrt (1 - (1 / s) ^ 2)) ^ 2 := sq_nonneg _
    have hsq_id : (s * Real.sqrt (1 - (1 / s) ^ 2)) ^ 2 = s ^ 2 - 1 := by
      rw [mul_pow, Real.sq_sqrt (by rw [h1s]; exact div_nonneg (by nlinarith [hs1]) (sq_nonneg s))]; field_simp [hs_pos.ne']
    nlinarith
  have tryW_ok : ∀ (wQ : Lower.NativeKernel.Q), 0 < wQ.den →
      Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero wQ = true →
      (s ^ 2 + (NativeBridge.toRat wQ : ℝ) ^ 2 - 1) / (2 * s * (NativeBridge.toRat wQ : ℝ)) ≤
        (s ^ 2 + wLen ^ 2 - 1) / (2 * s * wLen) →
      (if !Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero wQ then cone1
       else
         let tw := Lower.NativeKernel.Q.mul ⟨2, 1⟩ wQ
         let inv2W := Lower.NativeKernel.Q.div Lower.NativeKernel.Q.one tw
         let coeff := Lower.NativeKernel.Q.div (Lower.NativeKernel.Q.sub (Lower.NativeKernel.Q.sq wQ) Lower.NativeKernel.Q.one) tw
         let cosA := aAdd (aScaleQ x inv2W hSum) (aScaleQ invX coeff hSum)
         if cosA.ok && 0 ≤ cosA.lo then
           let a := aAcosTbl cosA hs ht hv hSum
           if a.ok && (!cone1.ok || a.hi ≤ cone1.hi) then a else cone1
         else cone1).ok = true →
      ∃ α, 0 ≤ α ∧ α ≤ Real.pi / 2 ∧ length p * length w * Real.cos α ≤ dot p w ∧
      (if !Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero wQ then cone1
       else
         let tw := Lower.NativeKernel.Q.mul ⟨2, 1⟩ wQ
         let inv2W := Lower.NativeKernel.Q.div Lower.NativeKernel.Q.one tw
         let coeff := Lower.NativeKernel.Q.div (Lower.NativeKernel.Q.sub (Lower.NativeKernel.Q.sq wQ) Lower.NativeKernel.Q.one) tw
         let cosA := aAdd (aScaleQ x inv2W hSum) (aScaleQ invX coeff hSum)
         if cosA.ok && 0 ≤ cosA.lo then
           let a := aAcosTbl cosA hs ht hv hSum
           if a.ok && (!cone1.ok || a.hi ≤ cone1.hi) then a else cone1
         else cone1).Holds ds dt dv α := by
    intro wQ dwQ hwQ_pos hmon htok
    simp only [hwQ_pos, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htok ⊢
    set tw := Lower.NativeKernel.Q.mul ⟨2, 1⟩ wQ
    set inv2W := Lower.NativeKernel.Q.div Lower.NativeKernel.Q.one tw
    set coeff := Lower.NativeKernel.Q.div (Lower.NativeKernel.Q.sub (Lower.NativeKernel.Q.sq wQ) Lower.NativeKernel.Q.one) tw
    set cosA := aAdd (aScaleQ x inv2W hSum) (aScaleQ invX coeff hSum)
    by_cases hca : cosA.ok && 0 ≤ cosA.lo
    · simp only [hca, ↓reduceIte] at htok ⊢
      set a := aAcosTbl cosA hs ht hv hSum
      by_cases ha : a.ok && (!cone1.ok || a.hi ≤ cone1.hi)
      · simp only [ha, ↓reduceIte] at htok ⊢
        obtain ⟨hcok, hclo⟩ := Bool.and_eq_true_iff.mp hca
        have hclo' : 0 ≤ cosA.lo := of_decide_eq_true hclo
        have hwR : (0 : ℝ) < (NativeBridge.toRat wQ : ℝ) := by
          have := (NativeIntervalBridge.q_lt_iff (by decide) dwQ).mp hwQ_pos
          have : (0 : ℚ) < NativeBridge.toRat wQ := by simpa [NativeBridge.toRat_zero] using this
          exact_mod_cast this
        have dtw : 0 < tw.den := NativeBridge.mul_den_pos _ _
        have di2 : 0 < inv2W.den := NativeIntervalBridge.div_den_pos _ _
        have dcf : 0 < coeff.den := NativeIntervalBridge.div_den_pos _ _
        have htwR : (NativeBridge.toRat tw : ℝ) = 2 * (NativeBridge.toRat wQ : ℝ) := by
          dsimp [tw]; rw [NativeBridge.toRat_mul (by decide) dwQ]
          have h2 : (NativeBridge.toRat ⟨2, 1⟩ : ℚ) = 2 := by simp [NativeBridge.toRat]
          rw [Rat.cast_mul, h2]; push_cast; ring
        have hi2R : (NativeBridge.toRat inv2W : ℝ) = 1 / (2 * (NativeBridge.toRat wQ : ℝ)) := by
          dsimp [inv2W]; rw [NativeIntervalBridge.toRat_div (by decide) dtw]
          push_cast; rw [NativeBridge.toRat_one, htwR]; push_cast; ring
        have hcfR : (NativeBridge.toRat coeff : ℝ) =
            ((NativeBridge.toRat wQ : ℝ) ^ 2 - 1) / (2 * (NativeBridge.toRat wQ : ℝ)) := by
          dsimp [coeff]
          rw [NativeIntervalBridge.toRat_div (NativeBridge.sub_den_pos _ _) dtw,
            NativeBridge.toRat_sub (NativeIntervalBridge.sq_den_pos _) (by decide)]
          push_cast; rw [NativeBridge.toRat_one, NativeIntervalBridge.toRat_sq dwQ, htwR]; push_cast; ring
        have haH : a.Holds ds dt dv (Real.arccos ((s ^ 2 + (NativeBridge.toRat wQ : ℝ) ^ 2 - 1) /
            (2 * s * (NativeBridge.toRat wQ : ℝ)))) :=
          angle1D_holds hd hh hx hinv hwR hs_pos hi2R hcfR
        set u := (s ^ 2 + (NativeBridge.toRat wQ : ℝ) ^ 2 - 1) / (2 * s * (NativeBridge.toRat wQ : ℝ))
        have hcosH : cosA.Holds ds dt dv u := by
          have hid : u = (NativeBridge.toRat inv2W : ℝ) * s + (NativeBridge.toRat coeff : ℝ) * (1 / s) := by
            dsimp [u]; rw [hi2R, hcfR]; field_simp [hwR.ne', hs_pos.ne']; ring
          rw [hid]
          exact aAdd_holds (aScaleQ_holds hd hh hx) (aScaleQ_holds hd hh hinv)
        have hu0 : 0 ≤ u :=
          (div_nonneg (by exact_mod_cast hclo') lSC_pos.le).trans (hcosH hcok).1
        have hu1 : u ≤ 1 := hmon.trans (hratio_le1.trans hcs)
        refine ⟨Real.arccos u, Real.arccos_nonneg u, ?_, ?_, haH⟩
        · have := Real.arccos_le_arccos hu0
          rwa [Real.arccos_zero] at this
        · rw [Real.cos_arccos (by linarith) hu1, hp, hww]
          have hmon1 : u ≤ dot p w / (s * wLen) := hmon.trans hratio_le1
          have h1 := (le_div_iff₀ (mul_pos hs_pos hw)).mp hmon1
          linarith
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at htok ⊢; exact hcone_ok htok
    · simp only [hca, Bool.false_eq_true, ↓reduceIte] at htok ⊢; exact hcone_ok htok
  unfold witnessSideAngle at hout ⊢
  dsimp only at hout ⊢
  by_cases h1 : Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero wLoQ &&
      Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sub (Lower.NativeKernel.Q.sq qBhi) Lower.NativeKernel.Q.one) (Lower.NativeKernel.Q.sq wLoQ)
  · simp only [h1, ↓reduceIte] at hout ⊢
    obtain ⟨hw0, hle⟩ := Bool.and_eq_true_iff.mp h1
    have hwR : (0 : ℝ) < (NativeBridge.toRat wLoQ : ℝ) := by
      have := (NativeIntervalBridge.q_lt_iff (by decide) hb.2.2.1).mp hw0
      exact_mod_cast (by simpa [NativeBridge.toRat_zero] using this : (0 : ℚ) < NativeBridge.toRat wLoQ)
    have hmon : (s ^ 2 + (NativeBridge.toRat wLoQ : ℝ) ^ 2 - 1) / (2 * s * (NativeBridge.toRat wLoQ : ℝ)) ≤
        (s ^ 2 + wLen ^ 2 - 1) / (2 * s * wLen) := by
      have hqR : (NativeBridge.toRat qBhi : ℝ) ^ 2 - 1 ≤ (NativeBridge.toRat wLoQ : ℝ) ^ 2 := by
        have hq := (NativeBridge.q_le_iff (NativeBridge.sub_den_pos _ _)
          (NativeIntervalBridge.sq_den_pos _)).mp hle
        have := (Rat.cast_le (K := ℝ)).mpr hq
        rw [NativeBridge.toRat_sub (NativeIntervalBridge.sq_den_pos _) (by decide)] at this
        push_cast at this
        rw [NativeBridge.toRat_one, NativeIntervalBridge.toRat_sq hb.2.1,
          NativeIntervalBridge.toRat_sq hb.2.2.1] at this
        simpa using this
      have hs2 : s ^ 2 ≤ (NativeBridge.toRat qBhi : ℝ) ^ 2 := by
        have := mul_le_mul hsB.2 hsB.2 hs_pos.le (hs_pos.le.trans hsB.2)
        simpa [sq] using this
      have hw_prod : s ^ 2 - 1 ≤ (NativeBridge.toRat wLoQ : ℝ) * wLen := by
        nlinarith [mul_le_mul_of_nonneg_left hwB.1 hwR.le]
      have hdiff := angleW_id hs_pos.ne' hwR.ne' hw.ne'
      have hpos : 0 ≤ (wLen - (NativeBridge.toRat wLoQ : ℝ)) *
          ((NativeBridge.toRat wLoQ : ℝ) * wLen - (s ^ 2 - 1)) / (2 * s * (NativeBridge.toRat wLoQ : ℝ) * wLen) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hwB.1) (sub_nonneg.mpr hw_prod)) (by positivity)
      linarith
    exact tryW_ok wLoQ hb.2.2.1 hw0 hmon hout
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hout ⊢
    by_cases h2 : Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero qBlo && Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero wHiQ &&
        Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sq wHiQ) (Lower.NativeKernel.Q.sub (Lower.NativeKernel.Q.sq qBlo) Lower.NativeKernel.Q.one)
    · simp only [h2, ↓reduceIte] at hout ⊢
      obtain ⟨h12, hle⟩ := Bool.and_eq_true_iff.mp h2
      obtain ⟨hqb_pos, hw0⟩ := Bool.and_eq_true_iff.mp h12
      have hwR : (0 : ℝ) < (NativeBridge.toRat wHiQ : ℝ) := by
        have := (NativeIntervalBridge.q_lt_iff (by decide) hb.2.2.2).mp hw0
        exact_mod_cast (by simpa [NativeBridge.toRat_zero] using this : (0 : ℚ) < NativeBridge.toRat wHiQ)
      have hqb0 : 0 ≤ (NativeBridge.toRat qBlo : ℝ) := by
        have := (NativeIntervalBridge.q_lt_iff (by decide) hb.1).mp hqb_pos
        exact_mod_cast (by simpa [NativeBridge.toRat_zero] using this : (0 : ℚ) < NativeBridge.toRat qBlo).le
      have hmon : (s ^ 2 + (NativeBridge.toRat wHiQ : ℝ) ^ 2 - 1) / (2 * s * (NativeBridge.toRat wHiQ : ℝ)) ≤
          (s ^ 2 + wLen ^ 2 - 1) / (2 * s * wLen) := by
        have hq := (NativeBridge.q_le_iff (NativeIntervalBridge.sq_den_pos _)
          (NativeBridge.sub_den_pos _ _)).mp hle
        have hqR : (NativeBridge.toRat wHiQ : ℝ) ^ 2 ≤ (NativeBridge.toRat qBlo : ℝ) ^ 2 - 1 := by
          have := (Rat.cast_le (K := ℝ)).mpr hq
          rw [NativeBridge.toRat_sub (NativeIntervalBridge.sq_den_pos _) (by decide)] at this
          push_cast at this
          rw [NativeBridge.toRat_one, NativeIntervalBridge.toRat_sq hb.1,
            NativeIntervalBridge.toRat_sq hb.2.2.2] at this
          simpa using this
        have hs2 : (NativeBridge.toRat qBlo : ℝ) ^ 2 ≤ s ^ 2 := by
          have := mul_le_mul hsB.1 hsB.1 hqb0 hs_pos.le
          simpa [sq] using this
        have hw_prod : (NativeBridge.toRat wHiQ : ℝ) * wLen ≤ s ^ 2 - 1 := by
          nlinarith [mul_le_mul_of_nonneg_left hwB.2 hwR.le]
        have hdiff := angleW_id hs_pos.ne' hwR.ne' hw.ne'
        have hnonneg : 0 ≤ (wLen - (NativeBridge.toRat wHiQ : ℝ)) *
            ((NativeBridge.toRat wHiQ : ℝ) * wLen - (s ^ 2 - 1)) / (2 * s * (NativeBridge.toRat wHiQ : ℝ) * wLen) :=
          div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hwB.2) (sub_nonpos.mpr hw_prod)) (by positivity)
        linarith
      exact tryW_ok wHiQ hb.2.2.2 hw0 hmon hout
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hout ⊢
      exact hcone_ok hout

@[inline] private def clamp082 (c82Lo c82Hi : Int) (d82 a : Aff) : Aff :=
  if !a.ok then d82
  else if c82Hi ≤ a.lo then d82
  else if a.lo ≤ c82Lo && c82Hi < a.hi then aBox (max 0 a.lo) c82Hi
  else if c82Hi < a.hi then d82
  else { a with lo := max 0 a.lo }

private theorem clamp082_spec {a : Aff} {ds dt dv absDelta : ℝ}
    (hstep : absDelta ≤ 82 / 100) (hnn : 0 ≤ absDelta)
    (ha : a.ok = true → ∃ v0 : ℝ, absDelta ≤ v0 ∧ a.Holds ds dt dv v0) :
    let c82Lo := ofRatFloor (82 / 100)
    let c82Hi := ofRatCeil (82 / 100)
    let d82 := aConstQ (ofRatQ (82 / 100))
    let r := clamp082 c82Lo c82Hi d82 a
    r.ok = true ∧ 0 ≤ r.lo ∧ r.hi ≤ c82Hi ∧
      ∃ dVal : ℝ, absDelta ≤ dVal ∧ dVal ≤ 1 ∧ r.Holds ds dt dv dVal := by
  intro c82Lo c82Hi d82 r
  have hc82_lo : (c82Lo : ℝ) / lSC ≤ 82 / 100 := by
    simpa [c82Lo] using ofRatFloor_le (82 / 100 : ℚ)
  have hc82_hi : (82 : ℝ) / 100 ≤ (c82Hi : ℝ) / lSC := by
    simpa [c82Hi] using le_ofRatCeil (82 / 100 : ℚ)
  have h0_c82Lo : 0 ≤ c82Lo := by
    unfold c82Lo ofRatFloor divFloor lSC; norm_num
  have h82_le1 : (c82Hi : ℝ) / lSC ≤ 1 := by
    have : c82Hi ≤ lSC := by unfold c82Hi ofRatCeil divCeil lSC; norm_num
    exact (div_le_one lSC_pos).mpr (by exact_mod_cast this)
  have hd82_ok : d82.ok = true ∧ 0 ≤ d82.lo ∧ d82.hi ≤ c82Hi ∧
      ∃ dVal : ℝ, absDelta ≤ dVal ∧ dVal ≤ 1 ∧ d82.Holds ds dt dv dVal := by
    refine ⟨rfl, h0_c82Lo, ?_, 82 / 100, hstep, by norm_num, ?_⟩
    · exact le_rfl
    · have h82_eq : (NativeBridge.toRat (ofRatQ (82 / 100)) : ℝ) = 82 / 100 := by
        rw [toRat_ofRatQ]; norm_num
      rw [← h82_eq]
      exact aConstQ_holds (ofRatQ_den _) ds dt dv
  dsimp only [r, clamp082]
  by_cases hok : !a.ok
  · simp [hok, hd82_ok]
  have ha_ok : a.ok = true := Bool.eq_true_of_not_eq_false (fun h => hok (by simp [h]))
  simp only [hok, Bool.false_eq_true, ↓reduceIte]
  by_cases hhi1 : c82Hi ≤ a.lo
  · simp [hhi1, hd82_ok]
  simp only [hhi1, ↓reduceIte]
  by_cases hbox : a.lo ≤ c82Lo && c82Hi < a.hi
  · simp only [hbox, ↓reduceIte]
    obtain ⟨v0, hv0, haH⟩ := ha ha_ok
    obtain ⟨halo, _, _⟩ := haH ha_ok
    obtain ⟨halo_lo, _⟩ := Bool.and_eq_true_iff.mp hbox
    have halo_lo' : a.lo ≤ c82Lo := of_decide_eq_true halo_lo
    set dv0 := min v0 (82 / 100)
    have hdv_min : ((max (0 : Int) a.lo : Int) : ℝ) / lSC ≤ dv0 := by
      rcases le_total (0 : Int) a.lo with h0 | h0
      · rw [max_eq_right h0]; exact le_min halo ((div_le_div_of_nonneg_right (by exact_mod_cast halo_lo') lSC_pos.le).trans hc82_lo)
      · rw [max_eq_left h0]; simp only [Int.cast_zero, zero_div]; exact le_min (hnn.trans hv0) (by linarith)
    have hdv_max : dv0 ≤ (c82Hi : ℝ) / lSC := (min_le_right _ _).trans hc82_hi
    refine ⟨rfl, le_max_left 0 a.lo, le_rfl, dv0, le_min hv0 hstep, hdv_max.trans h82_le1, ?_⟩
    exact aBox_holds hdv_min hdv_max
  simp only [hbox, Bool.false_eq_true, ↓reduceIte]
  by_cases hhi2 : c82Hi < a.hi
  · simp [hhi2, hd82_ok]
  simp only [hhi2, ↓reduceIte]
  obtain ⟨v0, hv0, haH⟩ := ha ha_ok
  obtain ⟨halo, hahi, haerr⟩ := haH ha_ok
  have hahi_c82 : a.hi ≤ c82Hi := not_lt.mp hhi2
  have hv0_le1 : v0 ≤ 1 := hahi.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hahi_c82) lSC_pos.le).trans h82_le1)
  refine ⟨ha_ok, le_max_left 0 a.lo, hahi_c82, v0, hv0, hv0_le1, ?_⟩
  intro _
  refine ⟨?_, hahi, haerr⟩
  rcases max_choice (0 : Int) a.lo with hm | hm <;> rw [hm]
  · simp only [Int.cast_zero, zero_div]; exact hnn.trans hv0
  · exact halo

@[no_expose] private def checkBwd (k : Nat) (feeJ areaAff dAff : Aff) (baQ linQ : Lower.NativeKernel.Q)
    (limFloor hs ht hv hSum : Int) : Bool :=
  if _hk : k ≤ 804 then
    let e := trigAt k
    let t2Q :=
      if k == 0 then Lower.NativeKernel.Q.zero
      else
        let t2Int := max 0 (e.sHi * lSC - e.th * e.cLo)
        Lower.NativeKernel.Q.mkNorm (divCeil t2Int lSC) lSCNat
    let slopeRaw := Lower.NativeKernel.Q.sub (Lower.NativeKernel.Q.mul baQ ⟨e.cHi, lSCNat⟩) linQ
    let slopeMaxQ := if Lower.NativeKernel.Q.le slopeRaw Lower.NativeKernel.Q.zero then Lower.NativeKernel.Q.zero else slopeRaw
    let bwd :=
      if k == 0 && Lower.NativeKernel.Q.le slopeMaxQ Lower.NativeKernel.Q.zero then aConst 0
      else aAdd (aScaleQ areaAff t2Q hSum) (aScaleQ dAff slopeMaxQ hSum)
    let bTotal := aTight (aAdd feeJ bwd) hs ht hv
    bTotal.ok && bTotal.hi ≤ limFloor
  else false

private theorem checkBwd_sound (k : Nat) {feeJ areaAff dAff : Aff} {baQ linQ : Lower.NativeKernel.Q}
    {limFloor hs ht hv hSum : Int} {ds dt dv feeVal areaVal dVal δ lim : ℝ}
    (hd : DeltaOk hs ht hv ds dt dv)
    (hh : ((hs + ht + hv : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ))
    (hfee : feeJ.Holds ds dt dv feeVal)
    (harea : areaAff.Holds ds dt dv areaVal)
    (hdH : dAff.Holds ds dt dv dVal)
    (dba : 0 < baQ.den) (dlin : 0 < linQ.den)
    (harea0 : 0 ≤ areaVal) (harea_le : areaVal ≤ (NativeBridge.toRat baQ : ℝ))
    (_hd0 : 0 ≤ dVal) (hd1 : dVal ≤ 1)
    (hδ0 : δ ≤ 0) (hδd : -δ ≤ dVal)
    (hlim : (limFloor : ℝ) / (lSC : ℝ) ≤ lim)
    (hok : checkBwd k feeJ areaAff dAff baQ linQ limFloor hs ht hv hSum = true) :
    feeVal + (NativeBridge.toRat linQ : ℝ) * δ - areaVal * Real.sin δ ≤ lim := by
  unfold checkBwd at hok
  by_cases hk : k ≤ 804
  · simp only [hk, ↓reduceDIte] at hok
    have hk807 : k < 807 := by omega
    obtain ⟨hth, hsLo, hsHi, hcLo, hcHi⟩ := trigTable_sound k hk807
    set e := trigAt k
    set th : ℝ := ((k : ℚ) / 512 : ℝ)
    have hth0 : 0 ≤ th := by dsimp [th]; positivity
    have hth_pi2 : th ≤ Real.pi / 2 := by
      have hkR : ((k : ℚ) : ℝ) ≤ 804 := by exact_mod_cast hk
      dsimp [th]; linarith [Real.pi_gt_d4]
    have hth_pi : th ≤ Real.pi := hth_pi2.trans (by linarith [Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos th :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hth0, Real.pi_pos], hth_pi2⟩
    set u := -δ
    have hu0 : 0 ≤ u := neg_nonneg.mpr hδ0
    have hu_le_d : u ≤ dVal := hδd
    have hu_pi : u ≤ Real.pi := hu_le_d.trans (hd1.trans (by linarith [Real.pi_gt_three]))
    have htan := Geometry.Wheel.FiniteWheelArea.sin_le_tangent ⟨hth0, hth_pi⟩ ⟨hu0, hu_pi⟩
    have ht2_nn : 0 ≤ Real.sin th - th * Real.cos th := by
      have := Geometry.Wheel.FiniteWheelArea.sin_le_tangent ⟨hth0, hth_pi⟩ ⟨le_rfl, Real.pi_pos.le⟩
      simp only [Real.sin_zero, zero_sub, mul_neg] at this
      linarith
    set t2Q := if k == 0 then Lower.NativeKernel.Q.zero
      else Lower.NativeKernel.Q.mkNorm (divCeil (max 0 (e.sHi * lSC - e.th * e.cLo)) lSC) lSCNat
    have dt2Q : 0 < t2Q.den := by
      dsimp [t2Q]; split_ifs; decide; exact NativeBridge.mkNorm_den_pos _ _
    have ht2_le : Real.sin th - th * Real.cos th ≤ (NativeBridge.toRat t2Q : ℝ) := by
      dsimp [t2Q]
      by_cases hk0 : k = 0
      · simp [hk0, th, NativeBridge.toRat_zero]
      · have hkf : (k == 0) = false := beq_false_of_ne hk0
        simp only [hkf, Bool.false_eq_true, ↓reduceIte]
        rw [NativeBridge.toRat_mkNorm _ _ (by decide)]
        have hlscN : ((lSCNat : Nat) : ℝ) = (lSC : ℝ) := by norm_num [lSC, lSCNat]
        push_cast; rw [hlscN]
        have hceil := le_divCeil (n := max 0 (e.sHi * lSC - e.th * e.cLo)) (by norm_num [lSC] : (0 : Int) < lSC)
        have hceil' := div_le_div_of_nonneg_right hceil lSC_pos.le
        have hmax : ((e.sHi * lSC - e.th * e.cLo : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) ≤
            ((max 0 (e.sHi * lSC - e.th * e.cLo) : Int) : ℝ) / lSC / lSC := by
          rw [div_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _)
            (mul_nonneg lSC_pos.le lSC_pos.le)
        have hmul : th * ((e.cLo : ℝ) / lSC) ≤ th * Real.cos th := mul_le_mul_of_nonneg_left hcLo hth0
        have hsub : Real.sin th - th * Real.cos th ≤ (e.sHi : ℝ) / lSC - ((e.th : ℝ) / lSC) * ((e.cLo : ℝ) / lSC) := by
          rw [hth]; linarith
        have hid : (e.sHi : ℝ) / lSC - ((e.th : ℝ) / lSC) * ((e.cLo : ℝ) / lSC) =
            ((e.sHi * lSC - e.th * e.cLo : Int) : ℝ) / ((lSC : ℝ) * (lSC : ℝ)) := by
          push_cast; field_simp [lSC_pos.ne']
        have hceil_div : ((max 0 (e.sHi * lSC - e.th * e.cLo) : Int) : ℝ) / lSC / lSC ≤
            (divCeil (max 0 (e.sHi * lSC - e.th * e.cLo)) lSC : ℝ) / lSC := by
          simpa [div_div] using hceil'
        exact hsub.trans (hid.symm ▸ (hmax.trans hceil_div))
    set slopeRaw := Lower.NativeKernel.Q.sub (Lower.NativeKernel.Q.mul baQ ⟨e.cHi, lSCNat⟩) linQ
    set slopeMaxQ := if Lower.NativeKernel.Q.le slopeRaw Lower.NativeKernel.Q.zero then Lower.NativeKernel.Q.zero else slopeRaw
    have dslopeRaw : 0 < slopeRaw.den := NativeBridge.sub_den_pos _ _
    have dslopeMax : 0 < slopeMaxQ.den := by
      dsimp [slopeMaxQ]; split_ifs; decide; exact dslopeRaw
    have hslopeMax_nn : (0 : ℝ) ≤ (NativeBridge.toRat slopeMaxQ : ℝ) := by
      dsimp [slopeMaxQ]
      split_ifs with hle
      · simp [NativeBridge.toRat_zero]
      · have := lt_of_not_ge (mt (NativeBridge.q_le_iff dslopeRaw (by decide)).mpr hle)
        exact_mod_cast (by simpa [NativeBridge.toRat_zero] using this.le : (0 : ℚ) ≤ NativeBridge.toRat slopeRaw)
    have hslopeMax_ge : (NativeBridge.toRat baQ : ℝ) * Real.cos th - (NativeBridge.toRat linQ : ℝ) ≤
        (NativeBridge.toRat slopeMaxQ : ℝ) := by
      have hba_nn : (0 : ℝ) ≤ (NativeBridge.toRat baQ : ℝ) := harea0.trans harea_le
      have hecHi : (NativeBridge.toRat ⟨e.cHi, lSCNat⟩ : ℝ) = (e.cHi : ℝ) / lSC := by
        unfold NativeBridge.toRat; norm_num [lSC, lSCNat]
      have hraw : (NativeBridge.toRat baQ : ℝ) * Real.cos th - (NativeBridge.toRat linQ : ℝ) ≤
          (NativeBridge.toRat slopeRaw : ℝ) := by
        dsimp [slopeRaw]
        rw [NativeBridge.toRat_sub (NativeBridge.mul_den_pos _ _) dlin,
          NativeBridge.toRat_mul dba (show 0 < lSCNat by decide)]
        push_cast; rw [hecHi]
        linarith [mul_le_mul_of_nonneg_left hcHi hba_nn]
      dsimp [slopeMaxQ]
      split_ifs with hle
      · have hleR := (NativeBridge.q_le_iff dslopeRaw (by decide)).mp hle
        have hleR' : (NativeBridge.toRat slopeRaw : ℝ) ≤ 0 := by
          exact_mod_cast (by simpa [NativeBridge.toRat_zero] using hleR : NativeBridge.toRat slopeRaw ≤ 0)
        simp only [NativeBridge.toRat_zero, Rat.cast_zero]; linarith
      · exact hraw
    have hbwd_bound : (NativeBridge.toRat linQ : ℝ) * δ - areaVal * Real.sin δ ≤
        (NativeBridge.toRat t2Q : ℝ) * areaVal + (NativeBridge.toRat slopeMaxQ : ℝ) * dVal := by
      have h1 : (NativeBridge.toRat linQ : ℝ) * δ - areaVal * Real.sin δ =
          areaVal * Real.sin u - (NativeBridge.toRat linQ : ℝ) * u := by
        have hsin_neg : Real.sin u = -Real.sin δ := by simp [u, Real.sin_neg]
        dsimp [u]; rw [hsin_neg]; ring
      rw [h1]
      have h2 : areaVal * Real.sin u - (NativeBridge.toRat linQ : ℝ) * u ≤
          areaVal * (Real.sin th - th * Real.cos th) + (areaVal * Real.cos th - (NativeBridge.toRat linQ : ℝ)) * u := by
        have hm := mul_le_mul_of_nonneg_left htan harea0
        linarith
      have h3 : areaVal * (Real.sin th - th * Real.cos th) ≤ (NativeBridge.toRat t2Q : ℝ) * areaVal := by
        rw [mul_comm (NativeBridge.toRat t2Q : ℝ) areaVal]
        exact mul_le_mul_of_nonneg_left ht2_le harea0
      have h4 : (areaVal * Real.cos th - (NativeBridge.toRat linQ : ℝ)) * u ≤
          (NativeBridge.toRat slopeMaxQ : ℝ) * dVal := by
        have ha_cos : areaVal * Real.cos th - (NativeBridge.toRat linQ : ℝ) ≤ (NativeBridge.toRat slopeMaxQ : ℝ) := by
          have := mul_le_mul_of_nonneg_right harea_le hcos_nn
          linarith
        exact (mul_le_mul_of_nonneg_right ha_cos hu0).trans (mul_le_mul_of_nonneg_left hu_le_d hslopeMax_nn)
      linarith
    set bwd := if k == 0 && Lower.NativeKernel.Q.le slopeMaxQ Lower.NativeKernel.Q.zero then aConst 0
      else aAdd (aScaleQ areaAff t2Q hSum) (aScaleQ dAff slopeMaxQ hSum)
    set bTotal := aTight (aAdd feeJ bwd) hs ht hv
    obtain ⟨hb_ok, hb_hi⟩ := Bool.and_eq_true_iff.mp hok
    have hb_hi' : bTotal.hi ≤ limFloor := of_decide_eq_true hb_hi
    have bwd_holds : bwd.Holds ds dt dv ((NativeBridge.toRat t2Q : ℝ) * areaVal +
        (NativeBridge.toRat slopeMaxQ : ℝ) * dVal) := by
      dsimp [bwd]
      split_ifs with hzero
      · obtain ⟨hk0, hsm0⟩ := Bool.and_eq_true_iff.mp hzero
        have hk0' : k = 0 := beq_iff_eq.mp hk0
        have ht2_0 : (NativeBridge.toRat t2Q : ℝ) = 0 := by simp [t2Q, hk0', NativeBridge.toRat_zero]
        have hsm_0 : (NativeBridge.toRat slopeMaxQ : ℝ) = 0 := by
          have := (NativeBridge.q_le_iff dslopeMax (by decide)).mp hsm0
          have hle0 : (NativeBridge.toRat slopeMaxQ : ℝ) ≤ 0 := by
            exact_mod_cast (by simpa [NativeBridge.toRat_zero] using this : NativeBridge.toRat slopeMaxQ ≤ 0)
          exact le_antisymm hle0 hslopeMax_nn
        rw [ht2_0, hsm_0, zero_mul, zero_mul, add_zero]
        simpa using aConst_holds 0 ds dt dv
      · exact aAdd_holds (aScaleQ_holds hd hh harea) (aScaleQ_holds hd hh hdH)
    have htot := aTight_holds hd (aAdd_holds hfee bwd_holds) hb_ok
    have hhi_le : feeVal + ((NativeBridge.toRat t2Q : ℝ) * areaVal +
        (NativeBridge.toRat slopeMaxQ : ℝ) * dVal) ≤ lim :=
      htot.2.1.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hb_hi') lSC_pos.le).trans hlim)
    linarith
  · simp [hk] at hok

@[no_expose] private def checkRowJ (qp : QPrices) (l r : Bool) (j : Fin 3)
    (halfET vMinusOut coneV dAff sinD areaAff : Aff)
    (baQ : Lower.NativeKernel.Q) (hs ht hv hSum : Int) : Bool :=
  let prem := qp.premium[j.val]'j.isLt
  let feeJ := aAdd halfET (aScaleQ (aAdd vMinusOut (aScaleQ coneV prem hSum)) ⟨1, j.val + 1⟩ hSum)
  let linQ := qp.linQ[j.val]'j.isLt
  let limFloor := qp.limFloor[(kind l r).val]'(kind l r).isLt
  let fwdRaw := aSub (aScaleQ dAff linQ hSum) (aMul areaAff sinD hs ht hv hSum)
  let fwdTight := aTight fwdRaw hs ht hv
  if !fwdTight.ok then false
  else
    let fwd := if 0 ≤ fwdTight.lo then fwdTight else if fwdTight.hi ≤ 0 then aConst 0 else aBox 0 fwdTight.hi
    let fTotal := aTight (aAdd feeJ fwd) hs ht hv
    if !(fTotal.ok && fTotal.hi ≤ limFloor) then false
    else
      let k_d := min 804 (Int.toNat (dAff.hi / lSTEP))
      let k_opt := if Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero linQ then
          findCosIdx (ofQFloor (Lower.NativeKernel.Q.div linQ baQ)) else 804
      let k := min k_d k_opt
      checkBwd k feeJ areaAff dAff baQ linQ limFloor hs ht hv hSum ||
        (0 < k && checkBwd 0 feeJ areaAff dAff baQ linQ limFloor hs ht hv hSum)

@[no_expose] private def checkRow (row : Fin 6) (l r : Bool) (axS axT axV : AxisAff)
    (coneV stAff dAff sinD : Aff) (hs ht hv hSum : Int) : Bool :=
  let qp := qAllPrices[row.val]'row.isLt
  let epS := if l then aAdd (axS.masses[row.val]'row.isLt) (aScaleQ axS.curve qp.lam hSum)
             else axS.masses[row.val]'row.isLt
  let epT0 := if r then aAdd (axT.masses[row.val]'row.isLt) (aScaleQ axT.curve qp.lam hSum)
              else axT.masses[row.val]'row.isLt
  let halfET := aScaleQ (aAdd epS (embedT epT0)) ⟨1, 2⟩ hSum
  let vMinusOut := aSub (embedV (axV.masses[row.val]'row.isLt)) (aConstQ qp.outer)
  let areaAff := aScaleQ stAff qp.areaQ hSum
  let areaTight := aTight areaAff hs ht hv
  if !(epS.ok && epT0.ok && halfET.ok && vMinusOut.ok && areaTight.ok) then false
  else
    let baQ : Lower.NativeKernel.Q := ⟨max 0 areaTight.hi, lSCNat⟩
    checkRowJ qp l r 0 halfET vMinusOut coneV dAff sinD areaTight baQ hs ht hv hSum &&
    checkRowJ qp l r 1 halfET vMinusOut coneV dAff sinD areaTight baQ hs ht hv hSum &&
    checkRowJ qp l r 2 halfET vMinusOut coneV dAff sinD areaTight baQ hs ht hv hSum

private def checkMaskRows (mask : Nat) (l r : Bool) (axS axT axV : AxisAff)
    (coneV stAff dAff sinD : Aff) (hs ht hv hSum : Int) : Nat → Bool
  | 0 => true
  | n + 1 =>
    checkMaskRows mask l r axS axT axV coneV stAff dAff sinD hs ht hv hSum n &&
    (if hn : n < 6 then
      if (mask &&& (1 <<< n)) == 0 then true
      else checkRow ⟨n, hn⟩ l r axS axT axV coneV stAff dAff sinD hs ht hv hSum
    else true)

private theorem checkMaskRows_spec (mask : Nat) (l r : Bool) (axS axT axV : AxisAff)
    (coneV stAff dAff sinD : Aff) (hs ht hv hSum : Int)
    (hok : checkMaskRows mask l r axS axT axV coneV stAff dAff sinD hs ht hv hSum 6 = true)
    (row : Fin 6) (hbit : (mask &&& (1 <<< row.val)) ≠ 0) :
    checkRow row l r axS axT axV coneV stAff dAff sinD hs ht hv hSum = true := by
  have go : ∀ m ≤ 6,
      checkMaskRows mask l r axS axT axV coneV stAff dAff sinD hs ht hv hSum m = true →
      ∀ rw : Fin 6, rw.val < m → (mask &&& (1 <<< rw.val)) ≠ 0 →
      checkRow rw l r axS axT axV coneV stAff dAff sinD hs ht hv hSum = true := by
    intro m hm htrue
    induction m with
    | zero => intro rw hrw; omega
    | succ k ih =>
      unfold checkMaskRows at htrue
      obtain ⟨hprev, hcur⟩ := Bool.and_eq_true_iff.mp htrue
      have hk6 : k < 6 := hm
      intro rw hrw hnz
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hrw) with hlt | heq
      · exact ih hk6.le hprev rw hlt hnz
      · simp only [hk6, ↓reduceDIte] at hcur
        have hbf : ((mask &&& (1 <<< k)) == 0) = false := beq_false_of_ne (by simpa [heq] using hnz)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hcur
        have hrw_eq : (⟨k, hk6⟩ : Fin 6) = rw := Fin.ext heq.symm
        rwa [hrw_eq] at hcur
  exact go 6 le_rfl hok row row.isLt hbit

@[no_expose] def qAffAccept (mask : Nat) (l r : Bool) (axS axT axV : AxisAff) : Bool :=
  if !(axS.ok && axT.ok && axV.ok && axS.x.ok && axT.x.ok && axV.x.ok &&
      axS.invX.ok && axT.invX.ok && axV.cone2.ok) then false
  else
    let both := l && r
    let hs := axS.hs; let ht := axT.hs; let hv := axV.hs
    let hSum := divCeilSC (hs + ht + hv)
    let xS := axS.x; let invXS := axS.invX
    let xT := embedT axT.x; let invXT := embedT axT.invX
    let coneV := embedV axV.cone2
    let xV := embedV axV.x
    let num0 := aSub (aAdd (aMul xS xS hs ht hv hSum) (aMul xT xT hs ht hv hSum)) (aConst (4 * lSC))
    let num :=
      if both then
        let vDiff := aSub xV (aConstQ (ofRatQ (47 / 20)))
        aAdd num0 (aMul vDiff vDiff hs ht hv hSum)
      else num0
    let den := aScaleQ (aMul xS xT hs ht hv hSum) ⟨2, 1⟩ hSum
    let cosChord := aMul num (aRecip den hs ht hv hSum) hs ht hv hSum
    let dChordRaw := aAcosTbl cosChord hs ht hv hSum
    let wLoOut := Lower.NativeKernel.Q.max (Lower.NativeKernel.Q.sub axV.qLo Lower.NativeKernel.Q.one)
      (Lower.NativeKernel.Q.max (Lower.NativeKernel.Q.sub axS.qLo Lower.NativeKernel.Q.one) (Lower.NativeKernel.Q.sub axT.qLo Lower.NativeKernel.Q.one))
    let wHiOut := Lower.NativeKernel.Q.add (Lower.NativeKernel.Q.min axS.qHi axT.qHi) Lower.NativeKernel.Q.one
    let sideOS := witnessSideAngle xS invXS axS.cone1 axS.qLo axS.qHi wLoOut wHiOut hs ht hv hSum
    let sideOT := witnessSideAngle xT invXT (embedT axT.cone1) axT.qLo axT.qHi wLoOut wHiOut hs ht hv hSum
    let dOuterRaw := aAdd sideOS sideOT
    let c82Lo := ofRatFloor (82 / 100)
    let c82Hi := ofRatCeil (82 / 100)
    let d82 := aConstQ (ofRatQ (82 / 100))
    let d0 := clamp082 c82Lo c82Hi d82 dChordRaw
    let d1 := clamp082 c82Lo c82Hi d82 dOuterRaw
    let dBest := if d1.hi < d0.hi then d1 else d0
    let dAff :=
      if both then
        let wLoIn := Lower.NativeKernel.Q.max (Lower.NativeKernel.Q.sub axS.qLo Lower.NativeKernel.Q.one)
          (Lower.NativeKernel.Q.sub axT.qLo Lower.NativeKernel.Q.one)
        let wHiIn : Lower.NativeKernel.Q := ⟨27, 20⟩
        let sideIS := witnessSideAngle xS invXS axS.cone1 axS.qLo axS.qHi wLoIn wHiIn hs ht hv hSum
        let sideIT := witnessSideAngle xT invXT (embedT axT.cone1) axT.qLo axT.qHi wLoIn wHiIn hs ht hv hSum
        let d2 := clamp082 c82Lo c82Hi d82 (aAdd sideIS sideIT)
        if d2.hi < dBest.hi then d2 else dBest
      else dBest
    let sinD := aSinTbl dAff hs ht hv hSum
    let stAff := aMul xS xT hs ht hv hSum
    if !(sinD.ok && stAff.ok) then false
    else checkMaskRows mask l r axS axT axV coneV stAff dAff sinD hs ht hv hSum 6

@[no_expose] def acceptAff (row : Fin 6) (l r : Bool) (S T V : Bounds) : Bool :=
  qAffAccept (1 <<< row.val) l r (mkAxisAff S) (mkAxisAff T) (mkAxisAff V)

private theorem eq_true_of_if_not_false {c r : Bool}
    (h : (if (!c) = true then false else r) = true) : c = true ∧ r = true := by
  cases c <;> simp_all

private theorem radial_difference {p w : Point} (r : sqDist p w ≤ 1) : |length p - length w| ≤ 1 := by
  have d : length (vsub p w) ≤ 1 := length_le_of_sq_le (show (0 : ℝ) ≤ 1 by norm_num)
    (by dsimp [sqDist] at r; dsimp [sqNorm, vsub]; linarith)
  have hp0 : length (vsub p (0, 0)) = length p := by dsimp [length, sqNorm, vsub]; simp only [sub_zero]
  have hw0 : length (vsub w (0, 0)) = length w := by dsimp [length, sqNorm, vsub]; simp only [sub_zero]
  have u := length_vsub_triangle p w (0, 0)
  have v := length_vsub_triangle w p (0, 0)
  rw [hp0, hw0] at u
  rw [hw0, hp0, length_vsub_swap w p] at v
  exact _root_.abs_le.mpr ⟨by linarith, by linarith⟩

private theorem qAffAccept_sound_aux (mask : Nat) (l r : Bool)
    {axS axT axV : AxisAff} {S T V : Bounds} {s t v δ : ℝ}
    (H : Scalar s t v δ (l && r))
    (haxS : AxisAffOk axS S s) (haxT : AxisAffOk axT T t) (haxV : AxisAffOk axV V v)
    (ok : qAffAccept mask l r axS axT axV = true)
    (row : Fin 6) (hbit : (mask &&& (1 <<< row.val)) ≠ 0) (j : Fin 3) :
    charge (rows row) l r s t v δ j ≤ ((rows row).limit (kind l r) : ℝ) := by
  unfold qAffAccept at ok
  obtain ⟨_, ok⟩ := eq_true_of_if_not_false ok
  rcases haxS with ⟨_, dqS0, dqS1, hqS_lo, hqS_hi, hhs_nn, hds, hxS, hSx, hinvS, hSi, hmS, hcS, hcS_o, hcone1S, hcone1S_o, _, _⟩
  rcases haxT with ⟨_, dqT0, dqT1, hqT_lo, hqT_hi, hht_nn, hdt, hxT, hTx, hinvT, hTi, hmT, hcT, hcT_o, hcone1T, hcone1T_o, _, _⟩
  rcases haxV with ⟨_, dqV0, dqV1, hqV_lo, hqV_hi, hhv_nn, hdv, hxV, hVx, _, _, hmV, _, _, _, _, hcone2V, hcone2V_o⟩
  set ds := s - (axS.x.c : ℝ) / (lSC : ℝ)
  set dt := t - (axT.x.c : ℝ) / (lSC : ℝ)
  set dv := v - (axV.x.c : ℝ) / (lSC : ℝ)
  set hs := axS.hs; set ht := axT.hs; set hv := axV.hs
  set hSum := divCeilSC (hs + ht + hv)
  have hd : DeltaOk hs ht hv ds dt dv := ⟨hhs_nn, hht_nn, hhv_nn, hds, hdt, hdv⟩
  have hh : ((hs + ht + hv : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ) := le_divCeilSC (hs + ht + hv)
  have hxS' := holds_toS (dt := dt) (dv := dv) hSx hxS
  have hinvS' := holds_toS (dt := dt) (dv := dv) hSi hinvS
  have hxT' := holds_toT (ds := ds) (dv := dv) hTx hxT
  have hinvT' := holds_toT (ds := ds) (dv := dv) hTi hinvT
  have hxV' := holds_toV (ds := ds) (dt := dt) hVx hxV
  have hcone1S' := holds_toS (dt := dt) (dv := dv) hcone1S_o hcone1S
  have hcone1T' := holds_toT (ds := ds) (dv := dv) hcone1T_o hcone1T
  have hcone2V' := holds_toV (ds := ds) (dt := dt) hcone2V_o hcone2V
  have hs1 : 1 < s := by linarith [H.low.1]
  have ht1 : 1 < t := by linarith [H.low.2]
  have hs_pos : 0 < s := by linarith
  have ht_pos : 0 < t := by linarith
  have hv_pos : 0 < v := by linarith [H.rim]
  have hPi : |δ| ≤ Real.pi := by linarith [H.step, Real.pi_gt_three]
  obtain ⟨p, z, o, wo, lp, lz, lo, dot_pz, sqp, sqz, sqo, hinside⟩ := H.witnesses
  have hangle_pz : Geometry.Basic.VectorAngle.angle p z = |δ| := by
    unfold Geometry.Basic.VectorAngle.angle
    rw [dot_pz, lp, lz, mul_div_cancel_left₀ _ (mul_pos hs_pos ht_pos).ne',
      ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hPi]
  set both := l && r
  set xS := axS.x; set invXS := axS.invX
  set xT := embedT axT.x; set invXT := embedT axT.invX
  set coneV := embedV axV.cone2
  set xV := embedV axV.x
  -- 1. Chord candidate
  set num0 := aSub (aAdd (aMul xS xS hs ht hv hSum) (aMul xT xT hs ht hv hSum)) (aConst (4 * lSC))
  set num := if both then let vDiff := aSub xV (aConstQ (ofRatQ (47 / 20))); aAdd num0 (aMul vDiff vDiff hs ht hv hSum) else num0
  set den := aScaleQ (aMul xS xT hs ht hv hSum) ⟨2, 1⟩ hSum
  set cosChord := aMul num (aRecip den hs ht hv hSum) hs ht hv hSum
  set dChordRaw := aAcosTbl cosChord hs ht hv hSum
  have hdChord_spec : dChordRaw.ok = true → ∃ v0, |δ| ≤ v0 ∧ dChordRaw.Holds ds dt dv v0 := by
    intro hdck
    have h4lsc : ((4 * lSC : Int) : ℝ) / lSC = 4 := by
      push_cast; field_simp [lSC_pos.ne']
    have hnum0 : num0.Holds ds dt dv (s ^ 2 + t ^ 2 - 4) := by
      have hss := aMul_holds hd hh hxS' hxS'
      have htt := aMul_holds hd hh hxT' hxT'
      have h4 := aConst_holds (4 * lSC) ds dt dv
      rw [h4lsc] at h4
      simpa only [num0, sq] using aSub_holds (aAdd_holds hss htt) h4
    set taxR : ℝ := if both then (v - 47 / 20) ^ 2 else 0
    have hnum : num.Holds ds dt dv (s ^ 2 + t ^ 2 - 4 + taxR) := by
      dsimp [num, taxR]
      split_ifs with hb
      · have hvDiff : (aSub xV (aConstQ (ofRatQ (47 / 20)))).Holds ds dt dv (v - 47 / 20) := by
          have hc := aConstQ_holds (ofRatQ_den (47 / 20)) ds dt dv
          rw [toRat_ofRatQ] at hc
          exact aSub_holds hxV' (by push_cast at hc; exact hc)
        have hvd2 := aMul_holds hd hh hvDiff hvDiff
        simpa only [sq] using aAdd_holds hnum0 hvd2
      · simpa using hnum0
    have hden : den.Holds ds dt dv (2 * (s * t)) := by
      have hst := aMul_holds hd hh hxS' hxT'
      have hsc := aScaleQ_holds hd hh hst (k := ⟨2, 1⟩)
      have h2 : (NativeBridge.toRat ⟨2, 1⟩ : ℝ) = 2 := by simp [NativeBridge.toRat]
      rwa [h2] at hsc
    have hcos : cosChord.Holds ds dt dv ((s ^ 2 + t ^ 2 - 4 + taxR) * (1 / (2 * (s * t)))) :=
      aMul_holds hd hh hnum (aRecip_holds hd hh hden)
    have hdac := aAcosTbl_holds hd hh hcos
    refine ⟨Real.arccos ((s ^ 2 + t ^ 2 - 4 + taxR) * (1 / (2 * (s * t)))), ?_, hdac⟩
    have hsqpz : sqDist p z = s ^ 2 + t ^ 2 - 2 * s * t * Real.cos δ := by
      rw [sqDist_eq, ← length_sq, ← length_sq, lp, lz, dot_pz]; ring
    have hsq_le : sqDist p z + taxR ≤ 4 := by
      dsimp [taxR]
      split_ifs with hb
      · have hi := (hinside hb).1
        linarith
      · have da : length (vsub p wo) ≤ 1 :=
          length_le_of_sq_le (by norm_num : (0 : ℝ) ≤ 1)
            (by dsimp [sqDist] at sqp; dsimp [sqNorm, vsub]; linarith)
        have db : length (vsub wo z) ≤ 1 := by
          have := length_le_of_sq_le (by norm_num : (0 : ℝ) ≤ 1)
            (by dsimp [sqDist] at sqz; dsimp [sqNorm, vsub]; linarith : sqNorm (vsub z wo) ≤ (1 : ℝ) ^ 2)
          rwa [length_vsub_swap] at this
        have tr := length_vsub_triangle p wo z
        have cc := pow_le_pow_left₀ (length_nonneg _) (show length (vsub p z) ≤ 2 by linarith) 2
        rw [length_sq] at cc
        change sqDist p z ≤ (2 : ℝ) ^ 2 at cc
        linarith
    have hcos_le : (s ^ 2 + t ^ 2 - 4 + taxR) * (1 / (2 * (s * t))) ≤ Real.cos δ := by
      rw [hsqpz] at hsq_le
      rw [mul_one_div, div_le_iff₀ (mul_pos (by norm_num) (mul_pos hs_pos ht_pos))]
      linarith
    have hcos_abs := Real.arccos_le_arccos hcos_le
    rwa [← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hPi] at hcos_abs
  -- 2. Outer witness candidate
  set wLoOut := Lower.NativeKernel.Q.max (Lower.NativeKernel.Q.sub axV.qLo Lower.NativeKernel.Q.one)
    (Lower.NativeKernel.Q.max (Lower.NativeKernel.Q.sub axS.qLo Lower.NativeKernel.Q.one) (Lower.NativeKernel.Q.sub axT.qLo Lower.NativeKernel.Q.one))
  set wHiOut := Lower.NativeKernel.Q.add (Lower.NativeKernel.Q.min axS.qHi axT.qHi) Lower.NativeKernel.Q.one
  set sideOS := witnessSideAngle xS invXS axS.cone1 axS.qLo axS.qHi wLoOut wHiOut hs ht hv hSum
  set sideOT := witnessSideAngle xT invXT (embedT axT.cone1) axT.qLo axT.qHi wLoOut wHiOut hs ht hv hSum
  set dOuterRaw := aAdd sideOS sideOT
  have hdOuter_spec : dOuterRaw.ok = true → ∃ v0, |δ| ≤ v0 ∧ dOuterRaw.Holds ds dt dv v0 := by
    intro hdo
    obtain ⟨hso, hto⟩ := Bool.and_eq_true_iff.mp hdo
    have dwLo : 0 < wLoOut.den := NativeIntervalBridge.max_den_pos (NativeBridge.sub_den_pos _ _)
      (NativeIntervalBridge.max_den_pos (NativeBridge.sub_den_pos _ _) (NativeBridge.sub_den_pos _ _))
    have dwHi : 0 < wHiOut.den := NativeBridge.add_den_pos _ _
    have hwo_pos : 0 < length wo := by
      have h := (_root_.abs_le.mp (radial_difference sqo)).2
      rw [lo] at h; linarith [H.rim]
    have hwo_B : (NativeBridge.toRat wLoOut : ℝ) ≤ length wo ∧ length wo ≤ (NativeBridge.toRat wHiOut : ℝ) := by
      have hp1 := (_root_.abs_le.mp (radial_difference sqp)).1
      have hp2 := (_root_.abs_le.mp (radial_difference sqp)).2
      have hz1 := (_root_.abs_le.mp (radial_difference sqz)).1
      have hz2 := (_root_.abs_le.mp (radial_difference sqz)).2
      have ho2 := (_root_.abs_le.mp (radial_difference sqo)).2
      rw [lp] at hp1 hp2; rw [lz] at hz1 hz2; rw [lo] at ho2
      dsimp [wLoOut, wHiOut]
      rw [NativeIntervalBridge.toRat_max (NativeBridge.sub_den_pos _ _)
          (NativeIntervalBridge.max_den_pos (NativeBridge.sub_den_pos _ _) (NativeBridge.sub_den_pos _ _)),
        NativeIntervalBridge.toRat_max (NativeBridge.sub_den_pos _ _) (NativeBridge.sub_den_pos _ _),
        NativeBridge.toRat_sub dqV0 (by decide), NativeBridge.toRat_sub dqS0 (by decide), NativeBridge.toRat_sub dqT0 (by decide),
        NativeBridge.toRat_add (NativeIntervalBridge.min_den_pos dqS1 dqT1) (by decide),
        NativeIntervalBridge.toRat_min dqS1 dqT1, NativeBridge.toRat_one]
      push_cast
      constructor
      · exact max_le (by linarith) (max_le (by linarith) (by linarith))
      · rcases min_choice (NativeBridge.toRat axS.qHi : ℝ) (NativeBridge.toRat axT.qHi : ℝ) with hm | hm <;> rw [hm]
        · linarith
        · linarith
    obtain ⟨α, hα0, hα1, hαd, hαH⟩ := witnessSideAngle_sound hd hh hxS' hinvS' hcone1S'
      ⟨dqS0, dqS1, dwLo, dwHi⟩ ⟨hqS_lo, hqS_hi⟩ hs1 hwo_pos hwo_B lp rfl sqp hso
    obtain ⟨β, hβ0, hβ1, hβd, hβH⟩ := witnessSideAngle_sound hd hh hxT' hinvT' hcone1T'
      ⟨dqT0, dqT1, dwLo, dwHi⟩ ⟨hqT_lo, hqT_hi⟩ ht1 hwo_pos hwo_B lz rfl sqz hto
    have hcap := Geometry.Rod.AngularWitness.cap_pair (lp.symm ▸ hs_pos) (lz.symm ▸ ht_pos) hwo_pos hα0 hα1 hβ0 hβ1 hαd hβd
    rw [hangle_pz] at hcap
    exact ⟨α + β, hcap, aAdd_holds hαH hβH⟩
  -- Clamp candidates `d0`, `d1`, and `d2` (when `both`)
  set c82Lo := ofRatFloor (82 / 100)
  set c82Hi := ofRatCeil (82 / 100)
  set d82 := aConstQ (ofRatQ (82 / 100))
  set d0 := clamp082 c82Lo c82Hi d82 dChordRaw
  set d1 := clamp082 c82Lo c82Hi d82 dOuterRaw
  set dBest := if d1.hi < d0.hi then d1 else d0
  have hd0_sp := clamp082_spec H.step (abs_nonneg δ) hdChord_spec
  have hd1_sp := clamp082_spec H.step (abs_nonneg δ) hdOuter_spec
  have hdBest_sp : dBest.ok = true ∧ 0 ≤ dBest.lo ∧ dBest.hi ≤ c82Hi ∧
      ∃ dVal, |δ| ≤ dVal ∧ dVal ≤ 1 ∧ dBest.Holds ds dt dv dVal := by
    dsimp [dBest]; split_ifs
    · exact hd1_sp
    · exact hd0_sp
  set dAff := if both then
    let wLoIn := Lower.NativeKernel.Q.max (Lower.NativeKernel.Q.sub axS.qLo Lower.NativeKernel.Q.one) (Lower.NativeKernel.Q.sub axT.qLo Lower.NativeKernel.Q.one)
    let wHiIn : Lower.NativeKernel.Q := ⟨27, 20⟩
    let sideIS := witnessSideAngle xS invXS axS.cone1 axS.qLo axS.qHi wLoIn wHiIn hs ht hv hSum
    let sideIT := witnessSideAngle xT invXT (embedT axT.cone1) axT.qLo axT.qHi wLoIn wHiIn hs ht hv hSum
    let d2 := clamp082 c82Lo c82Hi d82 (aAdd sideIS sideIT)
    if d2.hi < dBest.hi then d2 else dBest
  else dBest
  have hdAff_sp : dAff.ok = true ∧ 0 ≤ dAff.lo ∧ dAff.hi ≤ c82Hi ∧
      ∃ dVal, |δ| ≤ dVal ∧ dVal ≤ 1 ∧ dAff.Holds ds dt dv dVal := by
    dsimp [dAff]
    by_cases hb : both = true
    · simp only [hb, ↓reduceIte]
      obtain ⟨_, wi, hwi_pos, hwi_hi, sqpw, sqzw⟩ := hinside hb
      set wLoIn := Lower.NativeKernel.Q.max (Lower.NativeKernel.Q.sub axS.qLo Lower.NativeKernel.Q.one) (Lower.NativeKernel.Q.sub axT.qLo Lower.NativeKernel.Q.one)
      set wHiIn : Lower.NativeKernel.Q := ⟨27, 20⟩
      set sideIS := witnessSideAngle xS invXS axS.cone1 axS.qLo axS.qHi wLoIn wHiIn hs ht hv hSum
      set sideIT := witnessSideAngle xT invXT (embedT axT.cone1) axT.qLo axT.qHi wLoIn wHiIn hs ht hv hSum
      have hdInner_spec : (aAdd sideIS sideIT).ok = true → ∃ v0, |δ| ≤ v0 ∧ (aAdd sideIS sideIT).Holds ds dt dv v0 := by
        intro hdi
        obtain ⟨hsi, hti⟩ := Bool.and_eq_true_iff.mp hdi
        have dwLo : 0 < wLoIn.den := NativeIntervalBridge.max_den_pos (NativeBridge.sub_den_pos _ _) (NativeBridge.sub_den_pos _ _)
        have hwi_B : (NativeBridge.toRat wLoIn : ℝ) ≤ length wi ∧ length wi ≤ (NativeBridge.toRat wHiIn : ℝ) := by
          have hp2 := (_root_.abs_le.mp (radial_difference sqpw)).2
          have hz2 := (_root_.abs_le.mp (radial_difference sqzw)).2
          rw [lp] at hp2; rw [lz] at hz2
          dsimp [wLoIn, wHiIn]
          rw [NativeIntervalBridge.toRat_max (NativeBridge.sub_den_pos _ _) (NativeBridge.sub_den_pos _ _),
            NativeBridge.toRat_sub dqS0 (by decide), NativeBridge.toRat_sub dqT0 (by decide),
            NativeBridge.toRat_one]
          push_cast
          constructor
          · exact max_le (by linarith) (by linarith)
          · have h27 : (NativeBridge.toRat ⟨27, 20⟩ : ℝ) = 27 / 20 := by
              unfold NativeBridge.toRat; norm_num
            rw [h27]; linarith
        obtain ⟨α, hα0, hα1, hαd, hαH⟩ := witnessSideAngle_sound hd hh hxS' hinvS' hcone1S'
          ⟨dqS0, dqS1, dwLo, by decide⟩ ⟨hqS_lo, hqS_hi⟩ hs1 hwi_pos hwi_B lp rfl sqpw hsi
        obtain ⟨β, hβ0, hβ1, hβd, hβH⟩ := witnessSideAngle_sound hd hh hxT' hinvT' hcone1T'
          ⟨dqT0, dqT1, dwLo, by decide⟩ ⟨hqT_lo, hqT_hi⟩ ht1 hwi_pos hwi_B lz rfl sqzw hti
        have hcap := Geometry.Rod.AngularWitness.cap_pair (lp.symm ▸ hs_pos) (lz.symm ▸ ht_pos) hwi_pos hα0 hα1 hβ0 hβ1 hαd hβd
        rw [hangle_pz] at hcap
        exact ⟨α + β, hcap, aAdd_holds hαH hβH⟩
      have hd2_sp := clamp082_spec H.step (abs_nonneg δ) hdInner_spec
      split_ifs
      · exact hd2_sp
      · exact hdBest_sp
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact hdBest_sp
  rcases hdAff_sp with ⟨hdAff_ok, _, hdAff_c82, dVal, hδ_dVal, hdVal_le1, hdAff_H⟩
  set sinD := aSinTbl dAff hs ht hv hSum
  set stAff := aMul xS xT hs ht hv hSum
  change (if !(sinD.ok && stAff.ok) then false
    else checkMaskRows mask l r axS axT axV coneV stAff dAff sinD hs ht hv hSum 6) = true at ok
  obtain ⟨hs_true, ok⟩ := eq_true_of_if_not_false ok
  have hs_ok : sinD.ok = true ∧ stAff.ok = true := Bool.and_eq_true_iff.mp hs_true
  have hsinD : sinD.Holds ds dt dv (Real.sin dVal) := aSinTbl_holds hd hh hdAff_H
  have hstAff : stAff.Holds ds dt dv (s * t) := aMul_holds hd hh hxS' hxT'
  have hrow := checkMaskRows_spec mask l r axS axT axV coneV stAff dAff sinD hs ht hv hSum ok row hbit
  -- Now unpack `checkRow` and `checkRowJ` for `row` and `j`:
  unfold checkRow at hrow
  set qp := qAllPrices[row.val]'row.isLt
  set epS := if l then aAdd (axS.masses[row.val]'row.isLt) (aScaleQ axS.curve qp.lam hSum)
             else axS.masses[row.val]'row.isLt
  set epT0 := if r then aAdd (axT.masses[row.val]'row.isLt) (aScaleQ axT.curve qp.lam hSum)
              else axT.masses[row.val]'row.isLt
  set halfET := aScaleQ (aAdd epS (embedT epT0)) ⟨1, 2⟩ hSum
  set vMinusOut := aSub (embedV (axV.masses[row.val]'row.isLt)) (aConstQ qp.outer)
  set areaAff := aScaleQ stAff qp.areaQ hSum
  set areaTight := aTight areaAff hs ht hv
  change (if !(epS.ok && epT0.ok && halfET.ok && vMinusOut.ok && areaTight.ok) then false
    else let baQ : Lower.NativeKernel.Q := ⟨max 0 areaTight.hi, lSCNat⟩
      checkRowJ qp l r 0 halfET vMinusOut coneV dAff sinD areaTight baQ hs ht hv hSum &&
      checkRowJ qp l r 1 halfET vMinusOut coneV dAff sinD areaTight baQ hs ht hv hSum &&
      checkRowJ qp l r 2 halfET vMinusOut coneV dAff sinD areaTight baQ hs ht hv hSum) = true at hrow
  obtain ⟨h1, hrow⟩ := eq_true_of_if_not_false hrow
  have hpok : epS.ok = true ∧ epT0.ok = true ∧ halfET.ok = true ∧ vMinusOut.ok = true ∧ areaTight.ok = true := by
    simp only [Bool.and_eq_true] at h1
    exact ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
  have hqp_eq : qp = mkQPrices (rows row) := qAllPrices_get row
  obtain ⟨_,_,_,_,lp_row,_,_,eta_row,_,_,_,_,_⟩ := valid.2.2 row
  have hlamR : (NativeBridge.toRat qp.lam : ℝ) = ((rows row).lam : ℝ) := by
    rw [hqp_eq]; dsimp [mkQPrices]; exact toRat_ofRatQ _
  have dlam : 0 < qp.lam.den := by rw [hqp_eq]; dsimp [mkQPrices]; exact ofRatQ_den _
  have houtR : (NativeBridge.toRat qp.outer : ℝ) = ((rows row).outer : ℝ) := by
    rw [hqp_eq]; dsimp [mkQPrices]; exact toRat_ofRatQ _
  have dout : 0 < qp.outer.den := by rw [hqp_eq]; dsimp [mkQPrices]; exact ofRatQ_den _
  have hareaQR : (NativeBridge.toRat qp.areaQ : ℝ) = ((rows row).eta : ℝ) / 2 := by
    rw [hqp_eq]; dsimp [mkQPrices]; rw [toRat_ofRatQ]; push_cast; ring
  have dareaQ : 0 < qp.areaQ.den := by rw [hqp_eq]; dsimp [mkQPrices]; exact ofRatQ_den _
  have hepS_H : epS.Holds ds dt dv (markedMass (rows row) (l = true) s) := by
    have hmS' := holds_toS (dt := dt) (dv := dv) (hmS row).2 (hmS row).1
    have hcS' := holds_toS (dt := dt) (dv := dv) hcS_o hcS
    dsimp [epS, markedMass]
    cases l
    · simpa using hmS'
    · simp only [↓reduceIte]
      rw [← hlamR]
      exact aAdd_holds hmS' (aScaleQ_holds hd hh hcS')
  have hepT_H : (embedT epT0).Holds ds dt dv (markedMass (rows row) (r = true) t) := by
    have hmT' := hmT row
    dsimp [epT0, markedMass]
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact holds_toT hmT'.2 hmT'.1
    · simp only [↓reduceIte]
      have hS1 : OnlyS (aAdd (axT.masses[row.val]) (aScaleQ axT.curve qp.lam hSum)) :=
        onlyS_aAdd hmT'.2 (onlyS_aScaleQ hcT_o _ _)
      have hdT : DeltaOk ht 0 0 dt 0 0 := ⟨hht_nn, le_rfl, le_rfl, hdt, by simp, by simp⟩
      have hhT : ((ht + 0 + 0 : Int) : ℝ) / (lSC : ℝ) ≤ (hSum : ℝ) := by
        have : ((ht + 0 + 0 : Int) : ℝ) ≤ ((hs + ht + hv : Int) : ℝ) := by
          exact_mod_cast (by omega : ht + 0 + 0 ≤ hs + ht + hv)
        exact (div_le_div_of_nonneg_right this lSC_pos.le).trans hh
      have hH1 : (aAdd (axT.masses[row.val]) (aScaleQ axT.curve qp.lam hSum)).Holds dt 0 0
          (mass (rows row) t + ((rows row).lam : ℝ) * moving t) := by
        rw [← hlamR]
        exact aAdd_holds hmT'.1 (aScaleQ_holds hdT hhT hcT)
      exact holds_toT hS1 hH1
  have hhalfET : halfET.Holds ds dt dv ((markedMass (rows row) (l = true) s + markedMass (rows row) (r = true) t) / 2) := by
    have ha := aScaleQ_holds hd hh (aAdd_holds hepS_H hepT_H) (k := ⟨1, 2⟩)
    have hhalf : (NativeBridge.toRat ⟨1, 2⟩ : ℝ) = 1 / 2 := by
      unfold NativeBridge.toRat; norm_num
    rwa [hhalf, one_div_mul_eq_div] at ha
  have hvMinusOut : vMinusOut.Holds ds dt dv (mass (rows row) v - ((rows row).outer : ℝ)) := by
    have hmV' := holds_toV (ds := ds) (dt := dt) (hmV row).2 (hmV row).1
    have hcO := aConstQ_holds dout ds dt dv
    rw [houtR] at hcO
    exact aSub_holds hmV' hcO
  have hareaTight : areaTight.Holds ds dt dv (((rows row).eta : ℝ) / 2 * (s * t)) := by
    have ha := aScaleQ_holds hd hh hstAff (k := qp.areaQ)
    rw [hareaQR] at ha
    exact aTight_holds hd ha
  have hareaVal_nn : 0 ≤ ((rows row).eta : ℝ) / 2 * (s * t) :=
    mul_nonneg (div_nonneg (by exact_mod_cast eta_row.le) (by norm_num)) (mul_nonneg hs_pos.le ht_pos.le)
  set baQ : Lower.NativeKernel.Q := ⟨max 0 areaTight.hi, lSCNat⟩
  have harea_le_baQ : ((rows row).eta : ℝ) / 2 * (s * t) ≤ (NativeBridge.toRat baQ : ℝ) := by
    have hhi := (hareaTight hpok.2.2.2.2).2.1
    have hbaR : (NativeBridge.toRat baQ : ℝ) = ((max 0 areaTight.hi : Int) : ℝ) / lSC := by
      dsimp [baQ]; unfold NativeBridge.toRat; norm_num [lSC, lSCNat]
    rw [hbaR]
    exact hhi.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 0 areaTight.hi) lSC_pos.le)
  obtain ⟨hc01, hc2⟩ := Bool.and_eq_true_iff.mp hrow
  obtain ⟨hc0, hc1⟩ := Bool.and_eq_true_iff.mp hc01
  have hcj : checkRowJ qp l r j halfET vMinusOut coneV dAff sinD areaTight baQ hs ht hv hSum = true := by
    fin_cases j <;> assumption
  unfold checkRowJ at hcj
  set prem := qp.premium[j.val]'j.isLt
  set feeJ := aAdd halfET (aScaleQ (aAdd vMinusOut (aScaleQ coneV prem hSum)) ⟨1, j.val + 1⟩ hSum)
  set linQ := qp.linQ[j.val]'j.isLt
  set limFloor := qp.limFloor[(kind l r).val]'(kind l r).isLt
  set fwdRaw := aSub (aScaleQ dAff linQ hSum) (aMul areaTight sinD hs ht hv hSum)
  set fwdTight := aTight fwdRaw hs ht hv
  obtain ⟨hfwd_ok, hcj⟩ := eq_true_of_if_not_false hcj
  set fwd := if 0 ≤ fwdTight.lo then fwdTight else if fwdTight.hi ≤ 0 then aConst 0 else aBox 0 fwdTight.hi
  set fTotal := aTight (aAdd feeJ fwd) hs ht hv
  obtain ⟨hft_true, hcj⟩ := eq_true_of_if_not_false hcj
  obtain ⟨hft_ok, hft_hi⟩ := Bool.and_eq_true_iff.mp hft_true
  have hft_hi' : fTotal.hi ≤ limFloor := of_decide_eq_true hft_hi
  have hpremR : (NativeBridge.toRat prem : ℝ) = ((rows row).premium j : ℝ) := by
    dsimp [prem]; rw [hqp_eq, mkQPrices_premium]; exact toRat_ofRatQ _
  have dprem : 0 < prem.den := by dsimp [prem]; rw [hqp_eq, mkQPrices_premium]; exact ofRatQ_den _
  have hlinR : (NativeBridge.toRat linQ : ℝ) = ((rows row).g : ℝ) - ((rows row).premium j : ℝ) := by
    dsimp [linQ]; rw [hqp_eq, mkQPrices_linQ, toRat_ofRatQ]; push_cast; ring
  have dlin : 0 < linQ.den := by dsimp [linQ]; rw [hqp_eq, mkQPrices_linQ]; exact ofRatQ_den _
  have hlim_le : (limFloor : ℝ) / lSC ≤ ((rows row).limit (kind l r) : ℝ) := by
    dsimp [limFloor]; rw [hqp_eq, mkQPrices_limFloor]
    have hq := ofQFloor_le (ofRatQ_den ((rows row).limit (kind l r)))
    rwa [toRat_ofRatQ] at hq
  have hfee_H : feeJ.Holds ds dt dv
      ((markedMass (rows row) (l = true) s + markedMass (rows row) (r = true) t) / 2 +
       (mass (rows row) v + ((rows row).premium j : ℝ) * DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.cone v - ((rows row).outer : ℝ)) / (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult j : ℝ)) := by
    have hcp := aScaleQ_holds hd hh hcone2V' (k := prem)
    rw [hpremR] at hcp
    have hnum := aAdd_holds hvMinusOut hcp
    have hmdiv := aScaleQ_holds hd hh hnum (k := ⟨1, j.val + 1⟩)
    have hmult : (NativeBridge.toRat ⟨1, j.val + 1⟩ : ℝ) = 1 / (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult j : ℝ) := by
      unfold NativeBridge.toRat DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult; push_cast; ring
    rw [hmult, one_div_mul_eq_div] at hmdiv
    have hsum_eq : mass (rows row) v - ((rows row).outer : ℝ) + ((rows row).premium j : ℝ) * DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.cone v =
        mass (rows row) v + ((rows row).premium j : ℝ) * DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.cone v - ((rows row).outer : ℝ) := by ring
    rw [hsum_eq] at hmdiv
    exact aAdd_holds hhalfET hmdiv
  set feeVal := (markedMass (rows row) (l = true) s + markedMass (rows row) (r = true) t) / 2 +
    (mass (rows row) v + ((rows row).premium j : ℝ) * DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.cone v - ((rows row).outer : ℝ)) / (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.mult j : ℝ)
  set linVal := ((rows row).g : ℝ) - ((rows row).premium j : ℝ)
  set areaVal := ((rows row).eta : ℝ) / 2 * (s * t)
  change feeVal + linVal * δ - areaVal * Real.sin δ ≤ ((rows row).limit (kind l r) : ℝ)
  rcases le_total 0 δ with hpos | hneg
  · have hδ_d : δ ≤ dVal := (le_abs_self δ).trans hδ_dVal
    have hdVal_pi : dVal ≤ Real.pi := hdVal_le1.trans (by linarith [Real.pi_gt_three])
    have hfwd_ineq : linVal * δ - areaVal * Real.sin δ ≤ max 0 (linVal * dVal - areaVal * Real.sin dVal) := by
      rcases eq_or_lt_of_le (hpos.trans hδ_d) with hd0 | hd0
      · have hδ0 : δ = 0 := by linarith
        rw [hδ0]; simp
      · set w := δ / dVal
        have hw0 : 0 ≤ w := div_nonneg hpos hd0.le
        have hw1 : w ≤ 1 := (div_le_one hd0).mpr hδ_d
        have hconc := Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2 ⟨le_rfl, Real.pi_pos.le⟩ ⟨hd0.le, hdVal_pi⟩
          (sub_nonneg.mpr hw1) hw0 (sub_add_cancel 1 w)
        have hcomb : (1 - w) • (0 : ℝ) + w • dVal = δ := by
          change (1 - w) * 0 + w * dVal = δ
          dsimp [w]; field_simp [hd0.ne']; ring
        rw [hcomb] at hconc
        have hsin_w : w * Real.sin dVal ≤ Real.sin δ := by
          have : (1 - w) • Real.sin 0 + w • Real.sin dVal = w * Real.sin dVal := by
            change (1 - w) * Real.sin 0 + w * Real.sin dVal = w * Real.sin dVal
            simp
          linarith
        have h1 : linVal * δ - areaVal * Real.sin δ ≤ w * (linVal * dVal - areaVal * Real.sin dVal) := by
          have hlinw : linVal * δ = w * (linVal * dVal) := by dsimp [w]; field_simp [hd0.ne']
          have hareaw := mul_le_mul_of_nonneg_left hsin_w hareaVal_nn
          linarith
        have h2 : w * (linVal * dVal - areaVal * Real.sin dVal) ≤ max 0 (linVal * dVal - areaVal * Real.sin dVal) := by
          have := mul_le_mul_of_nonneg_left (le_max_right 0 (linVal * dVal - areaVal * Real.sin dVal)) hw0
          exact this.trans (mul_le_of_le_one_left (le_max_left _ _) hw1)
        exact h1.trans h2
    have hfwdT_H : fwdTight.Holds ds dt dv (linVal * dVal - areaVal * Real.sin dVal) := by
      have hsc := aScaleQ_holds hd hh hdAff_H (k := linQ)
      rw [hlinR] at hsc
      exact aTight_holds hd (aSub_holds hsc (aMul_holds hd hh hareaTight hsinD))
    have hfwd_H : fwd.Holds ds dt dv (max 0 (linVal * dVal - areaVal * Real.sin dVal)) := by
      obtain ⟨hflo, hfhi, _⟩ := hfwdT_H hfwd_ok
      dsimp [fwd]
      split_ifs with h1 h2
      · have hnn : 0 ≤ linVal * dVal - areaVal * Real.sin dVal :=
          (div_nonneg (by exact_mod_cast h1) lSC_pos.le).trans hflo
        rw [max_eq_right hnn]; exact hfwdT_H
      · have hnp : linVal * dVal - areaVal * Real.sin dVal ≤ 0 :=
          hfhi.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) lSC_pos.le)
        rw [max_eq_left hnp]; simpa using aConst_holds 0 ds dt dv
      · have hup : max 0 (linVal * dVal - areaVal * Real.sin dVal) ≤ (fwdTight.hi : ℝ) / lSC :=
          max_le (div_nonneg (by exact_mod_cast (not_le.mp h2).le) lSC_pos.le) hfhi
        exact aBox_holds (by simp) hup
    have htot := aTight_holds hd (aAdd_holds hfee_H hfwd_H) hft_ok
    have hsum_le : feeVal + max 0 (linVal * dVal - areaVal * Real.sin dVal) ≤ ((rows row).limit (kind l r) : ℝ) :=
      htot.2.1.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hft_hi') lSC_pos.le).trans hlim_le)
    linarith
  · have hδ_d : -δ ≤ dVal := by simpa only [abs_of_nonpos hneg] using hδ_dVal
    have hd0 : 0 ≤ dVal := (neg_nonneg.mpr hneg).trans hδ_d
    dsimp [linVal] at hlinR ⊢
    rw [← hlinR]
    rcases Bool.or_eq_true_iff.mp hcj with hbk | hbk0
    · exact checkBwd_sound _ hd hh hfee_H hareaTight hdAff_H (show 0 < lSCNat by decide) dlin
        hareaVal_nn harea_le_baQ hd0 hdVal_le1 hneg hδ_d hlim_le hbk
    · obtain ⟨_, hbk'⟩ := Bool.and_eq_true_iff.mp hbk0
      exact checkBwd_sound 0 hd hh hfee_H hareaTight hdAff_H (show 0 < lSCNat by decide) dlin
        hareaVal_nn harea_le_baQ hd0 hdVal_le1 hneg hδ_d hlim_le hbk'

theorem qAffAccept_sound (mask : Nat) (l r : Bool) {S T V : Bounds}
    {axS axT axV : AxisAff} {s t v δ : ℝ}
    (H : Scalar s t v δ (l && r)) (hs : Contains S s) (ht : Contains T t) (hv : Contains V v)
    (haxS : axS = mkAxisAff S) (haxT : axT = mkAxisAff T) (haxV : axV = mkAxisAff V)
    (ok : qAffAccept mask l r axS axT axV = true)
    (row : Fin 6) (hbit : (mask &&& (1 <<< row.val)) ≠ 0) (j : Fin 3) :
    charge (rows row) l r s t v δ j ≤ ((rows row).limit (kind l r) : ℝ) := by
  have hpre : axS.ok = true ∧ axT.ok = true ∧ axV.ok = true := by
    unfold qAffAccept at ok
    have h1 := (eq_true_of_if_not_false ok).1
    simp only [Bool.and_eq_true] at h1
    exact ⟨h1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2⟩
  subst haxS; subst haxT; subst haxV
  exact qAffAccept_sound_aux mask l r H (mkAxisAff_ok S hs hpre.1)
    (mkAxisAff_ok T ht hpre.2.1) (mkAxisAff_ok V hv hpre.2.2) ok row hbit j

theorem acceptAff_sound (row : Fin 6) (l r : Bool) {S T V : Bounds} {s t v δ : ℝ}
    (H : Scalar s t v δ (l && r)) (hs : Contains S s) (ht : Contains T t) (hv : Contains V v)
    (ok : acceptAff row l r S T V = true) (j : Fin 3) :
    charge (rows row) l r s t v δ j ≤ ((rows row).limit (kind l r) : ℝ) :=
  qAffAccept_sound (1 <<< row.val) l r H hs ht hv rfl rfl rfl ok row
    (by fin_cases row <;> decide) j

private theorem if_not_false_mono {c a b : Bool}
    (ha : (if (!c) = true then false else a) = true) (hab : a = true → b = true) :
    (if (!c) = true then false else b) = true := by
  cases c <;> simp_all

private theorem checkMaskRows_single (mask : Nat) (l r : Bool) (axS axT axV : AxisAff)
    (coneV stAff dAff sinD : Aff) (hs ht hv hSum : Int)
    (row : Fin 6) (hbit : (mask &&& (1 <<< row.val)) ≠ 0)
    (h : checkMaskRows mask l r axS axT axV coneV stAff dAff sinD hs ht hv hSum 6 = true) :
    checkMaskRows (1 <<< row.val) l r axS axT axV coneV stAff dAff sinD hs ht hv hSum 6 = true := by
  have hrow := checkMaskRows_spec mask l r axS axT axV coneV stAff dAff sinD hs ht hv hSum h row hbit
  have go : ∀ m ≤ 6,
      checkMaskRows (1 <<< row.val) l r axS axT axV coneV stAff dAff sinD hs ht hv hSum m = true := by
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      unfold checkMaskRows
      refine Bool.and_eq_true_iff.mpr ⟨ih (Nat.le_of_succ_le hm), ?_⟩
      have hk : k < 6 := hm
      simp only [hk, ↓reduceDIte]
      split_ifs with hz
      · rfl
      · have hne : ((1 <<< row.val) &&& (1 <<< k)) ≠ 0 := by simpa using hz
        have heq : k = row.val := by
          fin_cases row <;> interval_cases k <;> (first | rfl | exact absurd hne (by decide))
        have hrw : (⟨k, hk⟩ : Fin 6) = row := Fin.ext heq
        rwa [hrw]
  exact go 6 le_rfl

theorem qAffAccept_to_acceptAff {mask : Nat} {l r : Bool} {S T V : Bounds}
    (row : Fin 6) (hbit : (mask &&& (1 <<< row.val)) ≠ 0)
    (h : qAffAccept mask l r (mkAxisAff S) (mkAxisAff T) (mkAxisAff V) = true) :
    acceptAff row l r S T V = true := by
  unfold acceptAff
  unfold qAffAccept at h ⊢
  refine if_not_false_mono h (fun hb => ?_)
  dsimp only at hb ⊢
  exact if_not_false_mono hb (fun hm => checkMaskRows_single mask l r _ _ _ _ _ _ _ _ _ _ _ row hbit hm)

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Shared
