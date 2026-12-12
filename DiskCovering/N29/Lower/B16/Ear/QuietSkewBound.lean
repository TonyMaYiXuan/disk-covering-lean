module

public import DiskCovering.N29.Lower.B16.Ear.QuietEnvelope
public import DiskCovering.N29.Lower.Classification.AnnularChordBand

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
open DiskCovering.N29.Lower.Classification (rationalSinFast sinRadianBounds_eq_integer)
open Exact.Interval Geometry.Circle.HarmonicCapTree
noncomputable section
def narrow (s : ℚ) : ℕ→ℚ→ℚ→ℚ
  | 0,l,_=>l
  | k+1,l,u=>let m:=(l+u)/2
    if (Exact.Interval.RationalTrig.sinRadianBounds m).2≤s then narrow s k m u else narrow s k l m

def angleFloor (s : ℚ) :=
  let x:=narrow s 14 (-157/100) (157/100)
  if -157/100≤x ∧ x≤157/100 ∧ (Exact.Interval.RationalTrig.sinRadianBounds x).2≤s then x else -top

private inductive AngleTable where
  | leaf (lo : ℚ)
  | cut (upper : ℚ) (left right : Thunk AngleTable)

private def angleTable : Nat → ℚ → ℚ → AngleTable
  | 0, lo, _ => .leaf lo
  | k+1, lo, hi =>
    let mid := (lo+hi)/2
    .cut (rationalSinFast mid).2
      ⟨fun _ => angleTable k lo mid⟩ ⟨fun _ => angleTable k mid hi⟩

private def findAngle (s : ℚ) : Nat → AngleTable → ℚ
  | _, .leaf lo => lo
  | 0, .cut _ _ _ => 0
  | k+1, .cut upper left right =>
    if upper ≤ s then findAngle s k right.get else findAngle s k left.get

private theorem findAngle_eq (s : ℚ) (k : Nat) (lo hi : ℚ) :
    findAngle s k (angleTable k lo hi) = narrow s k lo hi := by
  induction k generalizing lo hi with
  | zero => rfl
  | succ k ih =>
    simp only [angleTable, findAngle, narrow, ←sinRadianBounds_eq_integer]
    split <;> apply ih

/-- The same dyadic angle probes are used in every cell of the quiet grid. -/
@[noinline] private def angleTable14 := angleTable 14 (-157/100) (157/100)

@[no_expose] def angleFloorCached (s : ℚ) :=
  let x := findAngle s 14 angleTable14
  if -157/100≤x ∧ x≤157/100 ∧ (rationalSinFast x).2≤s then x else -top

@[csimp] theorem angleFloor_eq_cached : angleFloor = angleFloorCached := by
  funext s
  simp only [angleFloor, angleFloorCached, angleTable14, findAngle_eq, sinRadianBounds_eq_integer]

theorem angle_floor {s : ℚ} {t : ℝ} (mem : t∈Set.Icc (-(Real.pi/2)) (Real.pi/2))
    (lower : (s:ℝ)≤Real.sin t) : (angleFloor s:ℝ)≤t := by
  unfold angleFloor
  dsimp only
  split
  · rename_i g
    let x:=narrow s 14 (-157/100) (157/100)
    have ends : -(157/100:ℚ)≤x ∧ x≤157/100 ∧ (Exact.Interval.RationalTrig.sinRadianBounds x).2≤s:= by simpa only [neg_div, x] using g
    have lo : -(157/100:ℝ) ≤ (x:ℝ) := by
      simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 ends.1
    have hi : (x:ℝ) ≤ 157/100 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 ends.2.1
    have ok:= (Exact.Interval.RationalTrig.sinRadian_enclosed x (abs_le.mpr ⟨by linarith only [ends.1],by linarith only [ends.2.1]⟩)).2
    have lt :(x:ℝ)≤Real.pi/2:=by linarith only [Real.pi_gt_d6,hi]
    have gt :-(Real.pi/2)≤(x:ℝ):=by linarith only [Real.pi_gt_d6,lo]
    have num : ((Exact.Interval.RationalTrig.sinRadianBounds x).2:ℝ)≤s:=by exact_mod_cast ends.2.2
    have comp:=Real.arcsin_le_arcsin (ok.trans (num.trans lower))
    rwa [Real.arcsin_sin gt lt,Real.arcsin_sin mem.1 mem.2] at comp
  · norm_num [top];linarith only [mem.1,Real.pi_lt_d6]

def num (V W T : Bounds) := min (W.lo-V.hi) ((W.lo-V.hi)*(1-T.hi^2/8))
def divisor (x dl du : ℚ) := if x≤0 then dl else du
def sinFloor (V W T : Bounds) (dl du : ℚ) :=
  let x:=num V W T;let a:=divisor x dl du
  if 0<a then x/a else -1

theorem sine_floor {V W T : Bounds} {dl du : ℚ} {v w δ d t : ℝ}
    (sv : Contains V v) (sw : Contains W w) (st : Contains T δ) (dom : 0≤δ ∧ T.hi≤1)
    (dp : 0<d) (lo : (dl:ℝ)≤d) (hi : d≤(du:ℝ))
    (eq : d*Real.sin t=(w-v)*Real.cos (δ/2)) : (sinFloor V W T dl du:ℝ)≤Real.sin t := by
  have T0:=dom.1.trans st.2
  have Th : (T.hi:ℝ)≤1:=by exact_mod_cast dom.2
  have cs : 1-(T.hi:ℝ)^2/8≤Real.cos (δ/2):=by
    nlinarith only [Real.one_sub_sq_div_two_le_cos (x:=δ/2),pow_le_pow_left₀ dom.1 st.2 2]
  have positive : 0≤Real.cos (δ/2):=by
    have :=pow_le_pow_left₀ T0 Th 2;nlinarith only [cs,this]
  have gap : (W.lo:ℝ)-V.hi≤w-v:=by linarith only [sw.1,sv.2]
  have mn : (num V W T:ℝ)≤(w-v)*Real.cos (δ/2):=by
    apply le_trans _ (mul_le_mul_of_nonneg_right gap positive)
    unfold num;push_cast;by_cases sig:0≤(W.lo:ℝ)-V.hi
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left cs sig)
    · have s:=mul_le_mul_of_nonpos_left (Real.cos_le_one (δ/2)) (le_of_not_ge sig)
      simpa only [mul_one] using (min_le_left ((W.lo:ℝ)-V.hi) (((W.lo:ℝ)-V.hi)*(1-(T.hi:ℝ)^2/8))).trans (by simpa only [mul_one] using s)
  let x:=num V W T;let a:=divisor x dl du
  change ((if 0<a then x/a else -1:ℚ):ℝ)≤Real.sin t
  by_cases good : 0<a
  · rw [ite_eq_left good,Rat.cast_div]
    have ap:0<(a:ℝ):=by exact_mod_cast good
    have prod:(x:ℝ)≤d*Real.sin t:=mn.trans_eq eq.symm
    have prev:(x:ℝ)/d≤Real.sin t:=(div_le_iff₀ dp).mpr (by linarith only [prod])
    apply le_trans _ prev
    rw [div_le_div_iff₀ ap dp]
    by_cases neg : x≤0
    · have ax : a=dl:=ite_eq_left neg
      rw [ax];exact mul_le_mul_of_nonpos_left lo (by exact_mod_cast neg)
    · have ax : a=du:=ite_eq_right neg
      rw [ax];exact mul_le_mul_of_nonneg_left hi (by exact_mod_cast (le_of_not_ge neg))
  · rw [ite_eq_right good];simpa using Real.neg_one_le_sin t

def loss (z h : ℚ) := if z≤0 then h*top else
  min (h*top) (max ((288/529:ℚ)*h^2/z)
    (max (h/2-11*z/100) (h*top+(57/800-29*top/80)*z)))

theorem loss_sound {z h : ℚ} {L : ℝ} (_dl : 0<L) (hz : (z:ℝ)≤L^2) :
    skewAllowance (L^2) h≤(loss z h:ℝ) := by
  by_cases zero : z≤0
  · rw [loss,ite_eq_left zero,Rat.cast_mul];exact min_le_left _ _
  · rw [loss,ite_eq_right zero];push_cast
    apply min_le_min le_rfl;apply max_le_max
    · have zp:0<(z:ℝ):=by exact_mod_cast (lt_of_not_ge zero)
      exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg _)) zp hz
    · unfold top
      rw [add_max];push_cast;apply max_le_max
      · nlinarith only [hz]
      · nlinarith only [hz]
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
