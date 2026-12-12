module

public import DiskCovering.N29.Lower.Candidate.FlowRootPolarData
public import DiskCovering.N29.Lower.Candidate.FlowBlockData
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.N29.Lower.Candidate.FlowRootPolarData
meta import DiskCovering.N29.Lower.Candidate.FlowBlockData
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

/-! Continuous semantics of the two real Chebyshev polar tables. Every
one of the 729 signed inputs is tied to its actual table address. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot.Polar
open DiskCovering.N29.Lower.Candidate.FlowBlockData Exact.Interval Set
open scoped BigOperators

abbrev Span := Fin 2
abbrev Sign := Fin 3
abbrev Pattern := Fin 6 → Sign

def eps : ℚ := 1/10^16
def scale : ℚ := 10^13
def width (s : Span) : ℚ := (17*(71150021/10^9:ℚ)-1)*(s.val+1)
def radiusQ (s : Span) : ℚ := Exact.Interval.RationalTrig.piApprox*width s
def epsWord (s : Span) (k : Fin 3) : ℚ :=
  ((errorWords.decode.getD #[]).getD (3*s.val+k.val) 0:ℚ)/2^384

def phaseWord (i : Fin 47) (j : Fin 5) : Int :=
  (phaseWords.decode.getD #[]).getD (5*i.val+j.val) 0
def turn (i : Fin 47) := (phaseWord i 0:ℚ)/(2*10^9)
def phaseBounds (i : Fin 47) (sine : Bool) : Bounds :=
  let p : Fin 5 := if sine then 1 else 3
  let q : Fin 5 := if sine then 2 else 4
  ⟨(phaseWord i p:ℚ)/2^384-eps,(phaseWord i q:ℚ)/2^384+eps⟩
def signed (i : Sign) : Int := ![0,1,-1] i
def code (i : Sign) : Nat := ![0,1,7] i
def address (p : Pattern) : Nat := ∑ i, code (p i)
def signedMoment (p : Pattern) (k : Fin 7) : ℚ :=
  (∑ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard k.val, ∏ j ∈ S, (signed (p j):ℚ)) /
    (Nat.choose 6 k.val:ℚ)
def moment (a : Nat) (k : Fin 7) : ℚ :=
  (∑ j : Fin 7, if j.val≤k.val then
    (-1:ℚ)^j.val*Nat.choose (a/7) j.val*Nat.choose (a%7) (k.val-j.val) else 0) /
    (Nat.choose 6 k.val:ℚ)
def lowerPolar (s : Span) (sine : Bool) (a : Nat) : ℚ :=
  ∑ k : Fin 7, low sine (radiusQ s) k*moment a k
def table (s : Span) (sine : Bool) (a : Nat) : ℚ :=
  ((polarWords.decode.getD #[]).getD (2*(43*s.val+a)+(if sine then 1 else 0)) 0:ℚ)/scale
def discarded (s : Span) (sine : Bool) : ℚ := ∑ i : Fin 6, |high sine (radiusQ s) i|
def taylorRest (s : Span) : ℚ := |radiusQ s|^13/6227020800

def Fields : Prop :=
  (∀ p : Pattern, address p < 43 ∧ address p/7+address p%7 ≤ 6 ∧
    ∀ k, signedMoment p k = moment (address p) k) ∧
  (∀ (s : Span) (b : Bool) (k : Fin 43), k.val/7+k.val%7 ≤ 6 →
    |lowerPolar s b k.val - table s b k.val| ≤ 1/scale) ∧
  (∀ s : Span, 0 ≤ width s ∧ width s ≤ 1 ∧
    discarded s false ≤ epsWord s 0+eps ∧ discarded s true ≤ epsWord s 1+eps ∧
    taylorRest s ≤ epsWord s 2+eps) ∧
  (∀ i : Fin 47, Exact.Interval.RationalTrig.checkSinTurn (turn i) (phaseBounds i true).lo (phaseBounds i true).hi=true ∧
    Exact.Interval.RationalTrig.checkCosTurn (turn i) (phaseBounds i false).lo (phaseBounds i false).hi=true)
instance : Decidable Fields := by unfold Fields; infer_instance
theorem actual_fields : decide Fields=true := by native_decide

theorem phases_real (i : Fin 47) :
    Contains (phaseBounds i true) (Real.sin (2*Real.pi*(turn i:ℝ))) ∧
    Contains (phaseBounds i false) (Real.cos (2*Real.pi*(turn i:ℝ))) := by
  have h := (of_decide_eq_true actual_fields : Fields).2.2.2 i
  exact ⟨Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h.1,Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ h.2⟩

theorem address_valid (p : Pattern) : address p < 43 ∧ address p/7+address p%7 ≤ 6 :=
  let h := (of_decide_eq_true actual_fields : Fields).1 p
  ⟨h.1,h.2.1⟩

theorem polar_eq (s : Span) (sine : Bool) (p : Pattern) :
    Energy.Simplex.QuarticSimplex.polar (fun a : Sign => (signed a : ℝ)) (low sine (radiusQ s:ℝ)) p =
      (lowerPolar s sine (address p):ℝ) := by
  have hm := ((of_decide_eq_true actual_fields : Fields).1 p).2.2
  unfold Energy.Simplex.QuarticSimplex.polar lowerPolar
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  rw [← hm k]
  unfold signedMoment Energy.Simplex.QuarticSimplex.monomial
  push_cast
  rw [← low_cast sine (radiusQ s) k]
  ring

theorem signedPolars (s : Span) (sine : Bool) (p : Pattern) :
    |Energy.Simplex.QuarticSimplex.polar (fun a : Sign => (signed a : ℝ)) (low sine (radiusQ s:ℝ)) p -
      (table s sine (address p):ℝ)| ≤ 1/(scale:ℝ) := by
  have hf : Fields := of_decide_eq_true actual_fields
  obtain ⟨ha,hc,hm⟩ := hf.1 p
  have hh := hf.2.1 s sine ⟨address p,ha⟩ hc
  rw [polar_eq]
  exact_mod_cast hh

private theorem cheb_cos (t : ℝ) (n : ℕ) : cheb (Real.cos t) n = Real.cos ((n:ℝ)*t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n h h' =>
    rw [cheb,h,h']
    have he := Real.two_mul_cos_mul_cos (((n:ℝ)+1)*t) t
    rw [show ((n:ℝ)+1)*t-t=(n:ℝ)*t by ring,
      show ((n:ℝ)+1)*t+t=((n:ℝ)+2)*t by ring] at he
    push_cast
    nlinarith only [he]

private theorem cheb_unit {z : ℝ} (hz : |z|≤1) (n : ℕ) : |cheb z n|≤1 := by
  have h := abs_le.mp hz
  rw [← Real.cos_arccos h.1 h.2,cheb_cos]
  exact Real.abs_cos_le_one _

noncomputable def lowEval (s : Span) (b : Bool) (z : ℝ) :=
  ∑ i : Fin 7, low b (radiusQ s:ℝ) i*z^i.val

private theorem tail_bound (s : Span) (b : Bool) {z : ℝ} (hz : |z|≤1) :
    |full b ((radiusQ s:ℝ)*z)-lowEval s b z| ≤ (discarded s b : ℝ) := by
  rw [full_split]
  unfold lowEval discarded
  rw [add_sub_cancel_left]
  push_cast
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, ← high_cast b (radiusQ s) i]
  exact mul_le_of_le_one_right (abs_nonneg _) (cheb_unit hz _)

private theorem full_taylor (c u : ℝ) :
    |Real.cos (c+u)-(Real.cos c*full false u-Real.sin c*full true u)| ≤ |u|^13/6227020800 := by
  by_cases hz : u=0
  · simp [hz,full]
  have hn : c ≠ c+u := fun h => hz (by linarith)
  obtain ⟨a,_,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f:=Real.cos) (n:=12) hn Real.contDiff_cos.contDiffOn
  have hd (j : ℕ) : iteratedDerivWithin j Real.cos (uIcc c (c+u)) c = iteratedDeriv j Real.cos c :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hn) Real.contDiff_cos.contDiffAt left_mem_uIcc
  have hp : taylorWithinEval Real.cos 12 (uIcc c (c+u)) c (c+u) =
      Real.cos c*full false u-Real.sin c*full true u := by
    rw [show 12=11+1 from rfl,taylorWithinEval_succ,
      show 11=10+1 from rfl,taylorWithinEval_succ,
      show 10=9+1 from rfl,taylorWithinEval_succ,
      show 9=8+1 from rfl,taylorWithinEval_succ,
      show 8=7+1 from rfl,taylorWithinEval_succ,
      show 7=6+1 from rfl,taylorWithinEval_succ,
      show 6=5+1 from rfl,taylorWithinEval_succ,
      show 5=4+1 from rfl,taylorWithinEval_succ,
      show 4=3+1 from rfl,taylorWithinEval_succ,
      show 3=2+1 from rfl,taylorWithinEval_succ,
      show 2=1+1 from rfl,taylorWithinEval_succ,
      show 1=0+1 from rfl,taylorWithinEval_succ,taylor_within_zero_eval]
    simp only [hd]
    norm_num [iteratedDeriv_succ,Real.deriv_cos,Real.deriv_sin,deriv_neg,full,Nat.factorial]; ring
  rw [hp,show c+u-c=u by ring] at h
  have h13 : iteratedDeriv 13 Real.cos a = -Real.sin a := by
    norm_num [iteratedDeriv_succ,Real.deriv_cos,Real.deriv_sin,deriv_neg]
  rw [h,h13,abs_div,abs_mul,abs_neg,abs_pow]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one a)) (by norm_num)

/-- Uniform lower and upper error of the *same* degree-six polynomial on the
entire normalized interval. Both the signed Chebyshev tails and the Taylor
remainder come from the source error rows. -/
theorem centered_error (s : Span) (c z : ℝ) (hz : |z|≤1) :
    |Real.cos (c+Real.pi*(width s:ℝ)*z)-
      (Real.cos c*lowEval s false z-Real.sin c*lowEval s true z)| ≤
        |Real.cos c| * ((epsWord s 0:ℝ)+(eps:ℝ)) +
        |Real.sin c| * ((epsWord s 1:ℝ)+(eps:ℝ)) + (epsWord s 2:ℝ) + 2*(eps:ℝ) := by
  let u := (radiusQ s:ℝ)*z
  have widths := (of_decide_eq_true actual_fields : Fields).2.2.1 s
  have hw : |(width s:ℝ)| ≤ 1 := abs_le.mpr ⟨by exact_mod_cast (by linarith [widths.1] : -(1:ℚ) ≤ width s),
    by exact_mod_cast widths.2.1⟩
  have hi : |Real.pi-(Exact.Interval.RationalTrig.piApprox:ℝ)| ≤ (eps:ℝ) := by
    rw [_root_.abs_le]; constructor <;> norm_num [eps,Exact.Interval.RationalTrig.piApprox] <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
  have lip := Real.abs_cos_sub_cos_le (c+Real.pi*(width s:ℝ)*z) (c+u)
  have harg : (c+Real.pi*(width s:ℝ)*z)-(c+u) = (Real.pi-(Exact.Interval.RationalTrig.piApprox:ℝ))*(width s:ℝ)*z := by
    dsimp [u,radiusQ]; push_cast; ring
  rw [harg,abs_mul,abs_mul] at lip
  have hl := lip.trans ((mul_le_of_le_one_right (by positivity) hz).trans
    ((mul_le_of_le_one_right (abs_nonneg _) hw).trans hi))
  have hT := full_taylor c u
  have hu : |u| ≤ |(radiusQ s:ℝ)| := by
    dsimp [u]; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz
  have hrest : |u|^13/6227020800 ≤ (taylorRest s:ℝ) := by
    unfold taylorRest; push_cast; gcongr
  have ht := hT.trans hrest
  have tc := tail_bound s false hz
  have ts := tail_bound s true hz
  have ec : (discarded s false:ℝ) ≤ (epsWord s 0:ℝ)+(eps:ℝ) := by exact_mod_cast widths.2.2.1
  have es : (discarded s true:ℝ) ≤ (epsWord s 1:ℝ)+(eps:ℝ) := by exact_mod_cast widths.2.2.2.1
  have er : (taylorRest s:ℝ) ≤ (epsWord s 2:ℝ)+(eps:ℝ) := by exact_mod_cast widths.2.2.2.2
  have x := mul_le_mul_of_nonneg_left (tc.trans ec) (abs_nonneg (Real.cos c))
  have y := mul_le_mul_of_nonneg_left (ts.trans es) (abs_nonneg (Real.sin c))
  rw [← abs_mul] at x y
  apply abs_le.mpr
  have ht' := abs_le.mp (ht.trans er)
  have hx := abs_le.mp x
  have hy := abs_le.mp y
  have hl' := abs_le.mp hl
  change |Real.cos (c+Real.pi*(width s:ℝ)*z)-Real.cos (c+u)| ≤ _ at hl
  change |Real.cos c*(full false u-lowEval s false z)| ≤ _ at x
  change |Real.sin c*(full true u-lowEval s true z)| ≤ _ at y
  obtain ⟨xl,xu⟩ := abs_le.mp x
  obtain ⟨yl,yu⟩ := abs_le.mp y
  constructor <;> nlinarith only [hl'.1,hl'.2,ht'.1,ht'.2,xl,xu,yl,yu]

end DiskCovering.N29.Lower.Candidate.FlowRoot.Polar
