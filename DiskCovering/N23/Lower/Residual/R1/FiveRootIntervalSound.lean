module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.Exact.Interval.InverseTrigUpper

@[expose] public section

/-! Semantic interpretation of the small five-root expression checker.
The proof is independent of every generated interval and uses only the
maintained exact interval and rational trigonometric kernels. -/

namespace DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSound

open DiskCovering.Exact.Interval DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource
noncomputable section

def evaluate : Expression → ℝ → ℝ
  | .rat q, _ => q
  | .variable, x => x
  | .pi, _ => Real.pi
  | .add a b, x => evaluate a x+evaluate b x
  | .neg a, x => -evaluate a x
  | .mul a b, x => evaluate a x*evaluate b x
  | .div a b, x => evaluate a x/evaluate b x
  | .sq a, x => (evaluate a x)^2
  | .sqrt a, x => Real.sqrt (evaluate a x)
  | .asin a, x => Real.arcsin (evaluate a x)
  | .acos a, x => Real.arccos (evaluate a x)

theorem pi_contains : Contains DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource.piBounds Real.pi :=
  DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains

theorem addBounds_check (a b : Bounds) : CheckAdd a b (addBounds a b) :=
  ⟨le_rfl,le_rfl⟩

theorem negBounds_check (a : Bounds) : CheckNeg a (negBounds a) :=
  ⟨le_rfl,le_rfl⟩

theorem mulBounds_check (a b : Bounds) : CheckMul a b (mulBounds a b) := by
  simp only [CheckMul,mulBounds,min_le_iff,le_max_iff,le_refl,
    true_or,or_true,and_self]

theorem invBounds_check (a : Bounds) (ha : 0 < a.lo ∨ a.hi < 0) :
    CheckInv a (invBounds a) := ⟨ha,le_rfl,le_rfl⟩

theorem acos_upper {lower angle : ℚ} (hc : acosCheck lower angle = true)
    {x : ℝ} (hx : (lower : ℝ) ≤ x) : Real.arccos x ≤ (angle : ℝ) := by
  unfold acosCheck at hc
  split_ifs at hc with hlarge
  · have hl : (1 : ℝ) ≤ lower := by exact_mod_cast hlarge
    rw [Real.arccos_of_one_le (hl.trans hx)]
    exact_mod_cast (of_decide_eq_true hc : 0 ≤ angle)
  · obtain ⟨ha,hcos⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨ha0,hapi⟩ := of_decide_eq_true ha
    have ha0R : (0 : ℝ) ≤ angle := by exact_mod_cast ha0
    have hapiR : (angle : ℝ) ≤ DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource.piBounds.lo := by
      exact_mod_cast hapi
    have hp : (angle : ℝ) ≤ Real.pi := hapiR.trans pi_contains.1
    have hbound := (DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ hcos).2
    have hmono := Real.antitone_arccos (hbound.trans hx)
    rwa [Real.arccos_cos ha0R hp] at hmono

theorem range_sound (c : Certificate) (input : Bounds) {x : ℝ} :
    check input c = true → Contains input x →
      Contains (range input c) (evaluate (expression c) x) := by
  induction c with
  | rat q =>
      intro _ _
      exact DiskCovering.Exact.Interval.constant q
  | «variable» =>
      intro _ hx
      exact hx
  | pi =>
      intro _ _
      exact pi_contains
  | add a b ha hb =>
      intro hc hx
      obtain ⟨hca,hcb⟩ := Bool.and_eq_true_iff.mp hc
      exact DiskCovering.Exact.Interval.add (addBounds_check _ _) (ha hca hx) (hb hcb hx)
  | neg a ha =>
      intro hc hx
      exact DiskCovering.Exact.Interval.neg (negBounds_check _) (ha hc hx)
  | mul a b ha hb =>
      intro hc hx
      obtain ⟨hca,hcb⟩ := Bool.and_eq_true_iff.mp hc
      exact DiskCovering.Exact.Interval.mul (mulBounds_check _ _) (ha hca hx) (hb hcb hx)
  | div a b ha hb =>
      intro hc hx
      obtain ⟨hab,hden⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hca,hcb⟩ := Bool.and_eq_true_iff.mp hab
      have hbinv := DiskCovering.Exact.Interval.inv (invBounds_check _ (of_decide_eq_true hden)) (hb hcb hx)
      simpa only [expression,evaluate,range,div_eq_mul_inv] using
        DiskCovering.Exact.Interval.mul (mulBounds_check _ _) (ha hca hx) hbinv
  | sq a ha =>
      intro hc hx
      have h := ha hc hx
      simpa only [expression,evaluate,range,pow_two] using
        DiskCovering.Exact.Interval.mul (mulBounds_check _ _) h h
  | sqrt result a ha =>
      intro hc hx
      obtain ⟨hca,hroot⟩ := Bool.and_eq_true_iff.mp hc
      exact DiskCovering.Exact.Interval.sqrt (of_decide_eq_true hroot) (ha hca hx)
  | asin angle a ha =>
      intro hc hx
      obtain ⟨hac,hangle⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hca,hpositive⟩ := Bool.and_eq_true_iff.mp hac
      have h := ha hca hx
      have hlo : (0 : ℝ) ≤ (range input a).lo := by
        exact_mod_cast (of_decide_eq_true hpositive : 0 ≤ (range input a).lo)
      have hzero : 0 ≤ Real.arcsin (evaluate (expression a) x) := by
        simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin (hlo.trans h.1)
      simpa only [Contains,range,expression,evaluate,Rat.cast_zero] using
        And.intro hzero (DiskCovering.Exact.Interval.InverseTrigUpper.asin_sound hangle h.2)
  | acos angle a ha =>
      intro hc hx
      obtain ⟨hca,hangle⟩ := Bool.and_eq_true_iff.mp hc
      simpa only [Contains,range,expression,evaluate,Rat.cast_zero] using
        And.intro (Real.arccos_nonneg (evaluate (expression a) x))
          (acos_upper hangle (ha hca hx).1)

theorem expression_sound {input : Bounds} {expected : Expression} {c : Certificate}
    (hc : checkExpression input expected c = true) {x : ℝ} (hx : Contains input x) :
    Contains (range input c) (evaluate expected x) := by
  obtain ⟨hcheck,hexpression⟩ := Bool.and_eq_true_iff.mp hc
  have he : expression c = expected := of_decide_eq_true hexpression
  have h := range_sound c input hcheck hx
  rwa [he] at h

theorem checkList_sound {expected : Expression} {upper : ℚ}
    {inputs : List Bounds} {cs : List Certificate}
    (hc : checkList expected upper inputs cs = true)
    {input : Bounds} (hin : input ∈ inputs) {x : ℝ} (hx : Contains input x) :
    evaluate expected x ≤ (upper : ℝ) := by
  induction inputs generalizing cs with
  | nil => simp at hin
  | cons a inputs ih =>
      cases cs with
      | nil => simp only [checkList,Bool.false_eq_true] at hc
      | cons c cs =>
          obtain ⟨hhead,htail⟩ := Bool.and_eq_true_iff.mp hc
          obtain ⟨heval,hupper⟩ := Bool.and_eq_true_iff.mp hhead
          rcases List.mem_cons.mp hin with heq | hrest
          · subst input
            have h := (expression_sound heval hx).2
            have hu : ((range a c).hi : ℝ) ≤ upper := by
              exact_mod_cast (of_decide_eq_true hupper : (range a c).hi ≤ upper)
            exact h.trans hu
          · exact ih htail hrest

def alpha (t : ℝ) : ℝ := Real.arccos
  (((DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource.comparisonScale : ℝ)^2+t^2-1)/
    (2*(DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource.comparisonScale : ℝ)*t))

def near (s t : ℝ) : ℝ :=
  let u := (t-s)/2
  let m := s+u
  (2*(DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource.price : ℝ)*alpha t+
    Real.arcsin ((1+Real.sqrt (1-u^2))/m))/(2*Real.pi)

def far (s t : ℝ) : ℝ :=
  let l := t-1
  (4*(DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource.price : ℝ)*alpha t+
    Real.arccos ((l^2+(s^2-9))/(2*s*l))+
    Real.arcsin (1/l))/(2*Real.pi)

theorem evaluate_near (s : ℚ) (t : ℝ) :
    evaluate (nearExpression s) t = near (s : ℝ) t := by
  simp only [nearExpression,evaluate,near,alpha]
  push_cast
  simp only [sub_eq_add_neg,add_assoc]

theorem evaluate_far (s : ℚ) (t : ℝ) :
    evaluate (farExpression s) t = far (s : ℝ) t := by
  simp only [farExpression,evaluate,far,alpha]
  push_cast
  simp only [sub_eq_add_neg,add_assoc]

theorem near_upper {s : ℚ} {input : Bounds} {c : Certificate}
    (hc : checkExpression input (nearExpression s) c = true)
    {t : ℝ} (ht : Contains input t) :
    near (s : ℝ) t ≤ (range input c).hi := by
  have h := (expression_sound hc ht).2
  rwa [evaluate_near] at h

theorem far_upper {s : ℚ} {input : Bounds} {c : Certificate}
    (hc : checkExpression input (farExpression s) c = true)
    {t : ℝ} (ht : Contains input t) :
    far (s : ℝ) t ≤ (range input c).hi := by
  have h := (expression_sound hc ht).2
  rwa [evaluate_far] at h

end
end DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSound
