module

public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Interval.IntervalRounded
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.Energy.Analytic.SegmentConvexity

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleRange
open Exact.Interval Set

inductive Tree where
  | amp | middle | left | right
  | branch (first last : Tree)
  deriving Inhabited

def cosBox (x : ℚ) : Bounds :=
  let (l,h):=Exact.Interval.RationalTrig.cosRadianBounds x
  Exact.Interval.Rounded.outward (2^26) ⟨l,h⟩
def sinBox (x : ℚ) : Bounds :=
  let (l,h):=Exact.Interval.RationalTrig.sinRadianBounds x
  Exact.Interval.Rounded.outward (2^26) ⟨l,h⟩
def evalBox (c s x : ℚ) : Bounds :=addBounds (scaleBounds (cosBox x) c) (scaleBounds (sinBox x) s)
noncomputable def eval (c s x : ℝ):=Real.cos x*c+Real.sin x*s
def check (c s e l h : ℚ) : Tree→Bool
  | .amp=>decide (e≤0 ∧ c*c+s*s≤e*e)
  | .middle=>let m:=(l+h)/2;decide (e≤(evalBox c s m).lo-(|c|+|s|)*((h-l)/2))
  | .left=>let m:=(l+h)/2;decide (e≤(evalBox c s l).lo ∧ (|c|+|s|)*((h-l)/2)≤(evalBox s (-c) m).lo)
  | .right=>let m:=(l+h)/2;decide (e≤(evalBox c s h).lo ∧ (evalBox s (-c) m).hi≤-(|c|+|s|)*((h-l)/2))
  | .branch a b=>check c s e l ((l+h)/2) a && check c s e ((l+h)/2) h b

theorem value_mem (c s x : ℚ) (valid : |x|≤7) : Contains (evalBox c s x) (eval c s x):=by
  apply addBounds_contains
  · apply scaleBounds_contains;apply Exact.Interval.Rounded.outward_contains
    exact Exact.Interval.RationalTrig.cosRadian_enclosed x valid
  · apply scaleBounds_contains;apply Exact.Interval.Rounded.outward_contains
    exact Exact.Interval.RationalTrig.sinRadian_enclosed x valid

private theorem derivative (c s x : ℝ) : HasDerivAt (eval c s) (eval s (-c) x) x:=by
  convert ((Real.hasDerivAt_cos x).mul_const c).add ((Real.hasDerivAt_sin x).mul_const s) using 1
  · funext y
    simp [eval, mul_comm]
  · simp [eval, add_comm, mul_comm]

private theorem lipschitz (c s x y : ℝ) :
    |eval c s x-eval c s y|≤(|c|+|s|)*|x-y|:=by
  have eq : eval c s x-eval c s y=c*(Real.cos x-Real.cos y)+s*(Real.sin x-Real.sin y):=by unfold eval;ring
  rw [eq,add_mul]
  apply (abs_add_le _ _).trans
  simpa only [abs_mul] using add_le_add
    (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le x y) (abs_nonneg c))
    (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le x y) (abs_nonneg s))

theorem sound (c s e : ℚ) (t : Tree) (l h : ℚ) (valid : -7≤l ∧ l≤h ∧ h≤7)
    (ok : check c s e l h t=true) {x : ℝ} (hx : x∈Icc (l:ℝ) h) : (e:ℝ)≤eval c s x:=by
  have span (l h : ℚ) (valid : -7 ≤ l ∧ l ≤ h ∧ h ≤ 7) (A B : ℚ) (u : ℝ)
      (hu : u ∈ Icc (l:ℝ) h) :
      let m := (l+h)/2
      (((evalBox A B m).lo-(|A|+|B|)*((h-l)/2):ℚ):ℝ) ≤ eval A B u ∧
      eval A B u ≤ (((evalBox A B m).hi+(|A|+|B|)*((h-l)/2):ℚ):ℝ) := by
    let m := (l+h)/2
    have bound : |m| ≤ 7 := abs_le.mpr
      ⟨by dsimp [m]; linarith [valid.1,valid.2.1],
       by dsimp [m]; linarith [valid.2.1,valid.2.2]⟩
    have dist : |u-(m:ℝ)| ≤ ((h-l)/2:ℚ) := by
      apply abs_le.mpr
      dsimp [m]
      push_cast
      constructor <;> linarith [hu.1,hu.2]
    have v := value_mem A B m bound
    have t := abs_le.mp ((lipschitz A B u m).trans
      (mul_le_mul_of_nonneg_left dist (by positivity)))
    push_cast at t ⊢
    exact ⟨by linarith only [v.1,t.1], by linarith only [v.2,t.2]⟩
  induction t generalizing l h x with
  | amp=>
    obtain ⟨ep,rad⟩:=of_decide_eq_true ok
    have neg : (e:ℝ)≤0:=by exact_mod_cast ep
    have size : (c:ℝ)*c+(s:ℝ)*s≤(e:ℝ)*e:=by exact_mod_cast rad
    have cs:=Real.sin_sq_add_cos_sq x
    have id : (eval c s x)^2+(eval s (-c) x)^2=(c:ℝ)^2+(s:ℝ)^2:=by
      unfold eval;nlinarith only [congrArg (fun u : ℝ=>u*((c:ℝ)^2+(s:ℝ)^2)) cs]
    by_contra! less
    have prod:=mul_pos (sub_pos.mpr less) (show 0< -(e:ℝ)-eval c s x by linarith)
    nlinarith only [id,size,prod,sq_nonneg (eval (s:ℝ) (-(c:ℝ)) x)]
  | branch a b ia ib=>
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp ok
    let m:=(l+h)/2
    by_cases le:x≤(m:ℝ)
    · exact ia l m ⟨valid.1,by dsimp [m];linarith [valid.2.1],by dsimp [m];linarith [valid.2.1,valid.2.2]⟩ left ⟨hx.1,le⟩
    · exact ib m h ⟨by dsimp [m];linarith [valid.1,valid.2.1],by dsimp [m];linarith [valid.2.1],valid.2.2⟩ right ⟨le_of_not_ge le,hx.2⟩
  | middle =>
    exact le_trans (by exact_mod_cast of_decide_eq_true ok) (span l h valid c s x hx).1
  | left =>
    let m := (l + h) / 2
    obtain ⟨base,sl⟩:=of_decide_eq_true ok
    have mono : MonotoneOn (eval c s) (Icc (l:ℝ) h):=by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro z _;exact (derivative _ _ z).continuousAt.continuousWithinAt
      · intro z _;exact (derivative _ _ z).differentiableAt.differentiableWithinAt
      · intro z hz;rw [(derivative _ _ z).deriv]
        have z0:0≤(evalBox s (-c) m).lo-(|s|+|-c|)*((h-l)/2):=by rw [abs_neg,add_comm (|s|)];linarith only [sl]
        simpa only [Rat.cast_neg] using (le_trans (by exact_mod_cast z0) (span l h valid s (-c) z (interior_subset hz)).1)
    have val:=value_mem c s l (abs_le.mpr ⟨valid.1,valid.2.1.trans valid.2.2⟩)
    exact (le_trans (by exact_mod_cast base) val.1).trans (mono (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1)
  | right =>
    let m := (l + h) / 2
    obtain ⟨base,sl⟩:=of_decide_eq_true ok
    have mono : AntitoneOn (eval c s) (Icc (l:ℝ) h):=by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro z _;exact (derivative _ _ z).continuousAt.continuousWithinAt
      · intro z _;exact (derivative _ _ z).differentiableAt.differentiableWithinAt
      · intro z hz;rw [(derivative _ _ z).deriv]
        have z0:(evalBox s (-c) m).hi+(|s|+|-c|)*((h-l)/2)≤0:=by rw [abs_neg,add_comm (|s|)];linarith only [sl]
        simpa only [Rat.cast_neg] using (le_trans (span l h valid s (-c) z (interior_subset hz)).2 (by exact_mod_cast z0))
    have val:=value_mem c s h (abs_le.mpr ⟨valid.1.trans valid.2.1,valid.2.2⟩)
    exact (le_trans (by exact_mod_cast base) val.1).trans (mono hx (right_mem_Icc.mpr (hx.1.trans hx.2)) hx.2)

theorem quadratic (c s e a x : ℝ) {l h : ℝ} (ha : a∈Icc l h) (hx : x∈Icc l h)
    (curvature : ∀u∈Icc l h,e≤eval (-c) (-s) u) :
    2*eval c s a+2*eval s (-c) a*(x-a)+e*(x-a)^2≤2*eval c s x:=by
  let d:=x-a
  let f (u : ℝ):=2*eval c s (a+u*d)-e*(u*d)^2
  let df (u : ℝ):=2*eval s (-c) (a+u*d)*d-2*e*u*d^2
  let ddf (u : ℝ):=2*(eval (-c) (-s) (a+u*d)-e)*d^2
  have phase (u : ℝ):HasDerivAt (fun t : ℝ=>a+t*d) d u:=by
    simpa using ((hasDerivAt_id u).mul_const d).const_add a
  have first (u : ℝ) : HasDerivAt f (df u) u:=by
    convert ((((derivative c s (a+u*d)).comp u (phase u)).const_mul 2).sub
      ((((hasDerivAt_id u).mul_const d).pow 2).const_mul e)) using 1
    · funext t
      simp [f]
    · simp [df]
      ring
  have second (u : ℝ) : HasDerivAt df (ddf u) u:=by
    convert (((((derivative s (-c) (a+u*d)).comp u (phase u)).const_mul 2).mul_const d).sub
      ((((hasDerivAt_id u).const_mul (2*e)).mul_const (d^2)))) using 1
    · funext t
      simp [df, mul_comm, mul_left_comm]
    · simp [ddf]
      ring
  have lower:=Energy.Analytic.SegmentConvexity.tangent_le_endpoint (fun u _=>first u) (fun u _=>second u) (fun u hu=>by
    have t:a+u*d∈Icc l h:=by
      have A:=mul_nonneg hu.1 (sub_nonneg.mpr hx.1);have B:=mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr ha.1)
      have C:=mul_nonneg hu.1 (sub_nonneg.mpr hx.2);have E:=mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr ha.2)
      dsimp only [d];constructor <;> nlinarith only [A,B,C,E]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (curvature _ t))) (sq_nonneg d))
  simp only [f,df,zero_mul,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,
    sub_zero,one_mul] at lower
  dsimp [d] at lower;rw [show a+(x-a)=x by ring] at lower;linarith only [lower]

end DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleRange
