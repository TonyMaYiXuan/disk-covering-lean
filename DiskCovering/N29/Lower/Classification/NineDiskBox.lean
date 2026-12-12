module

public import DiskCovering.N29.Lower.Classification.NineDiskMass
public import DiskCovering.Geometry.Circle.HarmonicCapTree

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.NineDisk
open Exact.Interval Set Geometry.Circle.HarmonicCircleMass
noncomputable section

/-- Weighted second-harmonic bracket. The lower endpoint uses k=1/2, e=0;
the upper endpoint uses k=1, e=1/8. -/
def bracket {K : Type*} [Field K] (k e s w : K) : K :=
  -(4/5)*w + (4/5)*s*(k*w^2-e)

def projection {K : Type*} [Field K] (t s : K) : K := (t^2-s^2-1/4)/(2*s)

private theorem projection_mono {t u s v : ℝ}
    (ht : 1 ≤ t) (hu : t ≤ u) (hv : 0<v) (hs : v≤s) : projection t s ≤ projection u v := by
  have hpos : 0<s := hv.trans_le hs
  have hsquare := pow_le_pow_left₀ (show 0≤t by linarith) hu 2
  have hnum : 0≤u^2-1/4 := by nlinarith [sq_nonneg (u-1)]
  have hfrac := div_le_div₀ hnum (show t^2-1/4≤u^2-1/4 by linarith)
    (show 0<2*v by positivity) (show 2*v≤2*s by linarith)
  have he (a b : ℝ) (hb : 0<b) : projection a b = (a^2-1/4)/(2*b)-b/2 := by
    dsimp [projection]; field_simp [hb.ne']; ring
  rw [he _ _ hpos,he _ _ hv]
  linarith

theorem bracket_upper {k e a b l h s w B : ℝ}
    (hk : 0≤k) (hs0 : 0≤s) (hs : s∈Icc l h) (hw : w∈Icc a b)
    (hc : bracket k e l a ≤ B ∧ bracket k e h a ≤ B ∧
      bracket k e l b ≤ B ∧ bracket k e h b ≤ B) : bracket k e s w ≤ B := by
  have f (p : ℝ) (hl : bracket k e l p ≤ B) (hh : bracket k e h p ≤ B) :
      bracket k e s p ≤ B := by
    unfold bracket at *
    by_cases hn : 0 ≤ k*p^2-e
    · have hm := mul_le_mul_of_nonneg_right hs.2 hn
      nlinarith only [hh,hm]
    · have hm := mul_le_mul_of_nonpos_right hs.1 (le_of_not_ge hn)
      nlinarith only [hl,hm]
  have ha := f a hc.1 hc.2.1
  have hb := f b hc.2.2.1 hc.2.2.2
  unfold bracket at ha hb ⊢
  have H := Geometry.Circle.HarmonicCapEnvelope.quadratic_le_of_endpoints (a := (4/5)*s*k)
    (b := -(4/5)) (c := -(4/5)*s*e) (bound := B) (by positivity) hw
    (by nlinarith only [ha]) (by nlinarith only [hb])
  nlinarith only [H]

private theorem joint_lower_eq (t s : ℝ) (hs : 0<s) :
    joint t s ((t-s)^2) = outerAngle t + Real.arccos (s/2)/3 +
      Real.sqrt (1-s^2/4)*bracket (1/2) 0 s (t-s) := by
  dsimp [joint,capMass,bracket]
  field_simp [hs.ne']; ring

private theorem joint_upper_eq (t s : ℝ) (hs : 0<s) :
    joint t s (1/4) = outerAngle t + Real.arccos (s/2)/3 +
      Real.sqrt (1-s^2/4)*bracket 1 (1/8) s (projection t s) := by
  dsimp [joint,capMass,bracket,projection]
  field_simp [hs.ne']; ring

structure Leaf where
  cosine : ℚ
  outer : ℚ
  inner : ℚ
  root : Bounds
  bracketLo : ℚ
  bracketHi : ℚ
  deriving DecidableEq, Repr

def corners (k e l h a b B : ℚ) : Prop :=
  bracket k e l a ≤ B ∧ bracket k e h a ≤ B ∧
  bracket k e l b ≤ B ∧ bracket k e h b ≤ B

instance (k e l h a b B : ℚ) : Decidable (corners k e l h a b B) := by
  unfold corners
  infer_instance

/-- An affine tangent to t^2 at v proves the outward cosine bound on the
whole box. At an interior vertex its slope is exactly zero. -/
def vertex (t : Bounds) (q : ℚ) := max t.lo (min t.hi (5*q/2))

def Leaf.check (v : Leaf) (t s : Bounds) : Bool :=
  let p := vertex t v.cosine
  (decide (1 ≤ t.lo ∧ 0 < s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ 2 ∧
    0 ≤ (2*p-5*v.cosine)*t.lo+21/4-p^2 ∧
    0 ≤ (2*p-5*v.cosine)*t.hi+21/4-p^2 ∧
    corners (1/2) 0 s.lo s.hi (t.lo-s.hi) (t.hi-s.lo) v.bracketLo ∧
    corners 1 (1/8) s.lo s.hi (projection t.lo s.hi) (projection t.hi s.lo) v.bracketHi ∧
    CheckSqrt ⟨1-s.hi^2/4,1-s.lo^2/4⟩ v.root ∧
    v.outer+v.inner/3+v.root.lo*v.bracketLo ≤ 1/2 ∧
    v.outer+v.inner/3+v.root.hi*v.bracketLo ≤ 1/2 ∧
    v.outer+v.inner/3+v.root.lo*v.bracketHi ≤ 1/2 ∧
    v.outer+v.inner/3+v.root.hi*v.bracketHi ≤ 1/2) &&
  Exact.Interval.InverseTrigUpper.acosCheck v.cosine v.outer) &&
  Exact.Interval.InverseTrigUpper.acosCheck (s.lo/2) v.inner

theorem Leaf.sound (v : Leaf) {T S : Bounds} (H : v.check T S = true)
    {t s : ℝ} (ht : Contains T t) (hs : Contains S s) :
    joint t s ((t-s)^2) ≤ 1/2 ∧ joint t s (1/4) ≤ 1/2 := by
  obtain ⟨H,Hinner⟩ := Bool.and_eq_true_iff.mp H
  obtain ⟨H,Houter⟩ := Bool.and_eq_true_iff.mp H
  obtain ⟨Ht,Hs,Hsh,Hs2,Hpl,Hph,Hb0,Hb1,Hsq,Ha,Hb,Hc,Hd⟩ := of_decide_eq_true H
  let p : ℝ := vertex T v.cosine
  have ht0 : (1 : ℝ) ≤ T.lo := by exact_mod_cast Ht
  have hs0 : (0 : ℝ) < S.lo := by exact_mod_cast Hs
  have hsh : (0 : ℝ) < S.hi := hs0.trans_le (hs.1.trans hs.2)
  have hts : 0<s := hs0.trans_le hs.1
  have htt : 0<t := by linarith [ht.1]
  have hpl : 0 ≤ (2*p-5*(v.cosine : ℝ))*(T.lo : ℝ)+21/4-p^2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr Hpl
    push_cast at h
    exact h
  have hph : 0 ≤ (2*p-5*(v.cosine : ℝ))*(T.hi : ℝ)+21/4-p^2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr Hph
    push_cast at h
    exact h
  have htangent : 0 ≤ (2*p-5*(v.cosine : ℝ))*t+21/4-p^2 := by
    by_cases hc : 0 ≤ 2*p-5*(v.cosine : ℝ)
    · nlinarith only [hpl,mul_le_mul_of_nonneg_left ht.1 hc]
    · nlinarith only [hph,mul_le_mul_of_nonpos_left ht.2 (le_of_not_ge hc)]
  have hOuter : outerAngle t ≤ (v.outer : ℝ) := by
    apply Exact.Interval.InverseTrigUpper.acos_sound Houter
    apply (le_div_iff₀ (by positivity : 0<2*t*(5/2))).mpr
    nlinarith only [htangent,sq_nonneg (t-p)]
  have hInner := Exact.Interval.InverseTrigUpper.acos_sound Hinner
    (show ((S.lo/2 : ℚ) : ℝ) ≤ s/2 by push_cast; linarith [hs.1])
  have hroot := Exact.Interval.sqrt Hsq (x := 1-s^2/4) (by
    constructor <;> push_cast <;> nlinarith [pow_le_pow_left₀ hs0.le hs.1 2,
      pow_le_pow_left₀ hts.le hs.2 2])
  have castcorners {k e l h a b B : ℚ} (hcorner : corners k e l h a b B) :
      bracket (k : ℝ) (e : ℝ) (l : ℝ) (a : ℝ) ≤ B ∧ bracket (k : ℝ) e (h : ℝ) a ≤ B ∧
      bracket (k : ℝ) e (l : ℝ) b ≤ B ∧ bracket (k : ℝ) e (h : ℝ) b ≤ B := by
    have lift {z w : ℚ} (hw : bracket k e z w ≤ B) :
        bracket (k : ℝ) e z w ≤ (B : ℝ) := by
      have casted := (Rat.cast_le (K := ℝ)).mpr hw
      unfold bracket at casted ⊢
      push_cast at casted
      exact casted
    exact ⟨lift hcorner.1, lift hcorner.2.1, lift hcorner.2.2.1, lift hcorner.2.2.2⟩
  have hw0 : t-s ∈ Icc (((T.lo-S.hi : ℚ) : ℝ)) (((T.hi-S.lo : ℚ) : ℝ)) := by
    constructor <;> push_cast <;> linarith [ht.1,ht.2,hs.1,hs.2]
  have hw1 : projection t s ∈ Icc ((projection T.lo S.hi : ℚ) : ℝ) ((projection T.hi S.lo : ℚ) : ℝ) := by
    have hmin := projection_mono ht0 ht.1 hts hs.2
    have hmax := projection_mono (ht0.trans ht.1) ht.2 hs0 hs.1
    simpa [projection] using And.intro hmin hmax
  have h0 := bracket_upper (show (0:ℝ) ≤ ((1/2 : ℚ) : ℝ) by norm_num) hts.le hs hw0 (castcorners Hb0)
  have h1 := bracket_upper (show (0:ℝ) ≤ ((1 : ℚ) : ℝ) by norm_num) hts.le hs hw1 (castcorners Hb1)
  push_cast at h0 h1
  have bound {B : ℚ} {b : ℝ} (hg : b≤(B : ℝ))
      (hl : v.outer+v.inner/3+v.root.lo*B ≤ 1/2)
      (hh : v.outer+v.inner/3+v.root.hi*B ≤ 1/2) :
      outerAngle t+Real.arccos (s/2)/3+Real.sqrt (1-s^2/4)*b ≤ 1/2 := by
    have hl' : (v.outer : ℝ)+v.inner/3+(v.root.lo : ℝ)*B ≤ 1/2 := by
      simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat]
        using (Rat.cast_le (K := ℝ)).mpr hl
    have hh' : (v.outer : ℝ)+v.inner/3+(v.root.hi : ℝ)*B ≤ 1/2 := by
      simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat]
        using (Rat.cast_le (K := ℝ)).mpr hh
    have hb := mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg (1-s^2/4))
    by_cases hb0 : (0 : ℝ) ≤ B
    · linarith only [hOuter,hInner,hb,hh',mul_le_mul_of_nonneg_right hroot.2 hb0]
    · linarith only [hOuter,hInner,hb,hl',mul_le_mul_of_nonpos_right hroot.1 (le_of_not_ge hb0)]
  rw [joint_lower_eq _ _ hts,joint_upper_eq _ _ hts]
  exact ⟨bound h0 Ha Hb,bound h1 Hc Hd⟩

inductive Tree where
  | leaf (certificate : Leaf)
  | empty
  | splitT (left right : Tree)
  | splitS (left right : Tree)
  deriving Repr

def Tree.check (T S : Bounds) : Tree → Bool
  | .leaf v => v.check T S
  | .empty => decide (1/2 < T.lo-S.hi ∨ 1/2 < S.lo-T.hi)
  | .splitT l r => l.check (Geometry.Circle.HarmonicCapTree.leftHalf T) S &&
      r.check (Geometry.Circle.HarmonicCapTree.rightHalf T) S
  | .splitS l r => l.check T (Geometry.Circle.HarmonicCapTree.leftHalf S) &&
      r.check T (Geometry.Circle.HarmonicCapTree.rightHalf S)

theorem Tree.sound (tr : Tree) {T S : Bounds} (h : tr.check T S = true)
    {t s : ℝ} (ht : Contains T t) (hs : Contains S s) (hband : |t-s| ≤ 1/2) :
    joint t s ((t-s)^2) ≤ 1/2 ∧ joint t s (1/4) ≤ 1/2 := by
  induction tr generalizing T S with
  | leaf v => exact v.sound h ht hs
  | empty =>
    exfalso
    have he : 1/2 < T.lo-S.hi ∨ 1/2 < S.lo-T.hi := of_decide_eq_true h
    have hh := _root_.abs_le.mp hband
    rcases he with he | he
    · have ha : 1/2 < (T.lo : ℝ) - S.hi := by
        simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]
          using (Rat.cast_lt (K := ℝ)).mpr he
      linarith [ht.1,hs.2,hh.2]
    · have ha : 1/2 < (S.lo : ℝ) - T.hi := by
        simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]
          using (Rat.cast_lt (K := ℝ)).mpr he
      linarith [ht.2,hs.1,hh.1]
  | splitT l r ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases Geometry.Circle.HarmonicCapTree.midpoint_cases ht with hleft | hright
    · exact ihl hl hleft hs
    · exact ihr hr hright hs
  | splitS l r ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases Geometry.Circle.HarmonicCapTree.midpoint_cases hs with hleft | hright
    · exact ihl hl ht hleft
    · exact ihr hr ht hright

end
end DiskCovering.N29.Lower.Classification.NineDisk
