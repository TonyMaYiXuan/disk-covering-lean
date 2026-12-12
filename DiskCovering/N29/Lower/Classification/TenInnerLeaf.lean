module

public import DiskCovering.N29.Lower.Classification.TenInnerBounds
public import DiskCovering.N29.Lower.Classification.NineDiskBox
public import DiskCovering.N29.Lower.Classification.IntegerRadianBounds
meta import DiskCovering.N29.Lower.Classification.IntegerRadianBounds

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.TenInnerRadial
open DiskCovering.N29.Lower.Classification.TenPrice Geometry.Circle.HarmonicCircleMass Exact.Interval Set
open scoped BigOperators
noncomputable section

structure AngleRow where
  cosine : ℚ
  upper : ℚ
  deriving Repr

def vertex (T : Bounds) (R c : ℚ) := max T.lo (min T.hi (R*c))
def tangent (R c p t : ℚ) := (2*p-2*R*c)*t+R^2-1-p^2

def AngleRow.check (v : AngleRow) (T : Bounds) (R : ℚ) :=
  let p := vertex T R v.cosine
  decide (0<R ∧ 0<T.lo ∧ 0≤tangent R v.cosine p T.lo ∧ 0≤tangent R v.cosine p T.hi) &&
    Exact.Interval.InverseTrigUpper.acosCheck v.cosine v.upper

theorem AngleRow.sound (v : AngleRow) {T : Bounds} {R : ℚ} {t : ℝ}
    (hh : v.check T R=true) (ht : Contains T t) : beta R t ≤ (v.upper : ℝ) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hR,hT,hlo,hhi⟩ := of_decide_eq_true ha
  let p : ℝ := vertex T R v.cosine
  have hR' : 0<(R : ℝ) := by exact_mod_cast hR
  have hT' : 0<(T.lo : ℝ) := by exact_mod_cast hT
  have ht' := hT'.trans_le ht.1
  have hlo' : 0≤(2*p-2*(R : ℝ)*v.cosine)*T.lo+(R:ℝ)^2-1-p^2 := by
    unfold tangent at hlo; dsimp [p]; exact_mod_cast hlo
  have hhi' : 0≤(2*p-2*(R : ℝ)*v.cosine)*T.hi+(R:ℝ)^2-1-p^2 := by
    unfold tangent at hhi; dsimp [p]; exact_mod_cast hhi
  have htan : 0≤(2*p-2*(R : ℝ)*v.cosine)*t+(R:ℝ)^2-1-p^2 := by
    by_cases h : 0≤2*p-2*(R:ℝ)*v.cosine
    · linarith only [hlo',mul_le_mul_of_nonneg_left ht.1 h]
    · linarith only [hhi',mul_le_mul_of_nonpos_left ht.2 (le_of_not_ge h)]
  unfold beta Geometry.Circle.CircleDiskCapacity.width
  rw [div_mul_cancel₀ _ Real.pi_ne_zero]
  apply Exact.Interval.InverseTrigUpper.acos_sound hb
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [htan,sq_nonneg (t-p)]

abbrev FixedRow (l : Layer) := Fin (terms l) → AngleRow
def checkFixed (l : Layer) (T : Bounds) (v : FixedRow l) : Bool :=
  decide (∀ k,(v k).check T (DiskCovering.N29.Lower.Classification.TenPrice.radius l k)=true)
def paidFixed (l : Layer) (v : FixedRow l) : ℚ := ∑ k,price l k*(v k).upper

theorem fixed_sound {l : Layer} {T : Bounds} {v : FixedRow l} (H : checkFixed l T v=true)
    {t : ℝ} (ht : Contains T t) : fixedMass l t ≤ (paidFixed l v : ℝ) := by
  have h : ∀ k,(v k).check T (DiskCovering.N29.Lower.Classification.TenPrice.radius l k)=true := of_decide_eq_true H
  simp only [fixedMass,paidFixed,Rat.cast_sum,Rat.cast_mul]
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left ((v k).sound (h k) ht) (by exact_mod_cast ((table_bounds l).1 k).2.2.le)

def projection49 {K : Type*} [Field K] (t s : K) := (t^2-s^2-(49/100)^2)/(2*s)

private theorem projection49_mono {t u s v : ℝ} (ht : 1≤t) (hu : t≤u) (hv : 0<v) (hs : v≤s) :
    projection49 t s ≤ projection49 u v := by
  have hpos := hv.trans_le hs
  have hsq := pow_le_pow_left₀ (by linarith : 0≤t) hu 2
  have hnum : 0≤u^2-(49/100)^2 := by nlinarith [sq_nonneg (u-1)]
  have hfrac := div_le_div₀ hnum (show t^2-(49/100)^2≤u^2-(49/100)^2 by linarith) (show 0<2*v by positivity)
    (show 2*v≤2*s by linarith)
  have he (a b : ℝ) (hb : 0<b) : projection49 a b = (a^2-(49/100)^2)/(2*b)-b/2 := by
    dsimp [projection49]; field_simp [hb.ne']; ring
  rw [he _ _ hpos,he _ _ hv]; linarith

structure MovingRow where
  angle : ℚ
  root : Bounds
  bracketMax : ℚ
  deriving Repr

def productHi (M : MovingRow) : ℚ := max (M.root.lo*M.bracketMax) (M.root.hi*M.bracketMax)
def paidMoving (l : Layer) (M : MovingRow) : ℚ := lam l*(M.angle+(27/8)*productHi M)

def MovingRow.check (M : MovingRow) (T S : Bounds) : Bool :=
  decide (1≤T.lo ∧ 0<S.lo ∧ S.hi≤2 ∧ CheckSqrt ⟨1-S.hi^2/4,1-S.lo^2/4⟩ M.root ∧
    DiskCovering.N29.Lower.Classification.NineDisk.corners (1/2) 0 S.lo S.hi (T.lo-S.hi) (T.hi-S.lo) M.bracketMax ∧
    DiskCovering.N29.Lower.Classification.NineDisk.corners 1 ((49/100)^2/2) S.lo S.hi (projection49 T.lo S.hi) (projection49 T.hi S.lo) M.bracketMax) &&
    Exact.Interval.InverseTrigUpper.acosCheck (S.lo/2) M.angle

theorem MovingRow.sound (M : MovingRow) {T S : Bounds} {t s : ℝ} (l : Layer)
    (H : M.check T S=true) (ht : Contains T t) (hs : Contains S s) :
    movingMass l t s ((t-s)^2) ≤ (paidMoving l M : ℝ) ∧
    movingMass l t s ((49/100 : ℝ)^2) ≤ (paidMoving l M : ℝ) := by
  obtain ⟨hnum,hangle⟩ := Bool.and_eq_true_iff.mp H
  obtain ⟨hT,hS,hS2,hroot,hb0,hb1⟩ := of_decide_eq_true hnum
  have ht₀ : (1:ℝ)≤T.lo := by exact_mod_cast hT
  have hs₀ : (0:ℝ)<S.lo := by exact_mod_cast hS
  have hsp := hs₀.trans_le hs.1
  have hangle' := Exact.Interval.InverseTrigUpper.acos_sound hangle
    (show ((S.lo/2 : ℚ) : ℝ)≤s/2 by push_cast; linarith [hs.1])
  have hsqrt := Exact.Interval.sqrt hroot (x:=1-s^2/4) (by
    constructor <;> push_cast <;> nlinarith [pow_le_pow_left₀ hs₀.le hs.1 2,pow_le_pow_left₀ hsp.le hs.2 2])
  have w0 : t-s ∈ Icc ((T.lo-S.hi : ℚ) : ℝ) ((T.hi-S.lo : ℚ) : ℝ) := by
    constructor <;> push_cast <;> linarith [ht.1,ht.2,hs.1,hs.2]
  have w1 : projection49 t s ∈ Icc ((projection49 T.lo S.hi : ℚ) : ℝ) ((projection49 T.hi S.lo : ℚ) : ℝ) := by
    have h1 := projection49_mono ht₀ ht.1 hsp hs.2
    have h2 := projection49_mono (ht₀.trans ht.1) ht.2 hs₀ hs.1
    simpa [projection49] using And.intro h1 h2
  have corners {k e a b B : ℚ} (hh : DiskCovering.N29.Lower.Classification.NineDisk.corners k e S.lo S.hi a b B) :
      DiskCovering.N29.Lower.Classification.NineDisk.bracket (k:ℝ) e (S.lo:ℝ) a≤B ∧ DiskCovering.N29.Lower.Classification.NineDisk.bracket (k:ℝ) e (S.hi:ℝ) a≤B ∧
      DiskCovering.N29.Lower.Classification.NineDisk.bracket (k:ℝ) e (S.lo:ℝ) b≤B ∧ DiskCovering.N29.Lower.Classification.NineDisk.bracket (k:ℝ) e (S.hi:ℝ) b≤B := by
    have lift {z w : ℚ} (h : DiskCovering.N29.Lower.Classification.NineDisk.bracket k e z w ≤ B) :
        DiskCovering.N29.Lower.Classification.NineDisk.bracket (k : ℝ) e z w ≤ B := by
      have real : ((_ : ℚ) : ℝ) ≤ ((_ : ℚ) : ℝ) := Rat.cast_le.mpr h
      simpa only [DiskCovering.N29.Lower.Classification.NineDisk.bracket, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg,
        Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] using real
    exact ⟨lift hh.1, lift hh.2.1, lift hh.2.2.1, lift hh.2.2.2⟩
  have h0 := DiskCovering.N29.Lower.Classification.NineDisk.bracket_upper (show (0:ℝ)≤((1/2 : ℚ):ℝ) by norm_num) hsp.le hs w0 (corners hb0)
  have h1 := DiskCovering.N29.Lower.Classification.NineDisk.bracket_upper (show (0:ℝ)≤((1:ℚ):ℝ) by norm_num) hsp.le hs w1 (corners hb1)
  push_cast at h0 h1
  have product {v : ℝ} (hv : v≤(M.bracketMax:ℝ)) :
      Real.sqrt (1-s^2/4)*v≤(productHi M:ℝ) := by
    have hle := mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg (1-s^2/4))
    unfold productHi
    push_cast
    by_cases h : 0≤(M.bracketMax:ℝ)
    · exact hle.trans ((mul_le_mul_of_nonneg_right hsqrt.2 h).trans (le_max_right _ _))
    · exact hle.trans ((mul_le_mul_of_nonpos_right hsqrt.1 (le_of_not_ge h)).trans (le_max_left _ _))
  have finish {y v : ℝ} (hv : v ≤ (M.bracketMax:ℝ))
      (he : capMass (-(27/10)) (27/10) t s y =
        Real.arccos (s/2)+(27/8)*(Real.sqrt (1-s^2/4)*v)) :
      movingMass l t s y ≤ (paidMoving l M : ℝ) := by
    unfold movingMass paidMoving
    push_cast
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast (table_bounds l).2.1.le)
    linarith only [hangle',product hv]
  constructor
  · apply finish h0
    dsimp [capMass,DiskCovering.N29.Lower.Classification.NineDisk.bracket]
    field_simp [hsp.ne']; ring
  · apply finish h1
    dsimp [capMass,DiskCovering.N29.Lower.Classification.NineDisk.bracket,projection49]
    field_simp [hsp.ne']; ring

end
end DiskCovering.N29.Lower.Classification.TenInnerRadial
