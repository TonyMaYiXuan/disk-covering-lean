module

public import DiskCovering.N29.Lower.B18.Cap

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen
open DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval Geometry.Circle.HarmonicCircleMass Geometry.Circle.HarmonicCapTree Set
open scoped BigOperators

noncomputable section
abbrev FixedRow := Fin 40 → AngleRow
def checkFixed (T : Bounds) (v : FixedRow) : Bool := decide (∀ k,(v k).check T (testRadius k)=true)
def paidFixed (v : FixedRow) : ℚ := ∑ k,price k*(v k).upper

theorem fixed_sound {T : Bounds} {v : FixedRow} (H : checkFixed T v=true)
    {t : ℝ} (ht : Contains T t) : fixedMass t ≤ (paidFixed v : ℝ) := by
  unfold checkFixed at H
  have h : ∀ k,(v k).check T (testRadius k)=true := of_decide_eq_true H
  simp only [fixedMass,paidFixed,Rat.cast_sum,Rat.cast_mul]
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left ((v k).sound (h k) ht)
    (by exact_mod_cast (prices_valid.1 k).2.2.le))

def paidMoving (M : MovingRow) : ℚ := lam*(M.angle+(5/2)*productHi M)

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

def checkMovingNumeric (M : MovingRow) (T S : Bounds) : Bool :=
  decide (1≤T.lo ∧ 0<S.lo ∧ S.hi≤2 ∧ CheckSqrt ⟨1-S.hi^2/4,1-S.lo^2/4⟩ M.root ∧
    DiskCovering.N29.Lower.Classification.NineDisk.corners (1/4) 0 S.lo S.hi (T.lo-S.hi) (T.hi-S.lo) M.bracketMax ∧
    DiskCovering.N29.Lower.Classification.NineDisk.corners (1/2) ((49/100)^2/4) S.lo S.hi (projection49 T.lo S.hi) (projection49 T.hi S.lo) M.bracketMax)

def checkMoving (M : MovingRow) (T S : Bounds) : Bool :=
  checkMovingNumeric M T S && Exact.Interval.InverseTrigUpper.acosCheck (S.lo/2) M.angle

theorem moving_sound (M : MovingRow) {T S : Bounds} {t s : ℝ}
    (H : checkMoving M T S=true) (ht : Contains T t) (hs : Contains S s) :
    movingMass t s ((t-s)^2) ≤ (paidMoving M : ℝ) ∧
    movingMass t s ((49/100 : ℝ)^2) ≤ (paidMoving M : ℝ) := by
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
    obtain ⟨ha₁, ha₂, hb₁, hb₂⟩ := hh
    have cast_le {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast h
    have h₁ := cast_le ha₁
    have h₂ := cast_le ha₂
    have h₃ := cast_le hb₁
    have h₄ := cast_le hb₂
    unfold DiskCovering.N29.Lower.Classification.NineDisk.bracket at h₁ h₂ h₃ h₄ ⊢
    push_cast at h₁ h₂ h₃ h₄ ⊢
    exact ⟨h₁, h₂, h₃, h₄⟩
  have h0 := DiskCovering.N29.Lower.Classification.NineDisk.bracket_upper (show (0:ℝ)≤((1/4 : ℚ):ℝ) by norm_num) hsp.le hs w0 (corners hb0)
  have h1 := DiskCovering.N29.Lower.Classification.NineDisk.bracket_upper (show (0:ℝ)≤((1/2:ℚ):ℝ) by norm_num) hsp.le hs w1 (corners hb1)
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
      (he : capMass (-2) 1 t s y =
        Real.arccos (s/2)+(5/2)*(Real.sqrt (1-s^2/4)*v)) :
      movingMass t s y ≤ (paidMoving M : ℝ) := by
    unfold movingMass paidMoving
    push_cast
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (by norm_num [lam])
    linarith only [hangle',product hv]
  constructor
  · apply finish h0
    dsimp [capMass,DiskCovering.N29.Lower.Classification.NineDisk.bracket]
    field_simp [hsp.ne']; ring
  · apply finish h1
    dsimp [capMass,DiskCovering.N29.Lower.Classification.NineDisk.bracket,projection49]
    field_simp [hsp.ne']; ring

end

end DiskCovering.N29.Lower.B18.Classification.Eighteen
