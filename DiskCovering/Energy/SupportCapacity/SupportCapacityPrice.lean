module

public import DiskCovering.Energy.SupportCapacity.SupportCapacity

@[expose] public section

/-! The exact common price range and the derivative ratio of the two
priced envelopes. No envelope maximum or concavity is assumed here. -/
namespace DiskCovering.Energy.SupportCapacity

inductive PricedKind where
  | E | J
  deriving DecidableEq,Repr

def PricedKind.shift : PricedKind → ℕ
  | .E => 1 | .J => 2

noncomputable section

def priceFactor : PricedKind → ℝ → ℝ
  | .E,η => 1+η
  | .J,_ => 1

def radialM (r : ℝ) : ℝ := Real.sqrt (1/r^2-1)
def criticalPrice (r : ℝ) : ℝ := 1/(radialM r-2)
def priceRoot (j γ η T : ℝ) : ℝ := Real.sqrt (γ-η^2*(T-j)^2)
def pricedFirst (j γ η T : ℝ) : ℝ := priceRoot j γ η T*profileFirst j 1 T
def pricedRatio (j γ η T : ℝ) : ℝ :=
  comparisonB (T-j)+(T-j)*η^2/(γ-η^2*(T-j)^2)
def pricedSecond (j γ η T : ℝ) : ℝ := -pricedFirst j γ η T*pricedRatio j γ η T

theorem radialM_facts {r a : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha : a ∈ physicalDomain r) :
    4 ≤ radialM r ∧ (radialM r)^2=(radialT r a)^2+2*radialT r a*radialK r a ∧
      radialT r a ≤ radialM r ∧ radialM r ≤ radialT r a+radialK r a := by
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hinv : (17 : ℝ) ≤ 1/r^2 := (le_div_iff₀ hr2).2 hbound
  have hM0 : 0 ≤ radialM r := Real.sqrt_nonneg _
  have hM2 : (radialM r)^2=1/r^2-1 := Real.sq_sqrt (by linarith)
  have hM4 : 4 ≤ radialM r := nonneg_le_of_sq_le (by norm_num) hM0 (by nlinarith)
  have hb := radial_bounds hr hbound ha
  have hT0 := hb.1
  have hk0 := hb.2.1
  have heq := radial_equation hr hbound ha
  have hrel : (radialM r)^2=(radialT r a)^2+2*radialT r a*radialK r a := by
    rw [hM2]
    apply (mul_left_cancel₀ hr2.ne')
    rw [heq]
    field_simp [hr.ne']
  have htM : radialT r a ≤ radialM r := nonneg_le_of_sq_le hb.1.le hM0 (by
    rw [hrel]
    have hp : 0 ≤ 2*radialT r a*radialK r a := by positivity
    linarith)
  have hMt : radialM r ≤ radialT r a+radialK r a :=
    nonneg_le_of_sq_le hM0 (by linarith [hb.1,hb.2.1]) (by
      rw [hrel]
      nlinarith [sq_nonneg (radialK r a)])
  exact ⟨hM4,hrel,htM,hMt⟩

theorem radialT_lt_M {r a : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha : a ∈ Set.Ico 0 (maxArc r)) : radialT r a < radialM r := by
  have hf := radialM_facts hr hbound ⟨ha.1,ha.2.le⟩
  have hT := (radial_bounds hr hbound ⟨ha.1,ha.2.le⟩).1
  have hq : 0 < radialRoot r a := Real.sqrt_pos.2 (radicand_pos hr hbound ha.1 ha.2)
  have hk : 0 < radialK r a := div_pos hq hr
  exact nonneg_lt_of_sq_lt hT.le (by linarith [hf.1]) (by
    rw [hf.2.1]
    nlinarith [mul_pos hT hk])

theorem price_effective_bound (kind : PricedKind) {M η : ℝ}
    (hM : 4 ≤ M) (hη0 : 0 ≤ η) (hη : η ≤ 1/(M-2)) :
    0 < priceFactor kind η ∧
      η*(M-(kind.shift : ℝ)) ≤ priceFactor kind η := by
  have hm : η*(M-2) ≤ 1 := (le_div_iff₀ (by linarith : 0 < M-2)).mp hη
  cases kind with
  | E =>
    simp only [priceFactor,PricedKind.shift,Nat.cast_one]
    constructor <;> nlinarith
  | J =>
    simp only [priceFactor,PricedKind.shift,Nat.cast_ofNat]
    exact ⟨by norm_num,hm⟩

theorem price_radicand_pos (kind : PricedKind) {M T η : ℝ}
    (hM : 4 ≤ M) (hT : 3 < T) (hTM : T < M)
    (hη0 : 0 ≤ η) (hη : η ≤ 1/(M-2)) :
    0 < (priceFactor kind η)^2-η^2*(T-(kind.shift : ℝ))^2 := by
  obtain ⟨hfac,hbound⟩ := price_effective_bound kind hM hη0 hη
  have hj : (kind.shift : ℝ) ≤ 2 := by cases kind <;> norm_num [PricedKind.shift]
  have hy : 0 < T-(kind.shift : ℝ) := by linarith
  have hm : η*(T-(kind.shift : ℝ)) < priceFactor kind η := by
    by_cases heq : η=0
    · simpa [heq] using hfac
    · have hηpos : 0 < η := lt_of_le_of_ne hη0 (by intro h; apply heq; linarith)
      exact (mul_lt_mul_of_pos_left (by linarith : T-(kind.shift : ℝ) < M-kind.shift)
        hηpos).trans_le hbound
  have hp := mul_pos (sub_pos.mpr hm)
    (show 0 < priceFactor kind η+η*(T-(kind.shift : ℝ)) by positivity)
  nlinarith

/-- The critical price pays at most 1/(2k) in radial logarithmic curvature. -/
theorem price_ratio_extra (kind : PricedKind) {M T k η : ℝ}
    (hM : 4 ≤ M) (hT : 3 < T) (hk : 0 < k)
    (hrel : M^2=T^2+2*T*k) (hTk : M ≤ T+k) (hTM : T < M)
    (hη0 : 0 ≤ η) (hη : η ≤ 1/(M-2)) :
    (T-(kind.shift : ℝ))*η^2/
        ((priceFactor kind η)^2-η^2*(T-(kind.shift : ℝ))^2) ≤ 1/(2*k) := by
  have hj0 : (0 : ℝ) ≤ kind.shift := Nat.cast_nonneg _
  have hj2 : (kind.shift : ℝ) ≤ 2 := by cases kind <;> norm_num [PricedKind.shift]
  have hmj : 0 ≤ M-(kind.shift : ℝ) := by linarith
  obtain ⟨hfac,hprice⟩ := price_effective_bound kind hM hη0 hη
  have hsq : (η*(M-(kind.shift : ℝ)))^2 ≤ (priceFactor kind η)^2 := by
    have h := mul_le_mul hprice hprice (mul_nonneg hη0 hmj) hfac.le
    nlinarith
  have hgeom : (T-(kind.shift : ℝ))*(T-(kind.shift : ℝ)+2*k) ≤
      (M-(kind.shift : ℝ))^2 := by
    have h := mul_nonneg (show 0 ≤ 2*(kind.shift : ℝ) by positivity) (sub_nonneg.mpr hTk)
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hgeom (sq_nonneg η)
  have hrad := price_radicand_pos kind hM hT hTM hη0 hη
  apply (div_le_div_iff₀ hrad (by positivity : 0 < 2*k)).2
  nlinarith

theorem price_comparison (kind : PricedKind) {r a η : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha : a ∈ Set.Ioo 0 (maxArc r))
    (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r) :
    pricedRatio kind.shift ((priceFactor kind η)^2) η (radialT r a) <
      radialRatio (radialT r a) (radialK r a) := by
  obtain ⟨hk0,hk1,_⟩ := radial_interior hr hbound ha
  have hb := radial_bounds hr hbound ⟨ha.1.le,ha.2.le⟩
  have hm := radialM_facts hr hbound ⟨ha.1.le,ha.2.le⟩
  have hlt := radialT_lt_M hr hbound ⟨ha.1.le,ha.2⟩
  have hextra := price_ratio_extra kind hm.1 hb.2.2.2.2 hk0 hm.2.1 hm.2.2.2 hlt hη0 hη
  have hB : comparisonB (radialT r a-(kind.shift : ℝ)) ≤ comparisonB (radialT r a-2) := by
    cases kind with
    | J => simp [PricedKind.shift]
    | E =>
      simp only [PricedKind.shift,Nat.cast_one]
      have h := profileRatio_le_comparisonB
        (j := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num) hb.2.2.2.2
      rw [comparisonB_decompose (by linarith [hb.2.2.2.2] : 1 < radialT r a-1)]
      simpa only [profileRatio,PricedKind.shift,Nat.cast_ofNat] using h
  have hradial := radial_margin hk0 hk1 hb.2.2.2.1
  unfold pricedRatio
  linarith

theorem hasDerivAt_priceRoot {j γ η T : ℝ}
    (hQ : 0 < γ-η^2*(T-j)^2) :
    HasDerivAt (priceRoot j γ η) (-η^2*(T-j)/priceRoot j γ η T) T := by
  have h := ((hasDerivAt_const T γ).sub
    ((((hasDerivAt_id T).sub_const j).pow 2).const_mul (η^2))).sqrt hQ.ne'
  convert h using 1 <;> first | rfl | (dsimp [priceRoot]; ring)

theorem pricedFirst_neg {j γ η T : ℝ} (hy : 1 < T-j)
    (hQ : 0 < γ-η^2*(T-j)^2) : pricedFirst j γ η T < 0 := by
  exact mul_neg_of_pos_of_neg (Real.sqrt_pos.2 hQ) (profileFirst_neg (by norm_num) hy)

theorem hasDerivAt_pricedFirst {j γ η T : ℝ} (hy : 1 < T-j)
    (hQ : 0 < γ-η^2*(T-j)^2) :
    HasDerivAt (pricedFirst j γ η) (pricedSecond j γ η T) T := by
  have hq : 0 < priceRoot j γ η T := Real.sqrt_pos.2 hQ
  have hq2 : (priceRoot j γ η T)^2=γ-η^2*(T-j)^2 := Real.sq_sqrt hQ.le
  have hratio : profileRatio j 1 T = comparisonB (T-j) := by
    rw [comparisonB_decompose hy]
    rfl
  have h := (hasDerivAt_priceRoot hQ).mul (hasDerivAt_profileFirst (by norm_num) hy)
  convert h using 1 <;> try rfl
  unfold pricedSecond pricedFirst pricedRatio profileSecond
  rw [hratio,← hq2]
  field_simp [hq.ne']
  ring

end
end DiskCovering.Energy.SupportCapacity
