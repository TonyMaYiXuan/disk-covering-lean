module

public import DiskCovering.N30.Lower.B16.K12.AreaPrice
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

namespace DiskCovering.N30.Lower.B16.K12.TwelveAreaPriceFast
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B18.TwoEars.Fan DiskCovering.N30.Lower.B16.StarFaceGeometry
open DiskCovering.N30.Lower.B16.K12.TwelveAreaPrice
open DiskCovering.Exact.Interval.RationalTrig

def S : ℤ := 1000000000
def C : ℤ := 1000000
def step : ℤ := 10000000
def piTop : ℤ := 3141592654

def sVal (k : Fin 315) : ℤ :=
  ⌊(S : ℚ) * (sinRadianBounds ((k.val : ℚ) / 100)).1⌋

def cVal (k : Fin 315) : ℤ :=
  ⌊(S : ℚ) * (cosRadianBounds ((k.val : ℚ) / 100)).1⌋

@[noinline] def sTab : Vector ℤ 315 := Vector.ofFn sVal
@[noinline] def cTab : Vector ℤ 315 := Vector.ofFn cVal

def readS (k : Fin 315) : ℤ := sTab.get k
def readC (k : Fin 315) : ℤ := cTab.get k

@[csimp] theorem sVal_eq_readS : sVal = readS := by
  funext k; simp only [readS, sTab, Exact.Certificate.FiniteTable.vector_get_ofFn]

@[csimp] theorem cVal_eq_readC : cVal = readC := by
  funext k; simp only [readC, cTab, Exact.Certificate.FiniteTable.vector_get_ofFn]

def sinApprox (n : ℤ) : ℤ :=
  let k : Fin 315 := ⟨min 314 (n / step).toNat, by omega⟩
  let d : ℤ := n - (k.val : ℤ) * step
  let sk := sVal k
  let ck := cVal k
  sk + (ck * d) / S - (sk * ((d * d) / S)) / (2 * S)

def loSinI (l h : ℤ) : ℤ :=
  let m := (l + h) / 2
  let rad := (h - l + 1) / 2
  max 0 (sinApprox m - rad - 300)

def hiSinI (l h : ℤ) : ℤ :=
  let m := (l + h) / 2
  let rad := (h - l + 1) / 2
  min S (sinApprox m + rad + 300)

structure IntFee where
  aC : ℤ
  bC : ℤ
  xC : ℤ
  yC : ℤ
  zC : ℤ
  capC : ℤ

def scaleFee (f : Fee) : IntFee where
  aC := ⌈(C : ℚ) * f.a⌉
  bC := ⌈(C : ℚ) * f.b⌉
  xC := ⌈(C : ℚ) * f.x⌉
  yC := ⌈(C : ℚ) * f.y⌉
  zC := ⌈(C : ℚ) * f.z⌉
  capC := ⌊(C : ℚ) * f.cap⌋

def sqFeeI (k lo hi : ℤ) : ℤ :=
  if 0 ≤ k then k * hi * hi else k * lo * lo

def leafI (g : IntFee) (l h a b : ℤ) : Bool :=
  if piTop < l + a then true
  else
    let hb := min (h + b) piTop
    let lx := loSinI l h
    let hx := hiSinI l h
    let ly := loSinI a b
    let hy := hiSinI a b
    let lz := loSinI (l + a) hb
    let hz := hiSinI (l + a) hb
    decide (2 * C * hx * hy * hz + g.aC * l * (S * S) + g.bC * a * (S * S) +
      4 * S * (sqFeeI g.xC lx hx + sqFeeI g.yC ly hy + sqFeeI g.zC lz hz) ≤ g.capC * (S * S * S))

def treeI (g : IntFee) : ℕ → Bool → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, _, l, h, a, b => leafI g l h a b
  | n + 1, splitX, l, h, a, b =>
    if leafI g l h a b then true
    else if splitX then
      let m := (l + h) / 2
      treeI g n false l m a b && treeI g n false m h a b
    else
      let m := (a + b) / 2
      treeI g n true l h a m && treeI g n true l h m b

def checkFast (f : Fee) : Bool :=
  treeI (scaleFee f) 32 true 0 piTop 0 piTop

noncomputable section

private theorem sVal_close (k : Fin 315) :
    ((sVal k : ℤ) : ℝ) ≤ (S : ℝ) * Real.sin ((k.val : ℝ) / 100) ∧
    (S : ℝ) * Real.sin ((k.val : ℝ) / 100) ≤ ((sVal k : ℤ) : ℝ) + 2 := by
  let x : ℚ := (k.val : ℚ) / 100
  have hx : |x| ≤ 7 := by
    have hk : (k.val : ℚ) ≤ 314 := by exact_mod_cast (show k.val ≤ 314 by omega)
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    rw [abs_of_nonneg hx0]; dsimp [x]; linarith
  have he := sinRadian_enclosed x hx
  have hcast : ((x : ℚ) : ℝ) = (k.val : ℝ) / 100 := by simp [x]
  rw [hcast] at he
  have hfl : ((sVal k : ℤ) : ℝ) ≤ (S : ℝ) * ((sinRadianBounds x).1 : ℝ) := by
    exact_mod_cast Int.floor_le ((S : ℚ) * (sinRadianBounds x).1)
  have hfl2 : (S : ℝ) * ((sinRadianBounds x).1 : ℝ) < ((sVal k : ℤ) : ℝ) + 1 := by
    exact_mod_cast Int.lt_floor_add_one ((S : ℚ) * (sinRadianBounds x).1)
  have hdiff : ((sinRadianBounds x).2 : ℝ) - ((sinRadianBounds x).1 : ℝ) = 2 * (radianError : ℝ) := by
    simp only [sinRadianBounds, Rat.cast_sub, Rat.cast_add]; ring
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have herr : (S : ℝ) * (2 * (radianError : ℝ)) ≤ 1 := by
    norm_num [S, radianError]
  constructor
  · exact hfl.trans (mul_le_mul_of_nonneg_left he.1 hS.le)
  · have h2 := mul_le_mul_of_nonneg_left he.2 hS.le
    have h3 : (S : ℝ) * ((sinRadianBounds x).2 : ℝ) =
        (S : ℝ) * ((sinRadianBounds x).1 : ℝ) + (S : ℝ) * (2 * (radianError : ℝ)) := by
      rw [← mul_add]; congr 1; linarith only [hdiff]
    nlinarith only [h2, h3, hfl2, herr]

private theorem cVal_close (k : Fin 315) :
    ((cVal k : ℤ) : ℝ) ≤ (S : ℝ) * Real.cos ((k.val : ℝ) / 100) ∧
    (S : ℝ) * Real.cos ((k.val : ℝ) / 100) ≤ ((cVal k : ℤ) : ℝ) + 2 := by
  let x : ℚ := (k.val : ℚ) / 100
  have hx : |x| ≤ 7 := by
    have hk : (k.val : ℚ) ≤ 314 := by exact_mod_cast (show k.val ≤ 314 by omega)
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    rw [abs_of_nonneg hx0]; dsimp [x]; linarith
  have he := cosRadian_enclosed x hx
  have hcast : ((x : ℚ) : ℝ) = (k.val : ℝ) / 100 := by simp [x]
  rw [hcast] at he
  have hfl : ((cVal k : ℤ) : ℝ) ≤ (S : ℝ) * ((cosRadianBounds x).1 : ℝ) := by
    exact_mod_cast Int.floor_le ((S : ℚ) * (cosRadianBounds x).1)
  have hfl2 : (S : ℝ) * ((cosRadianBounds x).1 : ℝ) < ((cVal k : ℤ) : ℝ) + 1 := by
    exact_mod_cast Int.lt_floor_add_one ((S : ℚ) * (cosRadianBounds x).1)
  have hdiff : ((cosRadianBounds x).2 : ℝ) - ((cosRadianBounds x).1 : ℝ) = 2 * (radianError : ℝ) := by
    simp only [cosRadianBounds, Rat.cast_sub, Rat.cast_add]; ring
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have herr : (S : ℝ) * (2 * (radianError : ℝ)) ≤ 1 := by
    norm_num [S, radianError]
  constructor
  · exact hfl.trans (mul_le_mul_of_nonneg_left he.1 hS.le)
  · have h2 := mul_le_mul_of_nonneg_left he.2 hS.le
    have h3 : (S : ℝ) * ((cosRadianBounds x).2 : ℝ) =
        (S : ℝ) * ((cosRadianBounds x).1 : ℝ) + (S : ℝ) * (2 * (radianError : ℝ)) := by
      rw [← mul_add]; congr 1; linarith only [hdiff]
    nlinarith only [h2, h3, hfl2, herr]

private theorem ediv_close (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) * (b : ℝ) ≤ (a : ℝ) ∧
    (a : ℝ) < ((a / b : ℤ) : ℝ) * (b : ℝ) + (b : ℝ) := by
  have h1 : (a / b) * b ≤ a := by
    have := Int.mul_ediv_add_emod a b
    have h0 := Int.emod_nonneg a (ne_of_gt hb)
    linarith
  have h2 : a < (a / b) * b + b := by
    have := Int.mul_ediv_add_emod a b
    have hlt := Int.emod_lt_of_pos a hb
    linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem div_ediv_err (a b : ℤ) (hb : 0 < b) :
    |(a : ℝ) / (b : ℝ) - ((a / b : ℤ) : ℝ)| ≤ 1 := by
  have h := ediv_close a b hb
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [abs_le]
  constructor
  · have : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := (le_div_iff₀ hbR).mpr h.1
    linarith only [this]
  · have : (a : ℝ) / (b : ℝ) < ((a / b : ℤ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hbR]; linarith only [h.2]
    linarith only [this]

private theorem sinApprox_close (n : ℤ) (hn0 : 0 ≤ n) (hn1 : n ≤ piTop) :
    |Real.sin ((n : ℝ) / (S : ℝ)) - ((sinApprox n : ℤ) : ℝ) / (S : ℝ)| ≤ 300 / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  let k : Fin 315 := ⟨min 314 (n / step).toNat, by omega⟩
  have hk_val : (k.val : ℤ) = n / step := by
    dsimp [k, step, piTop] at *; omega
  let d : ℤ := n - (k.val : ℤ) * step
  have hd_bounds : 0 ≤ d ∧ d < step := by
    dsimp [d, step, piTop] at *; omega
  let xk : ℝ := (k.val : ℝ) / 100
  let δ : ℝ := (d : ℝ) / (S : ℝ)
  have hδ0 : 0 ≤ δ := div_nonneg (by exact_mod_cast hd_bounds.1) hS.le
  have hδ_le : δ ≤ 1 / 100 := by
    dsimp [δ, S]
    have hdR : (d : ℝ) ≤ 10000000 := by
      have : d ≤ 10000000 := by dsimp [step] at hd_bounds; omega
      exact_mod_cast this
    linarith only [hdR]
  have hδ_abs : |δ| ≤ 1 := by rw [abs_of_nonneg hδ0]; linarith only [hδ_le]
  have hsplit : (n : ℝ) / (S : ℝ) = xk + δ := by
    have hd_eq : (d : ℝ) = (n : ℝ) - (k.val : ℝ) * (step : ℝ) := by
      dsimp [d]; push_cast; ring
    dsimp [xk, δ]; rw [hd_eq]; norm_num [S, step]; ring
  rw [hsplit, Real.sin_add]
  have hs := sVal_close k
  have hc := cVal_close k
  have happrox : ((sinApprox n : ℤ) : ℝ) =
      ((sVal k : ℤ) : ℝ) + (((cVal k * d) / S : ℤ) : ℝ) -
        (((sVal k * ((d * d) / S)) / (2 * S) : ℤ) : ℝ) := by
    change ((sVal k + (cVal k * d) / S - (sVal k * ((d * d) / S)) / (2 * S) : ℤ) : ℝ) = _
    push_cast; rfl
  rw [happrox]
  generalize sVal k = sk at hs ⊢
  generalize cVal k = ck at hc ⊢
  have hsb := Real.sin_bound hδ_abs
  have hcb := Real.cos_bound hδ_abs
  rw [abs_of_nonneg hδ0] at hsb hcb
  have hsin_err : |Real.sin δ - δ| ≤ 200 / (S : ℝ) := by
    have h1 := abs_le.mp hsb
    have hp3 : δ ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hδ0 hδ_le 3
    have hp5 : δ ^ 5 ≤ (1 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ hδ0 hδ_le 5
    have h3 : δ ^ 3 / 6 + δ ^ 5 / 100 ≤ 200 / (S : ℝ) := by
      norm_num [S] at hp3 hp5 ⊢; linarith only [hp3, hp5]
    rw [abs_le]
    have hp30 : 0 ≤ δ ^ 3 := pow_nonneg hδ0 3
    have hp50 : 0 ≤ δ ^ 5 := pow_nonneg hδ0 5
    constructor <;> linarith only [h1.1, h1.2, h3, hp30, hp50]
  have hcos_err : |Real.cos δ - (1 - δ ^ 2 / 2)| ≤ 1 / (S : ℝ) := by
    have h1 := abs_le.mp hcb
    have hp4 : δ ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hδ0 hδ_le 4
    have h4 : δ ^ 4 * (5 / 96) ≤ 1 / (S : ℝ) := by
      norm_num [S] at hp4 ⊢; linarith only [hp4]
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h4]
  have hsin1 := abs_le.mp (Real.abs_sin_le_one xk)
  have hcos1 := abs_le.mp (Real.abs_cos_le_one xk)
  have hsk_le : |(sk : ℝ)| ≤ (S : ℝ) + 2 := by
    rw [abs_le]
    have hS1 : (S : ℝ) * Real.sin xk ≤ (S : ℝ) := by nlinarith only [hS, hsin1.2]
    have hS2 : -(S : ℝ) ≤ (S : ℝ) * Real.sin xk := by nlinarith only [hS, hsin1.1]
    constructor <;> linarith only [hs.1, hs.2, hS1, hS2]
  have hck_le : |(ck : ℝ)| ≤ (S : ℝ) + 2 := by
    rw [abs_le]
    have hS1 : (S : ℝ) * Real.cos xk ≤ (S : ℝ) := by nlinarith only [hS, hcos1.2]
    have hS2 : -(S : ℝ) ≤ (S : ℝ) * Real.cos xk := by nlinarith only [hS, hcos1.1]
    constructor <;> linarith only [hc.1, hc.2, hS1, hS2]
  have hterm1 : |(S : ℝ) * Real.sin xk * Real.cos δ - (sk : ℝ) * (1 - δ ^ 2 / 2)| ≤ 10 := by
    have ha : |(S : ℝ) * Real.sin xk - (sk : ℝ)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hs.1, hs.2]
    have hd1 : |((S : ℝ) * Real.sin xk - (sk : ℝ)) * Real.cos δ| ≤ 2 := by
      rw [abs_mul]
      nlinarith only [ha, Real.abs_cos_le_one δ, abs_nonneg ((S : ℝ) * Real.sin xk - (sk : ℝ))]
    have hd2 : |(sk : ℝ) * (Real.cos δ - (1 - δ ^ 2 / 2))| ≤ 2 := by
      rw [abs_mul]
      have hm := mul_le_mul hsk_le hcos_err (abs_nonneg _) (by positivity)
      have hcan : ((S : ℝ) + 2) * (1 / (S : ℝ)) ≤ 2 := by norm_num [S]
      linarith only [hm, hcan]
    have heq : (S : ℝ) * Real.sin xk * Real.cos δ - (sk : ℝ) * (1 - δ ^ 2 / 2) =
        ((S : ℝ) * Real.sin xk - (sk : ℝ)) * Real.cos δ +
          (sk : ℝ) * (Real.cos δ - (1 - δ ^ 2 / 2)) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith only [hd1, hd2])
  have hterm2 : |(S : ℝ) * Real.cos xk * Real.sin δ - (ck : ℝ) * δ| ≤ 250 := by
    have ha : |(S : ℝ) * Real.cos xk - (ck : ℝ)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hc.1, hc.2]
    have hd1 : |((S : ℝ) * Real.cos xk - (ck : ℝ)) * Real.sin δ| ≤ 2 := by
      rw [abs_mul]
      nlinarith only [ha, Real.abs_sin_le_one δ, abs_nonneg ((S : ℝ) * Real.cos xk - (ck : ℝ))]
    have hd2 : |(ck : ℝ) * (Real.sin δ - δ)| ≤ 210 := by
      rw [abs_mul]
      have hm := mul_le_mul hck_le hsin_err (abs_nonneg _) (by positivity)
      have hcan : ((S : ℝ) + 2) * (200 / (S : ℝ)) ≤ 210 := by norm_num [S]
      linarith only [hm, hcan]
    have heq : (S : ℝ) * Real.cos xk * Real.sin δ - (ck : ℝ) * δ =
        ((S : ℝ) * Real.cos xk - (ck : ℝ)) * Real.sin δ +
          (ck : ℝ) * (Real.sin δ - δ) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith only [hd1, hd2])
  have hr1 : |(ck : ℝ) * δ - (((ck * d) / S : ℤ) : ℝ)| ≤ 1 := by
    have h := div_ediv_err (ck * d) S (by decide)
    have hmul : ((ck * d : ℤ) : ℝ) / (S : ℝ) = (ck : ℝ) * δ := by
      push_cast; dsimp [δ]; ring
    rwa [hmul] at h
  have hr3 : |(sk : ℝ) * (δ ^ 2 / 2) - (((sk * ((d * d) / S)) / (2 * S) : ℤ) : ℝ)| ≤ 3 := by
    have hdiv3 := div_ediv_err (sk * ((d * d) / S)) (2 * S) (by decide)
    have hdiv2 := div_ediv_err (d * d) S (by decide)
    have hmid : |(sk : ℝ) * (δ ^ 2 / 2) - ((sk * ((d * d) / S) : ℤ) : ℝ) / ((2 * S : ℤ) : ℝ)| ≤ 1 := by
      have hfac : (sk : ℝ) * (δ ^ 2 / 2) - ((sk * ((d * d) / S) : ℤ) : ℝ) / ((2 * S : ℤ) : ℝ) =
          ((sk : ℝ) / (2 * (S : ℝ))) * (((d * d : ℤ) : ℝ) / (S : ℝ) - (((d * d) / S : ℤ) : ℝ)) := by
        push_cast; dsimp [δ]; field_simp [hS.ne']
      rw [hfac, abs_mul]
      have h2S : (0 : ℝ) < 2 * (S : ℝ) := by linarith only [hS]
      have hsk_half : |(sk : ℝ) / (2 * (S : ℝ))| ≤ 1 := by
        rw [abs_div, abs_of_pos h2S, div_le_one h2S]
        have hS2 : (S : ℝ) + 2 ≤ 2 * (S : ℝ) := by norm_num [S]
        linarith only [hsk_le, hS2]
      nlinarith only [hsk_half, hdiv2, abs_nonneg (((d * d : ℤ) : ℝ) / (S : ℝ) - (((d * d) / S : ℤ) : ℝ))]
    have htri : (sk : ℝ) * (δ ^ 2 / 2) - (((sk * ((d * d) / S)) / (2 * S) : ℤ) : ℝ) =
        ((sk : ℝ) * (δ ^ 2 / 2) - ((sk * ((d * d) / S) : ℤ) : ℝ) / ((2 * S : ℤ) : ℝ)) +
        (((sk * ((d * d) / S) : ℤ) : ℝ) / ((2 * S : ℤ) : ℝ) - (((sk * ((d * d) / S)) / (2 * S) : ℤ) : ℝ)) := by ring
    rw [htri]
    exact (abs_add_le _ _).trans (by linarith only [hmid, hdiv3])
  have hGoal : |(S : ℝ) * (Real.sin xk * Real.cos δ + Real.cos xk * Real.sin δ) -
      ((sk : ℝ) + (((ck * d) / S : ℤ) : ℝ) - (((sk * ((d * d) / S)) / (2 * S) : ℤ) : ℝ))| ≤ 300 := by
    have hall : (S : ℝ) * (Real.sin xk * Real.cos δ + Real.cos xk * Real.sin δ) -
        ((sk : ℝ) + (((ck * d) / S : ℤ) : ℝ) - (((sk * ((d * d) / S)) / (2 * S) : ℤ) : ℝ)) =
        ((S : ℝ) * Real.sin xk * Real.cos δ - (sk : ℝ) * (1 - δ ^ 2 / 2)) +
        ((S : ℝ) * Real.cos xk * Real.sin δ - (ck : ℝ) * δ) +
        ((ck : ℝ) * δ - (((ck * d) / S : ℤ) : ℝ)) -
        ((sk : ℝ) * (δ ^ 2 / 2) - (((sk * ((d * d) / S)) / (2 * S) : ℤ) : ℝ)) := by ring
    rw [hall]
    have h1 := abs_le.mp hterm1; have h2 := abs_le.mp hterm2
    have h3 := abs_le.mp hr1; have h4 := abs_le.mp hr3
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have hG := abs_le.mp hGoal
  rw [abs_le]
  constructor
  · have hdiv := div_le_div_of_nonneg_right hG.1 hS.le
    rw [sub_div, mul_div_cancel_left₀ _ hS.ne', neg_div] at hdiv
    linarith only [hdiv]
  · have hdiv := div_le_div_of_nonneg_right hG.2 hS.le
    rw [sub_div, mul_div_cancel_left₀ _ hS.ne'] at hdiv
    linarith only [hdiv]

private theorem enclosureI (l h : ℤ) (hl0 : 0 ≤ l) (hlh : l ≤ h) (hh : h ≤ piTop)
    {x : ℝ} (xl : (l : ℝ) / (S : ℝ) ≤ x) (xh : x ≤ (h : ℝ) / (S : ℝ)) (sx : 0 ≤ Real.sin x) :
    ((loSinI l h : ℤ) : ℝ) / (S : ℝ) ≤ Real.sin x ∧ Real.sin x ≤ ((hiSinI l h : ℤ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  let m : ℤ := (l + h) / 2
  let rad : ℤ := (h - l + 1) / 2
  have hm0 : 0 ≤ m := by dsimp [m]; omega
  have hm1 : m ≤ piTop := by dsimp [m]; omega
  have hml : (m : ℤ) - rad ≤ l := by dsimp [m, rad]; omega
  have hmh : h ≤ (m : ℤ) + rad := by dsimp [m, rad]; omega
  have hdist : |x - (m : ℝ) / (S : ℝ)| ≤ (rad : ℝ) / (S : ℝ) := by
    have hmlR : ((m : ℝ) - (rad : ℝ)) / (S : ℝ) ≤ (l : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hml) hS.le
    have hmhR : (h : ℝ) / (S : ℝ) ≤ ((m : ℝ) + (rad : ℝ)) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmh) hS.le
    rw [abs_le, sub_div] at *
    constructor <;> linarith [add_div (m : ℝ) (rad : ℝ) (S : ℝ)]
  have hlip := abs_le.mp ((Real.abs_sin_sub_sin_le x ((m : ℝ) / (S : ℝ))).trans hdist)
  have happ := abs_le.mp (sinApprox_close m hm0 hm1)
  have hlo : ((loSinI l h : ℤ) : ℝ) / (S : ℝ) ≤ Real.sin x := by
    dsimp only [loSinI]
    push_cast
    rw [div_le_iff₀ hS, max_le_iff]
    refine ⟨by nlinarith, ?_⟩
    have haux : (((sinApprox m : ℤ) : ℝ) - (rad : ℝ) - 300) / (S : ℝ) ≤ Real.sin x := by
      simp only [sub_div]; linarith [hlip.1, happ.1]
    have := (div_le_iff₀ hS).mp haux
    linarith
  have hhi : Real.sin x ≤ ((hiSinI l h : ℤ) : ℝ) / (S : ℝ) := by
    dsimp only [hiSinI]
    push_cast
    rw [le_div_iff₀ hS, le_min_iff]
    refine ⟨by nlinarith [Real.sin_le_one x], ?_⟩
    have haux : Real.sin x ≤ (((sinApprox m : ℤ) : ℝ) + (rad : ℝ) + 300) / (S : ℝ) := by
      simp only [add_div]; linarith [hlip.2, happ.2]
    have := (le_div_iff₀ hS).mp haux
    linarith
  exact ⟨hlo, hhi⟩

private theorem sqFeeI_bound (f_k : ℚ) (lo hi : ℤ) {s : ℝ} (s0 : 0 ≤ s) (hlo0 : 0 ≤ lo)
    (hlo : (lo : ℝ) / (S : ℝ) ≤ s) (hhi : s ≤ (hi : ℝ) / (S : ℝ)) :
    4 * (f_k : ℝ) * s ^ 2 ≤
      4 * ((sqFeeI ⌈(C : ℚ) * f_k⌉ lo hi : ℤ) : ℝ) / ((C : ℝ) * (S : ℝ) ^ 2) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hC : (0 : ℝ) < (C : ℝ) := by norm_num [C]
  let k : ℤ := ⌈(C : ℚ) * f_k⌉
  have hfk : (f_k : ℝ) ≤ (k : ℝ) / (C : ℝ) := by
    rw [le_div_iff₀ hC]
    have h1 : (C : ℚ) * f_k ≤ (k : ℚ) := Int.le_ceil _
    have h2 : (C : ℝ) * (f_k : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    linarith
  have hstep1 : 4 * (f_k : ℝ) * s ^ 2 ≤ 4 * ((k : ℝ) / (C : ℝ)) * s ^ 2 := by
    have hs2 : 0 ≤ 4 * s ^ 2 := by positivity
    nlinarith
  refine hstep1.trans ?_
  dsimp only [sqFeeI]
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left hk]
    push_cast
    have hsq : s ^ 2 ≤ ((hi : ℝ) / (S : ℝ)) ^ 2 := pow_le_pow_left₀ s0 hhi 2
    have hkn : (0 : ℝ) ≤ (k : ℝ) / (C : ℝ) := div_nonneg (by exact_mod_cast hk) hC.le
    have hmul : 4 * ((k : ℝ) / (C : ℝ)) * s ^ 2 ≤ 4 * ((k : ℝ) / (C : ℝ)) * ((hi : ℝ) / (S : ℝ)) ^ 2 := by
      nlinarith
    have heq : 4 * ((k : ℝ) / (C : ℝ)) * ((hi : ℝ) / (S : ℝ)) ^ 2 =
        4 * ((k : ℝ) * (hi : ℝ) * (hi : ℝ)) / ((C : ℝ) * (S : ℝ) ^ 2) := by ring
    linarith
  · rw [ite_eq_right hk]
    push_cast
    have hloR : 0 ≤ (lo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hlo0) hS.le
    have hsq : ((lo : ℝ) / (S : ℝ)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hloR hlo 2
    have hkn : (k : ℝ) / (C : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge hk) hC.le
    have hmul : 4 * ((k : ℝ) / (C : ℝ)) * s ^ 2 ≤ 4 * ((k : ℝ) / (C : ℝ)) * ((lo : ℝ) / (S : ℝ)) ^ 2 := by
      nlinarith
    have heq : 4 * ((k : ℝ) / (C : ℝ)) * ((lo : ℝ) / (S : ℝ)) ^ 2 =
        4 * ((k : ℝ) * (lo : ℝ) * (lo : ℝ)) / ((C : ℝ) * (S : ℝ) ^ 2) := by ring
    linarith

theorem angle_bound_fast (f : Fee) (pa : f.a ≤ 0) (pb : f.b ≤ 0)
    (check : checkFast f = true)
    {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (total : x + y ≤ Real.pi) :
    2 * Real.sin x * Real.sin y * Real.sin (x + y) + (f.a : ℝ) * x + (f.b : ℝ) * y +
      4 * (f.x : ℝ) * (Real.sin x) ^ 2 + 4 * (f.y : ℝ) * (Real.sin y) ^ 2 +
      4 * (f.z : ℝ) * (Real.sin (x + y)) ^ 2 ≤ (f.cap : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hC : (0 : ℝ) < (C : ℝ) := by norm_num [C]
  have hpi : Real.pi < (piTop : ℝ) / (S : ℝ) := by
    have := Real.pi_lt_d20
    norm_num [piTop, S] at *
    linarith
  have sx := Real.sin_nonneg_of_nonneg_of_le_pi x0 (by linarith)
  have sy := Real.sin_nonneg_of_nonneg_of_le_pi y0 (by linarith)
  have st := Real.sin_nonneg_of_nonneg_of_le_pi (add_nonneg x0 y0) total
  let g := scaleFee f
  let goal := 2 * Real.sin x * Real.sin y * Real.sin (x + y) + (f.a : ℝ) * x + (f.b : ℝ) * y +
      4 * (f.x : ℝ) * (Real.sin x) ^ 2 + 4 * (f.y : ℝ) * (Real.sin y) ^ 2 +
      4 * (f.z : ℝ) * (Real.sin (x + y)) ^ 2 ≤ (f.cap : ℝ)
  have accept (l h a b : ℤ) (hl0 : 0 ≤ l) (hlh : l ≤ h) (hh : h ≤ piTop)
      (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ piTop)
      (xl : (l : ℝ) / (S : ℝ) ≤ x) (xh : x ≤ (h : ℝ) / (S : ℝ))
      (yl : (a : ℝ) / (S : ℝ) ≤ y) (yh : y ≤ (b : ℝ) / (S : ℝ))
      (ok : leafI g l h a b = true) : goal := by
    unfold leafI at ok
    by_cases hbig : piTop < l + a
    · have h1 : (piTop : ℝ) / (S : ℝ) < ((l + a : ℤ) : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hbig) hS
      push_cast at h1
      linarith [add_div (l : ℝ) (a : ℝ) (S : ℝ)]
    · rw [ite_eq_right hbig] at ok
      have hcmp := of_decide_eq_true ok
      let hb' : ℤ := min (h + b) piTop
      have hsum_le : l + a ≤ hb' := by dsimp [hb']; omega
      have hhb_le : hb' ≤ piTop := min_le_right _ _
      have hxy_lo : ((l + a : ℤ) : ℝ) / (S : ℝ) ≤ x + y := by
        push_cast; rw [add_div]; linarith
      have hxy_hi : x + y ≤ (hb' : ℝ) / (S : ℝ) := by
        dsimp [hb']
        rcases le_total (h + b) piTop with hle | hle
        · rw [min_eq_left hle]; push_cast; rw [add_div]; linarith
        · rw [min_eq_right hle]; linarith
      have X := enclosureI l h hl0 hlh hh xl xh sx
      have Y := enclosureI a b ha0 hab hb yl yh sy
      have T := enclosureI (l + a) hb' (by omega) hsum_le hhb_le hxy_lo hxy_hi st
      have hdet : 2 * Real.sin x * Real.sin y * Real.sin (x + y) ≤
          2 * ((hiSinI l h : ℤ) : ℝ) * ((hiSinI a b : ℤ) : ℝ) * ((hiSinI (l + a) hb' : ℤ) : ℝ) / (S : ℝ) ^ 3 := by
        have hm := mul_le_mul (mul_le_mul X.2 Y.2 sy (sx.trans X.2)) T.2 st (mul_nonneg (sx.trans X.2) (sy.trans Y.2))
        have heq : 2 * (((hiSinI l h : ℤ) : ℝ) / (S : ℝ)) * (((hiSinI a b : ℤ) : ℝ) / (S : ℝ)) *
            (((hiSinI (l + a) hb' : ℤ) : ℝ) / (S : ℝ)) =
            2 * ((hiSinI l h : ℤ) : ℝ) * ((hiSinI a b : ℤ) : ℝ) * ((hiSinI (l + a) hb' : ℤ) : ℝ) / (S : ℝ) ^ 3 := by ring
        linarith
      have ha_term : (f.a : ℝ) * x ≤ ((g.aC : ℤ) : ℝ) * (l : ℝ) / ((C : ℝ) * (S : ℝ)) := by
        have h1 : (f.a : ℝ) * x ≤ (f.a : ℝ) * ((l : ℝ) / (S : ℝ)) :=
          mul_le_mul_of_nonpos_left xl (Rat.cast_nonpos.mpr pa)
        have h2 : (f.a : ℝ) ≤ (g.aC : ℝ) / (C : ℝ) := by
          rw [le_div_iff₀ hC]
          have : (C : ℚ) * f.a ≤ (g.aC : ℚ) := Int.le_ceil _
          have : (C : ℝ) * (f.a : ℝ) ≤ (g.aC : ℝ) := by exact_mod_cast this
          linarith
        have hlR : 0 ≤ (l : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hl0) hS.le
        have h3 := mul_le_mul_of_nonneg_right h2 hlR
        have heq : (g.aC : ℝ) / (C : ℝ) * ((l : ℝ) / (S : ℝ)) = (g.aC : ℝ) * (l : ℝ) / ((C : ℝ) * (S : ℝ)) := by ring
        linarith
      have hb_term : (f.b : ℝ) * y ≤ ((g.bC : ℤ) : ℝ) * (a : ℝ) / ((C : ℝ) * (S : ℝ)) := by
        have h1 : (f.b : ℝ) * y ≤ (f.b : ℝ) * ((a : ℝ) / (S : ℝ)) :=
          mul_le_mul_of_nonpos_left yl (Rat.cast_nonpos.mpr pb)
        have h2 : (f.b : ℝ) ≤ (g.bC : ℝ) / (C : ℝ) := by
          rw [le_div_iff₀ hC]
          have : (C : ℚ) * f.b ≤ (g.bC : ℚ) := Int.le_ceil _
          have : (C : ℝ) * (f.b : ℝ) ≤ (g.bC : ℝ) := by exact_mod_cast this
          linarith
        have haR : 0 ≤ (a : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast ha0) hS.le
        have h3 := mul_le_mul_of_nonneg_right h2 haR
        have heq : (g.bC : ℝ) / (C : ℝ) * ((a : ℝ) / (S : ℝ)) = (g.bC : ℝ) * (a : ℝ) / ((C : ℝ) * (S : ℝ)) := by ring
        linarith
      have hsqx := sqFeeI_bound f.x (loSinI l h) (hiSinI l h) sx (le_max_left _ _) X.1 X.2
      have hsqy := sqFeeI_bound f.y (loSinI a b) (hiSinI a b) sy (le_max_left _ _) Y.1 Y.2
      have hsqz := sqFeeI_bound f.z (loSinI (l + a) hb') (hiSinI (l + a) hb') st (le_max_left _ _) T.1 T.2
      have hcap : ((g.capC : ℤ) : ℝ) / (C : ℝ) ≤ (f.cap : ℝ) := by
        rw [div_le_iff₀ hC]
        have : (g.capC : ℚ) ≤ (C : ℚ) * f.cap := Int.floor_le _
        have : (g.capC : ℝ) ≤ (C : ℝ) * (f.cap : ℝ) := by exact_mod_cast this
        linarith
      have hcmpR : (2 * (C : ℝ) * ((hiSinI l h : ℤ) : ℝ) * ((hiSinI a b : ℤ) : ℝ) * ((hiSinI (l + a) hb' : ℤ) : ℝ) +
          (g.aC : ℝ) * (l : ℝ) * ((S : ℝ) * (S : ℝ)) + (g.bC : ℝ) * (a : ℝ) * ((S : ℝ) * (S : ℝ)) +
          4 * (S : ℝ) * (((sqFeeI g.xC (loSinI l h) (hiSinI l h) : ℤ) : ℝ) +
            ((sqFeeI g.yC (loSinI a b) (hiSinI a b) : ℤ) : ℝ) +
            ((sqFeeI g.zC (loSinI (l + a) hb') (hiSinI (l + a) hb') : ℤ) : ℝ))) ≤
          (g.capC : ℝ) * ((S : ℝ) * (S : ℝ) * (S : ℝ)) := by
        exact_mod_cast hcmp
      have hden : 0 < (C : ℝ) * (S : ℝ) ^ 3 := by positivity
      have hdiv := div_le_div_of_nonneg_right hcmpR hden.le
      have hLHS : (2 * (C : ℝ) * ((hiSinI l h : ℤ) : ℝ) * ((hiSinI a b : ℤ) : ℝ) * ((hiSinI (l + a) hb' : ℤ) : ℝ) +
          (g.aC : ℝ) * (l : ℝ) * ((S : ℝ) * (S : ℝ)) + (g.bC : ℝ) * (a : ℝ) * ((S : ℝ) * (S : ℝ)) +
          4 * (S : ℝ) * (((sqFeeI g.xC (loSinI l h) (hiSinI l h) : ℤ) : ℝ) +
            ((sqFeeI g.yC (loSinI a b) (hiSinI a b) : ℤ) : ℝ) +
            ((sqFeeI g.zC (loSinI (l + a) hb') (hiSinI (l + a) hb') : ℤ) : ℝ))) / ((C : ℝ) * (S : ℝ) ^ 3) =
          2 * ((hiSinI l h : ℤ) : ℝ) * ((hiSinI a b : ℤ) : ℝ) * ((hiSinI (l + a) hb' : ℤ) : ℝ) / (S : ℝ) ^ 3 +
          (g.aC : ℝ) * (l : ℝ) / ((C : ℝ) * (S : ℝ)) +
          (g.bC : ℝ) * (a : ℝ) / ((C : ℝ) * (S : ℝ)) +
          4 * ((sqFeeI g.xC (loSinI l h) (hiSinI l h) : ℤ) : ℝ) / ((C : ℝ) * (S : ℝ) ^ 2) +
          4 * ((sqFeeI g.yC (loSinI a b) (hiSinI a b) : ℤ) : ℝ) / ((C : ℝ) * (S : ℝ) ^ 2) +
          4 * ((sqFeeI g.zC (loSinI (l + a) hb') (hiSinI (l + a) hb') : ℤ) : ℝ) / ((C : ℝ) * (S : ℝ) ^ 2) := by
        field_simp [hC.ne', hS.ne']; ring
      have hRHS : (g.capC : ℝ) * ((S : ℝ) * (S : ℝ) * (S : ℝ)) / ((C : ℝ) * (S : ℝ) ^ 3) = (g.capC : ℝ) / (C : ℝ) := by
        field_simp [hC.ne', hS.ne']
      rw [hLHS, hRHS] at hdiv
      dsimp only [goal, g, scaleFee] at *
      linarith only [hdet, ha_term, hb_term, hsqx, hsqy, hsqz, hdiv, hcap]
  have run (n : ℕ) (s : Bool) (l h a b : ℤ) (hl0 : 0 ≤ l) (hlh : l ≤ h) (hh : h ≤ piTop)
      (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ piTop)
      (xl : (l : ℝ) / (S : ℝ) ≤ x) (xh : x ≤ (h : ℝ) / (S : ℝ))
      (yl : (a : ℝ) / (S : ℝ) ≤ y) (yh : y ≤ (b : ℝ) / (S : ℝ))
      (ok : treeI g n s l h a b = true) : goal := by
    induction n generalizing s l h a b with
    | zero => exact accept l h a b hl0 hlh hh ha0 hab hb xl xh yl yh ok
    | succ n ih =>
      by_cases yes : leafI g l h a b = true
      · exact accept l h a b hl0 hlh hh ha0 hab hb xl xh yl yh yes
      cases s
      · simp only [treeI, yes, ite_false, Bool.false_eq_true, Bool.and_eq_true] at ok
        let m : ℤ := (a + b) / 2
        have hma : a ≤ m := by dsimp [m]; omega
        have hmb : m ≤ b := by dsimp [m]; omega
        rcases le_total y ((m : ℝ) / (S : ℝ)) with left | right
        · exact ih true l h a m hl0 hlh hh ha0 hma (hmb.trans hb) xl xh yl left ok.1
        · exact ih true l h m b hl0 hlh hh (ha0.trans hma) hmb hb xl xh right yh ok.2
      · simp only [treeI, yes, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true] at ok
        let m : ℤ := (l + h) / 2
        have hml : l ≤ m := by dsimp [m]; omega
        have hmh : m ≤ h := by dsimp [m]; omega
        rcases le_total x ((m : ℝ) / (S : ℝ)) with left | right
        · exact ih false l m a b hl0 hml (hmh.trans hh) ha0 hab hb xl left yl yh ok.1
        · exact ih false m h a b (hl0.trans hml) hmh hh ha0 hab hb right xh yl yh ok.2
  exact run 32 true 0 piTop 0 piTop (le_refl _) (by decide) (le_refl _) (le_refl _) (by decide) (le_refl _)
    (by simpa using x0) (by linarith) (by simpa using y0) (by linarith) check

theorem physicalFast {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (f : Fee) (pa : f.a ≤ 0) (pb : f.b ≤ 0) (pc : 0 ≤ f.cap) (check : checkFast f = true)
    (g : D.Face) {x y z : Fin D.m} (gx : x ∈ g.val) (gy : y ∈ g.val) (gz : z ∈ g.val)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    area g upperRadius + (f.a : ℝ) * angleAt x g + (f.b : ℝ) * angleAt y g +
      (f.x : ℝ) * B18.TwoEars.Fan.Zero.sideSq D z y +
      (f.y : ℝ) * B18.TwoEars.Fan.Zero.sideSq D x z +
      (f.z : ℝ) * B18.TwoEars.Fan.Zero.sideSq D y x ≤ (f.cap : ℝ) := by
  obtain ⟨r, r0, r1, total, ar, zy, xz', yx⟩ := B18.TwoEars.Fan.Zero.circle_data D hU g gx gy gz xy xz yz
  have X := angle_domain gx; have Y := angle_domain gy; have Z := angle_domain gz
  have cap := angle_bound_fast f pa pb check X.1 Y.1 (by linarith only [total, Z.1])
  rw [show angleAt x g + angleAt y g = Real.pi - angleAt z g by linarith only [total], Real.sin_pi_sub] at cap
  have small : (f.a : ℝ) * angleAt x g + (f.b : ℝ) * angleAt y g ≤ (f.cap : ℝ) :=
    (add_nonpos (mul_nonpos_of_nonpos_of_nonneg (Rat.cast_nonpos.mpr pa) X.1)
      (mul_nonpos_of_nonpos_of_nonneg (Rat.cast_nonpos.mpr pb) Y.1)).trans (Rat.cast_nonneg.mpr pc)
  have rr : r ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ r0 r1 2
  rw [ar, zy, xz', yx]
  linarith only [mul_le_mul_of_nonneg_left small (sub_nonneg.mpr rr), mul_le_mul_of_nonneg_left cap (sq_nonneg r)]

end
end DiskCovering.N30.Lower.B16.K12.TwelveAreaPriceFast
