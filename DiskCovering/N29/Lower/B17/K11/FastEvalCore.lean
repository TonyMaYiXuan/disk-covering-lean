module

public import DiskCovering.N29.Lower.B17.K11.Bisector
public import DiskCovering.N29.Lower.B17.K11.Affine
public import DiskCovering.N29.Lower.B17.K11.OriginalLineProbe
public import DiskCovering.N29.Lower.B17.K11.MarkedRadialProbe
public import DiskCovering.N29.Lower.B17.K11.UnpaidProbe
public import DiskCovering.N29.Lower.B17.K11.AdvanceProbe
public import DiskCovering.N29.Lower.B17.K11.ContractProbe
public import DiskCovering.N29.Lower.NativeKernel
public import DiskCovering.N29.Lower.Classification.NativeIntervalBridge
public import DiskCovering.N29.Lower.B17.K11.U64Proof
meta import DiskCovering.N29.Lower.B17.K11.Bisector
meta import DiskCovering.N29.Lower.B17.K11.Affine
meta import DiskCovering.N29.Lower.B17.K11.OriginalLineProbe
meta import DiskCovering.N29.Lower.B17.K11.MarkedRadialProbe
meta import DiskCovering.N29.Lower.B17.K11.UnpaidProbe
meta import DiskCovering.N29.Lower.B17.K11.AdvanceProbe
meta import DiskCovering.N29.Lower.B17.K11.ContractProbe
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeIntervalBridge
meta import DiskCovering.N29.Lower.B17.K11.U64Proof

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.FastEval
open DiskCovering.N29.Lower.Classification (empty_circle_identity)
open Geometry.Basic (cross dot length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_nonneg vsub)
open Geometry.Rod (orient)

open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open DiskCovering.N29.Lower.Classification
open scoped BigOperators

def scale60 : ℕ := 2 ^ 60
def scale48 : ℕ := 2 ^ 48
def scale30 : ℕ := 2 ^ 30

def roundQ (S : ℕ) (x : ℚ) : ℚ :=
  ((x.num * (S : ℤ) / (x.den : ℤ) : ℤ) : ℚ) / (S : ℚ)

theorem roundQ_bounds {S : ℕ} (hS : 0 < S) (x : ℚ) :
    roundQ S x ≤ x ∧ x ≤ roundQ S x + (1 : ℚ) / S := by
  have hS0 : (0 : ℚ) < S := by exact_mod_cast hS
  have hd0 : (0 : ℤ) < x.den := by exact_mod_cast x.den_pos
  have hdq : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  set n : ℤ := x.num * (S : ℤ)
  set d : ℤ := (x.den : ℤ)
  have hdiv : d * (n / d) + n % d = n := Int.mul_ediv_add_emod n d
  have hrem0 : 0 ≤ n % d := Int.emod_nonneg n (ne_of_gt hd0)
  have hrem1 : n % d < d := Int.emod_lt_of_pos n hd0
  have hle : ((n / d : ℤ) : ℚ) * (x.den : ℚ) ≤ (x.num : ℚ) * (S : ℚ) := by
    have : (n / d) * d ≤ n := by nlinarith only [hdiv, hrem0]
    have hq : (((n / d) * d : ℤ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast this
    simpa [n, d, Int.cast_mul, Int.cast_natCast] using hq
  have hlt : (x.num : ℚ) * (S : ℚ) ≤ (((n / d : ℤ) + 1 : ℤ) : ℚ) * (x.den : ℚ) := by
    have : n ≤ ((n / d) + 1) * d := by nlinarith only [hdiv, hrem1]
    have hq : (n : ℚ) ≤ (((n / d + 1) * d : ℤ) : ℚ) := by exact_mod_cast this
    simpa [n, d, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast] using hq
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := x.num_div_den.symm
  constructor
  · unfold roundQ
    change ((n / d : ℤ) : ℚ) / (S : ℚ) ≤ x
    rw [hx, div_le_div_iff₀ hS0 hdq]
    exact hle
  · unfold roundQ
    change x ≤ ((n / d : ℤ) : ℚ) / (S : ℚ) + (1 : ℚ) / (S : ℚ)
    rw [← add_div, hx, div_le_div_iff₀ hdq hS0]
    simpa [Int.cast_add, Int.cast_one, mul_comm (x.den : ℚ)] using hlt

theorem abs_sub_roundQ_le {S : ℕ} (hS : 0 < S) (x : ℚ) :
    |x - roundQ S x| ≤ (1 : ℚ) / S := by
  obtain ⟨h1, h2⟩ := roundQ_bounds hS x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def roundForm (a : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form) : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form :=
  let c := roundQ scale48 a.center
  let g := Vector.ofFn (fun i => roundQ scale48 (a.grad.get i))
  let e := ((a.error.num * (scale48 : ℤ) / (a.error.den : ℤ) + 7 : ℤ) : ℚ) / (scale48 : ℚ)
  ⟨c, g, e⟩

theorem roundForm_sound {a : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form} {x : Fin 5 → ℝ} {s : ℝ}
    (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x) (ha : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds a x s) : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds (roundForm a) x s := by
  have hS : 0 < scale48 := by decide
  have hc : |(a.center : ℝ) - (roundQ scale48 a.center : ℝ)| ≤ ((1 : ℚ) / scale48 : ℚ) := by
    have := abs_sub_roundQ_le hS a.center
    exact_mod_cast this
  have hg (i : Fin 5) :
      |((a.grad.get i : ℝ) - (roundQ scale48 (a.grad.get i) : ℝ)) * x i| ≤
        (((1 : ℚ) / scale48 : ℚ) : ℝ) := by
    rw [abs_mul]
    have hgi : |(a.grad.get i : ℝ) - (roundQ scale48 (a.grad.get i) : ℝ)| ≤
        ((1 : ℚ) / scale48 : ℚ) := by
      have := abs_sub_roundQ_le hS (a.grad.get i)
      exact_mod_cast this
    calc
      |(a.grad.get i : ℝ) - (roundQ scale48 (a.grad.get i) : ℝ)| * |x i|
        ≤ (((1 : ℚ) / scale48 : ℚ) : ℝ) * 1 :=
          mul_le_mul hgi (hx i) (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have he : a.error ≤
      ((a.error.num * (scale48 : ℤ) / (a.error.den : ℤ) + 1 : ℤ) : ℚ) / (scale48 : ℚ) := by
    have hb := (roundQ_bounds hS a.error).2
    simpa [roundQ, add_div, Int.cast_add, Int.cast_one] using hb
  have heR : (a.error : ℝ) + 6 * (((1 : ℚ) / scale48 : ℚ) : ℝ) ≤ ((roundForm a).error : ℝ) := by
    have hq : a.error + 6 * ((1 : ℚ) / scale48) ≤ (roundForm a).error := by
      have : ((a.error.num * (scale48 : ℤ) / (a.error.den : ℤ) + 1 : ℤ) : ℚ) / (scale48 : ℚ) +
          6 * ((1 : ℚ) / scale48) = (roundForm a).error := by
        simp only [roundForm, Int.cast_add, Int.cast_ofNat, Int.cast_one]
        ring
      linarith
    exact_mod_cast hq
  have hsum :
      |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart a x - DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart (roundForm a) x| ≤
        5 * (((1 : ℚ) / scale48 : ℚ) : ℝ) := by
    have hdiff : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart a x - DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart (roundForm a) x =
        ∑ i : Fin 5, ((a.grad.get i : ℝ) - (roundQ scale48 (a.grad.get i) : ℝ)) * x i := by
      simp only [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart, roundForm, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.get_ofFn, ← Finset.sum_sub_distrib, sub_mul]
    rw [hdiff]
    calc
      |∑ i : Fin 5, ((a.grad.get i : ℝ) - (roundQ scale48 (a.grad.get i) : ℝ)) * x i|
        ≤ ∑ i : Fin 5, |((a.grad.get i : ℝ) - (roundQ scale48 (a.grad.get i) : ℝ)) * x i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 5, (((1 : ℚ) / scale48 : ℚ) : ℝ) :=
          Finset.sum_le_sum fun i _ => hg i
      _ = 5 * (((1 : ℚ) / scale48 : ℚ) : ℝ) := by simp
  have hsplit : s - (((roundForm a).center : ℝ) + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart (roundForm a) x) =
      (s - ((a.center : ℝ) + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart a x)) +
      ((a.center : ℝ) - ((roundForm a).center : ℝ)) +
      (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart a x - DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart (roundForm a) x) := by ring
  unfold DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds
  rw [hsplit]
  dsimp only [roundForm] at heR hsum ⊢
  have h1 : |s - ((a.center : ℝ) + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart a x) + ((a.center : ℝ) - (roundQ scale48 a.center : ℝ)) +
      (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart a x - DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart ⟨roundQ scale48 a.center, Vector.ofFn (fun i => roundQ scale48 (a.grad.get i)),
        ((a.error.num * (scale48 : ℤ) / (a.error.den : ℤ) + 7 : ℤ) : ℚ) / (scale48 : ℚ)⟩ x)| ≤
      |s - ((a.center : ℝ) + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart a x)| + |(a.center : ℝ) - (roundQ scale48 a.center : ℝ)| +
      |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart a x - DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart ⟨roundQ scale48 a.center, Vector.ofFn (fun i => roundQ scale48 (a.grad.get i)),
        ((a.error.num * (scale48 : ℤ) / (a.error.den : ℤ) + 7 : ℤ) : ℚ) / (scale48 : ℚ)⟩ x| := by
    calc
      _ ≤ |s - ((a.center : ℝ) + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart a x) + ((a.center : ℝ) - (roundQ scale48 a.center : ℝ))| + _ := abs_add_le _ _
      _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
  change |s - ((a.center : ℝ) + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart a x)| ≤ (a.error : ℝ) at ha
  change |(a.center : ℝ) - (roundQ scale48 a.center : ℝ)| ≤ ((1 : ℚ) / scale48 : ℚ) at hc
  linarith only [h1, ha, hc, hsum, heR]

private def taylorFactor (sine : Bool) (n : ℕ) : ℕ :=
  if sine then (2 * n + 2) * (2 * n + 3) else (2 * n + 1) * (2 * n + 2)

private theorem taylorFactor_pos (sine : Bool) (n : ℕ) : 0 < taylorFactor sine n := by
  cases sine <;> simp [taylorFactor]

private theorem integerTaylor_den_pos (sine : Bool) (n : ℤ) (d : ℕ) (hd : 0 < d) (k : ℕ) :
    0 < (Lower.NativeKernel.Trig.integerTaylor sine n d k).2.2 := by
  induction k with
  | zero =>
    cases sine <;> simp [Lower.NativeKernel.Trig.integerTaylor]
    exact_mod_cast hd
  | succ k ih =>
    simp only [Lower.NativeKernel.Trig.integerTaylor]
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    have hf : 0 < (Lower.NativeKernel.Trig.taylorFactor sine k : ℤ) := by
      cases sine <;> simp [Lower.NativeKernel.Trig.taylorFactor] <;> positivity
    exact mul_pos ih (mul_pos (mul_pos hd' hd') hf)

private theorem integerTaylor_ratio_eq (sine : Bool) (x : ℚ) (k : ℕ) :
    let (term, sum, den) := Lower.NativeKernel.Trig.integerTaylor sine x.num x.den k
    ((term : ℚ) / (den : ℚ), (sum : ℚ) / (den : ℚ)) =
      if sine then Exact.Interval.RationalTrig.sinTaylorState x k else Exact.Interval.RationalTrig.cosTaylorState x k := by
  induction k with
  | zero =>
    cases sine <;> simp [Lower.NativeKernel.Trig.integerTaylor, Exact.Interval.RationalTrig.sinTaylorState,
      Exact.Interval.RationalTrig.cosTaylorState, Rat.num_div_den]
  | succ k ih =>
    set st := Lower.NativeKernel.Trig.integerTaylor sine x.num x.den k
    have hden : 0 < st.2.2 := integerTaylor_den_pos sine x.num x.den x.den_pos k
    have hden' : (st.2.2 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hden
    have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt x.den_pos
    have hfpos : 0 < Lower.NativeKernel.Trig.taylorFactor sine k := by
      unfold Lower.NativeKernel.Trig.taylorFactor; cases sine <;> simp
    have hf' : (Lower.NativeKernel.Trig.taylorFactor sine k : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hfpos
    have hxn : (x.num : ℚ) = x * (x.den : ℚ) := (div_eq_iff hxd).mp x.num_div_den
    have hstep :
        (((-st.1 * (x.num * x.num) : ℤ) : ℚ) / ((st.2.2 * ((x.den : ℤ) * (x.den : ℤ) * (Lower.NativeKernel.Trig.taylorFactor sine k : ℤ)) : ℤ) : ℚ),
         ((st.2.1 * ((x.den : ℤ) * (x.den : ℤ) * (Lower.NativeKernel.Trig.taylorFactor sine k : ℤ)) + -st.1 * (x.num * x.num) : ℤ) : ℚ) /
           ((st.2.2 * ((x.den : ℤ) * (x.den : ℤ) * (Lower.NativeKernel.Trig.taylorFactor sine k : ℤ)) : ℤ) : ℚ)) =
        (-((st.1 : ℚ) / (st.2.2 : ℚ)) * x ^ 2 / (Lower.NativeKernel.Trig.taylorFactor sine k : ℚ),
          ((st.2.1 : ℚ) / (st.2.2 : ℚ)) + (-((st.1 : ℚ) / (st.2.2 : ℚ)) * x ^ 2 / (Lower.NativeKernel.Trig.taylorFactor sine k : ℚ))) := by
      push_cast; rw [hxn]; exact Prod.ext (by field_simp) (by field_simp)
    cases sine
    · simp only [Bool.false_eq_true, ite_false] at ih ⊢
      rw [Exact.Interval.RationalTrig.cosTaylorState, ← ih]
      simpa only [Lower.NativeKernel.Trig.integerTaylor, Lower.NativeKernel.Trig.taylorFactor,
        Bool.false_eq_true, ite_false, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hstep
    · simp only [ite_true] at ih ⊢
      rw [Exact.Interval.RationalTrig.sinTaylorState, ← ih]
      simpa only [Lower.NativeKernel.Trig.integerTaylor, Lower.NativeKernel.Trig.taylorFactor,
        ite_true, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hstep

def chord60 (cosine : Bool) (x : ℚ) : Bounds :=
  if |x| ≤ 7 then
    let (_, s, d) := Lower.NativeKernel.Trig.integerTaylor (!cosine) x.num x.den 24
    let q := s * (scale60 : ℤ) / d
    ⟨((q - 1 : ℤ) : ℚ) / (scale60 : ℚ), ((q + 2 : ℤ) : ℚ) / (scale60 : ℚ)⟩
  else ⟨-1, 1⟩

theorem chord60_sound (cosine : Bool) (x : ℚ) : Contains (chord60 cosine x) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave cosine x) := by
  by_cases hx : |x| ≤ 7
  · simp only [chord60, hx, ite_true]
    set st := Lower.NativeKernel.Trig.integerTaylor (!cosine) x.num x.den 24
    have hd : 0 < st.2.2 := integerTaylor_den_pos (!cosine) x.num x.den x.den_pos 24
    have hdq : (0 : ℚ) < st.2.2 := by exact_mod_cast hd
    have hS : (0 : ℚ) < scale60 := by norm_num [scale60]
    set n : ℤ := st.2.1 * (scale60 : ℤ)
    set q : ℤ := n / st.2.2
    have hdiv : st.2.2 * q + n % st.2.2 = n := Int.mul_ediv_add_emod n st.2.2
    have hrem0 : 0 ≤ n % st.2.2 := Int.emod_nonneg n (ne_of_gt hd)
    have hrem1 : n % st.2.2 < st.2.2 := Int.emod_lt_of_pos n hd
    have hq1 : ((q : ℤ) : ℚ) / (scale60 : ℚ) ≤ (st.2.1 : ℚ) / (st.2.2 : ℚ) := by
      rw [div_le_div_iff₀ hS hdq]
      have : q * st.2.2 ≤ n := by nlinarith only [hdiv, hrem0]
      have h' : ((q * st.2.2 : ℤ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast this
      simpa [n, Int.cast_mul, Int.cast_natCast] using h'
    have hq2 : (st.2.1 : ℚ) / (st.2.2 : ℚ) ≤ ((q + 1 : ℤ) : ℚ) / (scale60 : ℚ) := by
      rw [div_le_div_iff₀ hdq hS]
      have : n ≤ (q + 1) * st.2.2 := by nlinarith only [hdiv, hrem1]
      have h' : (n : ℚ) ≤ (((q + 1) * st.2.2 : ℤ) : ℚ) := by exact_mod_cast this
      simpa [n, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast, mul_comm (st.2.2 : ℚ)] using h'
    have herr : Exact.Interval.RationalTrig.radianError ≤ (1 : ℚ) / (scale60 : ℚ) := by
      norm_num [Exact.Interval.RationalTrig.radianError, scale60]
    have hloQ : ((q - 1 : ℤ) : ℚ) / (scale60 : ℚ) ≤ (st.2.1 : ℚ) / (st.2.2 : ℚ) - Exact.Interval.RationalTrig.radianError := by
      have : ((q - 1 : ℤ) : ℚ) / (scale60 : ℚ) = ((q : ℤ) : ℚ) / (scale60 : ℚ) - (1 : ℚ) / (scale60 : ℚ) := by
        simp [sub_div]
      linarith
    have hhiQ : (st.2.1 : ℚ) / (st.2.2 : ℚ) + Exact.Interval.RationalTrig.radianError ≤ ((q + 2 : ℤ) : ℚ) / (scale60 : ℚ) := by
      have : ((q + 2 : ℤ) : ℚ) / (scale60 : ℚ) = ((q + 1 : ℤ) : ℚ) / (scale60 : ℚ) + (1 : ℚ) / (scale60 : ℚ) := by
        simp [add_div]; ring
      linarith
    have hratio := congrArg Prod.snd (integerTaylor_ratio_eq (!cosine) x 24)
    set sRat : ℚ := (st.2.1 : ℚ) / (st.2.2 : ℚ)
    have hloR : (((q - 1 : ℤ) : ℝ) / (scale60 : ℝ)) ≤
        (sRat : ℝ) - (Exact.Interval.RationalTrig.radianError : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hloQ
      simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using h
    have hhiR : (sRat : ℝ) + (Exact.Interval.RationalTrig.radianError : ℝ) ≤
        (((q + 2 : ℤ) : ℝ) / (scale60 : ℝ)) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hhiQ
      simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using h
    cases cosine
    · simp only [Bool.not_false, ite_true] at hratio
      have enc := Exact.Interval.RationalTrig.sinRadian_enclosed x hx
      simp only [Exact.Interval.RationalTrig.sinRadianBounds, Exact.Interval.RationalTrig.sinTaylor] at enc
      rw [Rat.cast_sub, Rat.cast_add, ← hratio] at enc
      simpa [chord60, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave, Contains] using And.intro (hloR.trans enc.1) (enc.2.trans hhiR)
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hratio
      have enc := Exact.Interval.RationalTrig.cosRadian_enclosed x hx
      simp only [Exact.Interval.RationalTrig.cosRadianBounds, Exact.Interval.RationalTrig.cosTaylor] at enc
      rw [Rat.cast_sub, Rat.cast_add, ← hratio] at enc
      simpa [chord60, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave, Contains] using And.intro (hloR.trans enc.1) (enc.2.trans hhiR)
  · simp only [chord60, hx, ite_false, Contains]
    cases cosine <;> simp [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave]
    · exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    · exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

def chord60Mid (cosine : Bool) (x : ℚ) : ℤ :=
  if |x| ≤ 7 then
    let (_, s, d) := Lower.NativeKernel.Trig.integerTaylor (!cosine) x.num x.den 24
    s * (scale60 : ℤ) / d
  else 0

theorem chord60Mid_bound (cosine : Bool) (x : ℚ) (hx : |x| ≤ 7) :
    |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave cosine x - ((chord60Mid cosine x : ℝ) / (scale60 : ℝ))| ≤ (2 : ℝ) / (scale60 : ℝ) := by
  have hS : (0 : ℝ) < (scale60 : ℝ) := by norm_num [scale60]
  have hc := chord60_sound cosine x
  simp only [chord60, hx, ite_true, Contains] at hc
  dsimp only [chord60Mid]; simp only [hx, ite_true]
  push_cast at hc ⊢
  rw [sub_div, add_div] at hc
  have h12 : (1 : ℝ) / (scale60 : ℝ) ≤ (2 : ℝ) / (scale60 : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) hS.le
  rw [_root_.abs_le]
  constructor <;> linarith [hc.1, hc.2, h12]

def trig256 : Array (ℤ × ℤ) :=
  (Array.range 406).map fun (k : ℕ) =>
    let x : ℚ := ((k : ℤ) : ℚ) / 256
    (chord60Mid true x, chord60Mid false x)

private theorem trig256_size : trig256.size = 406 := by simp [trig256]

private theorem trig256_get {k : ℕ} (hk : k < 406) :
    trig256[k]! = (chord60Mid true (((k : ℤ) : ℚ) / 256), chord60Mid false (((k : ℤ) : ℚ) / 256)) := by
  have h1 : k < trig256.size := by simpa [trig256_size] using hk
  rw [getElem!_pos _ k h1]
  simp only [trig256, Array.getElem_map, Array.getElem_range]

noncomputable section
private def cos4R (x : ℝ) : ℝ := 1 - x ^ 2 / 2 + x ^ 4 / 24
private def sin5R (x : ℝ) : ℝ := x - x ^ 3 / 6 + x ^ 5 / 120
private def expT6 (x : ℝ) : ℂ := (cos4R x : ℂ) + (sin5R x : ℂ) * Complex.I

private theorem expT6_eq_sum (x : ℝ) :
    expT6 x = ∑ m ∈ Finset.range 6, ((x : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.factorial, Nat.cast_one, div_one, expT6, cos4R, sin5R]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hi2]; ring
  have hi4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hi2]; ring
  have hi5 : Complex.I ^ 5 = Complex.I := by
    calc Complex.I ^ 5 = Complex.I ^ 4 * Complex.I := by ring
      _ = Complex.I := by rw [hi4]; ring
  simp only [mul_pow, hi2, hi3, hi4, hi5]
  push_cast
  norm_num [Nat.factorial]
  ring

private theorem expT6_error (x : ℝ) (hx : |x| ≤ 1 / 512) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - expT6 x‖ ≤ (1 : ℝ) / (scale60 : ℝ) := by
  have hnorm : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have hstep : ‖(x : ℂ) * Complex.I‖ / (Nat.succ 6 : ℝ) ≤ (1 : ℝ) / 2 := by
    rw [hnorm]; linarith
  have h := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 6) hstep
  have hp : ‖(x : ℂ) * Complex.I‖ ^ 6 / (Nat.factorial 6 : ℝ) * 2 ≤ (1 : ℝ) / (scale60 : ℝ) := by
    rw [hnorm]
    calc
      |x| ^ 6 / (Nat.factorial 6 : ℝ) * 2
        ≤ (1 / 512 : ℝ) ^ 6 / (Nat.factorial 6 : ℝ) * 2 := by gcongr
      _ ≤ (1 : ℝ) / (scale60 : ℝ) := by norm_num [Nat.factorial, scale60]
  rw [expT6_eq_sum]
  exact h.trans hp

private theorem cos4_error (x : ℝ) (hx : |x| ≤ 1 / 512) :
    |Real.cos x - cos4R x| ≤ (1 : ℝ) / (scale60 : ℝ) := by
  have h := expT6_error x hx
  have hr := Complex.abs_re_le_norm (Complex.exp ((x : ℂ) * Complex.I) - expT6 x)
  rw [Complex.sub_re, show (expT6 x).re = cos4R x by simp [expT6, Complex.add_re, Complex.mul_re],
    Complex.exp_ofReal_mul_I_re] at hr
  simpa [sub_eq_add_neg] using hr.trans h

private theorem sin5_error (x : ℝ) (hx : |x| ≤ 1 / 512) :
    |Real.sin x - sin5R x| ≤ (1 : ℝ) / (scale60 : ℝ) := by
  have h := expT6_error x hx
  have hi := Complex.abs_im_le_norm (Complex.exp ((x : ℂ) * Complex.I) - expT6 x)
  rw [Complex.sub_im, show (expT6 x).im = sin5R x by simp [expT6, Complex.add_im, Complex.mul_im],
    Complex.exp_ofReal_mul_I_im] at hi
  simpa [sub_eq_add_neg] using hi.trans h
end

private theorem ediv_abs_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    |((a / b : ℤ) : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdiv : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  have hm0 : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
  have hm1 : a % b < b := Int.emod_lt_of_pos a hb
  have hdR : (b : ℝ) * ((a / b : ℤ) : ℝ) + ((a % b : ℤ) : ℝ) = (a : ℝ) := by exact_mod_cast hdiv
  have hm0R : (0 : ℝ) ≤ ((a % b : ℤ) : ℝ) := by exact_mod_cast hm0
  have hm1R : ((a % b : ℤ) : ℝ) < (b : ℝ) := by exact_mod_cast hm1
  rw [_root_.abs_le]
  constructor
  · have h1 : (a : ℝ) - (b : ℝ) ≤ (b : ℝ) * ((a / b : ℤ) : ℝ) := by linarith
    have hdiv1 : ((a : ℝ) - (b : ℝ)) / (b : ℝ) ≤ ((a / b : ℤ) : ℝ) :=
      (div_le_iff₀ hbR).mpr (by linarith)
    rw [sub_div, div_self hbR.ne'] at hdiv1
    linarith
  · have h2 : (b : ℝ) * ((a / b : ℤ) : ℝ) ≤ (a : ℝ) := by linarith
    have h3 : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := (le_div_iff₀ hbR).mpr (by linarith)
    linarith

private theorem trigTaylor_pair_err (θ : ℝ) (δ : ℚ) (hδR : |(δ : ℝ)| ≤ 1 / 512)
    (cK sK S : ℤ) (hS0 : 0 < S) (hSinv : (S : ℝ) = 2 ^ 60) (hScale : (scale60 : ℝ) = (S : ℝ))
    (hcK_err : |Real.cos θ - (cK : ℝ) / (S : ℝ)| ≤ 2 / (S : ℝ))
    (hsK_err : |Real.sin θ - (sK : ℝ) / (S : ℝ)| ≤ 2 / (S : ℝ)) :
    let d0 : ℤ := δ.num * S / (δ.den : ℤ)
    let d2 : ℤ := d0 * d0 / S
    let d3 : ℤ := d2 * d0 / S
    let d4 : ℤ := d2 * d2 / S
    let d5 : ℤ := d4 * d0 / S
    let c4 : ℤ := S - d2 / 2 + d4 / 24
    let s5 : ℤ := d0 - d3 / 6 + d5 / 120
    |Real.cos (θ + (δ : ℝ)) - ((cK * c4 - sK * s5 : ℤ) : ℝ) / ((S * S : ℤ) : ℝ)| ≤ 16 / (S : ℝ) ∧
    |Real.sin (θ + (δ : ℝ)) - ((sK * c4 + cK * s5 : ℤ) : ℝ) / ((S * S : ℤ) : ℝ)| ≤ 16 / (S : ℝ) := by
  intro d0 d2 d3 d4 d5 c4 s5
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS0
  have hcK_abs : |(cK : ℝ) / (S : ℝ)| ≤ 1 + 2 / (S : ℝ) := by
    have h1 := Real.abs_cos_le_one θ
    have h2 := abs_sub_abs_le_abs_sub ((cK : ℝ) / (S : ℝ)) (Real.cos θ)
    rw [abs_sub_comm] at h2
    linarith [hcK_err]
  have hsK_abs : |(sK : ℝ) / (S : ℝ)| ≤ 1 + 2 / (S : ℝ) := by
    have h1 := Real.abs_sin_le_one θ
    have h2 := abs_sub_abs_le_abs_sub ((sK : ℝ) / (S : ℝ)) (Real.sin θ)
    rw [abs_sub_comm] at h2
    linarith [hsK_err]
  have hdd : (0 : ℤ) < (δ.den : ℤ) := by exact_mod_cast δ.den_pos
  have hd0_err : |(d0 : ℝ) / (S : ℝ) - (δ : ℝ)| ≤ 1 / (S : ℝ) := by
    have hdiv := ediv_abs_le (δ.num * S) hdd
    have heq : ((δ.num * S : ℤ) : ℝ) / (δ.den : ℝ) / (S : ℝ) = (δ : ℝ) := by
      have hnd : ((δ.num : ℝ) / (δ.den : ℝ)) = (δ : ℝ) := by
        simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
          congrArg (Rat.cast : ℚ → ℝ) δ.num_div_den
      push_cast
      rw [div_div, mul_comm (δ.den : ℝ) (S : ℝ), ← div_div, mul_div_assoc, div_self hSR.ne',
        mul_one]
      exact hnd
    have hsub : (d0 : ℝ) / (S : ℝ) - (δ : ℝ) = ((d0 : ℝ) - ((δ.num * S : ℤ) : ℝ) / (δ.den : ℝ)) / (S : ℝ) := by
      rw [sub_div, heq]
    rw [hsub, abs_div, abs_of_pos hSR]
    exact div_le_div_of_nonneg_right (by simpa [d0] using hdiv) hSR.le
  set r0 : ℝ := (d0 : ℝ) / (S : ℝ)
  have hr0_abs : |r0| ≤ 1 / 512 + 1 / (S : ℝ) := by
    have := abs_sub_abs_le_abs_sub r0 (δ : ℝ)
    linarith [hδR, hd0_err]
  have hr0_bd : |r0| ≤ 1 / 500 := by
    have hSbig : 1 / (S : ℝ) ≤ 1 / 500 - 1 / 512 := by
      rw [hSinv]; norm_num
    linarith
  have hd2_err : |(d2 : ℝ) / (S : ℝ) - r0 ^ 2| ≤ 1 / (S : ℝ) := by
    have hdiv := ediv_abs_le (d0 * d0) hS0
    have heq : ((d0 * d0 : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = r0 ^ 2 := by
      dsimp [r0]; push_cast; ring
    have hsub : (d2 : ℝ) / (S : ℝ) - r0 ^ 2 = ((d2 : ℝ) - ((d0 * d0 : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by
      rw [sub_div, heq]
    rw [hsub, abs_div, abs_of_pos hSR]
    exact div_le_div_of_nonneg_right hdiv hSR.le
  have hd3_err : |(d3 : ℝ) / (S : ℝ) - r0 ^ 3| ≤ 2 / (S : ℝ) := by
    have hdiv := ediv_abs_le (d2 * d0) hS0
    have h1 : |(d3 : ℝ) / (S : ℝ) - ((d2 : ℝ) / (S : ℝ)) * r0| ≤ 1 / (S : ℝ) := by
      have heq : ((d2 * d0 : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = ((d2 : ℝ) / (S : ℝ)) * r0 := by
        dsimp [r0]; push_cast; ring
      have hsub : (d3 : ℝ) / (S : ℝ) - ((d2 : ℝ) / (S : ℝ)) * r0 =
          ((d3 : ℝ) - ((d2 * d0 : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by rw [sub_div, heq]
      rw [hsub, abs_div, abs_of_pos hSR]
      exact div_le_div_of_nonneg_right hdiv hSR.le
    have h2 : |((d2 : ℝ) / (S : ℝ)) * r0 - r0 ^ 3| ≤ 1 / (S : ℝ) := by
      rw [show ((d2 : ℝ) / (S : ℝ)) * r0 - r0 ^ 3 = ((d2 : ℝ) / (S : ℝ) - r0 ^ 2) * r0 by ring, abs_mul]
      calc
        _ ≤ (1 / (S : ℝ)) * (1 / 500) := mul_le_mul hd2_err hr0_bd (abs_nonneg _) (by positivity)
        _ ≤ 1 / (S : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (S : ℝ) by positivity]
    calc
      |(d3 : ℝ) / (S : ℝ) - r0 ^ 3|
        = |((d3 : ℝ) / (S : ℝ) - ((d2 : ℝ) / (S : ℝ)) * r0) + (((d2 : ℝ) / (S : ℝ)) * r0 - r0 ^ 3)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 / (S : ℝ) + 1 / (S : ℝ) := add_le_add h1 h2
      _ = 2 / (S : ℝ) := by ring
  have hd4_err : |(d4 : ℝ) / (S : ℝ) - r0 ^ 4| ≤ 2 / (S : ℝ) := by
    have hdiv := ediv_abs_le (d2 * d2) hS0
    have h1 : |(d4 : ℝ) / (S : ℝ) - ((d2 : ℝ) / (S : ℝ)) ^ 2| ≤ 1 / (S : ℝ) := by
      have heq : ((d2 * d2 : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = ((d2 : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
      have hsub : (d4 : ℝ) / (S : ℝ) - ((d2 : ℝ) / (S : ℝ)) ^ 2 =
          ((d4 : ℝ) - ((d2 * d2 : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by rw [sub_div, heq]
      rw [hsub, abs_div, abs_of_pos hSR]
      exact div_le_div_of_nonneg_right hdiv hSR.le
    have h2 : |((d2 : ℝ) / (S : ℝ)) ^ 2 - r0 ^ 4| ≤ 1 / (S : ℝ) := by
      rw [show ((d2 : ℝ) / (S : ℝ)) ^ 2 - r0 ^ 4 = ((d2 : ℝ) / (S : ℝ) - r0 ^ 2) * ((d2 : ℝ) / (S : ℝ) + r0 ^ 2) by ring, abs_mul]
      have hsum : |(d2 : ℝ) / (S : ℝ) + r0 ^ 2| ≤ 1 := by
        have ha := abs_add_le ((d2 : ℝ) / (S : ℝ)) (r0 ^ 2)
        have hr2 : |r0 ^ 2| ≤ (1 / 500) ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hr0_bd 2
        have hS1 : 1 / (S : ℝ) ≤ 1 / 2 := by rw [hSinv]; norm_num
        have hd2_abs' : |(d2 : ℝ) / (S : ℝ)| ≤ (1 / 500) ^ 2 + 1 / (S : ℝ) := by
          have := abs_sub_abs_le_abs_sub ((d2 : ℝ) / (S : ℝ)) (r0 ^ 2)
          linarith [hd2_err]
        linarith
      calc
        _ ≤ (1 / (S : ℝ)) * 1 := mul_le_mul hd2_err hsum (abs_nonneg _) (by positivity)
        _ = 1 / (S : ℝ) := mul_one _
    calc
      |(d4 : ℝ) / (S : ℝ) - r0 ^ 4|
        = |((d4 : ℝ) / (S : ℝ) - ((d2 : ℝ) / (S : ℝ)) ^ 2) + (((d2 : ℝ) / (S : ℝ)) ^ 2 - r0 ^ 4)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 / (S : ℝ) + 1 / (S : ℝ) := add_le_add h1 h2
      _ = 2 / (S : ℝ) := by ring
  have hd5_err : |(d5 : ℝ) / (S : ℝ) - r0 ^ 5| ≤ 2 / (S : ℝ) := by
    have hdiv := ediv_abs_le (d4 * d0) hS0
    have h1 : |(d5 : ℝ) / (S : ℝ) - ((d4 : ℝ) / (S : ℝ)) * r0| ≤ 1 / (S : ℝ) := by
      have heq : ((d4 * d0 : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = ((d4 : ℝ) / (S : ℝ)) * r0 := by
        dsimp [r0]; push_cast; ring
      have hsub : (d5 : ℝ) / (S : ℝ) - ((d4 : ℝ) / (S : ℝ)) * r0 =
          ((d5 : ℝ) - ((d4 * d0 : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by rw [sub_div, heq]
      rw [hsub, abs_div, abs_of_pos hSR]
      exact div_le_div_of_nonneg_right hdiv hSR.le
    have h2 : |((d4 : ℝ) / (S : ℝ)) * r0 - r0 ^ 5| ≤ 1 / (S : ℝ) := by
      rw [show ((d4 : ℝ) / (S : ℝ)) * r0 - r0 ^ 5 = ((d4 : ℝ) / (S : ℝ) - r0 ^ 4) * r0 by ring, abs_mul]
      calc
        _ ≤ (2 / (S : ℝ)) * (1 / 500) := mul_le_mul hd4_err hr0_bd (abs_nonneg _) (by positivity)
        _ = (1 / 250 : ℝ) * (1 / (S : ℝ)) := by ring
        _ ≤ 1 * (1 / (S : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 1 / (S : ℝ) := one_mul _
    calc
      |(d5 : ℝ) / (S : ℝ) - r0 ^ 5|
        = |((d5 : ℝ) / (S : ℝ) - ((d4 : ℝ) / (S : ℝ)) * r0) + (((d4 : ℝ) / (S : ℝ)) * r0 - r0 ^ 5)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 / (S : ℝ) + 1 / (S : ℝ) := add_le_add h1 h2
      _ = 2 / (S : ℝ) := by ring
  have hc4_diff : |cos4R (δ : ℝ) - cos4R r0| ≤ 1 / (S : ℝ) := by
    have heq : cos4R (δ : ℝ) - cos4R r0 =
        ((δ : ℝ) - r0) * (-((δ : ℝ) + r0) / 2 + ((δ : ℝ) ^ 3 + (δ : ℝ) ^ 2 * r0 + (δ : ℝ) * r0 ^ 2 + r0 ^ 3) / 24) := by
      dsimp [cos4R]; ring
    rw [heq, abs_mul]
    have hd500 : |(δ : ℝ)| ≤ 1 / 500 := hδR.trans (by norm_num)
    have hf : |-((δ : ℝ) + r0) / 2 + ((δ : ℝ) ^ 3 + (δ : ℝ) ^ 2 * r0 + (δ : ℝ) * r0 ^ 2 + r0 ^ 3) / 24| ≤ 1 := by
      have ha : |-((δ : ℝ) + r0) / 2| ≤ 1 / 500 := by
        rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc
          |(δ : ℝ) + r0| / 2 ≤ (|(δ : ℝ)| + |r0|) / 2 :=
            div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
          _ ≤ (1 / 500 + 1 / 500) / 2 := by linarith
          _ = 1 / 500 := by norm_num
      have hb : |((δ : ℝ) ^ 3 + (δ : ℝ) ^ 2 * r0 + (δ : ℝ) * r0 ^ 2 + r0 ^ 3) / 24| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
        have hd_le1 : |(δ : ℝ)| ≤ 1 := hd500.trans (by norm_num)
        have hr_le1 : |r0| ≤ 1 := hr0_bd.trans (by norm_num)
        have h30 : |(δ : ℝ) ^ 3| ≤ 1 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hd_le1 3).trans (by norm_num)
        have h21 : |(δ : ℝ) ^ 2 * r0| ≤ 1 := by
          rw [abs_mul, abs_pow]
          exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd_le1 2) hr_le1 (abs_nonneg _) (by positivity)).trans (by norm_num)
        have h12 : |(δ : ℝ) * r0 ^ 2| ≤ 1 := by
          rw [abs_mul, abs_pow]
          exact (mul_le_mul hd_le1 (pow_le_pow_left₀ (abs_nonneg _) hr_le1 2)
            (pow_nonneg (abs_nonneg _) 2) (by positivity)).trans (by norm_num)
        have h03 : |r0 ^ 3| ≤ 1 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hr_le1 3).trans (by norm_num)
        have hsum : |(δ : ℝ) ^ 3 + (δ : ℝ) ^ 2 * r0 + (δ : ℝ) * r0 ^ 2 + r0 ^ 3| ≤ 4 := by
          calc
            _ ≤ |(δ : ℝ) ^ 3 + (δ : ℝ) ^ 2 * r0 + (δ : ℝ) * r0 ^ 2| + |r0 ^ 3| := abs_add_le _ _
            _ ≤ |(δ : ℝ) ^ 3 + (δ : ℝ) ^ 2 * r0| + |(δ : ℝ) * r0 ^ 2| + |r0 ^ 3| := add_le_add (abs_add_le _ _) le_rfl
            _ ≤ |(δ : ℝ) ^ 3| + |(δ : ℝ) ^ 2 * r0| + |(δ : ℝ) * r0 ^ 2| + |r0 ^ 3| :=
                add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
            _ ≤ 4 := by linarith
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    calc
      |(δ : ℝ) - r0| * _ ≤ (1 / (S : ℝ)) * 1 := mul_le_mul (by rw [abs_sub_comm]; exact hd0_err) hf (abs_nonneg _) (by positivity)
      _ = 1 / (S : ℝ) := mul_one _
  have abs_sub' (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    rw [sub_eq_add_neg]; exact (abs_add_le x (-y)).trans (by rw [abs_neg])
  have hs5_diff : |sin5R (δ : ℝ) - sin5R r0| ≤ 3 / (2 * (S : ℝ)) := by
    have heq : sin5R (δ : ℝ) - sin5R r0 =
        ((δ : ℝ) - r0) * (1 - ((δ : ℝ) ^ 2 + (δ : ℝ) * r0 + r0 ^ 2) / 6 +
          ((δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2 + (δ : ℝ) * r0 ^ 3 + r0 ^ 4) / 120) := by
      dsimp [sin5R]; ring
    rw [heq, abs_mul]
    have hd_le1 : |(δ : ℝ)| ≤ 1 := hδR.trans (by norm_num)
    have hr_le1 : |r0| ≤ 1 := hr0_bd.trans (by norm_num)
    have hd12 : |(δ : ℝ)| ≤ 1 / 2 := hδR.trans (by norm_num)
    have hr12 : |r0| ≤ 1 / 2 := hr0_bd.trans (by norm_num)
    have ha : |((δ : ℝ) ^ 2 + (δ : ℝ) * r0 + r0 ^ 2) / 6| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have h1 : |(δ : ℝ) ^ 2| ≤ 1 / 4 := by
        rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hd12 2).trans (by norm_num)
      have h2 : |(δ : ℝ) * r0| ≤ 1 / 4 := by
        rw [abs_mul]; exact (mul_le_mul hd12 hr12 (abs_nonneg _) (by positivity)).trans (by norm_num)
      have h3 : |r0 ^ 2| ≤ 1 / 4 := by
        rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hr12 2).trans (by norm_num)
      have hsum : |(δ : ℝ) ^ 2 + (δ : ℝ) * r0 + r0 ^ 2| ≤ 3 / 4 := by
        calc
          _ ≤ |(δ : ℝ) ^ 2 + (δ : ℝ) * r0| + |r0 ^ 2| := abs_add_le _ _
          _ ≤ |(δ : ℝ) ^ 2| + |(δ : ℝ) * r0| + |r0 ^ 2| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ 3 / 4 := by linarith
      linarith
    have hb : |((δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2 + (δ : ℝ) * r0 ^ 3 + r0 ^ 4) / 120| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
      have m4 {a b : ℝ} (ha1 : |a| ≤ 1) (hb1 : |b| ≤ 1) (m n : ℕ) : |a ^ m * b ^ n| ≤ 1 := by
        rw [abs_mul, abs_pow, abs_pow]
        exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha1 m) (pow_le_pow_left₀ (abs_nonneg _) hb1 n)
          (pow_nonneg (abs_nonneg _) n) (by positivity)).trans (by norm_num)
      have hsum : |(δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2 + (δ : ℝ) * r0 ^ 3 + r0 ^ 4| ≤ 5 := by
        have s40 : |(δ : ℝ) ^ 4| ≤ 1 := by simpa using m4 hd_le1 hr_le1 4 0
        have s31 : |(δ : ℝ) ^ 3 * r0| ≤ 1 := by simpa using m4 hd_le1 hr_le1 3 1
        have s22 : |(δ : ℝ) ^ 2 * r0 ^ 2| ≤ 1 := m4 hd_le1 hr_le1 2 2
        have s13 : |(δ : ℝ) * r0 ^ 3| ≤ 1 := by simpa using m4 hd_le1 hr_le1 1 3
        have s04 : |r0 ^ 4| ≤ 1 := by simpa using m4 hd_le1 hr_le1 0 4
        calc
          _ ≤ |(δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2 + (δ : ℝ) * r0 ^ 3| + |r0 ^ 4| := abs_add_le _ _
          _ ≤ |(δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2| + |(δ : ℝ) * r0 ^ 3| + |r0 ^ 4| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ |(δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0| + |(δ : ℝ) ^ 2 * r0 ^ 2| + |(δ : ℝ) * r0 ^ 3| + |r0 ^ 4| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
          _ ≤ |(δ : ℝ) ^ 4| + |(δ : ℝ) ^ 3 * r0| + |(δ : ℝ) ^ 2 * r0 ^ 2| + |(δ : ℝ) * r0 ^ 3| + |r0 ^ 4| :=
              add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
          _ ≤ 5 := by linarith
      linarith
    have hf : |1 - ((δ : ℝ) ^ 2 + (δ : ℝ) * r0 + r0 ^ 2) / 6 +
        ((δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2 + (δ : ℝ) * r0 ^ 3 + r0 ^ 4) / 120| ≤ 3 / 2 := by
      calc
        _ ≤ |1 - ((δ : ℝ) ^ 2 + (δ : ℝ) * r0 + r0 ^ 2) / 6| +
              |((δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2 + (δ : ℝ) * r0 ^ 3 + r0 ^ 4) / 120| := abs_add_le _ _
        _ ≤ (|(1 : ℝ)| + |((δ : ℝ) ^ 2 + (δ : ℝ) * r0 + r0 ^ 2) / 6|) +
              |((δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2 + (δ : ℝ) * r0 ^ 3 + r0 ^ 4) / 120| :=
            add_le_add (abs_sub' _ _) le_rfl
        _ ≤ (1 + 1 / 4) + 1 / 4 := by rw [abs_one]; linarith
        _ = 3 / 2 := by norm_num
    calc
      |(δ : ℝ) - r0| * _ ≤ (1 / (S : ℝ)) * (3 / 2) := mul_le_mul (by rw [abs_sub_comm]; exact hd0_err) hf (abs_nonneg _) (by positivity)
      _ = 3 / (2 * (S : ℝ)) := by ring
  have hd2_2 := ediv_abs_le d2 (by decide : (0 : ℤ) < 2)
  have hd4_24 := ediv_abs_le d4 (by decide : (0 : ℤ) < 24)
  have hd3_6 := ediv_abs_le d3 (by decide : (0 : ℤ) < 6)
  have hd5_120 := ediv_abs_le d5 (by decide : (0 : ℤ) < 120)
  have hc4_int : |(c4 : ℝ) / (S : ℝ) - cos4R r0| ≤ 3 / (S : ℝ) := by
    have hdecomp : (c4 : ℝ) / (S : ℝ) - cos4R r0 =
        (-(((d2 / 2 : ℤ) : ℝ) - (d2 : ℝ) / 2) + (((d4 / 24 : ℤ) : ℝ) - (d4 : ℝ) / 24)) / (S : ℝ) -
          ((d2 : ℝ) / (S : ℝ) - r0 ^ 2) / 2 + ((d4 : ℝ) / (S : ℝ) - r0 ^ 4) / 24 := by
      dsimp [c4, cos4R]; push_cast; field_simp [hSR.ne']; ring
    have h1 : |-(((d2 / 2 : ℤ) : ℝ) - (d2 : ℝ) / 2) + (((d4 / 24 : ℤ) : ℝ) - (d4 : ℝ) / 24)| ≤ 2 := by
      obtain ⟨a1, a2⟩ := _root_.abs_le.mp hd2_2
      obtain ⟨b1, b2⟩ := _root_.abs_le.mp hd4_24
      rw [_root_.abs_le]; constructor <;> linarith
    have h1' : |(-(((d2 / 2 : ℤ) : ℝ) - (d2 : ℝ) / 2) + (((d4 / 24 : ℤ) : ℝ) - (d4 : ℝ) / 24)) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
      rw [abs_div, abs_of_pos hSR]
      exact div_le_div_of_nonneg_right h1 hSR.le
    have h2 : |((d2 : ℝ) / (S : ℝ) - r0 ^ 2) / 2| ≤ 1 / (2 * (S : ℝ)) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        _ ≤ (1 / (S : ℝ)) / 2 := div_le_div_of_nonneg_right hd2_err (by norm_num)
        _ = 1 / (2 * (S : ℝ)) := by ring
    have h3 : |((d4 : ℝ) / (S : ℝ) - r0 ^ 4) / 24| ≤ 1 / (12 * (S : ℝ)) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      calc
        _ ≤ (2 / (S : ℝ)) / 24 := div_le_div_of_nonneg_right hd4_err (by norm_num)
        _ = 1 / (12 * (S : ℝ)) := by ring
    rw [hdecomp]
    calc
      _ ≤ |(-(((d2 / 2 : ℤ) : ℝ) - (d2 : ℝ) / 2) + (((d4 / 24 : ℤ) : ℝ) - (d4 : ℝ) / 24)) / (S : ℝ) -
            ((d2 : ℝ) / (S : ℝ) - r0 ^ 2) / 2| + |((d4 : ℝ) / (S : ℝ) - r0 ^ 4) / 24| := abs_add_le _ _
      _ ≤ |(-(((d2 / 2 : ℤ) : ℝ) - (d2 : ℝ) / 2) + (((d4 / 24 : ℤ) : ℝ) - (d4 : ℝ) / 24)) / (S : ℝ)| +
            |((d2 : ℝ) / (S : ℝ) - r0 ^ 2) / 2| + |((d4 : ℝ) / (S : ℝ) - r0 ^ 4) / 24| :=
        add_le_add (abs_sub' _ _) le_rfl
      _ ≤ 2 / (S : ℝ) + 1 / (2 * (S : ℝ)) + 1 / (12 * (S : ℝ)) := add_le_add (add_le_add h1' h2) h3
      _ ≤ 3 / (S : ℝ) := by
        calc
          2 / (S : ℝ) + 1 / (2 * (S : ℝ)) + 1 / (12 * (S : ℝ))
            = (31 / 12 : ℝ) * (1 / (S : ℝ)) := by ring
          _ ≤ 3 * (1 / (S : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 3 / (S : ℝ) := by ring
  have hs5_int : |(s5 : ℝ) / (S : ℝ) - sin5R r0| ≤ 5 / (2 * (S : ℝ)) := by
    have hdecomp : (s5 : ℝ) / (S : ℝ) - sin5R r0 =
        (-(((d3 / 6 : ℤ) : ℝ) - (d3 : ℝ) / 6) + (((d5 / 120 : ℤ) : ℝ) - (d5 : ℝ) / 120)) / (S : ℝ) -
          ((d3 : ℝ) / (S : ℝ) - r0 ^ 3) / 6 + ((d5 : ℝ) / (S : ℝ) - r0 ^ 5) / 120 := by
      dsimp [s5, sin5R, r0]; push_cast; field_simp [hSR.ne']; ring
    have h1 : |-(((d3 / 6 : ℤ) : ℝ) - (d3 : ℝ) / 6) + (((d5 / 120 : ℤ) : ℝ) - (d5 : ℝ) / 120)| ≤ 2 := by
      obtain ⟨a1, a2⟩ := _root_.abs_le.mp hd3_6
      obtain ⟨b1, b2⟩ := _root_.abs_le.mp hd5_120
      rw [_root_.abs_le]; constructor <;> linarith
    have h1' : |(-(((d3 / 6 : ℤ) : ℝ) - (d3 : ℝ) / 6) + (((d5 / 120 : ℤ) : ℝ) - (d5 : ℝ) / 120)) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
      rw [abs_div, abs_of_pos hSR]
      exact div_le_div_of_nonneg_right h1 hSR.le
    have h2 : |((d3 : ℝ) / (S : ℝ) - r0 ^ 3) / 6| ≤ 1 / (3 * (S : ℝ)) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      calc
        _ ≤ (2 / (S : ℝ)) / 6 := div_le_div_of_nonneg_right hd3_err (by norm_num)
        _ = 1 / (3 * (S : ℝ)) := by ring
    have h3 : |((d5 : ℝ) / (S : ℝ) - r0 ^ 5) / 120| ≤ 1 / (60 * (S : ℝ)) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
      calc
        _ ≤ (2 / (S : ℝ)) / 120 := div_le_div_of_nonneg_right hd5_err (by norm_num)
        _ = 1 / (60 * (S : ℝ)) := by ring
    rw [hdecomp]
    calc
      _ ≤ |(-(((d3 / 6 : ℤ) : ℝ) - (d3 : ℝ) / 6) + (((d5 / 120 : ℤ) : ℝ) - (d5 : ℝ) / 120)) / (S : ℝ) -
            ((d3 : ℝ) / (S : ℝ) - r0 ^ 3) / 6| + |((d5 : ℝ) / (S : ℝ) - r0 ^ 5) / 120| := abs_add_le _ _
      _ ≤ |(-(((d3 / 6 : ℤ) : ℝ) - (d3 : ℝ) / 6) + (((d5 / 120 : ℤ) : ℝ) - (d5 : ℝ) / 120)) / (S : ℝ)| +
            |((d3 : ℝ) / (S : ℝ) - r0 ^ 3) / 6| + |((d5 : ℝ) / (S : ℝ) - r0 ^ 5) / 120| :=
        add_le_add (abs_sub' _ _) le_rfl
      _ ≤ 2 / (S : ℝ) + 1 / (3 * (S : ℝ)) + 1 / (60 * (S : ℝ)) := add_le_add (add_le_add h1' h2) h3
      _ ≤ 5 / (2 * (S : ℝ)) := by
        calc
          2 / (S : ℝ) + 1 / (3 * (S : ℝ)) + 1 / (60 * (S : ℝ))
            = (141 / 60 : ℝ) * (1 / (S : ℝ)) := by ring
          _ ≤ (5 / 2 : ℝ) * (1 / (S : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 5 / (2 * (S : ℝ)) := by ring
  have hcos_d_err : |Real.cos (δ : ℝ) - (c4 : ℝ) / (S : ℝ)| ≤ 5 / (S : ℝ) := by
    have ht1 := cos4_error (δ : ℝ) hδR
    rw [hScale] at ht1
    have h12 := abs_sub_le (Real.cos (δ : ℝ)) (cos4R (δ : ℝ)) (cos4R r0)
    have h123 := abs_sub_le (Real.cos (δ : ℝ)) (cos4R r0) ((c4 : ℝ) / (S : ℝ))
    rw [abs_sub_comm ((c4 : ℝ) / (S : ℝ)) (cos4R r0)] at hc4_int
    have h5 : 1 / (S : ℝ) + 1 / (S : ℝ) + 3 / (S : ℝ) = 5 / (S : ℝ) := by ring
    linarith [ht1, hc4_diff, hc4_int, h12, h123, h5]
  have hsin_d_err : |Real.sin (δ : ℝ) - (s5 : ℝ) / (S : ℝ)| ≤ 5 / (S : ℝ) := by
    have ht1 := sin5_error (δ : ℝ) hδR
    rw [hScale] at ht1
    have h12 := abs_sub_le (Real.sin (δ : ℝ)) (sin5R (δ : ℝ)) (sin5R r0)
    have h123 := abs_sub_le (Real.sin (δ : ℝ)) (sin5R r0) ((s5 : ℝ) / (S : ℝ))
    rw [abs_sub_comm ((s5 : ℝ) / (S : ℝ)) (sin5R r0)] at hs5_int
    have h5 : 1 / (S : ℝ) + 3 / (2 * (S : ℝ)) + 5 / (2 * (S : ℝ)) = 5 / (S : ℝ) := by ring
    linarith [ht1, hs5_diff, hs5_int, h12, h123, h5]
  have prod_err {a b a' b' : ℝ} (ha1 : |a'| ≤ 1) (hb : |b| ≤ 1 + 2 / (S : ℝ))
      (ea : |a' - a| ≤ 5 / (S : ℝ)) (eb : |b' - b| ≤ 2 / (S : ℝ)) :
      |b' * a' - b * a| ≤ 8 / (S : ℝ) := by
    have heq : b' * a' - b * a = (b' - b) * a' + b * (a' - a) := by ring
    rw [heq]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have p1 := mul_le_mul eb ha1 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul hb ea (abs_nonneg _) (by positivity)
    have hSS : 2 / (S : ℝ) ≤ 1 / 5 := by rw [hSinv]; norm_num
    have h5 : (0 : ℝ) ≤ 5 / (S : ℝ) := by positivity
    have hp2' : |b| * |a' - a| ≤ (1 + 1 / 5) * (5 / (S : ℝ)) :=
      p2.trans (mul_le_mul_of_nonneg_right (by linarith) h5)
    calc
      |b' - b| * |a'| + |b| * |a' - a|
        ≤ (2 / (S : ℝ)) * 1 + (1 + 1 / 5) * (5 / (S : ℝ)) := add_le_add p1 hp2'
      _ = 8 / (S : ℝ) := by ring
  have hcc := prod_err (Real.abs_cos_le_one (δ : ℝ)) hcK_abs hcos_d_err hcK_err
  have hss := prod_err (Real.abs_sin_le_one (δ : ℝ)) hsK_abs hsin_d_err hsK_err
  have hsc := prod_err (Real.abs_cos_le_one (δ : ℝ)) hsK_abs hcos_d_err hsK_err
  have hcs := prod_err (Real.abs_sin_le_one (δ : ℝ)) hcK_abs hsin_d_err hcK_err
  have hcosEq : (((cK * c4 - sK * s5 : ℤ) : ℝ) / ((S * S : ℤ) : ℝ)) =
      ((cK : ℝ) / (S : ℝ)) * ((c4 : ℝ) / (S : ℝ)) - ((sK : ℝ) / (S : ℝ)) * ((s5 : ℝ) / (S : ℝ)) := by
    push_cast; field_simp [hSR.ne']
  have hsinEq : (((sK * c4 + cK * s5 : ℤ) : ℝ) / ((S * S : ℤ) : ℝ)) =
      ((sK : ℝ) / (S : ℝ)) * ((c4 : ℝ) / (S : ℝ)) + ((cK : ℝ) / (S : ℝ)) * ((s5 : ℝ) / (S : ℝ)) := by
    push_cast; field_simp [hSR.ne']
  constructor
  · rw [Real.cos_add, hcosEq]
    have hdiff : Real.cos θ * Real.cos (δ : ℝ) - Real.sin θ * Real.sin (δ : ℝ) -
        (((cK : ℝ) / (S : ℝ)) * ((c4 : ℝ) / (S : ℝ)) - ((sK : ℝ) / (S : ℝ)) * ((s5 : ℝ) / (S : ℝ))) =
        (Real.cos θ * Real.cos (δ : ℝ) - ((cK : ℝ) / (S : ℝ)) * ((c4 : ℝ) / (S : ℝ))) -
        (Real.sin θ * Real.sin (δ : ℝ) - ((sK : ℝ) / (S : ℝ)) * ((s5 : ℝ) / (S : ℝ))) := by ring
    rw [hdiff]
    exact (abs_sub' _ _).trans (by linarith [hcc, hss, show (8 : ℝ) / (S : ℝ) + 8 / (S : ℝ) = 16 / (S : ℝ) by ring])
  · rw [Real.sin_add, hsinEq]
    have hdiff : Real.sin θ * Real.cos (δ : ℝ) + Real.cos θ * Real.sin (δ : ℝ) -
        (((sK : ℝ) / (S : ℝ)) * ((c4 : ℝ) / (S : ℝ)) + ((cK : ℝ) / (S : ℝ)) * ((s5 : ℝ) / (S : ℝ))) =
        (Real.sin θ * Real.cos (δ : ℝ) - ((sK : ℝ) / (S : ℝ)) * ((c4 : ℝ) / (S : ℝ))) +
        (Real.cos θ * Real.sin (δ : ℝ) - ((cK : ℝ) / (S : ℝ)) * ((s5 : ℝ) / (S : ℝ))) := by ring
    rw [hdiff]
    exact (abs_add_le _ _).trans (by linarith [hsc, hcs, show (8 : ℝ) / (S : ℝ) + 8 / (S : ℝ) = 16 / (S : ℝ) by ring])

def cosSin48Fast (x : ℚ) : Bounds × Bounds :=
  let u := |x|
  if u ≤ 8 / 5 then
    let S : ℤ := (scale60 : ℤ)
    let k := min 405 (((2 * u.num * 256 + (u.den : ℤ)) / (2 * (u.den : ℤ))).toNat)
    let δ := u - ((k : ℤ) : ℚ) / 256
    if -(1 / 512) ≤ δ ∧ δ ≤ 1 / 512 then
      let d0 : ℤ := δ.num * S / (δ.den : ℤ)
      let d2 := d0 * d0 / S
      let d3 := d2 * d0 / S
      let d4 := d2 * d2 / S
      let d5 := d4 * d0 / S
      let c4 := S - d2 / 2 + d4 / 24
      let s5 := d0 - d3 / 6 + d5 / 120
      let (cK, sK) := trig256[k]!
      let D72 : ℤ := 2 ^ 72
      let qc : ℤ := (cK * c4 - sK * s5) / D72
      let qs : ℤ := (sK * c4 + cK * s5) / D72
      let S48 : ℚ := (scale48 : ℚ)
      let cosB : Bounds := ⟨((qc - 1 : ℤ) : ℚ) / S48, ((qc + 2 : ℤ) : ℚ) / S48⟩
      let sinPos : Bounds := ⟨((qs - 1 : ℤ) : ℚ) / S48, ((qs + 2 : ℤ) : ℚ) / S48⟩
      let sinB : Bounds := if x < 0 then ⟨-sinPos.hi, -sinPos.lo⟩ else sinPos
      (cosB, sinB)
    else (chord60 true x, chord60 false x)
  else (chord60 true x, chord60 false x)

theorem cosSin48Fast_sound (x : ℚ) :
    Contains (cosSin48Fast x).1 (Real.cos x) ∧ Contains (cosSin48Fast x).2 (Real.sin x) := by
  unfold cosSin48Fast
  by_cases hu : |x| ≤ 8 / 5
  · simp only [hu, ite_true]
    set u := |x|
    set S : ℤ := (scale60 : ℤ)
    set k := min 405 (((2 * u.num * 256 + (u.den : ℤ)) / (2 * (u.den : ℤ))).toNat)
    set δ := u - ((k : ℤ) : ℚ) / 256
    by_cases hδ : -(1 / 512) ≤ δ ∧ δ ≤ 1 / 512
    · simp only [hδ, and_self, ite_true]
      have hS0 : (0 : ℤ) < S := by norm_num [S, scale60]
      have hSinv : (S : ℝ) = (2 ^ 60 : ℝ) := by norm_num [S, scale60]
      have hScale : (scale60 : ℝ) = (S : ℝ) := by dsimp [S]; norm_cast
      have hk : k < 406 := Nat.lt_succ_of_le (Nat.min_le_left _ _)
      have hkVal := trig256_get hk
      have hk_range : |(((k : ℤ) : ℚ) / 256)| ≤ 7 := by
        have hk0 : (0 : ℚ) ≤ ((k : ℤ) : ℚ) / 256 := by positivity
        rw [abs_of_nonneg hk0]
        have hku : ((k : ℤ) : ℚ) ≤ 405 := by exact_mod_cast (Nat.min_le_left 405 _ : k ≤ 405)
        linarith
      set cK := (trig256[k]!).1
      set sK := (trig256[k]!).2
      have hcK_err : |Real.cos ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (cK : ℝ) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
        dsimp [cK]; rw [hkVal]
        simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave, S, scale60] using chord60Mid_bound true (((k : ℤ) : ℚ) / 256) hk_range
      have hsK_err : |Real.sin ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (sK : ℝ) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
        dsimp [sK]; rw [hkVal]
        simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave, S, scale60] using chord60Mid_bound false (((k : ℤ) : ℚ) / 256) hk_range
      have hδR : |(δ : ℝ)| ≤ 1 / 512 := by
        have h1 : (-(1 / 512 : ℚ) : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ.1
        have h2 : (δ : ℝ) ≤ ((1 / 512 : ℚ) : ℝ) := by exact_mod_cast hδ.2
        rw [_root_.abs_le]; norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h1 h2 ⊢
        exact ⟨h1, h2⟩
      have hpair := trigTaylor_pair_err ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) δ hδR cK sK S hS0 hSinv hScale hcK_err hsK_err
      have huEq : (u : ℝ) = ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) + (δ : ℝ) := by
        dsimp [δ]; push_cast; ring
      set D72 : ℤ := 2 ^ 72
      have hD0 : (0 : ℤ) < D72 := by norm_num [D72]
      have hDR : (0 : ℝ) < (D72 : ℝ) := by exact_mod_cast hD0
      have hS48 : (0 : ℝ) < (scale48 : ℝ) := by norm_num [scale48]
      have hMul : ((scale48 : ℝ) * (D72 : ℝ)) = ((S * S : ℤ) : ℝ) := by norm_num [scale48, D72, S, scale60]
      have h16 : (16 : ℝ) / (S : ℝ) ≤ 1 / (scale48 : ℝ) := by norm_num [S, scale60, scale48]
      have ediv_bounds (v : ℤ) {r : ℝ} (hv : |r - (v : ℝ) / ((S * S : ℤ) : ℝ)| ≤ 16 / (S : ℝ)) :
          (((v / D72 - 1 : ℤ) : ℚ) : ℝ) / (scale48 : ℝ) ≤ r ∧
          r ≤ (((v / D72 + 2 : ℤ) : ℚ) : ℝ) / (scale48 : ℝ) := by
        have hdiv : D72 * (v / D72) + v % D72 = v := Int.mul_ediv_add_emod v D72
        have hm0 : 0 ≤ v % D72 := Int.emod_nonneg v (ne_of_gt hD0)
        have hm1 : v % D72 < D72 := Int.emod_lt_of_pos v hD0
        have hdR : (D72 : ℝ) * ((v / D72 : ℤ) : ℝ) + ((v % D72 : ℤ) : ℝ) = (v : ℝ) := by exact_mod_cast hdiv
        have hm0R : (0 : ℝ) ≤ ((v % D72 : ℤ) : ℝ) := by exact_mod_cast hm0
        have hm1R : ((v % D72 : ℤ) : ℝ) < (D72 : ℝ) := by exact_mod_cast hm1
        have hlo1 : ((v / D72 : ℤ) : ℝ) * (D72 : ℝ) ≤ (v : ℝ) := by
          exact_mod_cast (by nlinarith only [hdiv, hm0] : (v / D72) * D72 ≤ v)
        have hhi1 : (v : ℝ) ≤ (((v / D72 : ℤ) : ℝ) + 1) * (D72 : ℝ) := by
          exact_mod_cast (by nlinarith only [hdiv, hm1] : v ≤ (v / D72 + 1) * D72)
        have hlo2 : ((v / D72 : ℤ) : ℝ) / (scale48 : ℝ) ≤ (v : ℝ) / ((S * S : ℤ) : ℝ) := by
          rw [← hMul, div_le_div_iff₀ hS48 (mul_pos hS48 hDR)]
          nlinarith [hlo1, hS48]
        have hhi2 : (v : ℝ) / ((S * S : ℤ) : ℝ) ≤ (((v / D72 : ℤ) : ℝ) + 1) / (scale48 : ℝ) := by
          rw [← hMul, div_le_div_iff₀ (mul_pos hS48 hDR) hS48]
          nlinarith [hhi1, hS48]
        have hab := _root_.abs_le.mp hv
        have hs_lo : (((v / D72 - 1 : ℤ) : ℚ) : ℝ) / (scale48 : ℝ) =
            ((v / D72 : ℤ) : ℝ) / (scale48 : ℝ) - 1 / (scale48 : ℝ) := by
          push_cast; rw [sub_div]
        have hs_hi : (((v / D72 + 2 : ℤ) : ℚ) : ℝ) / (scale48 : ℝ) =
            (((v / D72 : ℤ) : ℝ) + 1) / (scale48 : ℝ) + 1 / (scale48 : ℝ) := by
          push_cast; rw [add_div]; ring
        rw [hs_lo, hs_hi]
        constructor <;> linarith [hab.1, hab.2, hlo2, hhi2, h16]
      have hcosU := ediv_bounds _ (by rw [← huEq] at hpair; exact hpair.1)
      have hsinU := ediv_bounds _ (by rw [← huEq] at hpair; exact hpair.2)
      push_cast at hcosU hsinU
      refine ⟨?_, ?_⟩
      · have hca : Real.cos (x : ℝ) = Real.cos (u : ℝ) := by
          rw [show (u : ℝ) = |(x : ℝ)| by dsimp [u]; push_cast; rfl, Real.cos_abs]
        rw [hca]; exact ⟨by dsimp [Contains]; push_cast; exact hcosU.1, by dsimp [Contains]; push_cast; exact hcosU.2⟩
      · by_cases hx : x < 0
        · simp only [hx, ite_true, Contains]
          have hsu : (u : ℝ) = -(x : ℝ) := by dsimp [u]; rw [abs_of_neg hx]; push_cast; rfl
          have hsinNeg : Real.sin (x : ℝ) = -Real.sin (u : ℝ) := by rw [hsu, Real.sin_neg, neg_neg]
          rw [hsinNeg]
          constructor <;> push_cast <;> linarith [hsinU.1, hsinU.2]
        · simp only [hx, ite_false, Contains]
          have hsu : (u : ℝ) = (x : ℝ) := by dsimp [u]; rw [abs_of_nonneg (not_lt.mp hx)]
          rw [← hsu]
          exact ⟨by push_cast; exact hsinU.1, by push_cast; exact hsinU.2⟩
    · simp only [hδ, ite_false]
      exact ⟨by simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using chord60_sound true x,
             by simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using chord60_sound false x⟩
  · simp only [hu, ite_false]
    exact ⟨by simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using chord60_sound true x,
           by simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using chord60_sound false x⟩

def trigPair48 (B : Bounds) : Bounds × Bounds :=
  let (c, s) := cosSin48Fast (line B)
  let w := width B
  (⟨c.lo - w, c.hi + w⟩, ⟨s.lo - w, s.hi + w⟩)

def trig60 (cosine : Bool) (B : Bounds) : Bounds :=
  if cosine then (trigPair48 B).1 else (trigPair48 B).2

theorem trig60_sound (cosine : Bool) {B : Bounds} {x : ℝ} (h : Contains B x) :
    Contains (trig60 cosine B) (if cosine then Real.cos x else Real.sin x) := by
  have hcs := cosSin48Fast_sound (line B)
  have hd : |x - (line B : ℝ)| ≤ (width B : ℝ) := by
    dsimp [line, width]; push_cast
    exact abs_le.mpr ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  cases cosine
  · have htrig := (Real.abs_sin_sub_sin_le x (line B : ℝ)).trans hd
    have hlo := (abs_le.mp htrig).1
    have hhi := (abs_le.mp htrig).2
    constructor <;> dsimp [trig60, trigPair48] <;> push_cast <;> linarith [hcs.2.1, hcs.2.2]
  · have htrig := (Real.abs_cos_sub_cos_le x (line B : ℝ)).trans hd
    have hlo := (abs_le.mp htrig).1
    have hhi := (abs_le.mp htrig).2
    constructor <;> dsimp [trig60, trigPair48] <;> push_cast <;> linarith [hcs.1.1, hcs.1.2]

def scale20Z : ℤ := (2 ^ 20 : ℤ)
def scale40Z : ℤ := (2 ^ 40 : ℤ)

def toIBounds (S : ℤ) (B : Bounds) : ℤ × ℤ :=
  (B.lo.num * S / (B.lo.den : ℤ), B.hi.num * S / (B.hi.den : ℤ) + 1)

private def IContains (a : ℤ × ℤ) (x : ℝ) : Prop := (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)

private theorem toIBounds_sound {S : ℤ} (hS : 0 < S) {B : Bounds} {x : ℝ} (hx : Contains B x) :
    ((toIBounds S B).1 : ℝ) ≤ x * (S : ℝ) ∧ x * (S : ℝ) ≤ ((toIBounds S B).2 : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h1 := Int.mul_ediv_add_emod (B.lo.num * S) (B.lo.den : ℤ)
  have hd1 : (0 : ℤ) < (B.lo.den : ℤ) := by exact_mod_cast B.lo.den_pos
  have hd1R : (0 : ℝ) < (B.lo.den : ℝ) := by exact_mod_cast B.lo.den_pos
  have hm1 : 0 ≤ (B.lo.num * S) % (B.lo.den : ℤ) := Int.emod_nonneg _ (ne_of_gt hd1)
  have hle1 : ((B.lo.num * S / (B.lo.den : ℤ) : ℤ) : ℝ) * (B.lo.den : ℝ) ≤ (B.lo.num : ℝ) * (S : ℝ) := by
    have : (B.lo.num * S / (B.lo.den : ℤ)) * (B.lo.den : ℤ) ≤ B.lo.num * S := by nlinarith only [h1, hm1]
    exact_mod_cast this
  have h2 := Int.mul_ediv_add_emod (B.hi.num * S) (B.hi.den : ℤ)
  have hd2 : (0 : ℤ) < (B.hi.den : ℤ) := by exact_mod_cast B.hi.den_pos
  have hd2R : (0 : ℝ) < (B.hi.den : ℝ) := by exact_mod_cast B.hi.den_pos
  have hm2 : (B.hi.num * S) % (B.hi.den : ℤ) < (B.hi.den : ℤ) := Int.emod_lt_of_pos _ hd2
  have hle2 : (B.hi.num : ℝ) * (S : ℝ) ≤ ((B.hi.num * S / (B.hi.den : ℤ) + 1 : ℤ) : ℝ) * (B.hi.den : ℝ) := by
    have : B.hi.num * S ≤ (B.hi.num * S / (B.hi.den : ℤ) + 1) * (B.hi.den : ℤ) := by nlinarith only [h2, hm2]
    exact_mod_cast this
  have hloR : ((B.lo.num : ℝ) / (B.lo.den : ℝ)) = (B.lo : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
      congrArg (Rat.cast : ℚ → ℝ) B.lo.num_div_den
  have hhiR : ((B.hi.num : ℝ) / (B.hi.den : ℝ)) = (B.hi : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
      congrArg (Rat.cast : ℚ → ℝ) B.hi.num_div_den
  constructor
  · have hlo : ((B.lo.num * S / (B.lo.den : ℤ) : ℤ) : ℝ) ≤ (B.lo : ℝ) * (S : ℝ) := by
      rw [← hloR, div_mul_eq_mul_div, le_div_iff₀ hd1R]
      exact hle1
    exact hlo.trans (mul_le_mul_of_nonneg_right hx.1 hSR.le)
  · have hhi : (B.hi : ℝ) * (S : ℝ) ≤ ((B.hi.num * S / (B.hi.den : ℤ) + 1 : ℤ) : ℝ) := by
      rw [← hhiR, div_mul_eq_mul_div, div_le_iff₀ hd2R]
      exact hle2
    exact (mul_le_mul_of_nonneg_right hx.2 hSR.le).trans hhi

def isep (a b : ℤ × ℤ) : Bool := decide (a.2 < b.1 ∨ b.2 < a.1)
def iadd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
def isub (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.2, a.2 - b.1)
def isq (a : ℤ × ℤ) : ℤ × ℤ :=
  if 0 ≤ a.1 then (a.1 * a.1, a.2 * a.2)
  else if a.2 ≤ 0 then (a.2 * a.2, a.1 * a.1)
  else (0, max (a.1 * a.1) (a.2 * a.2))

def imul (a b : ℤ × ℤ) : ℤ × ℤ :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))

def idivS (S : ℤ) (a : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 / S, a.2 / S + 1)

private theorem isep_sound {a b : ℤ × ℤ} {x : ℝ} (ha : IContains a x) (hb : IContains b x)
    (ok : isep a b = true) : False := by
  rcases of_decide_eq_true ok with h | h
  · have : (a.2 : ℝ) < (b.1 : ℝ) := by exact_mod_cast h
    linarith [ha.2, hb.1]
  · have : (b.2 : ℝ) < (a.1 : ℝ) := by exact_mod_cast h
    linarith [hb.2, ha.1]

private theorem isq_sound {a : ℤ × ℤ} {x : ℝ} (ha : IContains a x) : IContains (isq a) (x ^ 2) := by
  unfold isq
  split_ifs with h1 h2
  · have ha1 : (0 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast h1
    constructor <;> push_cast <;> nlinarith only [ha.1, ha.2, ha1]
  · have ha2 : (a.2 : ℝ) ≤ 0 := by exact_mod_cast h2
    constructor <;> push_cast <;> nlinarith only [ha.1, ha.2, ha2]
  · constructor
    · push_cast; exact sq_nonneg x
    · push_cast
      rcases le_total x 0 with hx | hx
      · exact le_max_of_le_left (by nlinarith only [ha.1, hx])
      · exact le_max_of_le_right (by nlinarith only [ha.2, hx])

private theorem isq_nonneg (a : ℤ × ℤ) : 0 ≤ (isq a).1 := by
  unfold isq
  split_ifs <;> nlinarith

private theorem imul_sound {a b : ℤ × ℤ} {x y : ℝ} (ha : IContains a x) (hb : IContains b y) :
    IContains (imul a b) (x * y) := by
  have hx1 := ha.1; have hx2 := ha.2; have hy1 := hb.1; have hy2 := hb.2
  dsimp [imul, IContains]
  push_cast
  constructor
  · rcases le_total 0 y with hy | hy
    · rcases le_total 0 (a.1 : ℝ) with ha1 | ha1
      · exact (min_le_of_left_le (min_le_left _ _)).trans (by nlinarith only [hx1, hy1, hy, ha1])
      · exact (min_le_of_left_le (min_le_right _ _)).trans (by nlinarith only [hx1, hy2, hy, ha1])
    · rcases le_total 0 (a.2 : ℝ) with ha2 | ha2
      · exact (min_le_of_right_le (min_le_left _ _)).trans (by nlinarith only [hx2, hy1, hy, ha2])
      · exact (min_le_of_right_le (min_le_right _ _)).trans (by nlinarith only [hx2, hy2, hy, ha2])
  · rcases le_total 0 y with hy | hy
    · rcases le_total 0 (a.2 : ℝ) with ha2 | ha2
      · exact (by nlinarith only [hx2, hy2, hy, ha2] : x * y ≤ (a.2 : ℝ) * (b.2 : ℝ)).trans (le_max_of_le_right (le_max_right _ _))
      · exact (by nlinarith only [hx2, hy1, hy, ha2] : x * y ≤ (a.2 : ℝ) * (b.1 : ℝ)).trans (le_max_of_le_right (le_max_left _ _))
    · rcases le_total 0 (a.1 : ℝ) with ha1 | ha1
      · exact (by nlinarith only [hx1, hy2, hy, ha1] : x * y ≤ (a.1 : ℝ) * (b.2 : ℝ)).trans (le_max_of_le_left (le_max_right _ _))
      · exact (by nlinarith only [hx1, hy1, hy, ha1] : x * y ≤ (a.1 : ℝ) * (b.1 : ℝ)).trans (le_max_of_le_left (le_max_left _ _))

private theorem idivS_sound {S : ℤ} (hS : 0 < S) {a : ℤ × ℤ} {x : ℝ} (ha : IContains a (x * (S : ℝ))) :
    IContains (idivS S a) x := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h1 := Int.mul_ediv_add_emod a.1 S
  have hm1 : 0 ≤ a.1 % S := Int.emod_nonneg _ (ne_of_gt hS)
  have hle1 : ((a.1 / S : ℤ) : ℝ) * (S : ℝ) ≤ (a.1 : ℝ) := by
    exact_mod_cast (by nlinarith only [h1, hm1] : (a.1 / S) * S ≤ a.1)
  have h2 := Int.mul_ediv_add_emod a.2 S
  have hm2 : a.2 % S < S := Int.emod_lt_of_pos _ hS
  have hle2 : (a.2 : ℝ) ≤ ((a.2 / S + 1 : ℤ) : ℝ) * (S : ℝ) := by
    exact_mod_cast (by nlinarith only [h2, hm2] : a.2 ≤ (a.2 / S + 1) * S)
  exact ⟨le_of_mul_le_mul_right (hle1.trans ha.1) hSR, le_of_mul_le_mul_right (ha.2.trans hle2) hSR⟩

def polar20Int (R A : Bounds) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let rI := toIBounds scale20Z R
  let cs := trigPair48 A
  (idivS scale20Z (imul rI (toIBounds scale20Z cs.1)),
   idivS scale20Z (imul rI (toIBounds scale20Z cs.2)))

private theorem polar20Int_cover {R A : Bounds} {r a : ℝ} (p : Contains R r) (q : Contains A a) :
    IContains (polar20Int R A).1 (r * Real.cos a * (scale20Z : ℝ)) ∧
    IContains (polar20Int R A).2 (r * Real.sin a * (scale20Z : ℝ)) := by
  have hS : (0 : ℤ) < scale20Z := by norm_num [scale20Z]
  have hr := toIBounds_sound hS p
  have hc := toIBounds_sound hS (by simpa [trig60] using trig60_sound true q)
  have hs := toIBounds_sound hS (by simpa [trig60] using trig60_sound false q)
  refine ⟨idivS_sound hS ?_, idivS_sound hS ?_⟩
  · rw [show r * Real.cos a * (scale20Z : ℝ) * (scale20Z : ℝ) = (r * (scale20Z : ℝ)) * (Real.cos a * (scale20Z : ℝ)) by ring]
    exact imul_sound hr hc
  · rw [show r * Real.sin a * (scale20Z : ℝ) * (scale20Z : ℝ) = (r * (scale20Z : ℝ)) * (Real.sin a * (scale20Z : ℝ)) by ring]
    exact imul_sound hr hs

def impossibleTriangleNums (dhx1 dhy1 dxy1 d2 dsq2 : ℤ) : Bool :=
  decide (4 * scale40Z < dhx1 ∨ 4 * scale40Z < dhy1 ∨ 4 * scale40Z < dxy1 ∨ d2 < 0 ∨
    dsq2 * (4 * scale40Z) < (dhx1 * dhy1) * dxy1)

def impossibleTriangleCheck (h : ℤ × ℤ) (x y : (ℤ × ℤ) × (ℤ × ℤ)) : Bool :=
  let dx1 := isub x.1 h
  let dy1 := isub y.1 h
  let dhx := iadd (isq dx1) (isq x.2)
  let dhy := iadd (isq dy1) (isq y.2)
  let dxy := iadd (isq (isub x.1 y.1)) (isq (isub x.2 y.2))
  let d := isub (imul dx1 y.2) (imul x.2 dy1)
  impossibleTriangleNums dhx.1 dhy.1 dxy.1 d.2 (isq d).2

@[csimp] theorem impossibleTriangleCheck_eq_native :
    @impossibleTriangleCheck = @Lower.NativeKernel.K11Fast.impossibleTriangleCheck := by
  funext h x y
  rfl

def impossibleTriangleFast (B : FaceBox) : Bool :=
  impossibleTriangleCheck (toIBounds scale20Z B.hold)
    (polar20Int B.old B.angleOld) (polar20Int B.new B.angleNew)

private theorem impossibleTriangleNums_sound {t : Vars} (geom : Edges t)
    {dhx1 dhy1 dxy1 d2 dsq2 : ℤ}
    (hn1 : 0 ≤ dhx1) (hn2 : 0 ≤ dhy1) (hn3 : 0 ≤ dxy1)
    (hdx12 : (dhx1 : ℝ) ≤ sqDist (oldPoint t) (axial t) * (scale40Z : ℝ))
    (hdy12 : (dhy1 : ℝ) ≤ sqDist (newPoint t) (axial t) * (scale40Z : ℝ))
    (hdxy12 : (dxy1 : ℝ) ≤ sqDist (oldPoint t) (newPoint t) * (scale40Z : ℝ))
    (hdt2 : orient (axial t) (oldPoint t) (newPoint t) * (scale40Z : ℝ) ≤ (d2 : ℝ))
    (hdsq : (orient (axial t) (oldPoint t) (newPoint t) * (scale40Z : ℝ)) ^ 2 ≤ (dsq2 : ℝ))
    (done : impossibleTriangleNums dhx1 dhy1 dxy1 d2 dsq2 = true) : False := by
  have hS40 : (0 : ℤ) < scale40Z := by norm_num [scale40Z]
  have hS40R : (0 : ℝ) < (scale40Z : ℝ) := by exact_mod_cast hS40
  obtain ⟨sign, o, tie1, tie2, leg⟩ := geom
  have id := empty_circle_identity tie1 tie2
  have pos := mul_le_mul_of_nonneg_left leg (show 0 ≤ 4 * (orient (axial t) (oldPoint t) (newPoint t)) ^ 2 by positivity)
  have pair {p q : Point} (hp : sqDist o p ≤ 1) (hq : sqDist o q ≤ 1) : sqDist p q ≤ 4 := by
    have A := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le (show (0 : ℝ) ≤ 1 by norm_num) (by simpa using hp : sqDist o p ≤ (1 : ℝ) ^ 2)
    have B' := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le (show (0 : ℝ) ≤ 1 by norm_num) (by simpa using hq : sqDist o q ≤ (1 : ℝ) ^ 2)
    have tri := length_vsub_triangle p o q
    rw [length_vsub_swap p o] at tri
    have up := pow_le_pow_left₀ (length_nonneg _) (show length (vsub p q) ≤ 2 by linarith only [tri, A, B']) 2
    norm_num [length_sq] at up
    exact up
  dsimp only [impossibleTriangleNums] at done
  rcases of_decide_eq_true done with h | h | h | h | h
  · have h' : 4 * (scale40Z : ℝ) < (dhx1 : ℝ) := by exact_mod_cast h
    have h4 : sqDist (oldPoint t) (axial t) * (scale40Z : ℝ) ≤ 4 * (scale40Z : ℝ) :=
      mul_le_mul_of_nonneg_right (pair (tie1 ▸ leg) leg) hS40R.le
    linarith [hdx12, h', h4]
  · have h' : 4 * (scale40Z : ℝ) < (dhy1 : ℝ) := by exact_mod_cast h
    have h4 : sqDist (newPoint t) (axial t) * (scale40Z : ℝ) ≤ 4 * (scale40Z : ℝ) :=
      mul_le_mul_of_nonneg_right (pair (tie2 ▸ leg) leg) hS40R.le
    linarith [hdy12, h', h4]
  · have h' : 4 * (scale40Z : ℝ) < (dxy1 : ℝ) := by exact_mod_cast h
    have h4 : sqDist (oldPoint t) (newPoint t) * (scale40Z : ℝ) ≤ 4 * (scale40Z : ℝ) :=
      mul_le_mul_of_nonneg_right (pair (tie1 ▸ leg) (tie2 ▸ leg)) hS40R.le
    linarith [hdxy12, h', h4]
  · have h' : (d2 : ℝ) < 0 := by exact_mod_cast h
    have h0 : 0 ≤ orient (axial t) (oldPoint t) (newPoint t) * (scale40Z : ℝ) :=
      mul_nonneg sign hS40R.le
    linarith [hdt2, h', h0]
  · have h' : (dsq2 : ℝ) * (4 * (scale40Z : ℝ)) < ((dhx1 : ℝ) * (dhy1 : ℝ)) * (dxy1 : ℝ) := by
      exact_mod_cast h
    have hnn1 : 0 ≤ (dhx1 : ℝ) := by exact_mod_cast hn1
    have hnn2 : 0 ≤ (dhy1 : ℝ) := by exact_mod_cast hn2
    have hnn3 : 0 ≤ (dxy1 : ℝ) := by exact_mod_cast hn3
    have hprod12 : (dhx1 : ℝ) * (dhy1 : ℝ) ≤
        (sqDist (oldPoint t) (axial t) * (scale40Z : ℝ)) * (sqDist (newPoint t) (axial t) * (scale40Z : ℝ)) :=
      mul_le_mul hdx12 hdy12 hnn2 (mul_nonneg (sqNorm_nonneg (vsub (oldPoint t) (axial t))) hS40R.le)
    have hprod123 := mul_le_mul hprod12 hdxy12 hnn3
      (mul_nonneg (mul_nonneg (sqNorm_nonneg (vsub (oldPoint t) (axial t))) hS40R.le)
        (mul_nonneg (sqNorm_nonneg (vsub (newPoint t) (axial t))) hS40R.le))
    have id_symm : 4 * (orient (axial t) (oldPoint t) (newPoint t)) ^ 2 * sqDist o (axial t) =
        sqDist (oldPoint t) (axial t) * sqDist (newPoint t) (axial t) * sqDist (oldPoint t) (newPoint t) := by
      have hx : sqDist (oldPoint t) (axial t) = sqDist (axial t) (oldPoint t) := by dsimp [sqDist, vsub]; ring
      have hy : sqDist (newPoint t) (axial t) = sqDist (axial t) (newPoint t) := by dsimp [sqDist, vsub]; ring
      rw [hx, hy]; exact id
    have hsc : (sqDist (oldPoint t) (axial t) * (scale40Z : ℝ)) *
          (sqDist (newPoint t) (axial t) * (scale40Z : ℝ)) *
          (sqDist (oldPoint t) (newPoint t) * (scale40Z : ℝ)) ≤
        (4 * (orient (axial t) (oldPoint t) (newPoint t)) ^ 2) * (scale40Z : ℝ) ^ 3 := by
      calc
        _ = (sqDist (oldPoint t) (axial t) * sqDist (newPoint t) (axial t) * sqDist (oldPoint t) (newPoint t)) * (scale40Z : ℝ) ^ 3 := by ring
        _ ≤ (4 * (orient (axial t) (oldPoint t) (newPoint t)) ^ 2) * (scale40Z : ℝ) ^ 3 := by
          rw [← id_symm]
          exact mul_le_mul_of_nonneg_right (by simpa only [mul_one] using pos) (pow_nonneg hS40R.le 3)
    have hrhs : (4 * (orient (axial t) (oldPoint t) (newPoint t)) ^ 2) * (scale40Z : ℝ) ^ 3 =
        ((orient (axial t) (oldPoint t) (newPoint t) * (scale40Z : ℝ)) ^ 2) * (4 * (scale40Z : ℝ)) := by ring
    rw [hrhs] at hsc
    have hupper : (sqDist (oldPoint t) (axial t) * (scale40Z : ℝ)) *
          (sqDist (newPoint t) (axial t) * (scale40Z : ℝ)) *
          (sqDist (oldPoint t) (newPoint t) * (scale40Z : ℝ)) ≤
        (dsq2 : ℝ) * (4 * (scale40Z : ℝ)) :=
      hsc.trans (mul_le_mul_of_nonneg_right hdsq (by linarith [hS40R]))
    linarith [h', hprod123, hupper]

private theorem impossibleTriangleCheck_sound {hI : ℤ × ℤ} {oI nI : (ℤ × ℤ) × (ℤ × ℤ)}
    {t : Vars} (geom : Edges t)
    (ha : IContains hI ((axial t).1 * (scale20Z : ℝ)))
    (hb : IContains oI.1 ((oldPoint t).1 * (scale20Z : ℝ)) ∧ IContains oI.2 ((oldPoint t).2 * (scale20Z : ℝ)))
    (hc : IContains nI.1 ((newPoint t).1 * (scale20Z : ℝ)) ∧ IContains nI.2 ((newPoint t).2 * (scale20Z : ℝ)))
    (done : impossibleTriangleCheck hI oI nI = true) : False := by
  have hSsq : (scale20Z : ℝ) ^ 2 = (scale40Z : ℝ) := by norm_num [scale20Z, scale40Z]
  let dx1 := isub oI.1 hI
  let dy1 := isub nI.1 hI
  let dhx := iadd (isq dx1) (isq oI.2)
  let dhy := iadd (isq dy1) (isq nI.2)
  let dxy := iadd (isq (isub oI.1 nI.1)) (isq (isub oI.2 nI.2))
  let d := isub (imul dx1 nI.2) (imul oI.2 dy1)
  have hdx1 : IContains dx1 (((oldPoint t).1 - (axial t).1) * (scale20Z : ℝ)) := by
    rw [sub_mul]
    exact ⟨by dsimp [dx1, isub]; push_cast; linarith [hb.1.1, ha.2],
           by dsimp [dx1, isub]; push_cast; linarith [hb.1.2, ha.1]⟩
  have hdx2 : IContains oI.2 (((oldPoint t).2 - (axial t).2) * (scale20Z : ℝ)) := by
    simpa only [axial, sub_zero] using hb.2
  have hdy1 : IContains dy1 (((newPoint t).1 - (axial t).1) * (scale20Z : ℝ)) := by
    rw [sub_mul]
    exact ⟨by dsimp [dy1, isub]; push_cast; linarith [hc.1.1, ha.2],
           by dsimp [dy1, isub]; push_cast; linarith [hc.1.2, ha.1]⟩
  have hdy2 : IContains nI.2 (((newPoint t).2 - (axial t).2) * (scale20Z : ℝ)) := by
    simpa only [axial, sub_zero] using hc.2
  have mkSqDist {p q : Point} {P1 P2 : ℤ × ℤ}
      (hp1 : IContains P1 ((p.1 - q.1) * (scale20Z : ℝ)))
      (hp2 : IContains P2 ((p.2 - q.2) * (scale20Z : ℝ))) :
      IContains (iadd (isq P1) (isq P2)) (sqDist p q * (scale40Z : ℝ)) := by
    have s1 := isq_sound hp1
    have s2 := isq_sound hp2
    have hEq : ((p.1 - q.1) * (scale20Z : ℝ)) ^ 2 + ((p.2 - q.2) * (scale20Z : ℝ)) ^ 2 =
        sqDist p q * (scale40Z : ℝ) := by dsimp [sqDist, vsub]; rw [← hSsq]; ring
    rw [← hEq]
    exact ⟨by dsimp [iadd]; push_cast; linarith [s1.1, s2.1],
           by dsimp [iadd]; push_cast; linarith [s1.2, s2.2]⟩
  have hdx12 := mkSqDist hdx1 hdx2
  have hdy12 := mkSqDist hdy1 hdy2
  have hdxy1 : IContains (isub oI.1 nI.1) (((oldPoint t).1 - (newPoint t).1) * (scale20Z : ℝ)) := by
    rw [sub_mul]; exact ⟨by dsimp [isub]; push_cast; linarith [hb.1.1, hc.1.2],
                       by dsimp [isub]; push_cast; linarith [hb.1.2, hc.1.1]⟩
  have hdxy2 : IContains (isub oI.2 nI.2) (((oldPoint t).2 - (newPoint t).2) * (scale20Z : ℝ)) := by
    rw [sub_mul]; exact ⟨by dsimp [isub]; push_cast; linarith [hb.2.1, hc.2.2],
                       by dsimp [isub]; push_cast; linarith [hb.2.2, hc.2.1]⟩
  have hdxy12 := mkSqDist hdxy1 hdxy2
  have hdt : IContains d (orient (axial t) (oldPoint t) (newPoint t) * (scale40Z : ℝ)) := by
    have m1 := imul_sound hdx1 hdy2
    have m2 := imul_sound hdx2 hdy1
    have hEq : (((oldPoint t).1 - (axial t).1) * (scale20Z : ℝ)) * (((newPoint t).2 - (axial t).2) * (scale20Z : ℝ)) -
        (((oldPoint t).2 - (axial t).2) * (scale20Z : ℝ)) * (((newPoint t).1 - (axial t).1) * (scale20Z : ℝ)) =
        orient (axial t) (oldPoint t) (newPoint t) * (scale40Z : ℝ) := by
      dsimp [orient, cross, vsub]; rw [← hSsq]; ring
    rw [← hEq]
    exact ⟨by dsimp [d, isub]; push_cast; linarith [m1.1, m2.2],
           by dsimp [d, isub]; push_cast; linarith [m1.2, m2.1]⟩
  exact impossibleTriangleNums_sound geom
    (add_nonneg (isq_nonneg _) (isq_nonneg _))
    (add_nonneg (isq_nonneg _) (isq_nonneg _))
    (add_nonneg (isq_nonneg _) (isq_nonneg _))
    hdx12.1 hdy12.1 hdxy12.1 hdt.2 (isq_sound hdt).2 done

theorem impossibleTriangleFast_sound {B : FaceBox} {t : Vars} (hit : Inside B t)
    (geom : Edges t) (done : impossibleTriangleFast B = true) : False :=
  impossibleTriangleCheck_sound geom (toIBounds_sound (by norm_num [scale20Z]) hit.1)
    (polar20Int_cover hit.2.1 hit.2.2.2.1) (polar20Int_cover hit.2.2.1 hit.2.2.2.2) done

def bisectorRejectFast (b : FaceBox) (K : Bounds) : Bool :=
  let ag := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.angleGap b
  let prod := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.product b
  let cs := trigPair48 ag
  let c := cs.1
  let s := cs.2
  let d := addBounds (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.square (subBounds b.old b.new))
    (scaleBounds (mulBounds prod (subBounds (pointBounds 1) c)) 2)
  let l := max 0 d.lo
  let h := min 4 d.hi
  let j := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.square (mulBounds prod s)
  let q := mulBounds prod c
  let g := K.lo - 1 - q.hi
  let u := 1 + q.lo - K.hi
  decide ((0 < g ∧ (4 - l) * j.hi < l * g ^ 2) ∨ 4 * K.hi * h < (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.diffSq b).lo ∨
    (h * (4 - l) ≤ 4 * j.lo ∧ 0 < u ∧ (4 - l) * j.hi < l * u ^ 2))

private theorem sq_contains {b : Bounds} {x : ℝ} (hit : Contains b x) :
    Contains (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.square b) (x ^ 2) := by
  have h := mulBounds_contains hit hit
  constructor
  · change ((max 0 (mulBounds b b).lo : ℚ) : ℝ) ≤ x ^ 2
    rw [Rat.cast_max, Rat.cast_zero]; exact max_le (sq_nonneg _) (by simpa only [pow_two] using h.1)
  · simpa only [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.square, pow_two] using h.2

theorem bisectorRejectFast_sound {b : FaceBox} {t : Vars} {K : Bounds} (hit : Inside b t)
    (ok : bisectorRejectFast b K = true) : ¬ChordWitness t K := by
  rintro ⟨w, rng, eq, cov⟩
  obtain ⟨_, a, c, u, v⟩ := hit
  let x := oldPoint t; let y := newPoint t
  have dx : dot x y = t.a * t.b * Real.cos (t.v - t.u) := Geometry.Wheel.PolarChordDistance.dot_polarPoint ..
  have jx : cross x y = t.a * t.b * Real.sin (t.v - t.u) := by
    dsimp [x, y, oldPoint, newPoint, cross]; rw [Real.sin_sub]; ring
  have nx : sqNorm x = t.a ^ 2 := Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint ..
  have ny : sqNorm y = t.b ^ 2 := Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint ..
  have dr := subBounds_contains v u
  have prod := mulBounds_contains a c
  have hcos := trig60_sound true dr
  have hsin := trig60_sound false dr
  have db : Contains (mulBounds (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.product b) (trig60 true (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.angleGap b))) (dot x y) := by
    rw [dx]; exact mulBounds_contains prod hcos
  have jb : Contains (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.square (mulBounds (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.product b) (trig60 false (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.angleGap b)))) ((cross x y) ^ 2) := by
    rw [jx]; exact sq_contains (mulBounds_contains prod hsin)
  have span : Contains (addBounds (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.square (subBounds b.old b.new))
      (scaleBounds (mulBounds (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.product b) (subBounds (pointBounds 1) (trig60 true (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.angleGap b)))) 2)) (sqDist x y) := by
    have sq_eq : sqDist x y = (t.a - t.b) ^ 2 + t.a * t.b * (1 - Real.cos (t.v - t.u)) * ((2 : ℚ) : ℝ) := by
      have hsq : sqDist x y = sqNorm x + sqNorm y - 2 * dot x y := by dsimp [sqDist, sqNorm, dot, vsub]; ring
      rw [hsq, nx, ny, dx]; norm_num; ring
    rw [sq_eq]
    have one : Contains (pointBounds 1) (1 : ℝ) := by
      simpa only [Rat.cast_one] using pointBounds_contains 1
    exact addBounds_contains (sq_contains (subBounds_contains a c))
      (scaleBounds_contains (mulBounds_contains prod (subBounds_contains one hcos)) 2)
  have rad : Contains (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.diffSq b) ((sqNorm x - sqNorm y) ^ 2) := by
    rw [nx, ny]; exact sq_contains (subBounds_contains (sq_contains a) (sq_contains c))
  let d := sqDist x y; let J := (cross x y) ^ 2
  let l := max 0 (addBounds (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.square (subBounds b.old b.new))
    (scaleBounds (mulBounds (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.product b) (subBounds (pointBounds 1) (trig60 true (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.angleGap b)))) 2)).lo
  let h := min 4 (addBounds (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.square (subBounds b.old b.new))
    (scaleBounds (mulBounds (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.product b) (subBounds (pointBounds 1) (trig60 true (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.angleGap b)))) 2)).hi
  obtain ⟨outer, spread, inner, _⟩ := Geometry.Circle.EqualRadiusBisector.radial eq cov
  have first := (Geometry.Circle.EqualRadiusBisector.conservation eq).1
  have d4 : d ≤ 4 := by linarith only [cov, first, sqNorm_nonneg (Geometry.Circle.EqualRadiusBisector.normal x y w)]
  have d0 : 0 ≤ d := sqNorm_nonneg (vsub x y)
  have low : (l : ℝ) ≤ d := by dsimp only [l]; push_cast; exact max_le d0 span.1
  have high : d ≤ (h : ℝ) := by dsimp only [h]; push_cast; exact le_min d4 span.2
  have l0 : 0 ≤ (l : ℝ) := by
    exact_mod_cast (le_max_left (0 : ℚ) (addBounds (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.square (subBounds b.old b.new))
      (scaleBounds (mulBounds (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.product b) (subBounds (pointBounds 1) (trig60 true (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.angleGap b)))) 2)).lo)
  let jBox := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.square (mulBounds (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.product b) (trig60 false (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.angleGap b)))
  let qBox := mulBounds (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.product b) (trig60 true (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Bisector.angleGap b))
  have rhs : (4 - d) * J ≤ (4 - (l : ℝ)) * (jBox.hi : ℝ) :=
    mul_le_mul (sub_le_sub_left low 4) jb.2 (sq_nonneg _) (sub_nonneg.mpr (low.trans d4))
  have lower {g v : ℝ} (start : 0 ≤ g) (up : g ≤ v) : (l : ℝ) * g ^ 2 ≤ d * v ^ 2 :=
    mul_le_mul low (pow_le_pow_left₀ start up 2) (sq_nonneg _) d0
  dsimp only [bisectorRejectFast] at ok
  rcases of_decide_eq_true ok with ⟨positive, stop⟩ | stop | ⟨cut, positive, stop⟩
  · let g := K.lo - 1 - qBox.hi
    have p : 0 < (g : ℝ) := by exact_mod_cast positive
    have bound : (g : ℝ) ≤ sqNorm w - 1 - dot x y := by dsimp only [g]; push_cast; linarith only [rng.1, db.2]
    have val := (lower p.le bound).trans ((outer (p.le.trans bound)).trans rhs)
    exact (not_lt_of_ge val) (by exact_mod_cast stop)
  · have bound := mul_le_mul (mul_le_mul_of_nonneg_left rng.2 (by norm_num : (0 : ℝ) ≤ 4)) high d0
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ((sqNorm_nonneg w).trans rng.2))
    exact (not_lt_of_ge (rad.1.trans (spread.trans bound))) (by exact_mod_cast stop)
  · let g := 1 + qBox.lo - K.hi
    have p : 0 < (g : ℝ) := by exact_mod_cast positive
    have bound : (g : ℝ) ≤ 1 + dot x y - sqNorm w := by dsimp only [g]; push_cast; linarith only [rng.2, db.1]
    have mul := mul_le_mul high (sub_le_sub_left low 4) (sub_nonneg.mpr d4) (d0.trans high)
    have checked : (h : ℝ) * (4 - (l : ℝ)) ≤ 4 * (jBox.lo : ℝ) := by exact_mod_cast cut
    have feasible := mul.trans (checked.trans (mul_le_mul_of_nonneg_left jb.1 (by norm_num : (0 : ℝ) ≤ 4)))
    have val := (lower p.le bound).trans ((inner feasible (p.le.trans bound)).trans rhs)
    exact (not_lt_of_ge val) (by exact_mod_cast stop)

def roundBounds (S : ℕ) (B : Bounds) : Bounds :=
  ⟨roundQ S B.lo, roundQ S B.hi + (1 : ℚ) / (S : ℚ)⟩

theorem roundBounds_contains {S : ℕ} (hS : 0 < S) {B : Bounds} {x : ℝ} (hx : Contains B x) :
    Contains (roundBounds S B) x := by
  have h1 := (roundQ_bounds hS B.lo).1
  have h2 := (roundQ_bounds hS B.hi).2
  constructor
  · exact (by exact_mod_cast h1 : (roundQ S B.lo : ℝ) ≤ B.lo).trans hx.1
  · exact hx.2.trans (by exact_mod_cast h2 : (B.hi : ℝ) ≤ ((roundQ S B.hi + (1 : ℚ) / (S : ℚ) : ℚ) : ℝ))

def witnessLeafInt (oldB newB : (ℤ × ℤ) × (ℤ × ℤ)) (W : (ℤ × ℤ) × (ℤ × ℤ)) (K : ℤ × ℤ) : Bool :=
  if isep (iadd (isq W.1) (isq W.2)) K then true
  else
    let x := iadd (isq (isub W.1 oldB.1)) (isq (isub W.2 oldB.2))
    let y := iadd (isq (isub W.1 newB.1)) (isq (isub W.2 newB.2))
    isep x y || decide (scale40Z < x.1)

def witnessRunIntAux (oldB newB : (ℤ × ℤ) × (ℤ × ℤ)) (K : ℤ × ℤ) (W : (ℤ × ℤ) × (ℤ × ℤ)) : ℕ → Bool
  | 0 => witnessLeafInt oldB newB W K
  | k + 1 =>
    witnessLeafInt oldB newB W K ||
      if W.1.2 - W.1.1 ≥ W.2.2 - W.2.1 then
        let m := (W.1.1 + W.1.2) / 2
        witnessRunIntAux oldB newB K ((W.1.1, m), W.2) k &&
        witnessRunIntAux oldB newB K ((m, W.1.2), W.2) k
      else
        let m := (W.2.1 + W.2.2) / 2
        witnessRunIntAux oldB newB K (W.1, (W.2.1, m)) k &&
        witnessRunIntAux oldB newB K (W.1, (m, W.2.2)) k

@[csimp] theorem witnessRunIntAux_eq_native :
    @witnessRunIntAux = @Lower.NativeKernel.K11Fast.witnessRunIntAux := by
  funext oldB newB K W k
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
    unfold witnessRunIntAux Lower.NativeKernel.K11Fast.witnessRunIntAux
    split_ifs
    · dsimp only; rw [ih, ih]; rfl
    · dsimp only; rw [ih, ih]; rfl

def witnessRunFast (B : FaceBox) (K : Bounds) (_W : Rect) (d : ℕ) : Bool :=
  let oI := polar20Int B.old B.angleOld
  let nI := polar20Int B.new B.angleNew
  let kI := toIBounds scale40Z K
  let w0 : (ℤ × ℤ) × (ℤ × ℤ) := ((-5 * scale20Z, 5 * scale20Z), (-5 * scale20Z, 5 * scale20Z))
  witnessRunIntAux oI nI kI w0 d

theorem witnessRunFast_sound {B : FaceBox} {t : Vars} (hit : Inside B t) {K : Bounds}
    (h : K.hi ≤ 25) (k : ℕ) (ck : witnessRunFast B K witnessRoot k = true) : ¬ChordWitness t K := by
  rintro ⟨w, rad, tie, arm⟩
  have upper : w.1 ^ 2 + w.2 ^ 2 ≤ 25 := rad.2.trans (by exact_mod_cast h)
  have hw1 : |w.1| ≤ 5 := by
    rw [_root_.abs_le]
    constructor <;> nlinarith only [upper, sq_nonneg w.2]
  have hw2 : |w.2| ≤ 5 := by
    rw [_root_.abs_le]
    constructor <;> nlinarith only [upper, sq_nonneg w.1]
  have hS20 : (0 : ℤ) < scale20Z := by norm_num [scale20Z]
  have hS40 : (0 : ℤ) < scale40Z := by norm_num [scale40Z]
  set oI := polar20Int B.old B.angleOld
  set nI := polar20Int B.new B.angleNew
  set kI := toIBounds scale40Z K
  have hoI : IContains oI.1 ((oldPoint t).1 * (scale20Z : ℝ)) ∧
      IContains oI.2 ((oldPoint t).2 * (scale20Z : ℝ)) :=
    polar20Int_cover hit.2.1 hit.2.2.2.1
  have hnI : IContains nI.1 ((newPoint t).1 * (scale20Z : ℝ)) ∧
      IContains nI.2 ((newPoint t).2 * (scale20Z : ℝ)) :=
    polar20Int_cover hit.2.2.1 hit.2.2.2.2
  have hkI : IContains kI (sqNorm w * (scale40Z : ℝ)) := toIBounds_sound hS40 rad
  have hSsq : (scale20Z : ℝ) ^ 2 = (scale40Z : ℝ) := by norm_num [scale20Z, scale40Z]
  have leaf {W : (ℤ × ℤ) × (ℤ × ℤ)}
      (hwW : IContains W.1 (w.1 * (scale20Z : ℝ)) ∧ IContains W.2 (w.2 * (scale20Z : ℝ)))
      (done : witnessLeafInt oI nI W kI = true) : False := by
    unfold witnessLeafInt at done
    have hnorm : IContains (iadd (isq W.1) (isq W.2)) (sqNorm w * (scale40Z : ℝ)) := by
      have h1 := isq_sound hwW.1
      have h2 := isq_sound hwW.2
      have hEq : (w.1 * (scale20Z : ℝ)) ^ 2 + (w.2 * (scale20Z : ℝ)) ^ 2 = sqNorm w * (scale40Z : ℝ) := by
        dsimp [sqNorm]; rw [← hSsq]; ring
      rw [← hEq]
      exact ⟨by dsimp [iadd]; push_cast; linarith [h1.1, h2.1],
             by dsimp [iadd]; push_cast; linarith [h1.2, h2.2]⟩
    by_cases hsep : isep (iadd (isq W.1) (isq W.2)) kI = true
    · exact isep_sound hnorm hkI hsep
    · rw [ite_eq_right hsep] at done
      have mkDist {p : Point} {PI : (ℤ × ℤ) × (ℤ × ℤ)}
          (hp : IContains PI.1 (p.1 * (scale20Z : ℝ)) ∧ IContains PI.2 (p.2 * (scale20Z : ℝ))) :
          IContains (iadd (isq (isub W.1 PI.1)) (isq (isub W.2 PI.2))) (sqDist w p * (scale40Z : ℝ)) := by
        have hd1 : IContains (isub W.1 PI.1) ((w.1 - p.1) * (scale20Z : ℝ)) := by
          rw [sub_mul]; exact ⟨by dsimp [isub]; push_cast; linarith [hwW.1.1, hp.1.2],
                             by dsimp [isub]; push_cast; linarith [hwW.1.2, hp.1.1]⟩
        have hd2 : IContains (isub W.2 PI.2) ((w.2 - p.2) * (scale20Z : ℝ)) := by
          rw [sub_mul]; exact ⟨by dsimp [isub]; push_cast; linarith [hwW.2.1, hp.2.2],
                             by dsimp [isub]; push_cast; linarith [hwW.2.2, hp.2.1]⟩
        have hs1 := isq_sound hd1
        have hs2 := isq_sound hd2
        have hEq : ((w.1 - p.1) * (scale20Z : ℝ)) ^ 2 + ((w.2 - p.2) * (scale20Z : ℝ)) ^ 2 =
            sqDist w p * (scale40Z : ℝ) := by
          dsimp [sqDist, vsub]; rw [← hSsq]; ring
        rw [← hEq]
        exact ⟨by dsimp [iadd]; push_cast; linarith [hs1.1, hs2.1],
               by dsimp [iadd]; push_cast; linarith [hs1.2, hs2.2]⟩
      have hx := mkDist hoI
      have hy := mkDist hnI
      rcases Bool.or_eq_true_iff.mp done with hq | hc
      · exact isep_sound hx (tie.symm ▸ hy) hq
      · have hgt : (scale40Z : ℝ) < (iadd (isq (isub W.1 oI.1)) (isq (isub W.2 oI.2))).1 :=
          by exact_mod_cast of_decide_eq_true hc
        have hle : sqDist w (oldPoint t) * (scale40Z : ℝ) ≤ (scale40Z : ℝ) := by
          have : (0 : ℝ) ≤ (scale40Z : ℝ) := by exact_mod_cast hS40.le
          nlinarith [arm]
        linarith [hx.1, hgt, hle]
  have aux : ∀ (m : ℕ) (W : (ℤ × ℤ) × (ℤ × ℤ)),
      (IContains W.1 (w.1 * (scale20Z : ℝ)) ∧ IContains W.2 (w.2 * (scale20Z : ℝ))) →
      witnessRunIntAux oI nI kI W m = true → False := by
    intro m
    induction m with
    | zero => intro W hw hck; exact leaf hw hck
    | succ m ih =>
      intro W hw hck
      rcases Bool.or_eq_true_iff.mp hck with h0 | split
      · exact leaf hw h0
      split_ifs at split
      · obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp split
        rcases le_total (w.1 * (scale20Z : ℝ)) (((W.1.1 + W.1.2) / 2 : ℤ) : ℝ) with first | second
        · exact ih ((W.1.1, (W.1.1 + W.1.2) / 2), W.2) ⟨⟨hw.1.1, first⟩, hw.2⟩ l
        · exact ih (((W.1.1 + W.1.2) / 2, W.1.2), W.2) ⟨⟨second, hw.1.2⟩, hw.2⟩ r
      · obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp split
        rcases le_total (w.2 * (scale20Z : ℝ)) (((W.2.1 + W.2.2) / 2 : ℤ) : ℝ) with first | second
        · exact ih (W.1, (W.2.1, (W.2.1 + W.2.2) / 2)) ⟨hw.1, ⟨hw.2.1, first⟩⟩ l
        · exact ih (W.1, ((W.2.1 + W.2.2) / 2, W.2.2)) ⟨hw.1, ⟨second, hw.2.2⟩⟩ r
  have hw0 : IContains (-5 * scale20Z, 5 * scale20Z) (w.1 * (scale20Z : ℝ)) ∧
      IContains (-5 * scale20Z, 5 * scale20Z) (w.2 * (scale20Z : ℝ)) := by
    obtain ⟨hw1a, hw1b⟩ := _root_.abs_le.mp hw1
    obtain ⟨hw2a, hw2b⟩ := _root_.abs_le.mp hw2
    have hSR : (0 : ℝ) ≤ (scale20Z : ℝ) := by exact_mod_cast hS20.le
    exact ⟨⟨by push_cast; nlinarith, by push_cast; nlinarith⟩,
           ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩⟩
  exact aux k ((-5 * scale20Z, 5 * scale20Z), (-5 * scale20Z, 5 * scale20Z)) hw0
    (by simpa [witnessRunFast, oI, nI, kI] using ck)

def anglePair48 (a : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form) : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form × DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form :=
  let (cBox, sBox) := cosSin48Fast a.center
  let r := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.rad a
  let mk (k : Bool) (c1 c2 : Bounds) : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form :=
    let g := if k then -(line c2) else line c2
    roundForm ⟨line c1, Vector.ofFn (fun i => g * a.grad.get i),
      width c1 + width c2 * r + |g| * a.error + r ^ 2 / 2⟩
  (mk true cBox sBox, mk false sBox cBox)

def angle60 (k : Bool) (a : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form) : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form :=
  if k then (anglePair48 a).1 else (anglePair48 a).2

theorem angle60_sound (k : Bool) {a : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form} {x : Fin 5 → ℝ} {s : ℝ}
    (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x) (ha : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds a x s) : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds (angle60 k a) x (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k s) := by
  have hcs := cosSin48Fast_sound a.center
  let c1 := if k then (cosSin48Fast a.center).1 else (cosSin48Fast a.center).2
  let c2 := if !k then (cosSin48Fast a.center).1 else (cosSin48Fast a.center).2
  have hc1 : Contains c1 (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k a.center) := by
    cases k <;> simp [c1, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave, hcs.1, hcs.2]
  have hc2 : Contains c2 (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave (!k) a.center) := by
    cases k <;> simp [c2, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave, hcs.1, hcs.2]
  have heq : angle60 k a =
      let g := if k then -(line c2) else line c2
      let r := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.rad a
      roundForm ⟨line c1, Vector.ofFn (fun i => g * a.grad.get i),
        width c1 + width c2 * r + |g| * a.error + r ^ 2 / 2⟩ := by
    cases k <;> rfl
  rw [heq]
  apply roundForm_sound hx
  let ck := line c1
  let ek := width c1
  let clk := line c2
  let elk := width c2
  let g : ℚ := if k then -clk else clk
  let m : ℝ := a.center
  let z := s - m
  let y := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart a x
  have mid : |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k a.center - (ck : ℝ)| ≤ (ek : ℝ) := by
    dsimp [ck, ek, line, width]; push_cast
    exact abs_le.mpr ⟨by linarith only [hc1.1], by linarith only [hc1.2]⟩
  have deriv : |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope k m - (g : ℝ)| ≤ (elk : ℝ) := by
    have h2 : |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave (!k) a.center - (clk : ℝ)| ≤ (elk : ℝ) := by
      dsimp [clk, elk, line, width]; push_cast
      exact abs_le.mpr ⟨by linarith only [hc2.1], by linarith only [hc2.2]⟩
    cases k
    · simpa [g, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using h2
    · change |-Real.sin (a.center : ℝ) - ((-(clk : ℚ) : ℚ) : ℝ)| ≤ (elk : ℝ)
      rw [Rat.cast_neg, show -Real.sin (a.center : ℝ) - (-(clk : ℝ)) =
        -(Real.sin (a.center : ℝ) - (clk : ℝ)) by ring, abs_neg]
      simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using h2
  have Z : |z| ≤ (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.rad a : ℝ) := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.reach hx ha
  have E : |z - y| ≤ (a.error : ℝ) := by dsimp [z, y, m]; simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds, sub_sub] using ha
  have Tay : |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k s - (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k m + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope k m * z)| ≤ |z| ^ 2 / 2 := by
    simpa [z] using DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.first_order k m z
  have affine : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart ⟨ck, Vector.ofFn (fun i => g * a.grad.get i),
      ek + elk * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.rad a + |g| * a.error + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.rad a ^ 2 / 2⟩ x = (g : ℝ) * y := by
    change (∑ i : Fin 5, ((Vector.ofFn (fun i => g * a.grad.get i)).get i : ℝ) * x i) =
      (g : ℝ) * (∑ i : Fin 5, (a.grad.get i : ℝ) * x i)
    simp only [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.get_ofFn, Rat.cast_mul, mul_assoc, Finset.mul_sum]
  have split : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k s - ((ck : ℝ) + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart ⟨ck, Vector.ofFn (fun i => g * a.grad.get i),
      ek + elk * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.rad a + |g| * a.error + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.rad a ^ 2 / 2⟩ x) =
      (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k s - (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k m + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope k m * z)) + (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k m - (ck : ℝ)) +
        (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope k m - (g : ℝ)) * z + (g : ℝ) * (z - y) := by rw [affine]; ring
  unfold DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds; dsimp only; rw [split]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans
  rw [abs_mul, abs_mul]
  have one := mul_le_mul deriv Z (abs_nonneg _) ((abs_nonneg _).trans deriv)
  have two := mul_le_mul_of_nonneg_left E (abs_nonneg (g : ℝ))
  have three := pow_le_pow_left₀ (abs_nonneg z) Z 2
  change _ ≤ ((ek + elk * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.rad a + |g| * a.error + (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.rad a) ^ 2 / 2 : ℚ) : ℝ)
  push_cast
  linarith only [Tay, mid, one, two, three]

def prodR (a b : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form) : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form := roundForm (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.prod a b)

theorem prodR_sound {a b : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form} {x : Fin 5 → ℝ} {s t : ℝ}
    (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x) (ha : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds a x s) (hb : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds b x t) :
    DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds (prodR a b) x (s * t) :=
  roundForm_sound hx (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.prod_sound hx ha hb)

def formsFast (B : FaceBox) : Vector DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form 5 :=
  let h := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 0; let a := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 1; let b := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 2
  let u := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 3; let v := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 4
  let (U, S) := anglePair48 u
  let (V, T) := anglePair48 v
  let sideF (x y c : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form) :=
    let d := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub x y
    DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.plus (prodR d d) (prodR (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.times 2 (prodR x y)) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.val 1) c))
  let X := sideF h a U; let Y := sideF h b V; let Z := sideF a b (angle60 true (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub v u))
  let cr := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub (prodR (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub (prodR a U) h) (prodR b T)) (prodR (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub (prodR b V) h) (prodR a S))
  #v[roundForm (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.val 4) X), roundForm (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.val 4) Y), roundForm (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.val 4) Z),
     roundForm cr, roundForm (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.times 4 (prodR cr cr)) (prodR (prodR X Y) Z))]

private theorem polar_dist (s t a b : ℝ) :
    sqDist (s * Real.cos a, s * Real.sin a) (t * Real.cos b, t * Real.sin b) =
      DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge s t (Real.cos (b - a)) := by
  simp only [sqDist, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge, Real.cos_sub]
  linear_combination s ^ 2 * (Real.sin_sq_add_cos_sq a) + t ^ 2 * (Real.sin_sq_add_cos_sq b)

theorem encloseFast {B : FaceBox} {t : Vars} (h : Inside B t) (i : Fin 5) :
    DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds ((formsFast B).get i) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.rows t).get i) := by
  obtain ⟨U, N⟩ := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalizes h
  let h0 := N 0; let a := N 1; let b := N 2; let u := N 3; let v := N 4
  have su := angle60_sound false U u; have sv := angle60_sound false U v
  have cu := angle60_sound true U u; have cv := angle60_sound true U v
  have cd := angle60_sound true U (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub_sound v u)
  have sideF_sound {x y c : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form} {sx sy sc : ℝ}
      (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds x (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) sx) (hy : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds y (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) sy)
      (hc : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds c (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) sc) :
      DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds (let d := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub x y; DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.plus (prodR d d) (prodR (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.times 2 (prodR x y)) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.val 1) c)))
        (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge sx sy sc) := by
    simpa only [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge, pow_two, mul_assoc, Rat.cast_ofNat, Rat.cast_one] using
      DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.plus_sound (prodR_sound U (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub_sound hx hy) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub_sound hx hy))
        (prodR_sound U (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.times_sound 2 (prodR_sound U hx hy)) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub_sound (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.val_sound 1 _) hc))
  have X := sideF_sound h0 a cu
  have Y := sideF_sound h0 b cv
  have Z := sideF_sound a b cd
  have A : sqDist (axial t) (oldPoint t) = DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge t.h t.a (Real.cos t.u) := by
    simpa [axial, oldPoint] using polar_dist t.h t.a 0 t.u
  have B' : sqDist (axial t) (newPoint t) = DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge t.h t.b (Real.cos t.v) := by
    simpa [axial, newPoint] using polar_dist t.h t.b 0 t.v
  have C : sqDist (oldPoint t) (newPoint t) = DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge t.a t.b (Real.cos (t.v - t.u)) := polar_dist _ _ _ _
  let crForm := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub (prodR (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub (prodR (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 1) (angle60 true (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 3))) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 0))
      (prodR (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 2) (angle60 false (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 4))))
    (prodR (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub (prodR (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 2) (angle60 true (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 4))) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 0))
      (prodR (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 1) (angle60 false (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input B 3))))
  have D : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds crForm (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) (orient (axial t) (oldPoint t) (newPoint t)) := by
    have cc := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub_sound
      (prodR_sound U (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub_sound (prodR_sound U a cu) h0) (prodR_sound U b sv))
      (prodR_sound U (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub_sound (prodR_sound U b cv) h0) (prodR_sound U a su))
    simpa [crForm, orient, cross, vsub, axial, oldPoint, newPoint, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave, Vector.get, mul_comm] using cc
  fin_cases i <;> simp only [formsFast, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.rows, A, B', C, pow_two] <;> first
    | exact roundForm_sound U (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub_sound (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.val_sound 4 _) X)
    | exact roundForm_sound U (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub_sound (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.val_sound 4 _) Y)
    | exact roundForm_sound U (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub_sound (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.val_sound 4 _) Z)
    | exact roundForm_sound U D
    | exact roundForm_sound U (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub_sound (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.times_sound 4 (prodR_sound U D D))
        (prodR_sound U (prodR_sound U X Y) Z))

def scale48Z : ℤ := (2 ^ 48 : ℤ)

def imul48 (a b : ℤ × ℤ) : ℤ × ℤ := idivS scale48Z (imul a b)
def isq48 (a : ℤ × ℤ) : ℤ × ℤ := idivS scale48Z (isq a)
def ineg (a : ℤ × ℤ) : ℤ × ℤ := (-a.2, -a.1)
def idbl (a : ℤ × ℤ) : ℤ × ℤ := (2 * a.1, 2 * a.2)

def ptIBounds48 (q : ℚ) : ℤ × ℤ :=
  let v := q.num * scale48Z / (q.den : ℤ)
  (v, v + 1)

private theorem iadd_sound {a b : ℤ × ℤ} {x y : ℝ} (ha : IContains a x) (hb : IContains b y) :
    IContains (iadd a b) (x + y) :=
  ⟨by dsimp [iadd]; push_cast; linarith [ha.1, hb.1],
   by dsimp [iadd]; push_cast; linarith [ha.2, hb.2]⟩

private theorem isub_sound {a b : ℤ × ℤ} {x y : ℝ} (ha : IContains a x) (hb : IContains b y) :
    IContains (isub a b) (x - y) :=
  ⟨by dsimp [isub]; push_cast; linarith [ha.1, hb.2],
   by dsimp [isub]; push_cast; linarith [ha.2, hb.1]⟩

private theorem ineg_sound {a : ℤ × ℤ} {x : ℝ} (ha : IContains a x) :
    IContains (ineg a) (-x) :=
  ⟨by dsimp [ineg]; push_cast; linarith [ha.2],
   by dsimp [ineg]; push_cast; linarith [ha.1]⟩

private theorem idbl_sound {a : ℤ × ℤ} {x S : ℝ} (ha : IContains a (x * S)) :
    IContains (idbl a) ((2 * x) * S) :=
  ⟨by dsimp [idbl]; push_cast; linarith [ha.1],
   by dsimp [idbl]; push_cast; linarith [ha.2]⟩

private theorem imul48_sound {a b : ℤ × ℤ} {x y : ℝ}
    (ha : IContains a (x * (scale48Z : ℝ))) (hb : IContains b (y * (scale48Z : ℝ))) :
    IContains (imul48 a b) (x * y * (scale48Z : ℝ)) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  refine idivS_sound hS ?_
  rw [show x * y * (scale48Z : ℝ) * (scale48Z : ℝ) =
    (x * (scale48Z : ℝ)) * (y * (scale48Z : ℝ)) by ring]
  exact imul_sound ha hb

private theorem isq48_sound {a : ℤ × ℤ} {x : ℝ}
    (ha : IContains a (x * (scale48Z : ℝ))) :
    IContains (isq48 a) (x ^ 2 * (scale48Z : ℝ)) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  refine idivS_sound hS ?_
  rw [show x ^ 2 * (scale48Z : ℝ) * (scale48Z : ℝ) =
    (x * (scale48Z : ℝ)) ^ 2 by ring]
  exact isq_sound ha

private theorem ptIBounds48_sound (q : ℚ) :
    IContains (ptIBounds48 q) ((q : ℝ) * (scale48Z : ℝ)) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  exact toIBounds_sound hS (pointBounds_contains q)

def coeff48F : Vector (ℤ × ℤ) 10 :=
  Vector.ofFn (fun i => ptIBounds48 (coeff false i))

def coeff48T : Vector (ℤ × ℤ) 10 :=
  Vector.ofFn (fun i => ptIBounds48 (coeff true i))

def coeff48 (b : Bool) (i : Fin 10) : ℤ × ℤ :=
  if b then coeff48T.get i else coeff48F.get i

private theorem coeff48_sound (b : Bool) (i : Fin 10) :
    IContains (coeff48 b i) ((coeff b i : ℝ) * (scale48Z : ℝ)) := by
  cases b
  · change IContains ((Vector.ofFn (fun j => ptIBounds48 (coeff false j))).get i) _
    rw [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.get_ofFn]
    exact ptIBounds48_sound _
  · change IContains ((Vector.ofFn (fun j => ptIBounds48 (coeff true j))).get i) _
    rw [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.get_ofFn]
    exact ptIBounds48_sound _

def curve48 (b : Bool) (x y z : ℤ × ℤ) : ℤ × ℤ :=
  iadd (iadd (iadd (iadd (iadd
    (imul48 (isq48 x) (coeff48 b 4))
    (imul48 (isq48 y) (coeff48 b 5)))
    (imul48 (isq48 z) (coeff48 b 6)))
    (imul48 (imul48 x y) (coeff48 b 7)))
    (imul48 (imul48 x z) (coeff48 b 8)))
    (imul48 (imul48 y z) (coeff48 b 9))

private theorem curve48_sound (b : Bool) {xI yI zI : ℤ × ℤ} {x y z : ℝ}
    (hx : IContains xI (x * (scale48Z : ℝ))) (hy : IContains yI (y * (scale48Z : ℝ)))
    (hz : IContains zI (z * (scale48Z : ℝ))) :
    IContains (curve48 b xI yI zI) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.curve (fun i => (coeff b i : ℝ)) x y z * (scale48Z : ℝ)) := by
  have hc := coeff48_sound b
  have t4 := imul48_sound (by simpa only [pow_two] using isq48_sound hx) (hc 4)
  have t5 := imul48_sound (by simpa only [pow_two] using isq48_sound hy) (hc 5)
  have t6 := imul48_sound (by simpa only [pow_two] using isq48_sound hz) (hc 6)
  have t7 := imul48_sound (imul48_sound hx hy) (hc 7)
  have t8 := imul48_sound (imul48_sound hx hz) (hc 8)
  have t9 := imul48_sound (imul48_sound hy hz) (hc 9)
  rw [show DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.curve (fun i => (coeff b i : ℝ)) x y z * (scale48Z : ℝ) =
    x * x * (coeff b 4 : ℝ) * (scale48Z : ℝ) + y * y * (coeff b 5 : ℝ) * (scale48Z : ℝ) +
    z * z * (coeff b 6 : ℝ) * (scale48Z : ℝ) + x * y * (coeff b 7 : ℝ) * (scale48Z : ℝ) +
    x * z * (coeff b 8 : ℝ) * (scale48Z : ℝ) + y * z * (coeff b 9 : ℝ) * (scale48Z : ℝ) by
      dsimp [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.curve, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.quad]; ring]
  exact iadd_sound (iadd_sound (iadd_sound (iadd_sound (iadd_sound t4 t5) t6) t7) t8) t9

def poly48 (b : Bool) (x y z : ℤ × ℤ) : ℤ × ℤ :=
  iadd (iadd (iadd (iadd (coeff48 b 0)
    (imul48 x (coeff48 b 1)))
    (imul48 y (coeff48 b 2)))
    (imul48 z (coeff48 b 3)))
    (curve48 b x y z)

private theorem poly48_sound (b : Bool) {xI yI zI : ℤ × ℤ} {x y z : ℝ}
    (hx : IContains xI (x * (scale48Z : ℝ))) (hy : IContains yI (y * (scale48Z : ℝ)))
    (hz : IContains zI (z * (scale48Z : ℝ))) :
    IContains (poly48 b xI yI zI) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.poly (fun i => (coeff b i : ℝ)) x y z * (scale48Z : ℝ)) := by
  have hc := coeff48_sound b
  rw [show DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.poly (fun i => (coeff b i : ℝ)) x y z * (scale48Z : ℝ) =
    (coeff b 0 : ℝ) * (scale48Z : ℝ) + x * (coeff b 1 : ℝ) * (scale48Z : ℝ) +
    y * (coeff b 2 : ℝ) * (scale48Z : ℝ) + z * (coeff b 3 : ℝ) * (scale48Z : ℝ) +
    DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.curve (fun i => (coeff b i : ℝ)) x y z * (scale48Z : ℝ) by
      dsimp [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.poly]; ring]
  exact iadd_sound (iadd_sound (iadd_sound (iadd_sound (hc 0)
    (imul48_sound hx (hc 1))) (imul48_sound hy (hc 2))) (imul48_sound hz (hc 3)))
    (curve48_sound b hx hy hz)

def gx48 (b : Bool) (x y z : ℤ × ℤ) : ℤ × ℤ :=
  iadd (iadd (iadd (coeff48 b 1) (imul48 (idbl x) (coeff48 b 4)))
    (imul48 y (coeff48 b 7))) (imul48 z (coeff48 b 8))

def gy48 (b : Bool) (x y z : ℤ × ℤ) : ℤ × ℤ :=
  iadd (iadd (iadd (coeff48 b 2) (imul48 (idbl y) (coeff48 b 5)))
    (imul48 x (coeff48 b 7))) (imul48 z (coeff48 b 9))

def gz48 (b : Bool) (x y z : ℤ × ℤ) : ℤ × ℤ :=
  iadd (iadd (iadd (coeff48 b 3) (imul48 (idbl z) (coeff48 b 6)))
    (imul48 x (coeff48 b 8))) (imul48 y (coeff48 b 9))

private theorem gx48_sound (b : Bool) {xI yI zI : ℤ × ℤ} {x y z : ℝ}
    (hx : IContains xI (x * (scale48Z : ℝ))) (hy : IContains yI (y * (scale48Z : ℝ)))
    (hz : IContains zI (z * (scale48Z : ℝ))) :
    IContains (gx48 b xI yI zI) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.gx (fun i => (coeff b i : ℝ)) x y z * (scale48Z : ℝ)) := by
  have hc := coeff48_sound b
  rw [show DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.gx (fun i => (coeff b i : ℝ)) x y z * (scale48Z : ℝ) =
    (coeff b 1 : ℝ) * (scale48Z : ℝ) + (2 * x) * (coeff b 4 : ℝ) * (scale48Z : ℝ) +
    y * (coeff b 7 : ℝ) * (scale48Z : ℝ) + z * (coeff b 8 : ℝ) * (scale48Z : ℝ) by
      dsimp [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.gx]; ring]
  exact iadd_sound (iadd_sound (iadd_sound (hc 1) (imul48_sound (idbl_sound hx) (hc 4)))
    (imul48_sound hy (hc 7))) (imul48_sound hz (hc 8))

private theorem gy48_sound (b : Bool) {xI yI zI : ℤ × ℤ} {x y z : ℝ}
    (hx : IContains xI (x * (scale48Z : ℝ))) (hy : IContains yI (y * (scale48Z : ℝ)))
    (hz : IContains zI (z * (scale48Z : ℝ))) :
    IContains (gy48 b xI yI zI) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.gy (fun i => (coeff b i : ℝ)) x y z * (scale48Z : ℝ)) := by
  have hc := coeff48_sound b
  rw [show DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.gy (fun i => (coeff b i : ℝ)) x y z * (scale48Z : ℝ) =
    (coeff b 2 : ℝ) * (scale48Z : ℝ) + (2 * y) * (coeff b 5 : ℝ) * (scale48Z : ℝ) +
    x * (coeff b 7 : ℝ) * (scale48Z : ℝ) + z * (coeff b 9 : ℝ) * (scale48Z : ℝ) by
      dsimp [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.gy]; ring]
  exact iadd_sound (iadd_sound (iadd_sound (hc 2) (imul48_sound (idbl_sound hy) (hc 5)))
    (imul48_sound hx (hc 7))) (imul48_sound hz (hc 9))

private theorem gz48_sound (b : Bool) {xI yI zI : ℤ × ℤ} {x y z : ℝ}
    (hx : IContains xI (x * (scale48Z : ℝ))) (hy : IContains yI (y * (scale48Z : ℝ)))
    (hz : IContains zI (z * (scale48Z : ℝ))) :
    IContains (gz48 b xI yI zI) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.gz (fun i => (coeff b i : ℝ)) x y z * (scale48Z : ℝ)) := by
  have hc := coeff48_sound b
  rw [show DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.gz (fun i => (coeff b i : ℝ)) x y z * (scale48Z : ℝ) =
    (coeff b 3 : ℝ) * (scale48Z : ℝ) + (2 * z) * (coeff b 6 : ℝ) * (scale48Z : ℝ) +
    x * (coeff b 8 : ℝ) * (scale48Z : ℝ) + y * (coeff b 9 : ℝ) * (scale48Z : ℝ) by
      dsimp [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.gz]; ring]
  exact iadd_sound (iadd_sound (iadd_sound (hc 3) (imul48_sound (idbl_sound hz) (hc 6)))
    (imul48_sound hx (hc 8))) (imul48_sound hy (hc 9))

def toBounds30 (a : ℤ × ℤ) : Bounds :=
  let b := idivS (2 ^ 18 : ℤ) a
  ⟨(b.1 : ℚ) / (2 ^ 30 : ℚ), (b.2 : ℚ) / (2 ^ 30 : ℚ)⟩

private theorem toBounds30_sound {a : ℤ × ℤ} {x : ℝ} (ha : IContains a (x * (scale48Z : ℝ))) :
    Contains (toBounds30 a) x := by
  have h18 : (0 : ℤ) < (2 ^ 18 : ℤ) := by decide
  have h30 : (0 : ℝ) < (2 ^ 30 : ℝ) := by norm_num
  have hEq : x * (scale48Z : ℝ) = (x * (2 ^ 30 : ℝ)) * ((2 ^ 18 : ℤ) : ℝ) := by
    norm_num [scale48Z]; ring
  have hb := idivS_sound h18 (hEq ▸ ha)
  constructor <;> dsimp [toBounds30] <;> push_cast
  · exact (div_le_iff₀ h30).mpr hb.1
  · exact (le_div_iff₀ h30).mpr hb.2

def potBoxFast (b : Bool) (S V A : Bounds) : Bounds :=
  let xI := toIBounds scale48Z (scaleBounds (subBounds S (pointBounds (B18.Classification.Eighteen.Chord.q - 3))) (1 / 3))
  let yI := toIBounds scale48Z (subBounds V (pointBounds (B18.Classification.Eighteen.Chord.q - 1)))
  let zI := toIBounds scale48Z (scaleBounds A (100 / 61))
  toBounds30 (poly48 b xI yI zI)

theorem potBoxFast_sound (b : Bool) {S V A : Bounds} {s v a : ℝ}
    (hs : Contains S s) (hv : Contains V v) (ha : Contains A a) :
    Contains (potBoxFast b S V A) (pot b s v a) := by
  rw [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.original]
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  have hx := toIBounds_sound hS (scaleBounds_contains (subBounds_contains hs (pointBounds_contains (B18.Classification.Eighteen.Chord.q - 3))) (1 / 3))
  have hy := toIBounds_sound hS (subBounds_contains hv (pointBounds_contains (B18.Classification.Eighteen.Chord.q - 1)))
  have hz := toIBounds_sound hS (scaleBounds_contains ha (100 / 61))
  exact toBounds30_sound (poly48_sound b hx hy hz)

def expand48 (b : Bool) (S V A : Bounds) :
    (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  let x := ptIBounds48 ((line S - (B18.Classification.Eighteen.Chord.q - 3)) * (1 / 3))
  let y := ptIBounds48 (line V - (B18.Classification.Eighteen.Chord.q - 1))
  let z := ptIBounds48 (line A * (100 / 61))
  let wx := ptIBounds48 (width S * (1 / 3))
  let wy := ptIBounds48 (width V)
  let wz := ptIBounds48 (width A * (100 / 61))
  let c0 := poly48 b x y z
  let cx := imul48 (gx48 b x y z) wx
  let cy := imul48 (gy48 b x y z) wy
  let cz := imul48 (gz48 b x y z) wz
  let err := curve48 b (-wx.2, wx.2) (-wy.2, wy.2) (-wz.2, wz.2)
  (c0, cx, cy, cz, err)

private theorem expand48_sound (b : Bool) {S V A : Bounds} {s v a ξs ξv ξa : ℝ}
    (hbS : Contains S s) (hbV : Contains V v) (hbA : Contains A a)
    (hs : s = (line S : ℝ) + (width S : ℝ) * ξs) (hξs : |ξs| ≤ 1)
    (hv : v = (line V : ℝ) + (width V : ℝ) * ξv) (hξv : |ξv| ≤ 1)
    (ha : a = (line A : ℝ) + (width A : ℝ) * ξa) (hξa : |ξa| ≤ 1) :
    ∃ c0 cx cy cz err : ℝ,
      IContains (expand48 b S V A).1 (c0 * (scale48Z : ℝ)) ∧
      IContains (expand48 b S V A).2.1 (cx * (scale48Z : ℝ)) ∧
      IContains (expand48 b S V A).2.2.1 (cy * (scale48Z : ℝ)) ∧
      IContains (expand48 b S V A).2.2.2.1 (cz * (scale48Z : ℝ)) ∧
      IContains (expand48 b S V A).2.2.2.2 (err * (scale48Z : ℝ)) ∧
      pot b s v a = c0 + cx * ξs + cy * ξv + cz * ξa + err := by
  let C : Fin 10 → ℝ := fun i => (coeff b i : ℝ)
  let x0 : ℝ := (((line S - (B18.Classification.Eighteen.Chord.q - 3)) * (1 / 3) : ℚ) : ℝ)
  let y0 : ℝ := ((line V - (B18.Classification.Eighteen.Chord.q - 1) : ℚ) : ℝ)
  let z0 : ℝ := ((line A * (100 / 61) : ℚ) : ℝ)
  let wxR : ℝ := ((width S * (1 / 3) : ℚ) : ℝ)
  let wyR : ℝ := (width V : ℝ)
  let wzR : ℝ := ((width A * (100 / 61) : ℚ) : ℝ)
  let dx := wxR * ξs
  let dy := wyR * ξv
  let dz := wzR * ξa
  refine ⟨DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.poly C x0 y0 z0, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.gx C x0 y0 z0 * wxR,
    DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.gy C x0 y0 z0 * wyR, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.gz C x0 y0 z0 * wzR, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.curve C dx dy dz,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact poly48_sound b (ptIBounds48_sound _) (ptIBounds48_sound _) (ptIBounds48_sound _)
  · exact imul48_sound (gx48_sound b (ptIBounds48_sound _) (ptIBounds48_sound _) (ptIBounds48_sound _)) (ptIBounds48_sound _)
  · exact imul48_sound (gy48_sound b (ptIBounds48_sound _) (ptIBounds48_sound _) (ptIBounds48_sound _)) (ptIBounds48_sound _)
  · exact imul48_sound (gz48_sound b (ptIBounds48_sound _) (ptIBounds48_sound _) (ptIBounds48_sound _)) (ptIBounds48_sound _)
  · have hS48 : (0 : ℝ) ≤ (scale48Z : ℝ) := by norm_num [scale48Z]
    have hbox {q : ℝ} {W : ℤ × ℤ} {ξ : ℝ} (hq : 0 ≤ q) (hξ : |ξ| ≤ 1)
        (hW : IContains W (q * (scale48Z : ℝ))) : IContains (-W.2, W.2) (q * ξ * (scale48Z : ℝ)) := by
      obtain ⟨h1, h2⟩ := abs_le.mp hξ
      have hW2 : q * (scale48Z : ℝ) ≤ (W.2 : ℝ) := hW.2
      have hn : 0 ≤ q * (scale48Z : ℝ) := mul_nonneg hq hS48
      exact ⟨by dsimp; push_cast; nlinarith only [h1, hW2, hn],
             by dsimp; nlinarith only [h2, hW2, hn]⟩
    have hwx : 0 ≤ wxR := by
      dsimp [wxR, width]; push_cast; linarith [hbS.1, hbS.2]
    have hwy : 0 ≤ wyR := by
      dsimp [wyR, width]; push_cast; linarith [hbV.1, hbV.2]
    have hwz : 0 ≤ wzR := by
      dsimp [wzR, width]; push_cast; linarith [hbA.1, hbA.2]
    exact curve48_sound b (hbox hwx hξs (ptIBounds48_sound _))
      (hbox hwy hξv (ptIBounds48_sound _)) (hbox hwz hξa (ptIBounds48_sound _))
  · rw [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.original]
    have hxeq : (s - ((B18.Classification.Eighteen.Chord.q - 3 : ℚ) : ℝ)) * ((1 / 3 : ℚ) : ℝ) = x0 + dx := by
      rw [hs]; dsimp [x0, wxR, dx]; push_cast; ring
    have hyeq : v - ((B18.Classification.Eighteen.Chord.q - 1 : ℚ) : ℝ) = y0 + dy := by
      rw [hv]; dsimp [y0, wyR, dy]; push_cast; ring
    have hzeq : a * ((100 / 61 : ℚ) : ℝ) = z0 + dz := by
      rw [ha]; dsimp [z0, wzR, dz]; push_cast; ring
    rw [hxeq, hyeq, hzeq, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.translate]
    ring

structure Form48 where
  c : ℤ
  g0 : ℤ
  g1 : ℤ
  g2 : ℤ
  g3 : ℤ
  g4 : ℤ
  e : ℤ
  deriving Inhabited

def Form48.toJet (a : Form48) : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form :=
  ⟨(a.c : ℚ) / (scale48 : ℚ),
   Vector.ofFn (fun i : Fin 5 => match i.val with
     | 0 => (a.g0 : ℚ) / (scale48 : ℚ)
     | 1 => (a.g1 : ℚ) / (scale48 : ℚ)
     | 2 => (a.g2 : ℚ) / (scale48 : ℚ)
     | 3 => (a.g3 : ℚ) / (scale48 : ℚ)
     | _ => (a.g4 : ℚ) / (scale48 : ℚ)),
   (a.e : ℚ) / (scale48 : ℚ)⟩

def l48 (a : Form48) (x : Fin 5 → ℝ) : ℝ :=
  (a.g0 : ℝ) * x 0 + (a.g1 : ℝ) * x 1 + (a.g2 : ℝ) * x 2 +
  (a.g3 : ℝ) * x 3 + (a.g4 : ℝ) * x 4

def F48Holds (a : Form48) (x : Fin 5 → ℝ) (s : ℝ) : Prop :=
  |s - (((a.c : ℝ) + l48 a x) / (scale48 : ℝ))| ≤ (a.e : ℝ) / (scale48 : ℝ)

theorem Form48.toJet_Holds (a : Form48) (x : Fin 5 → ℝ) (s : ℝ) :
    DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds a.toJet x s ↔ F48Holds a x s := by
  have hl : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart a.toJet x = l48 a x / (scale48 : ℝ) := by
    simp only [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart, Form48.toJet, Fin.sum_univ_five, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.get_ofFn, l48]
    dsimp; push_cast; ring
  rw [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds, hl, F48Holds]
  dsimp only [Form48.toJet]
  push_cast
  rw [add_div]

def packForm48Int (cI g0I g1I g2I g3I g4I : ℤ × ℤ) : Form48 :=
  let cMid := (cI.1 + cI.2) / 2
  let g0 := (g0I.1 + g0I.2) / 2
  let g1 := (g1I.1 + g1I.2) / 2
  let g2 := (g2I.1 + g2I.2) / 2
  let g3 := (g3I.1 + g3I.2) / 2
  let g4 := (g4I.1 + g4I.2) / 2
  let errZ := (cI.2 - cMid) + (g0I.2 - g0) + (g1I.2 - g1) + (g2I.2 - g2) + (g3I.2 - g3) + (g4I.2 - g4)
  ⟨cMid, g0, g1, g2, g3, g4, errZ⟩

def packForm48 (cI g0I g1I g2I g3I g4I : ℤ × ℤ) : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form :=
  (packForm48Int cI g0I g1I g2I g3I g4I).toJet

private theorem iMid_abs {a : ℤ × ℤ} {x : ℝ} (ha : IContains a (x * (scale48Z : ℝ))) :
    |x - (((a.1 + a.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)| ≤
      (((a.2 - (a.1 + a.2) / 2 : ℤ) : ℝ)) / (scale48 : ℝ) := by
  have hS : (0 : ℝ) < (scale48 : ℝ) := by norm_num [scale48]
  have hEq : (scale48Z : ℝ) = (scale48 : ℝ) := by norm_num [scale48Z, scale48]
  rw [hEq] at ha
  set m := (a.1 + a.2) / 2
  have hdiv := Int.mul_ediv_add_emod (a.1 + a.2) 2
  have hm0 : 0 ≤ (a.1 + a.2) % 2 := Int.emod_nonneg _ (by decide)
  have h2m : 2 * (m : ℝ) ≤ (a.1 : ℝ) + (a.2 : ℝ) := by
    exact_mod_cast (by nlinarith only [hdiv, hm0] : 2 * m ≤ a.1 + a.2)
  have hlo : -((a.2 - m : ℤ) : ℝ) ≤ (a.1 : ℝ) - (m : ℝ) := by push_cast; linarith
  have hhi : (a.2 : ℝ) - (m : ℝ) = ((a.2 - m : ℤ) : ℝ) := by push_cast; ring
  rw [_root_.abs_le]
  constructor
  · have hdn' : ((m : ℝ) - ((a.2 - m : ℤ) : ℝ)) / (scale48 : ℝ) ≤ x := (div_le_iff₀ hS).mpr (by linarith [ha.1, hlo])
    rw [sub_div] at hdn'
    linarith
  · have hup' : x ≤ ((m : ℝ) + ((a.2 - m : ℤ) : ℝ)) / (scale48 : ℝ) := (le_div_iff₀ hS).mpr (by linarith [ha.2, hhi])
    rw [add_div] at hup'
    linarith

private theorem packForm48Int_sound {cI g0I g1I g2I g3I g4I : ℤ × ℤ} {c v0 v1 v2 v3 v4 : ℝ}
    {ξ : Fin 5 → ℝ} (hU : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit ξ)
    (hc : IContains cI (c * (scale48Z : ℝ)))
    (h0 : IContains g0I (v0 * (scale48Z : ℝ))) (h1 : IContains g1I (v1 * (scale48Z : ℝ)))
    (h2 : IContains g2I (v2 * (scale48Z : ℝ))) (h3 : IContains g3I (v3 * (scale48Z : ℝ)))
    (h4 : IContains g4I (v4 * (scale48Z : ℝ))) :
    F48Holds (packForm48Int cI g0I g1I g2I g3I g4I) ξ
      (c + v0 * ξ 0 + v1 * ξ 1 + v2 * ξ 2 + v3 * ξ 3 + v4 * ξ 4) := by
  have hc' := iMid_abs hc
  have h0' := (mul_le_mul (iMid_abs h0) (hU 0) (abs_nonneg _) ((abs_nonneg _).trans (iMid_abs h0))).trans (by rw [mul_one])
  have h1' := (mul_le_mul (iMid_abs h1) (hU 1) (abs_nonneg _) ((abs_nonneg _).trans (iMid_abs h1))).trans (by rw [mul_one])
  have h2' := (mul_le_mul (iMid_abs h2) (hU 2) (abs_nonneg _) ((abs_nonneg _).trans (iMid_abs h2))).trans (by rw [mul_one])
  have h3' := (mul_le_mul (iMid_abs h3) (hU 3) (abs_nonneg _) ((abs_nonneg _).trans (iMid_abs h3))).trans (by rw [mul_one])
  have h4' := (mul_le_mul (iMid_abs h4) (hU 4) (abs_nonneg _) ((abs_nonneg _).trans (iMid_abs h4))).trans (by rw [mul_one])
  rw [← abs_mul] at h0' h1' h2' h3' h4'
  dsimp only [F48Holds]
  have hdiff : c + v0 * ξ 0 + v1 * ξ 1 + v2 * ξ 2 + v3 * ξ 3 + v4 * ξ 4 -
      (((packForm48Int cI g0I g1I g2I g3I g4I).c : ℝ) + l48 (packForm48Int cI g0I g1I g2I g3I g4I) ξ) / (scale48 : ℝ) =
      (c - (((cI.1 + cI.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) +
      (v0 - (((g0I.1 + g0I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 0 +
      (v1 - (((g1I.1 + g1I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 1 +
      (v2 - (((g2I.1 + g2I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 2 +
      (v3 - (((g3I.1 + g3I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 3 +
      (v4 - (((g4I.1 + g4I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 4 := by
    dsimp [packForm48Int, l48]; ring
  rw [hdiff]
  have htri : |((c - (((cI.1 + cI.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) +
      (v0 - (((g0I.1 + g0I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 0 +
      (v1 - (((g1I.1 + g1I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 1 +
      (v2 - (((g2I.1 + g2I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 2 +
      (v3 - (((g3I.1 + g3I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 3 +
      (v4 - (((g4I.1 + g4I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 4)| ≤
      |c - (((cI.1 + cI.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)| +
      |(v0 - (((g0I.1 + g0I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 0| +
      |(v1 - (((g1I.1 + g1I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 1| +
      |(v2 - (((g2I.1 + g2I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 2| +
      |(v3 - (((g3I.1 + g3I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 3| +
      |(v4 - (((g4I.1 + g4I.2) / 2 : ℤ) : ℝ) / (scale48 : ℝ)) * ξ 4| := by
    apply (abs_add_le _ _).trans; apply add_le_add _ le_rfl
    apply (abs_add_le _ _).trans; apply add_le_add _ le_rfl
    apply (abs_add_le _ _).trans; apply add_le_add _ le_rfl
    apply (abs_add_le _ _).trans; exact add_le_add (abs_add_le _ _) le_rfl
  refine htri.trans ?_
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hc' h0') h1') h2') h3') h4'
  refine hsum.trans_eq ?_
  dsimp [packForm48Int]; push_cast; ring

def incomeFormFast48 (k : Kind) (p q : Bool) (B : FaceBox) : Form48 :=
  if k == .shell then
    let L := expand48 p B.old B.hold B.angleOld
    let R := expand48 q B.new B.hold B.angleNew
    let cI := iadd (iadd (ptIBounds48 (cost 1)) (isub R.1 L.1)) (isub R.2.2.2.2 L.2.2.2.2)
    packForm48Int cI (isub R.2.2.1 L.2.2.1) (ineg L.2.1) R.2.1 (ineg L.2.2.2.1) R.2.2.2.1
  else
    let L := expand48 p B.hold B.old B.angleOld
    let R := expand48 p B.hold B.new B.angleNew
    let adj := ptIBounds48 (cost (tag k) - adv * (line B.angleNew - line B.angleOld))
    let advU := ptIBounds48 (adv * width B.angleOld)
    let advV := ptIBounds48 (adv * width B.angleNew)
    let cI := iadd (iadd adj (isub R.1 L.1)) (isub R.2.2.2.2 L.2.2.2.2)
    packForm48Int cI (isub R.2.1 L.2.1) (ineg L.2.2.1) R.2.2.1 (isub advU L.2.2.2.1) (isub R.2.2.2.1 advV)

def incomeFormFast (k : Kind) (p q : Bool) (B : FaceBox) : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form :=
  (incomeFormFast48 k p q B).toJet

private theorem jet_input_eq {B : FaceBox} {t : Vars} (h : Inside B t) (i : Fin 5) :
    (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates t).get i =
      (line ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes B).get i) : ℝ) + (width ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes B).get i) : ℝ) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t i := by
  have hi := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalizes h).2 i
  dsimp [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.input, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.axis, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart] at hi
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.get_ofFn, hj]) (by simp)] at hi
  simp only [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.get_ofFn, ite_true, Rat.cast_zero] at hi
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)

theorem incomeFast48_sound (k : Kind) (p q : Bool) {B : FaceBox} {t : Vars} (h : Inside B t) :
    F48Holds (incomeFormFast48 k p q B) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income k p q t) := by
  have hU := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalizes h).1
  have h0 : t.h = (line B.hold : ℝ) + (width B.hold : ℝ) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 0 := by
    simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes, Vector.get] using jet_input_eq h 0
  have h1 : t.a = (line B.old : ℝ) + (width B.old : ℝ) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 1 := by
    simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes, Vector.get] using jet_input_eq h 1
  have h2 : t.b = (line B.new : ℝ) + (width B.new : ℝ) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 2 := by
    simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes, Vector.get] using jet_input_eq h 2
  have h3 : t.u = (line B.angleOld : ℝ) + (width B.angleOld : ℝ) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 3 := by
    simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes, Vector.get] using jet_input_eq h 3
  have h4 : t.v = (line B.angleNew : ℝ) + (width B.angleNew : ℝ) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 4 := by
    simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes, Vector.get] using jet_input_eq h 4
  by_cases hk : k = .shell
  · subst hk
    obtain ⟨lc0, lcx, lcy, lcz, lerr, hl1, hl2, hl3, hl4, hl5, hL⟩ :=
      expand48_sound p h.2.1 h.1 h.2.2.2.1 h1 (hU 1) h0 (hU 0) h3 (hU 3)
    obtain ⟨rc0, rcx, rcy, rcz, rerr, hr1, hr2, hr3, hr4, hr5, hR⟩ :=
      expand48_sound q h.2.2.1 h.1 h.2.2.2.2 h2 (hU 2) h0 (hU 0) h4 (hU 4)
    have hinc : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income .shell p q t =
        ((cost 1 : ℝ) + rc0 - lc0 + (rerr - lerr)) +
        (rcy - lcy) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 0 + (-lcx) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 1 +
        rcx * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 2 + (-lcz) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 3 +
        rcz * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 4 := by
      simp only [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income, ite_true, hL, hR]; ring
    simp only [incomeFormFast48, beq_self_eq_true, ite_true, hinc]
    exact packForm48Int_sound hU
      (by simpa only [add_mul, sub_mul, add_sub_assoc] using
        iadd_sound (iadd_sound (ptIBounds48_sound (cost 1)) (isub_sound hr1 hl1)) (isub_sound hr5 hl5))
      (by simpa only [sub_mul] using isub_sound hr3 hl3)
      (by simpa only [neg_mul] using ineg_sound hl2)
      hr2
      (by simpa only [neg_mul] using ineg_sound hl4)
      hr4
  · obtain ⟨lc0, lcx, lcy, lcz, lerr, hl1, hl2, hl3, hl4, hl5, hL⟩ :=
      expand48_sound p h.1 h.2.1 h.2.2.2.1 h0 (hU 0) h1 (hU 1) h3 (hU 3)
    obtain ⟨rc0, rcx, rcy, rcz, rerr, hr1, hr2, hr3, hr4, hr5, hR⟩ :=
      expand48_sound p h.1 h.2.2.1 h.2.2.2.2 h0 (hU 0) h2 (hU 2) h4 (hU 4)
    have hinc : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income k p q t =
        (((cost (tag k) - adv * (line B.angleNew - line B.angleOld) : ℚ) : ℝ) + rc0 - lc0 + (rerr - lerr)) +
        (rcx - lcx) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 0 + (-lcy) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 1 +
        rcy * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 2 + ((adv * width B.angleOld : ℚ) - lcz) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 3 +
        (rcz - (adv * width B.angleNew : ℚ)) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t 4 := by
      simp only [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income, hk, ite_false, hL, hR]
      rw [h3, h4]
      push_cast
      ring
    simp only [incomeFormFast48, beq_iff_eq, ite_eq_right hk, hinc]
    exact packForm48Int_sound hU
      (by simpa only [add_mul, sub_mul, add_sub_assoc] using
        iadd_sound (iadd_sound (ptIBounds48_sound (cost (tag k) - adv * (line B.angleNew - line B.angleOld)))
          (isub_sound hr1 hl1)) (isub_sound hr5 hl5))
      (by simpa only [sub_mul] using isub_sound hr2 hl2)
      (by simpa only [neg_mul] using ineg_sound hl3)
      hr3
      (by simpa only [sub_mul] using isub_sound (ptIBounds48_sound (adv * width B.angleOld)) hl4)
      (by simpa only [sub_mul] using isub_sound hr4 (ptIBounds48_sound (adv * width B.angleNew)))

theorem incomeFast_sound (k : Kind) (p q : Bool) {B : FaceBox} {t : Vars} (h : Inside B t) :
    DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds (incomeFormFast k p q B) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income k p q t) :=
  (Form48.toJet_Holds _ _ _).mpr (incomeFast48_sound k p q h)

/-! ### Pure-integer Form48 and Region15 evaluators -/

def scale15Z : ℤ := 32768
def scale30Z : ℤ := (2 ^ 30 : ℤ)

private theorem ediv_S48_abs_le (n : ℤ) :
    |(n : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)| ≤
      1 / (scale48Z : ℝ) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by exact_mod_cast hS
  have hd := ediv_abs_le n hS
  have heq : (n : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ) =
      (((n : ℝ) / (scale48Z : ℝ) - ((n / scale48Z : ℤ) : ℝ)) / (scale48Z : ℝ)) := by
    push_cast; rw [← div_div, sub_div]
  rw [heq, abs_div, abs_of_pos hSR]
  rw [abs_sub_comm] at hd
  exact div_le_div_of_nonneg_right hd hSR.le

private theorem div_mul_S_le (N D : ℤ) (hD : 0 < D) :
    (N : ℝ) / ((D * scale48Z : ℤ) : ℝ) ≤ ((N / D + 1 : ℤ) : ℝ) / (scale48Z : ℝ) := by
  have hS : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hdiv := Int.mul_ediv_add_emod N D
  have hm := Int.emod_lt_of_pos N hD
  have hZ : N ≤ (N / D + 1) * D := by nlinarith only [hdiv, hm]
  have hR : (N : ℝ) ≤ ((N / D + 1 : ℤ) : ℝ) * (D : ℝ) := by exact_mod_cast hZ
  push_cast
  rw [div_le_div_iff₀ (mul_pos hDR hS) hS]
  refine (mul_le_mul_of_nonneg_right hR hS.le).trans_eq ?_
  push_cast; ring

private theorem scale48_eq_Z : (scale48 : ℝ) = (scale48Z : ℝ) := by norm_num [scale48, scale48Z]

private theorem l48_le {a : Form48} {x : Fin 5 → ℝ} (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x) :
    |l48 a x| ≤
      ((a.g0.natAbs : ℤ) + (a.g1.natAbs : ℤ) + (a.g2.natAbs : ℤ) +
        (a.g3.natAbs : ℤ) + (a.g4.natAbs : ℤ) : ℝ) := by
  dsimp [l48]
  have b (g : ℤ) (i : Fin 5) : |(g : ℝ) * x i| ≤ (g.natAbs : ℝ) := by
    rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact (mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg _)).trans (by rw [mul_one])
  have ha := abs_add_le ((a.g0 : ℝ) * x 0 + (a.g1 : ℝ) * x 1 + (a.g2 : ℝ) * x 2 + (a.g3 : ℝ) * x 3)
    ((a.g4 : ℝ) * x 4)
  have hb := abs_add_le ((a.g0 : ℝ) * x 0 + (a.g1 : ℝ) * x 1 + (a.g2 : ℝ) * x 2) ((a.g3 : ℝ) * x 3)
  have hc := abs_add_le ((a.g0 : ℝ) * x 0 + (a.g1 : ℝ) * x 1) ((a.g2 : ℝ) * x 2)
  have hd := abs_add_le ((a.g0 : ℝ) * x 0) ((a.g1 : ℝ) * x 1)
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (b a.g0 0) (b a.g1 1)) (b a.g2 2)) (b a.g3 3)) (b a.g4 4)
  refine (ha.trans (add_le_add (hb.trans (add_le_add (hc.trans (add_le_add hd le_rfl)) le_rfl)) le_rfl)).trans ?_
  exact hsum.trans_eq (by norm_cast)

def Form48.absG (a : Form48) : ℤ :=
  (a.g0.natAbs : ℤ) + (a.g1.natAbs : ℤ) + (a.g2.natAbs : ℤ) + (a.g3.natAbs : ℤ) + (a.g4.natAbs : ℤ)

def Form48.rad48 (a : Form48) : ℤ := a.absG + a.e

def Form48.lowerNum (a : Form48) : ℤ := a.c - a.rad48

def Form48.lowerQ (a : Form48) : ℚ := (a.lowerNum : ℚ) / (scale48 : ℚ)

private theorem F48_reach {a : Form48} {x : Fin 5 → ℝ} {s : ℝ}
    (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x) (ha : F48Holds a x s) :
    |s - (a.c : ℝ) / (scale48Z : ℝ)| ≤ (a.rad48 : ℝ) / (scale48Z : ℝ) := by
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
  rw [F48Holds, scale48_eq_Z] at ha
  have hl := l48_le (a := a) hx
  have h2 : |l48 a x / (scale48Z : ℝ)| ≤ (a.absG : ℝ) / (scale48Z : ℝ) := by
    rw [abs_div, abs_of_pos hSR]
    exact div_le_div_of_nonneg_right (by simpa [Form48.absG] using hl) hSR.le
  have hsplit : s - (a.c : ℝ) / (scale48Z : ℝ) =
      (s - ((a.c : ℝ) + l48 a x) / (scale48Z : ℝ)) + l48 a x / (scale48Z : ℝ) := by
    rw [add_div]; ring
  rw [hsplit]
  have had : (a.rad48 : ℝ) / (scale48Z : ℝ) = (a.e : ℝ) / (scale48Z : ℝ) + (a.absG : ℝ) / (scale48Z : ℝ) := by
    dsimp [Form48.rad48]; push_cast; rw [add_div]; ring
  rw [had]
  exact (abs_add_le _ _).trans (add_le_add ha h2)

theorem Form48.lower_sound {a : Form48} {x : Fin 5 → ℝ} {s : ℝ}
    (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x) (ha : F48Holds a x s) : (a.lowerQ : ℝ) ≤ s := by
  have hlo := (_root_.abs_le.mp (F48_reach hx ha)).1
  have hS : (a.lowerQ : ℝ) = ((a.c : ℝ) - (a.rad48 : ℝ)) / (scale48Z : ℝ) := by
    dsimp [Form48.lowerQ, Form48.lowerNum]
    rw [← scale48_eq_Z]; push_cast; ring
  rw [hS, sub_div]
  linarith only [hlo]

def Form48.valZ (n : ℤ) : Form48 := ⟨n * scale48Z, 0, 0, 0, 0, 0, 0⟩

private theorem Form48.valZ_sound (n : ℤ) (x : Fin 5 → ℝ) : F48Holds (Form48.valZ n) x (n : ℝ) := by
  have hl : l48 (Form48.valZ n) x = 0 := by dsimp [Form48.valZ, l48]; simp
  dsimp [F48Holds]; rw [hl, add_zero, scale48_eq_Z]
  have hS : (scale48Z : ℝ) ≠ 0 := by norm_num [scale48Z]
  have h1 : (((Form48.valZ n).c : ℝ)) / (scale48Z : ℝ) = (n : ℝ) := by
    dsimp [Form48.valZ]; push_cast; field_simp [hS]
  rw [h1, sub_self, abs_zero]
  dsimp [Form48.valZ]; norm_num

def Form48.add (a b : Form48) : Form48 :=
  ⟨a.c + b.c, a.g0 + b.g0, a.g1 + b.g1, a.g2 + b.g2, a.g3 + b.g3, a.g4 + b.g4, a.e + b.e⟩

theorem Form48.add_sound {a b : Form48} {x : Fin 5 → ℝ} {s t : ℝ}
    (ha : F48Holds a x s) (hb : F48Holds b x t) : F48Holds (a.add b) x (s + t) := by
  dsimp only [F48Holds] at ha hb ⊢
  have alg : s + t - (((a.add b).c : ℝ) + l48 (a.add b) x) / (scale48 : ℝ) =
      (s - ((a.c : ℝ) + l48 a x) / (scale48 : ℝ)) + (t - ((b.c : ℝ) + l48 b x) / (scale48 : ℝ)) := by
    dsimp [Form48.add, l48]; push_cast; ring
  rw [alg]
  have hadd : ((a.add b).e : ℝ) / (scale48 : ℝ) = (a.e : ℝ) / (scale48 : ℝ) + (b.e : ℝ) / (scale48 : ℝ) := by
    dsimp [Form48.add]; push_cast; rw [add_div]
  rw [hadd]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

def Form48.sub (a b : Form48) : Form48 :=
  ⟨a.c - b.c, a.g0 - b.g0, a.g1 - b.g1, a.g2 - b.g2, a.g3 - b.g3, a.g4 - b.g4, a.e + b.e⟩

theorem Form48.sub_sound {a b : Form48} {x : Fin 5 → ℝ} {s t : ℝ}
    (ha : F48Holds a x s) (hb : F48Holds b x t) : F48Holds (a.sub b) x (s - t) := by
  dsimp only [F48Holds] at ha hb ⊢
  have alg : s - t - (((a.sub b).c : ℝ) + l48 (a.sub b) x) / (scale48 : ℝ) =
      (s - ((a.c : ℝ) + l48 a x) / (scale48 : ℝ)) - (t - ((b.c : ℝ) + l48 b x) / (scale48 : ℝ)) := by
    dsimp [Form48.sub, l48]; push_cast; ring
  rw [alg]
  have hadd : ((a.sub b).e : ℝ) / (scale48 : ℝ) = (a.e : ℝ) / (scale48 : ℝ) + (b.e : ℝ) / (scale48 : ℝ) := by
    dsimp [Form48.sub]; push_cast; rw [add_div]
  rw [hadd, sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add ha hb)

def Form48.timesZ (k : ℤ) (a : Form48) : Form48 :=
  ⟨k * a.c, k * a.g0, k * a.g1, k * a.g2, k * a.g3, k * a.g4, (k.natAbs : ℤ) * a.e⟩

private theorem Form48.timesZ_sound (k : ℤ) {a : Form48} {x : Fin 5 → ℝ} {s : ℝ}
    (ha : F48Holds a x s) : F48Holds (a.timesZ k) x ((k : ℝ) * s) := by
  dsimp only [F48Holds] at ha ⊢
  have alg : (k : ℝ) * s - (((a.timesZ k).c : ℝ) + l48 (a.timesZ k) x) / (scale48 : ℝ) =
      (k : ℝ) * (s - ((a.c : ℝ) + l48 a x) / (scale48 : ℝ)) := by
    dsimp [Form48.timesZ, l48]; push_cast; ring
  rw [alg, abs_mul]
  have hmul : ((a.timesZ k).e : ℝ) / (scale48 : ℝ) =
      |(k : ℝ)| * ((a.e : ℝ) / (scale48 : ℝ)) := by
    dsimp [Form48.timesZ]; push_cast; ring
  rw [hmul]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

def Form48.prod (a b : Form48) : Form48 :=
  let S := scale48Z
  let rem := ((a.c.natAbs : ℤ) * b.e + (b.c.natAbs : ℤ) * a.e + a.rad48 * b.rad48) / S + 7
  ⟨(a.c * b.c) / S,
   (a.c * b.g0 + b.c * a.g0) / S,
   (a.c * b.g1 + b.c * a.g1) / S,
   (a.c * b.g2 + b.c * a.g2) / S,
   (a.c * b.g3 + b.c * a.g3) / S,
   (a.c * b.g4 + b.c * a.g4) / S,
   rem⟩

private theorem Form48.prod_sound {a b : Form48} {x : Fin 5 → ℝ} {s t : ℝ}
    (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x) (ha : F48Holds a x s) (hb : F48Holds b x t) :
    F48Holds (a.prod b) x (s * t) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by exact_mod_cast hS
  have ha' := ha; have hb' := hb
  rw [F48Holds, scale48_eq_Z] at ha' hb'
  have ra := F48_reach hx ha
  have rb := F48_reach hx hb
  set nc := a.c * b.c
  set n0 := a.c * b.g0 + b.c * a.g0
  set n1 := a.c * b.g1 + b.c * a.g1
  set n2 := a.c * b.g2 + b.c * a.g2
  set n3 := a.c * b.g3 + b.c * a.g3
  set n4 := a.c * b.g4 + b.c * a.g4
  have hd_c := ediv_S48_abs_le nc
  have hd_g (n : ℤ) (i : Fin 5) :
      |((n : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x i| ≤
        1 / (scale48Z : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul (ediv_S48_abs_le n) (hx i) (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
  have h0 := hd_g n0 0; have h1 := hd_g n1 1; have h2 := hd_g n2 2; have h3 := hd_g n3 3; have h4 := hd_g n4 4
  have hsplit : s * t - (((a.prod b).c : ℝ) + l48 (a.prod b) x) / (scale48Z : ℝ) =
      ((a.c : ℝ) / (scale48Z : ℝ)) * (t - ((b.c : ℝ) + l48 b x) / (scale48Z : ℝ)) +
      ((b.c : ℝ) / (scale48Z : ℝ)) * (s - ((a.c : ℝ) + l48 a x) / (scale48Z : ℝ)) +
      (s - (a.c : ℝ) / (scale48Z : ℝ)) * (t - (b.c : ℝ) / (scale48Z : ℝ)) +
      ((nc : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((nc / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) +
      ((n0 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n0 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 0 +
      ((n1 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n1 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 1 +
      ((n2 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n2 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 2 +
      ((n3 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n3 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 3 +
      ((n4 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n4 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 4 := by
    have hpc : (a.prod b).c = nc / scale48Z := rfl
    have hpg0 : (a.prod b).g0 = n0 / scale48Z := rfl
    have hpg1 : (a.prod b).g1 = n1 / scale48Z := rfl
    have hpg2 : (a.prod b).g2 = n2 / scale48Z := rfl
    have hpg3 : (a.prod b).g3 = n3 / scale48Z := rfl
    have hpg4 : (a.prod b).g4 = n4 / scale48Z := rfl
    rw [hpc, l48, hpg0, hpg1, hpg2, hpg3, hpg4]
    have hnc : (nc : ℝ) = (a.c : ℝ) * (b.c : ℝ) := by dsimp [nc]; push_cast; rfl
    have hn0 : (n0 : ℝ) = (a.c : ℝ) * (b.g0 : ℝ) + (b.c : ℝ) * (a.g0 : ℝ) := by dsimp [n0]; push_cast; rfl
    have hn1 : (n1 : ℝ) = (a.c : ℝ) * (b.g1 : ℝ) + (b.c : ℝ) * (a.g1 : ℝ) := by dsimp [n1]; push_cast; rfl
    have hn2 : (n2 : ℝ) = (a.c : ℝ) * (b.g2 : ℝ) + (b.c : ℝ) * (a.g2 : ℝ) := by dsimp [n2]; push_cast; rfl
    have hn3 : (n3 : ℝ) = (a.c : ℝ) * (b.g3 : ℝ) + (b.c : ℝ) * (a.g3 : ℝ) := by dsimp [n3]; push_cast; rfl
    have hn4 : (n4 : ℝ) = (a.c : ℝ) * (b.g4 : ℝ) + (b.c : ℝ) * (a.g4 : ℝ) := by dsimp [n4]; push_cast; rfl
    dsimp [l48]
    push_cast
    field_simp [hSR.ne']
    rw [hnc, hn0, hn1, hn2, hn3, hn4]
    ring
  have hp1 : |((a.c : ℝ) / (scale48Z : ℝ)) * (t - ((b.c : ℝ) + l48 b x) / (scale48Z : ℝ))| ≤
      (((a.c.natAbs : ℤ) * b.e : ℤ) : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) := by
    rw [abs_mul, abs_div, abs_of_pos hSR]
    have hm := mul_le_mul_of_nonneg_left hb' (div_nonneg (abs_nonneg (a.c : ℝ)) hSR.le)
    refine hm.trans_eq ?_; push_cast; ring
  have hp2 : |((b.c : ℝ) / (scale48Z : ℝ)) * (s - ((a.c : ℝ) + l48 a x) / (scale48Z : ℝ))| ≤
      (((b.c.natAbs : ℤ) * a.e : ℤ) : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) := by
    rw [abs_mul, abs_div, abs_of_pos hSR]
    have hm := mul_le_mul_of_nonneg_left ha' (div_nonneg (abs_nonneg (b.c : ℝ)) hSR.le)
    refine hm.trans_eq ?_; push_cast; ring
  have hp3 : |(s - (a.c : ℝ) / (scale48Z : ℝ)) * (t - (b.c : ℝ) / (scale48Z : ℝ))| ≤
      ((a.rad48 * b.rad48 : ℤ) : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) := by
    rw [abs_mul]
    have hm := mul_le_mul ra rb (abs_nonneg _) ((abs_nonneg _).trans ra)
    refine hm.trans_eq ?_; push_cast; ring
  set N := (a.c.natAbs : ℤ) * b.e + (b.c.natAbs : ℤ) * a.e + a.rad48 * b.rad48
  have hdiv := div_mul_S_le N scale48Z hS
  have hstep : |((a.c : ℝ) / (scale48Z : ℝ)) * (t - ((b.c : ℝ) + l48 b x) / (scale48Z : ℝ)) +
      ((b.c : ℝ) / (scale48Z : ℝ)) * (s - ((a.c : ℝ) + l48 a x) / (scale48Z : ℝ)) +
      (s - (a.c : ℝ) / (scale48Z : ℝ)) * (t - (b.c : ℝ) / (scale48Z : ℝ))| ≤
      (N : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) := by
    have hsum : (N : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) =
        (((a.c.natAbs : ℤ) * b.e : ℤ) : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) +
        (((b.c.natAbs : ℤ) * a.e : ℤ) : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) +
        ((a.rad48 * b.rad48 : ℤ) : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) := by
      dsimp [N]; push_cast; rw [add_div, add_div]
    rw [hsum]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hp1 hp2) hp3)
  have htri : |s * t - (((a.prod b).c : ℝ) + l48 (a.prod b) x) / (scale48Z : ℝ)| ≤
      |((a.c : ℝ) / (scale48Z : ℝ)) * (t - ((b.c : ℝ) + l48 b x) / (scale48Z : ℝ)) +
      ((b.c : ℝ) / (scale48Z : ℝ)) * (s - ((a.c : ℝ) + l48 a x) / (scale48Z : ℝ)) +
      (s - (a.c : ℝ) / (scale48Z : ℝ)) * (t - (b.c : ℝ) / (scale48Z : ℝ))| +
      |(nc : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((nc / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)| +
      |((n0 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n0 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 0| +
      |((n1 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n1 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 1| +
      |((n2 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n2 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 2| +
      |((n3 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n3 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 3| +
      |((n4 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n4 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 4| := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  rw [F48Holds, scale48_eq_Z]
  have htot := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (hstep.trans hdiv) hd_c) h0) h1) h2) h3) h4
  refine htri.trans (htot.trans_eq ?_)
  dsimp [Form48.prod, N]; push_cast; ring

def Form48.fromQ (q : ℚ) : Form48 :=
  let qI := ptIBounds48 q
  let m := (qI.1 + qI.2) / 2
  ⟨m, 0, 0, 0, 0, 0, qI.2 - m⟩

theorem Form48.fromQ_sound (q : ℚ) (x : Fin 5 → ℝ) : F48Holds (Form48.fromQ q) x (q : ℝ) := by
  have hl : l48 (Form48.fromQ q) x = 0 := by dsimp [Form48.fromQ, l48]; simp
  dsimp [F48Holds]; rw [hl, add_zero]
  exact iMid_abs (ptIBounds48_sound q)

def Form48.fromJet (f : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form) : Form48 :=
  let p := packForm48Int (ptIBounds48 f.center) (ptIBounds48 (f.grad.get 0))
    (ptIBounds48 (f.grad.get 1)) (ptIBounds48 (f.grad.get 2))
    (ptIBounds48 (f.grad.get 3)) (ptIBounds48 (f.grad.get 4))
  let eHi := (ptIBounds48 f.error).2
  ⟨p.c, p.g0, p.g1, p.g2, p.g3, p.g4, p.e + eHi⟩

theorem Form48.fromJet_sound {f : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form} {x : Fin 5 → ℝ} {s : ℝ}
    (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x) (hf : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Holds f x s) : F48Holds (Form48.fromJet f) x s := by
  have hS : (0 : ℝ) < (scale48 : ℝ) := by norm_num [scale48]
  set p := packForm48Int (ptIBounds48 f.center) (ptIBounds48 (f.grad.get 0))
    (ptIBounds48 (f.grad.get 1)) (ptIBounds48 (f.grad.get 2))
    (ptIBounds48 (f.grad.get 3)) (ptIBounds48 (f.grad.get 4))
  have hp := packForm48Int_sound hx
    (ptIBounds48_sound f.center) (ptIBounds48_sound (f.grad.get 0))
    (ptIBounds48_sound (f.grad.get 1)) (ptIBounds48_sound (f.grad.get 2))
    (ptIBounds48_sound (f.grad.get 3)) (ptIBounds48_sound (f.grad.get 4))
  have hl : (f.center : ℝ) + (f.grad.get 0 : ℝ) * x 0 + (f.grad.get 1 : ℝ) * x 1 +
      (f.grad.get 2 : ℝ) * x 2 + (f.grad.get 3 : ℝ) * x 3 + (f.grad.get 4 : ℝ) * x 4 =
      (f.center : ℝ) + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart f x := by
    simp only [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart, Fin.sum_univ_five]; ring
  rw [hl] at hp
  have he := (ptIBounds48_sound f.error).2
  have he' : (f.error : ℝ) ≤ ((ptIBounds48 f.error).2 : ℝ) / (scale48 : ℝ) :=
    (le_div_iff₀ hS).mpr (by rw [scale48_eq_Z]; exact he)
  have hlp : l48 (Form48.fromJet f) x = l48 p x := rfl
  have hcp : (Form48.fromJet f).c = p.c := rfl
  have hep : (Form48.fromJet f).e = p.e + (ptIBounds48 f.error).2 := rfl
  dsimp only [F48Holds] at hp ⊢
  rw [hlp, hcp, hep]
  have hsplit : s - ((p.c : ℝ) + l48 p x) / (scale48 : ℝ) =
      (s - ((f.center : ℝ) + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart f x)) +
      ((f.center : ℝ) + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lpart f x - ((p.c : ℝ) + l48 p x) / (scale48 : ℝ)) := by ring
  have hesum : ((p.e + (ptIBounds48 f.error).2 : ℤ) : ℝ) / (scale48 : ℝ) =
      ((ptIBounds48 f.error).2 : ℝ) / (scale48 : ℝ) + (p.e : ℝ) / (scale48 : ℝ) := by
    push_cast; rw [add_div]; ring
  rw [hsplit, hesum]
  exact (abs_add_le _ _).trans (add_le_add (hf.trans he') hp)

def Form48.input48 (B : FaceBox) (i : Fin 5) : Form48 :=
  let A := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes B).get i
  let cI := ptIBounds48 (line A)
  let wI := ptIBounds48 (width A)
  let cM := (cI.1 + cI.2) / 2
  let wM := (wI.1 + wI.2) / 2
  let err := (cI.2 - cM) + (wI.2 - wM)
  match i.val with
  | 0 => ⟨cM, wM, 0, 0, 0, 0, err⟩
  | 1 => ⟨cM, 0, wM, 0, 0, 0, err⟩
  | 2 => ⟨cM, 0, 0, wM, 0, 0, err⟩
  | 3 => ⟨cM, 0, 0, 0, wM, 0, err⟩
  | _ => ⟨cM, 0, 0, 0, 0, wM, err⟩

theorem Form48.input48_sound {B : FaceBox} {t : Vars} (h : Inside B t) (i : Fin 5) :
    F48Holds (Form48.input48 B i) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates t).get i) := by
  have hx := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalizes h).1
  have hcoord := jet_input_eq h i
  set A := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes B).get i
  set cI := ptIBounds48 (line A)
  set wI := ptIBounds48 (width A)
  set cM := (cI.1 + cI.2) / 2
  set wM := (wI.1 + wI.2) / 2
  have hc := iMid_abs (ptIBounds48_sound (line A))
  have hw := iMid_abs (ptIBounds48_sound (width A))
  have hwm : |((width A : ℝ) - (wM : ℝ) / (scale48 : ℝ)) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t i| ≤
      ((wI.2 - wM : ℤ) : ℝ) / (scale48 : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul hw (hx i) (abs_nonneg _) ((abs_nonneg _).trans hw)).trans (by rw [mul_one])
  have hcm : (Form48.input48 B i).c = cM := by fin_cases i <;> rfl
  have hem : (Form48.input48 B i).e = (cI.2 - cM) + (wI.2 - wM) := by fin_cases i <;> rfl
  have hlm : l48 (Form48.input48 B i) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) = (wM : ℝ) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t i := by
    fin_cases i <;> simp [Form48.input48, l48, wM, wI, A]
  dsimp only [F48Holds]
  rw [hcoord, hcm, hem, hlm]
  have hsplit : (line A : ℝ) + (width A : ℝ) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t i -
      ((cM : ℝ) + (wM : ℝ) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t i) / (scale48 : ℝ) =
      ((line A : ℝ) - (cM : ℝ) / (scale48 : ℝ)) +
      ((width A : ℝ) - (wM : ℝ) / (scale48 : ℝ)) * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t i := by ring
  have hdiv : (((cI.2 - cM) + (wI.2 - wM) : ℤ) : ℝ) / (scale48 : ℝ) =
      ((cI.2 - cM : ℤ) : ℝ) / (scale48 : ℝ) + ((wI.2 - wM : ℤ) : ℝ) / (scale48 : ℝ) := by
    push_cast; rw [add_div]
  rw [hsplit, hdiv]
  exact (abs_add_le _ _).trans (add_le_add hc hwm)

def cosSin48TaylorVals (k : ℕ) (δ48 : ℤ) : ℤ × ℤ :=
  let S : ℤ := (scale60 : ℤ)
  let d0 := δ48 * (2 ^ 12 : ℤ)
  let d2 := d0 * d0 / S
  let d3 := d2 * d0 / S
  let d4 := d2 * d2 / S
  let d5 := d4 * d0 / S
  let c4 := S - d2 / 2 + d4 / 24
  let s5 := d0 - d3 / 6 + d5 / 120
  let (cK, sK) := trig256[k]!
  let D72 : ℤ := 2 ^ 72
  ((cK * c4 - sK * s5) / D72, (sK * c4 + cK * s5) / D72)

def cosSin48Taylor (x48 : ℤ) (k : ℕ) (δ48 : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let q := cosSin48TaylorVals k δ48
  let cosB := (q.1 - 1, q.1 + 2)
  let sinPos := (q.2 - 1, q.2 + 2)
  let sinB := if x48 < 0 then ineg sinPos else sinPos
  (cosB, sinB)

def cosSin48Int (x48 : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let u48 : ℤ := (x48.natAbs : ℤ)
  let k := min 405 ((u48 + (2 ^ 39 : ℤ)) / (2 ^ 40 : ℤ)).toNat
  let δ48 := u48 - (k : ℤ) * (2 ^ 40 : ℤ)
  if -(2 ^ 39 : ℤ) ≤ δ48 ∧ δ48 ≤ (2 ^ 39 : ℤ) then
    cosSin48Taylor x48 k δ48
  else
    let (cB, sB) := cosSin48Fast ((x48 : ℚ) / (scale48 : ℚ))
    (toIBounds scale48Z cB, toIBounds scale48Z sB)

private theorem cosSin48TaylorVals_sound (k : ℕ) (δ48 : ℤ)
    (hk : k < 406) (hδ : -(2 ^ 39 : ℤ) ≤ δ48 ∧ δ48 ≤ (2 ^ 39 : ℤ)) :
    let q := cosSin48TaylorVals k δ48
    IContains (q.1 - 1, q.1 + 2)
      (Real.cos ((((k : ℤ) : ℚ) / 256 : ℚ) + (δ48 : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ)) ∧
    IContains (q.2 - 1, q.2 + 2)
      (Real.sin ((((k : ℤ) : ℚ) / 256 : ℚ) + (δ48 : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ)) := by
  dsimp only [cosSin48TaylorVals]
  set S : ℤ := (scale60 : ℤ)
  have hS0 : (0 : ℤ) < S := by norm_num [S, scale60]
  have hSinv : (S : ℝ) = (2 ^ 60 : ℝ) := by norm_num [S, scale60]
  have hScale : (scale60 : ℝ) = (S : ℝ) := by dsimp [S]; norm_cast
  have hkVal := trig256_get hk
  have hk_range : |(((k : ℤ) : ℚ) / 256)| ≤ 7 := by
    have hk0 : (0 : ℚ) ≤ ((k : ℤ) : ℚ) / 256 := by positivity
    rw [abs_of_nonneg hk0]
    have hku : ((k : ℤ) : ℚ) ≤ 405 := by exact_mod_cast Nat.lt_succ_iff.mp hk
    linarith
  set cK := (trig256[k]!).1
  set sK := (trig256[k]!).2
  have hcK_err : |Real.cos ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (cK : ℝ) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
    dsimp [cK]; rw [hkVal]
    simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave, S, scale60] using chord60Mid_bound true (((k : ℤ) : ℚ) / 256) hk_range
  have hsK_err : |Real.sin ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (sK : ℝ) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
    dsimp [sK]; rw [hkVal]
    simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave, S, scale60] using chord60Mid_bound false (((k : ℤ) : ℚ) / 256) hk_range
  set δ : ℚ := (δ48 : ℚ) / (scale48 : ℚ)
  have hδR : |(δ : ℝ)| ≤ 1 / 512 := by
    have h1 : -((2 ^ 39 : ℤ) : ℝ) ≤ (δ48 : ℝ) := by exact_mod_cast hδ.1
    have h2 : (δ48 : ℝ) ≤ ((2 ^ 39 : ℤ) : ℝ) := by exact_mod_cast hδ.2
    have hS48 : (0 : ℝ) < (scale48 : ℝ) := by norm_num [scale48]
    have hs1 : -(1 / 512 : ℝ) = -((2 ^ 39 : ℤ) : ℝ) / (scale48 : ℝ) := by norm_num [scale48]
    have hs2 : (1 / 512 : ℝ) = ((2 ^ 39 : ℤ) : ℝ) / (scale48 : ℝ) := by norm_num [scale48]
    rw [_root_.abs_le, hs1, hs2]
    dsimp [δ]; push_cast
    exact ⟨div_le_div_of_nonneg_right h1 hS48.le, div_le_div_of_nonneg_right h2 hS48.le⟩
  have hd0_eq : δ.num * S / (δ.den : ℤ) = δ48 * (2 ^ 12 : ℤ) := by
    have hden0 : (δ.den : ℤ) ≠ 0 := by exact_mod_cast δ.den_pos.ne'
    have hmul : δ.num * (scale48 : ℤ) = δ48 * (δ.den : ℤ) := by
      have hq : (δ.num : ℚ) * (scale48 : ℚ) = (δ48 : ℚ) * (δ.den : ℚ) := by
        have hnd : (δ.num : ℚ) / (δ.den : ℚ) = δ := δ.num_div_den
        have hs : (scale48 : ℚ) ≠ 0 := by norm_num [scale48]
        have hdq : (δ.den : ℚ) ≠ 0 := by exact_mod_cast δ.den_pos.ne'
        dsimp [δ] at hnd
        field_simp [hs, hdq] at hnd ⊢
        linarith only [hnd]
      exact_mod_cast hq
    have hSrel : S = (scale48 : ℤ) * (2 ^ 12 : ℤ) := by norm_num [S, scale60, scale48]
    calc δ.num * S / (δ.den : ℤ)
        = (δ.num * (scale48 : ℤ) * (2 ^ 12 : ℤ)) / (δ.den : ℤ) := by rw [hSrel]; ring_nf
      _ = ((δ48 * (2 ^ 12 : ℤ)) * (δ.den : ℤ)) / (δ.den : ℤ) := by rw [hmul]; ring_nf
      _ = δ48 * (2 ^ 12 : ℤ) := Int.mul_ediv_cancel _ hden0
  have hpair := trigTaylor_pair_err ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) δ hδR cK sK S hS0 hSinv hScale hcK_err hsK_err
  rw [hd0_eq] at hpair
  have hδEq : (δ : ℝ) = (δ48 : ℝ) / (scale48Z : ℝ) := by
    dsimp [δ]; rw [← scale48_eq_Z]; push_cast; ring
  rw [hδEq] at hpair
  set D72 : ℤ := 2 ^ 72
  have hD0 : (0 : ℤ) < D72 := by norm_num [D72]
  have hDR : (0 : ℝ) < (D72 : ℝ) := by exact_mod_cast hD0
  have hS48 : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
  have hMul : ((scale48Z : ℝ) * (D72 : ℝ)) = ((S * S : ℤ) : ℝ) := by norm_num [scale48Z, D72, S, scale60]
  have h16 : (16 : ℝ) / (S : ℝ) ≤ 1 / (scale48Z : ℝ) := by norm_num [S, scale60, scale48Z]
  have ediv_bounds (v : ℤ) {r : ℝ} (hv : |r - (v : ℝ) / ((S * S : ℤ) : ℝ)| ≤ 16 / (S : ℝ)) :
      IContains (v / D72 - 1, v / D72 + 2) (r * (scale48Z : ℝ)) := by
    have hdiv := Int.mul_ediv_add_emod v D72
    have hm0 := Int.emod_nonneg v (ne_of_gt hD0)
    have hm1 := Int.emod_lt_of_pos v hD0
    have hlo1 : ((v / D72 : ℤ) : ℝ) * (D72 : ℝ) ≤ (v : ℝ) := by
      exact_mod_cast (by nlinarith only [hdiv, hm0] : (v / D72) * D72 ≤ v)
    have hhi1 : (v : ℝ) ≤ (((v / D72 : ℤ) : ℝ) + 1) * (D72 : ℝ) := by
      exact_mod_cast (by nlinarith only [hdiv, hm1] : v ≤ (v / D72 + 1) * D72)
    have hlo2 : ((v / D72 : ℤ) : ℝ) / (scale48Z : ℝ) ≤ (v : ℝ) / ((S * S : ℤ) : ℝ) := by
      rw [← hMul, div_le_div_iff₀ hS48 (mul_pos hS48 hDR)]
      linarith only [mul_le_mul_of_nonneg_right hlo1 hS48.le]
    have hhi2 : (v : ℝ) / ((S * S : ℤ) : ℝ) ≤ (((v / D72 : ℤ) : ℝ) + 1) / (scale48Z : ℝ) := by
      rw [← hMul, div_le_div_iff₀ (mul_pos hS48 hDR) hS48]
      linarith only [mul_le_mul_of_nonneg_right hhi1 hS48.le]
    have hab := _root_.abs_le.mp hv
    have hdn : ((v / D72 - 1 : ℤ) : ℝ) / (scale48Z : ℝ) =
        ((v / D72 : ℤ) : ℝ) / (scale48Z : ℝ) - 1 / (scale48Z : ℝ) := by push_cast; ring
    have hup : ((v / D72 + 2 : ℤ) : ℝ) / (scale48Z : ℝ) =
        (((v / D72 : ℤ) : ℝ) + 1) / (scale48Z : ℝ) + 1 / (scale48Z : ℝ) := by push_cast; ring
    dsimp [IContains]
    constructor
    · rw [← div_le_iff₀ hS48, hdn]; linarith only [hab.1, hlo2, h16]
    · rw [← le_div_iff₀ hS48, hup]; linarith only [hab.2, hhi2, h16]
  exact ⟨ediv_bounds _ hpair.1, ediv_bounds _ hpair.2⟩

private theorem cosSin48Int_sound (x48 : ℤ) :
    IContains (cosSin48Int x48).1 (Real.cos ((x48 : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ)) ∧
    IContains (cosSin48Int x48).2 (Real.sin ((x48 : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ)) := by
  dsimp only [cosSin48Int]
  split_ifs with hδ
  · set u48 : ℤ := (x48.natAbs : ℤ)
    set k := min 405 ((u48 + (2 ^ 39 : ℤ)) / (2 ^ 40 : ℤ)).toNat
    set δ48 := u48 - (k : ℤ) * (2 ^ 40 : ℤ)
    have hk : k < 406 := Nat.lt_succ_of_le (Nat.min_le_left _ _)
    have hvals := cosSin48TaylorVals_sound k δ48 hk hδ
    have huEq : (u48 : ℝ) / (scale48Z : ℝ) =
        ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) + (δ48 : ℝ) / (scale48Z : ℝ) := by
      dsimp [δ48]; push_cast
      have hsr : (scale48Z : ℝ) = 256 * ((2 ^ 40 : ℤ) : ℝ) := by norm_num [scale48Z]
      rw [hsr]; ring
    have hS48 : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
    have hca : Real.cos ((x48 : ℝ) / (scale48Z : ℝ)) = Real.cos ((u48 : ℝ) / (scale48Z : ℝ)) := by
      dsimp [u48]
      by_cases hxn : x48 < 0
      · have hu : (x48.natAbs : ℤ) = -x48 := by omega
        rw [hu]; push_cast; rw [neg_div, Real.cos_neg]
      · have hu : (x48.natAbs : ℤ) = x48 := by omega
        rw [hu]
    dsimp only [cosSin48Taylor]
    refine ⟨?_, ?_⟩
    · rw [hca, huEq]; exact hvals.1
    · split_ifs with hx
      · have huNeg : (u48 : ℝ) / (scale48Z : ℝ) = -((x48 : ℝ) / (scale48Z : ℝ)) := by
          dsimp [u48]
          have : (x48.natAbs : ℤ) = -x48 := by omega
          rw [this]; push_cast; ring
        have hsinNeg : Real.sin ((x48 : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ) =
            -(Real.sin ((u48 : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ)) := by
          rw [huNeg, Real.sin_neg]; ring
        rw [hsinNeg, huEq]
        exact ineg_sound hvals.2
      · have huPos : (u48 : ℝ) / (scale48Z : ℝ) = (x48 : ℝ) / (scale48Z : ℝ) := by
          dsimp [u48]
          have : (x48.natAbs : ℤ) = x48 := by omega
          rw [this]
        rw [← huPos, huEq]
        exact hvals.2
  · have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
    have hxEq : ((((x48 : ℚ) / (scale48 : ℚ) : ℚ) : ℝ)) = (x48 : ℝ) / (scale48Z : ℝ) := by
      rw [← scale48_eq_Z]; push_cast; ring
    have hcs := cosSin48Fast_sound ((x48 : ℚ) / (scale48 : ℚ))
    rw [hxEq] at hcs
    exact ⟨toIBounds_sound hS hcs.1, toIBounds_sound hS hcs.2⟩

def mkAngleForm (cMid cw gMid gw : ℤ) (a : Form48) : Form48 :=
  let r48 := a.rad48
  let err := cw + (2 * gw * r48 + 2 * (gMid.natAbs : ℤ) * a.e + r48 * r48) / (2 * scale48Z) + 6
  ⟨cMid, (gMid * a.g0) / scale48Z, (gMid * a.g1) / scale48Z, (gMid * a.g2) / scale48Z,
    (gMid * a.g3) / scale48Z, (gMid * a.g4) / scale48Z, err⟩

def anglePair48IntAux (cs : (ℤ × ℤ) × (ℤ × ℤ)) (a : Form48) : Form48 × Form48 :=
  let cMid := (cs.1.1 + cs.1.2) / 2
  let cw := cs.1.2 - cMid
  let sMid := (cs.2.1 + cs.2.2) / 2
  let sw := cs.2.2 - sMid
  (mkAngleForm cMid cw (-sMid) sw a, mkAngleForm sMid sw cMid cw a)

def anglePair48Int (a : Form48) : Form48 × Form48 :=
  anglePair48IntAux (cosSin48Int a.c) a

private theorem mkAngleForm_sound (k : Bool) {cPair c2Pair : ℤ × ℤ} {a : Form48} {x : Fin 5 → ℝ} {s : ℝ}
    (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x) (ha : F48Holds a x s)
    (hc1 : IContains cPair (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k ((a.c : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ)))
    (hc2 : IContains c2Pair (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave (!k) ((a.c : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ))) :
    let cMid := (cPair.1 + cPair.2) / 2
    let cw := cPair.2 - cMid
    let c2Mid := (c2Pair.1 + c2Pair.2) / 2
    let gw := c2Pair.2 - c2Mid
    let gMid := if k then -c2Mid else c2Mid
    F48Holds (mkAngleForm cMid cw gMid gw a) x (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k s) := by
  intro cMid cw c2Mid gw gMid
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  have hS2 : (0 : ℤ) < 2 * scale48Z := by norm_num [scale48Z]
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by exact_mod_cast hS
  have hc1' : IContains cPair (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k ((a.c : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ)) := hc1
  have hc2' : IContains c2Pair (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave (!k) ((a.c : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ)) := hc2
  have mid : |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k ((a.c : ℝ) / (scale48Z : ℝ)) - (cMid : ℝ) / (scale48Z : ℝ)| ≤ (cw : ℝ) / (scale48Z : ℝ) := by
    rw [← scale48_eq_Z]; exact iMid_abs hc1'
  have deriv : |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope k ((a.c : ℝ) / (scale48Z : ℝ)) - (gMid : ℝ) / (scale48Z : ℝ)| ≤ (gw : ℝ) / (scale48Z : ℝ) := by
    have h2 : |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave (!k) ((a.c : ℝ) / (scale48Z : ℝ)) - (c2Mid : ℝ) / (scale48Z : ℝ)| ≤ (gw : ℝ) / (scale48Z : ℝ) := by
      rw [← scale48_eq_Z]; exact iMid_abs hc2'
    cases k
    · simpa [gMid, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using h2
    · have halg : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope true ((a.c : ℝ) / (scale48Z : ℝ)) - ((-c2Mid : ℤ) : ℝ) / (scale48Z : ℝ) =
          -(Real.sin ((a.c : ℝ) / (scale48Z : ℝ)) - (c2Mid : ℝ) / (scale48Z : ℝ)) := by
        dsimp [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope]; push_cast; ring
      dsimp [gMid]; rw [halg, abs_neg]
      simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using h2
  set m : ℝ := (a.c : ℝ) / (scale48Z : ℝ)
  set z : ℝ := s - m
  set y : ℝ := l48 a x / (scale48Z : ℝ)
  have Z := F48_reach hx ha
  have E : |z - y| ≤ (a.e : ℝ) / (scale48Z : ℝ) := by
    dsimp [z, y, m]; rw [F48Holds, scale48_eq_Z] at ha
    simpa only [add_div, sub_sub] using ha
  have Tay : |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k s - (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k m + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope k m * z)| ≤ |z| ^ 2 / 2 := by
    simpa [z] using DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.first_order k m z
  set n0 := gMid * a.g0; set n1 := gMid * a.g1; set n2 := gMid * a.g2
  set n3 := gMid * a.g3; set n4 := gMid * a.g4
  have hd_g (n : ℤ) (i : Fin 5) :
      |((n : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x i| ≤
        1 / (scale48Z : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul (ediv_S48_abs_le n) (hx i) (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
  have h0 := hd_g n0 0; have h1 := hd_g n1 1; have h2 := hd_g n2 2; have h3 := hd_g n3 3; have h4 := hd_g n4 4
  have hsplit : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k s - (((mkAngleForm cMid cw gMid gw a).c : ℝ) +
      l48 (mkAngleForm cMid cw gMid gw a) x) / (scale48Z : ℝ) =
      (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k m - (cMid : ℝ) / (scale48Z : ℝ)) +
      ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k s - (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k m + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope k m * z)) +
       (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope k m - (gMid : ℝ) / (scale48Z : ℝ)) * z +
       ((gMid : ℝ) / (scale48Z : ℝ)) * (z - y)) +
      ((n0 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n0 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 0 +
      ((n1 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n1 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 1 +
      ((n2 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n2 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 2 +
      ((n3 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n3 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 3 +
      ((n4 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n4 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 4 := by
    have hmc : (mkAngleForm cMid cw gMid gw a).c = cMid := rfl
    have hmg0 : (mkAngleForm cMid cw gMid gw a).g0 = n0 / scale48Z := rfl
    have hmg1 : (mkAngleForm cMid cw gMid gw a).g1 = n1 / scale48Z := rfl
    have hmg2 : (mkAngleForm cMid cw gMid gw a).g2 = n2 / scale48Z := rfl
    have hmg3 : (mkAngleForm cMid cw gMid gw a).g3 = n3 / scale48Z := rfl
    have hmg4 : (mkAngleForm cMid cw gMid gw a).g4 = n4 / scale48Z := rfl
    rw [hmc, l48, hmg0, hmg1, hmg2, hmg3, hmg4]
    have hn0 : (n0 : ℝ) = (gMid : ℝ) * (a.g0 : ℝ) := by dsimp [n0]; push_cast; rfl
    have hn1 : (n1 : ℝ) = (gMid : ℝ) * (a.g1 : ℝ) := by dsimp [n1]; push_cast; rfl
    have hn2 : (n2 : ℝ) = (gMid : ℝ) * (a.g2 : ℝ) := by dsimp [n2]; push_cast; rfl
    have hn3 : (n3 : ℝ) = (gMid : ℝ) * (a.g3 : ℝ) := by dsimp [n3]; push_cast; rfl
    have hn4 : (n4 : ℝ) = (gMid : ℝ) * (a.g4 : ℝ) := by dsimp [n4]; push_cast; rfl
    dsimp [l48, y]
    push_cast
    field_simp [hSR.ne']
    rw [hn0, hn1, hn2, hn3, hn4]
    ring
  have one : |(DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope k m - (gMid : ℝ) / (scale48Z : ℝ)) * z| ≤
      ((2 * gw * a.rad48 : ℤ) : ℝ) / (((2 * scale48Z) * scale48Z : ℤ) : ℝ) := by
    rw [abs_mul]
    have hm := mul_le_mul deriv Z (abs_nonneg _) ((abs_nonneg _).trans deriv)
    refine hm.trans_eq ?_; push_cast; field_simp [hSR.ne']
  have two : |((gMid : ℝ) / (scale48Z : ℝ)) * (z - y)| ≤
      ((2 * (gMid.natAbs : ℤ) * a.e : ℤ) : ℝ) / (((2 * scale48Z) * scale48Z : ℤ) : ℝ) := by
    rw [abs_mul, abs_div, abs_of_pos hSR]
    have hm := mul_le_mul_of_nonneg_left E (div_nonneg (abs_nonneg (gMid : ℝ)) hSR.le)
    refine hm.trans_eq ?_; push_cast; field_simp [hSR.ne']
  have three : |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k s - (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k m + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope k m * z)| ≤
      ((a.rad48 * a.rad48 : ℤ) : ℝ) / (((2 * scale48Z) * scale48Z : ℤ) : ℝ) := by
    have hp := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) Z 2) (by norm_num : (0 : ℝ) ≤ 2)
    refine Tay.trans (hp.trans_eq ?_)
    push_cast; field_simp [hSR.ne']
  set T := 2 * gw * a.rad48 + 2 * (gMid.natAbs : ℤ) * a.e + a.rad48 * a.rad48
  have hdiv := div_mul_S_le T (2 * scale48Z) hS2
  have hstep : |(DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k s - (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k m + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope k m * z)) +
      (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope k m - (gMid : ℝ) / (scale48Z : ℝ)) * z +
      ((gMid : ℝ) / (scale48Z : ℝ)) * (z - y)| ≤ (T : ℝ) / (((2 * scale48Z) * scale48Z : ℤ) : ℝ) := by
    have hsum : (T : ℝ) / (((2 * scale48Z) * scale48Z : ℤ) : ℝ) =
        ((a.rad48 * a.rad48 : ℤ) : ℝ) / (((2 * scale48Z) * scale48Z : ℤ) : ℝ) +
        ((2 * gw * a.rad48 : ℤ) : ℝ) / (((2 * scale48Z) * scale48Z : ℤ) : ℝ) +
        ((2 * (gMid.natAbs : ℤ) * a.e : ℤ) : ℝ) / (((2 * scale48Z) * scale48Z : ℤ) : ℝ) := by
      dsimp [T]; push_cast; ring
    rw [hsum]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add three one) two)
  have htri : |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k s - (((mkAngleForm cMid cw gMid gw a).c : ℝ) +
      l48 (mkAngleForm cMid cw gMid gw a) x) / (scale48Z : ℝ)| ≤
      |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k m - (cMid : ℝ) / (scale48Z : ℝ)| +
      |(DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k s - (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave k m + DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope k m * z)) +
       (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.slope k m - (gMid : ℝ) / (scale48Z : ℝ)) * z +
       ((gMid : ℝ) / (scale48Z : ℝ)) * (z - y)| +
      |((n0 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n0 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 0| +
      |((n1 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n1 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 1| +
      |((n2 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n2 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 2| +
      |((n3 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n3 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 3| +
      |((n4 : ℝ) / ((scale48Z * scale48Z : ℤ) : ℝ) - ((n4 / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 4| := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  rw [F48Holds, scale48_eq_Z]
  have htot := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    mid (hstep.trans hdiv)) h0) h1) h2) h3) h4
  refine htri.trans (htot.trans_eq ?_)
  dsimp [mkAngleForm, T]; push_cast; ring

private theorem anglePair48IntAux_sound {cs : (ℤ × ℤ) × (ℤ × ℤ)} {a : Form48} {x : Fin 5 → ℝ} {s : ℝ}
    (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x) (ha : F48Holds a x s)
    (hc : IContains cs.1 (Real.cos ((a.c : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ)))
    (hs : IContains cs.2 (Real.sin ((a.c : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ))) :
    F48Holds (anglePair48IntAux cs a).1 x (Real.cos s) ∧
      F48Holds (anglePair48IntAux cs a).2 x (Real.sin s) := by
  have hc' : IContains cs.1 (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave true ((a.c : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ)) := by
    simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using hc
  have hs' : IContains cs.2 (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave (!true) ((a.c : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ)) := by
    simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using hs
  have hs0 : IContains cs.2 (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave false ((a.c : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ)) := by
    simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using hs
  have hc0 : IContains cs.1 (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave (!false) ((a.c : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ)) := by
    simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using hc
  refine ⟨?_, ?_⟩
  · have hm := mkAngleForm_sound true hx ha hc' hs'
    simpa [anglePair48IntAux, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using hm
  · have hm := mkAngleForm_sound false hx ha hs0 hc0
    simpa [anglePair48IntAux, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using hm

private theorem cos48Int_sound {a : Form48} {x : Fin 5 → ℝ} {s : ℝ}
    (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x) (ha : F48Holds a x s) :
    F48Holds (anglePair48Int a).1 x (Real.cos s) :=
  (anglePair48IntAux_sound hx ha (cosSin48Int_sound a.c).1 (cosSin48Int_sound a.c).2).1

private theorem sin48Int_sound {a : Form48} {x : Fin 5 → ℝ} {s : ℝ}
    (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x) (ha : F48Holds a x s) :
    F48Holds (anglePair48Int a).2 x (Real.sin s) :=
  (anglePair48IntAux_sound hx ha (cosSin48Int_sound a.c).1 (cosSin48Int_sound a.c).2).2

structure Forms48 where
  f0 : Form48
  f1 : Form48
  f2 : Form48
  f3 : Form48
  f4 : Form48
  deriving Inhabited

def Forms48.get (fs : Forms48) (i : Fin 5) : Form48 :=
  match i.val with
  | 0 => fs.f0
  | 1 => fs.f1
  | 2 => fs.f2
  | 3 => fs.f3
  | _ => fs.f4

def sideF48 (x y c : Form48) : Form48 :=
  let d := x.sub y
  (d.prod d).add (((x.prod y).timesZ 2).prod ((Form48.valZ 1).sub c))

private theorem sideF48_sound {x y c : Form48} {ξ : Fin 5 → ℝ} {sx sy sc : ℝ}
    (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit ξ) (hf : F48Holds x ξ sx) (hg : F48Holds y ξ sy) (hc : F48Holds c ξ sc) :
    F48Holds (sideF48 x y c) ξ (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge sx sy sc) := by
  simpa only [sideF48, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge, pow_two, mul_assoc, Int.cast_ofNat, Int.cast_one] using
    Form48.add_sound (Form48.prod_sound hx (Form48.sub_sound hf hg) (Form48.sub_sound hf hg))
      (Form48.prod_sound hx (Form48.timesZ_sound 2 (Form48.prod_sound hx hf hg))
        (Form48.sub_sound (Form48.valZ_sound 1 _) hc))

def crossF48 (h a b U S V T : Form48) : Form48 :=
  ((a.prod U).sub h).prod (b.prod T) |>.sub (((b.prod V).sub h).prod (a.prod S))

def formsFast48 (B : FaceBox) : Forms48 :=
  let h := Form48.input48 B 0
  let a := Form48.input48 B 1
  let b := Form48.input48 B 2
  let u := Form48.input48 B 3
  let v := Form48.input48 B 4
  let U := (anglePair48Int u).1
  let S := (anglePair48Int u).2
  let V := (anglePair48Int v).1
  let T := (anglePair48Int v).2
  let X := sideF48 h a U
  let Y := sideF48 h b V
  let Z := sideF48 a b (anglePair48Int (v.sub u)).1
  let cr := crossF48 h a b U S V T
  ⟨(Form48.valZ 4).sub X, (Form48.valZ 4).sub Y, (Form48.valZ 4).sub Z,
   cr, ((cr.prod cr).timesZ 4).sub ((X.prod Y).prod Z)⟩

private theorem encloseFast48_aux {x : Fin 5 → ℝ} (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x)
    {hF aF bF U S V T cdF : Form48} {ht at' bt cu su cv sv cd : ℝ}
    (hh : F48Holds hF x ht) (ha : F48Holds aF x at') (hb : F48Holds bF x bt)
    (hcu : F48Holds U x cu) (hsu : F48Holds S x su)
    (hcv : F48Holds V x cv) (hsv : F48Holds T x sv)
    (hcd : F48Holds cdF x cd) :
    let X := sideF48 hF aF U
    let Y := sideF48 hF bF V
    let Z := sideF48 aF bF cdF
    let cr := crossF48 hF aF bF U S V T
    F48Holds ((Form48.valZ 4).sub X) x (4 - DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge ht at' cu) ∧
    F48Holds ((Form48.valZ 4).sub Y) x (4 - DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge ht bt cv) ∧
    F48Holds ((Form48.valZ 4).sub Z) x (4 - DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge at' bt cd) ∧
    F48Holds cr x ((at' * cu - ht) * (bt * sv) - (bt * cv - ht) * (at' * su)) ∧
    F48Holds (((cr.prod cr).timesZ 4).sub ((X.prod Y).prod Z)) x
      (4 * ((at' * cu - ht) * (bt * sv) - (bt * cv - ht) * (at' * su)) ^ 2 -
        DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge ht at' cu * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge ht bt cv * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge at' bt cd) := by
  have X := sideF48_sound hx hh ha hcu
  have Y := sideF48_sound hx hh hb hcv
  have Z := sideF48_sound hx ha hb hcd
  have D : F48Holds (crossF48 hF aF bF U S V T) x
      ((at' * cu - ht) * (bt * sv) - (bt * cv - ht) * (at' * su)) :=
    Form48.sub_sound
      (Form48.prod_sound hx (Form48.sub_sound (Form48.prod_sound hx ha hcu) hh) (Form48.prod_sound hx hb hsv))
      (Form48.prod_sound hx (Form48.sub_sound (Form48.prod_sound hx hb hcv) hh) (Form48.prod_sound hx ha hsu))
  refine ⟨?_, ?_, ?_, D, ?_⟩
  · exact Form48.sub_sound (Form48.valZ_sound 4 _) X
  · exact Form48.sub_sound (Form48.valZ_sound 4 _) Y
  · exact Form48.sub_sound (Form48.valZ_sound 4 _) Z
  · rw [pow_two]
    exact Form48.sub_sound (Form48.timesZ_sound 4 (Form48.prod_sound hx D D))
      (Form48.prod_sound hx (Form48.prod_sound hx X Y) Z)

theorem encloseFast48 {B : FaceBox} {t : Vars} (h : Inside B t) (i : Fin 5) :
    F48Holds ((formsFast48 B).get i) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.rows t).get i) := by
  have U := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalizes h).1
  have h0 : F48Holds (Form48.input48 B 0) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) t.h := Form48.input48_sound h 0
  have a : F48Holds (Form48.input48 B 1) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) t.a := Form48.input48_sound h 1
  have b : F48Holds (Form48.input48 B 2) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) t.b := Form48.input48_sound h 2
  have u : F48Holds (Form48.input48 B 3) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) t.u := Form48.input48_sound h 3
  have v : F48Holds (Form48.input48 B 4) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) t.v := Form48.input48_sound h 4
  have su := sin48Int_sound U u
  have sv := sin48Int_sound U v
  have cu := cos48Int_sound U u
  have cv := cos48Int_sound U v
  have cd := cos48Int_sound U (Form48.sub_sound v u)
  have haux := encloseFast48_aux U h0 a b cu su cv sv cd
  have A : sqDist (axial t) (oldPoint t) = DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge t.h t.a (Real.cos t.u) := by
    simpa [axial, oldPoint] using polar_dist t.h t.a 0 t.u
  have B' : sqDist (axial t) (newPoint t) = DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge t.h t.b (Real.cos t.v) := by
    simpa [axial, newPoint] using polar_dist t.h t.b 0 t.v
  have C : sqDist (oldPoint t) (newPoint t) = DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.edge t.a t.b (Real.cos (t.v - t.u)) := polar_dist _ _ _ _
  have hcr : ((t.a * Real.cos t.u - t.h) * (t.b * Real.sin t.v) -
      (t.b * Real.cos t.v - t.h) * (t.a * Real.sin t.u)) =
      orient (axial t) (oldPoint t) (newPoint t) := by
    simp only [orient, cross, vsub, axial, oldPoint, newPoint]; ring
  fin_cases i
  · change F48Holds (formsFast48 B).f0 (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) (4 - sqDist (axial t) (oldPoint t))
    dsimp only [formsFast48]; rw [A]; exact haux.1
  · change F48Holds (formsFast48 B).f1 (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) (4 - sqDist (axial t) (newPoint t))
    dsimp only [formsFast48]; rw [B']; exact haux.2.1
  · change F48Holds (formsFast48 B).f2 (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) (4 - sqDist (oldPoint t) (newPoint t))
    dsimp only [formsFast48]; rw [C]; exact haux.2.2.1
  · change F48Holds (formsFast48 B).f3 (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t) (orient (axial t) (oldPoint t) (newPoint t))
    dsimp only [formsFast48]; rw [← hcr]; exact haux.2.2.2.1
  · change F48Holds (formsFast48 B).f4 (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t)
      (4 * orient (axial t) (oldPoint t) (newPoint t) ^ 2 -
        sqDist (axial t) (oldPoint t) * sqDist (axial t) (newPoint t) * sqDist (oldPoint t) (newPoint t))
    dsimp only [formsFast48]; rw [A, B', C, ← hcr]; exact haux.2.2.2.2

def Form48.subComb30 (base : Form48) (fs : Forms48) (v0 v1 v2 v3 v4 : ℤ) : Form48 :=
  let S := scale30Z
  let sc := (v0 * fs.f0.c + v1 * fs.f1.c + v2 * fs.f2.c + v3 * fs.f3.c + v4 * fs.f4.c) / S
  let sg0 := (v0 * fs.f0.g0 + v1 * fs.f1.g0 + v2 * fs.f2.g0 + v3 * fs.f3.g0 + v4 * fs.f4.g0) / S
  let sg1 := (v0 * fs.f0.g1 + v1 * fs.f1.g1 + v2 * fs.f2.g1 + v3 * fs.f3.g1 + v4 * fs.f4.g1) / S
  let sg2 := (v0 * fs.f0.g2 + v1 * fs.f1.g2 + v2 * fs.f2.g2 + v3 * fs.f3.g2 + v4 * fs.f4.g2) / S
  let sg3 := (v0 * fs.f0.g3 + v1 * fs.f1.g3 + v2 * fs.f2.g3 + v3 * fs.f3.g3 + v4 * fs.f4.g3) / S
  let sg4 := (v0 * fs.f0.g4 + v1 * fs.f1.g4 + v2 * fs.f2.g4 + v3 * fs.f3.g4 + v4 * fs.f4.g4) / S
  let se := (v0 * fs.f0.e + v1 * fs.f1.e + v2 * fs.f2.e + v3 * fs.f3.e + v4 * fs.f4.e) / S + 1
  ⟨base.c - sc, base.g0 - sg0, base.g1 - sg1, base.g2 - sg2, base.g3 - sg3, base.g4 - sg4, base.e + se + 6⟩

private theorem ediv30_S48_abs_le (n : ℤ) :
    |(n : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((n / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)| ≤
      1 / (scale48Z : ℝ) := by
  have hS30 : (0 : ℤ) < scale30Z := by norm_num [scale30Z]
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
  have hd := ediv_abs_le n hS30
  have heq : (n : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((n / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ) =
      (((n : ℝ) / (scale30Z : ℝ) - ((n / scale30Z : ℤ) : ℝ)) / (scale48Z : ℝ)) := by
    push_cast; rw [← div_div, sub_div]
  rw [heq, abs_div, abs_of_pos hSR]
  rw [abs_sub_comm] at hd
  exact div_le_div_of_nonneg_right hd hSR.le

theorem Form48.subComb30_sound {base : Form48} {fs : Forms48} {x : Fin 5 → ℝ} {inc r0 r1 r2 r3 r4 : ℝ}
    {v0 v1 v2 v3 v4 : ℤ}
    (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x) (hb : F48Holds base x inc)
    (hf0 : F48Holds fs.f0 x r0) (hf1 : F48Holds fs.f1 x r1) (hf2 : F48Holds fs.f2 x r2)
    (hf3 : F48Holds fs.f3 x r3) (hf4 : F48Holds fs.f4 x r4)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv3 : 0 ≤ v3) (hv4 : 0 ≤ v4) :
    F48Holds (base.subComb30 fs v0 v1 v2 v3 v4) x
      (inc - (((v0 : ℝ) / (scale30Z : ℝ)) * r0 + ((v1 : ℝ) / (scale30Z : ℝ)) * r1 +
        ((v2 : ℝ) / (scale30Z : ℝ)) * r2 + ((v3 : ℝ) / (scale30Z : ℝ)) * r3 +
        ((v4 : ℝ) / (scale30Z : ℝ)) * r4)) := by
  have hS30 : (0 : ℤ) < scale30Z := by norm_num [scale30Z]
  have hS30R : (0 : ℝ) < (scale30Z : ℝ) := by exact_mod_cast hS30
  have hS48R : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
  rw [F48Holds, scale48_eq_Z] at hb hf0 hf1 hf2 hf3 hf4 ⊢
  have hvTerm (v : ℤ) (hv : 0 ≤ v) (f : Form48) (r : ℝ)
      (hf : |r - ((f.c : ℝ) + l48 f x) / (scale48Z : ℝ)| ≤ (f.e : ℝ) / (scale48Z : ℝ)) :
      |((v : ℝ) / (scale30Z : ℝ)) * (r - ((f.c : ℝ) + l48 f x) / (scale48Z : ℝ))| ≤
        ((v * f.e : ℤ) : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) := by
    have hvR : (0 : ℝ) ≤ (v : ℝ) / (scale30Z : ℝ) := div_nonneg (by exact_mod_cast hv) hS30R.le
    rw [abs_mul, abs_of_nonneg hvR]
    have hm := mul_le_mul_of_nonneg_left hf hvR
    refine hm.trans_eq ?_; push_cast; ring
  have e0 := hvTerm v0 hv0 fs.f0 r0 hf0; have e1 := hvTerm v1 hv1 fs.f1 r1 hf1
  have e2 := hvTerm v2 hv2 fs.f2 r2 hf2; have e3 := hvTerm v3 hv3 fs.f3 r3 hf3
  have e4 := hvTerm v4 hv4 fs.f4 r4 hf4
  set nc := v0 * fs.f0.c + v1 * fs.f1.c + v2 * fs.f2.c + v3 * fs.f3.c + v4 * fs.f4.c
  set ng0 := v0 * fs.f0.g0 + v1 * fs.f1.g0 + v2 * fs.f2.g0 + v3 * fs.f3.g0 + v4 * fs.f4.g0
  set ng1 := v0 * fs.f0.g1 + v1 * fs.f1.g1 + v2 * fs.f2.g1 + v3 * fs.f3.g1 + v4 * fs.f4.g1
  set ng2 := v0 * fs.f0.g2 + v1 * fs.f1.g2 + v2 * fs.f2.g2 + v3 * fs.f3.g2 + v4 * fs.f4.g2
  set ng3 := v0 * fs.f0.g3 + v1 * fs.f1.g3 + v2 * fs.f2.g3 + v3 * fs.f3.g3 + v4 * fs.f4.g3
  set ng4 := v0 * fs.f0.g4 + v1 * fs.f1.g4 + v2 * fs.f2.g4 + v3 * fs.f3.g4 + v4 * fs.f4.g4
  set ne := v0 * fs.f0.e + v1 * fs.f1.e + v2 * fs.f2.e + v3 * fs.f3.e + v4 * fs.f4.e
  have hc := ediv30_S48_abs_le nc
  have hd_g (n : ℤ) (i : Fin 5) :
      |((n : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((n / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x i| ≤
        1 / (scale48Z : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul (ediv30_S48_abs_le n) (hx i) (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
  have g0 := hd_g ng0 0; have g1 := hd_g ng1 1; have g2 := hd_g ng2 2; have g3 := hd_g ng3 3; have g4 := hd_g ng4 4
  have hse := div_mul_S_le ne scale30Z hS30
  have hsplit : inc - (((v0 : ℝ) / (scale30Z : ℝ)) * r0 + ((v1 : ℝ) / (scale30Z : ℝ)) * r1 +
      ((v2 : ℝ) / (scale30Z : ℝ)) * r2 + ((v3 : ℝ) / (scale30Z : ℝ)) * r3 + ((v4 : ℝ) / (scale30Z : ℝ)) * r4) -
      (((base.subComb30 fs v0 v1 v2 v3 v4).c : ℝ) + l48 (base.subComb30 fs v0 v1 v2 v3 v4) x) / (scale48Z : ℝ) =
      (inc - ((base.c : ℝ) + l48 base x) / (scale48Z : ℝ)) -
      ((v0 : ℝ) / (scale30Z : ℝ)) * (r0 - ((fs.f0.c : ℝ) + l48 fs.f0 x) / (scale48Z : ℝ)) -
      ((v1 : ℝ) / (scale30Z : ℝ)) * (r1 - ((fs.f1.c : ℝ) + l48 fs.f1 x) / (scale48Z : ℝ)) -
      ((v2 : ℝ) / (scale30Z : ℝ)) * (r2 - ((fs.f2.c : ℝ) + l48 fs.f2 x) / (scale48Z : ℝ)) -
      ((v3 : ℝ) / (scale30Z : ℝ)) * (r3 - ((fs.f3.c : ℝ) + l48 fs.f3 x) / (scale48Z : ℝ)) -
      ((v4 : ℝ) / (scale30Z : ℝ)) * (r4 - ((fs.f4.c : ℝ) + l48 fs.f4 x) / (scale48Z : ℝ)) -
      ((nc : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((nc / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) -
      ((ng0 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng0 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 0 -
      ((ng1 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng1 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 1 -
      ((ng2 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng2 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 2 -
      ((ng3 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng3 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 3 -
      ((ng4 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng4 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 4 := by
    have hc_eq : (base.subComb30 fs v0 v1 v2 v3 v4).c = base.c - nc / scale30Z := rfl
    have hg0_eq : (base.subComb30 fs v0 v1 v2 v3 v4).g0 = base.g0 - ng0 / scale30Z := rfl
    have hg1_eq : (base.subComb30 fs v0 v1 v2 v3 v4).g1 = base.g1 - ng1 / scale30Z := rfl
    have hg2_eq : (base.subComb30 fs v0 v1 v2 v3 v4).g2 = base.g2 - ng2 / scale30Z := rfl
    have hg3_eq : (base.subComb30 fs v0 v1 v2 v3 v4).g3 = base.g3 - ng3 / scale30Z := rfl
    have hg4_eq : (base.subComb30 fs v0 v1 v2 v3 v4).g4 = base.g4 - ng4 / scale30Z := rfl
    rw [hc_eq, l48, hg0_eq, hg1_eq, hg2_eq, hg3_eq, hg4_eq]
    have hnc : (nc : ℝ) = (v0 : ℝ) * (fs.f0.c : ℝ) + (v1 : ℝ) * (fs.f1.c : ℝ) + (v2 : ℝ) * (fs.f2.c : ℝ) +
        (v3 : ℝ) * (fs.f3.c : ℝ) + (v4 : ℝ) * (fs.f4.c : ℝ) := by dsimp [nc]; push_cast; rfl
    have hng0 : (ng0 : ℝ) = (v0 : ℝ) * (fs.f0.g0 : ℝ) + (v1 : ℝ) * (fs.f1.g0 : ℝ) + (v2 : ℝ) * (fs.f2.g0 : ℝ) +
        (v3 : ℝ) * (fs.f3.g0 : ℝ) + (v4 : ℝ) * (fs.f4.g0 : ℝ) := by dsimp [ng0]; push_cast; rfl
    have hng1 : (ng1 : ℝ) = (v0 : ℝ) * (fs.f0.g1 : ℝ) + (v1 : ℝ) * (fs.f1.g1 : ℝ) + (v2 : ℝ) * (fs.f2.g1 : ℝ) +
        (v3 : ℝ) * (fs.f3.g1 : ℝ) + (v4 : ℝ) * (fs.f4.g1 : ℝ) := by dsimp [ng1]; push_cast; rfl
    have hng2 : (ng2 : ℝ) = (v0 : ℝ) * (fs.f0.g2 : ℝ) + (v1 : ℝ) * (fs.f1.g2 : ℝ) + (v2 : ℝ) * (fs.f2.g2 : ℝ) +
        (v3 : ℝ) * (fs.f3.g2 : ℝ) + (v4 : ℝ) * (fs.f4.g2 : ℝ) := by dsimp [ng2]; push_cast; rfl
    have hng3 : (ng3 : ℝ) = (v0 : ℝ) * (fs.f0.g3 : ℝ) + (v1 : ℝ) * (fs.f1.g3 : ℝ) + (v2 : ℝ) * (fs.f2.g3 : ℝ) +
        (v3 : ℝ) * (fs.f3.g3 : ℝ) + (v4 : ℝ) * (fs.f4.g3 : ℝ) := by dsimp [ng3]; push_cast; rfl
    have hng4 : (ng4 : ℝ) = (v0 : ℝ) * (fs.f0.g4 : ℝ) + (v1 : ℝ) * (fs.f1.g4 : ℝ) + (v2 : ℝ) * (fs.f2.g4 : ℝ) +
        (v3 : ℝ) * (fs.f3.g4 : ℝ) + (v4 : ℝ) * (fs.f4.g4 : ℝ) := by dsimp [ng4]; push_cast; rfl
    dsimp [l48]
    push_cast
    field_simp [hS30R.ne', hS48R.ne']
    rw [hnc, hng0, hng1, hng2, hng3, hng4]
    ring
  have abs_sub' (u v : ℝ) : |u - v| ≤ |u| + |v| := by
    rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
  have htri : |inc - (((v0 : ℝ) / (scale30Z : ℝ)) * r0 + ((v1 : ℝ) / (scale30Z : ℝ)) * r1 +
      ((v2 : ℝ) / (scale30Z : ℝ)) * r2 + ((v3 : ℝ) / (scale30Z : ℝ)) * r3 + ((v4 : ℝ) / (scale30Z : ℝ)) * r4) -
      (((base.subComb30 fs v0 v1 v2 v3 v4).c : ℝ) + l48 (base.subComb30 fs v0 v1 v2 v3 v4) x) / (scale48Z : ℝ)| ≤
      |inc - ((base.c : ℝ) + l48 base x) / (scale48Z : ℝ)| +
      (|((v0 : ℝ) / (scale30Z : ℝ)) * (r0 - ((fs.f0.c : ℝ) + l48 fs.f0 x) / (scale48Z : ℝ))| +
       |((v1 : ℝ) / (scale30Z : ℝ)) * (r1 - ((fs.f1.c : ℝ) + l48 fs.f1 x) / (scale48Z : ℝ))| +
       |((v2 : ℝ) / (scale30Z : ℝ)) * (r2 - ((fs.f2.c : ℝ) + l48 fs.f2 x) / (scale48Z : ℝ))| +
       |((v3 : ℝ) / (scale30Z : ℝ)) * (r3 - ((fs.f3.c : ℝ) + l48 fs.f3 x) / (scale48Z : ℝ))| +
       |((v4 : ℝ) / (scale30Z : ℝ)) * (r4 - ((fs.f4.c : ℝ) + l48 fs.f4 x) / (scale48Z : ℝ))|) +
      |(nc : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((nc / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)| +
      |((ng0 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng0 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 0| +
      |((ng1 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng1 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 1| +
      |((ng2 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng2 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 2| +
      |((ng3 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng3 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 3| +
      |((ng4 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng4 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 4| := by
    rw [hsplit]
    have h12 : |inc - ((base.c : ℝ) + l48 base x) / (scale48Z : ℝ) -
        ((v0 : ℝ) / (scale30Z : ℝ)) * (r0 - ((fs.f0.c : ℝ) + l48 fs.f0 x) / (scale48Z : ℝ)) -
        ((v1 : ℝ) / (scale30Z : ℝ)) * (r1 - ((fs.f1.c : ℝ) + l48 fs.f1 x) / (scale48Z : ℝ)) -
        ((v2 : ℝ) / (scale30Z : ℝ)) * (r2 - ((fs.f2.c : ℝ) + l48 fs.f2 x) / (scale48Z : ℝ)) -
        ((v3 : ℝ) / (scale30Z : ℝ)) * (r3 - ((fs.f3.c : ℝ) + l48 fs.f3 x) / (scale48Z : ℝ)) -
        ((v4 : ℝ) / (scale30Z : ℝ)) * (r4 - ((fs.f4.c : ℝ) + l48 fs.f4 x) / (scale48Z : ℝ)) -
        ((nc : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((nc / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) -
        ((ng0 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng0 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 0 -
        ((ng1 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng1 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 1 -
        ((ng2 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng2 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 2 -
        ((ng3 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng3 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 3 -
        ((ng4 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng4 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 4| ≤
        |inc - ((base.c : ℝ) + l48 base x) / (scale48Z : ℝ)| +
        |((v0 : ℝ) / (scale30Z : ℝ)) * (r0 - ((fs.f0.c : ℝ) + l48 fs.f0 x) / (scale48Z : ℝ))| +
        |((v1 : ℝ) / (scale30Z : ℝ)) * (r1 - ((fs.f1.c : ℝ) + l48 fs.f1 x) / (scale48Z : ℝ))| +
        |((v2 : ℝ) / (scale30Z : ℝ)) * (r2 - ((fs.f2.c : ℝ) + l48 fs.f2 x) / (scale48Z : ℝ))| +
        |((v3 : ℝ) / (scale30Z : ℝ)) * (r3 - ((fs.f3.c : ℝ) + l48 fs.f3 x) / (scale48Z : ℝ))| +
        |((v4 : ℝ) / (scale30Z : ℝ)) * (r4 - ((fs.f4.c : ℝ) + l48 fs.f4 x) / (scale48Z : ℝ))| +
        |(nc : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((nc / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)| +
        |((ng0 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng0 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 0| +
        |((ng1 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng1 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 1| +
        |((ng2 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng2 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 2| +
        |((ng3 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng3 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 3| +
        |((ng4 : ℝ) / ((scale30Z * scale48Z : ℤ) : ℝ) - ((ng4 / scale30Z : ℤ) : ℝ) / (scale48Z : ℝ)) * x 4| := by
      iterate 11 (refine (abs_sub' _ _).trans (add_le_add ?_ le_rfl))
      exact le_rfl
    exact h12.trans_eq (by ring)
  have hsumE : (|((v0 : ℝ) / (scale30Z : ℝ)) * (r0 - ((fs.f0.c : ℝ) + l48 fs.f0 x) / (scale48Z : ℝ))| +
      |((v1 : ℝ) / (scale30Z : ℝ)) * (r1 - ((fs.f1.c : ℝ) + l48 fs.f1 x) / (scale48Z : ℝ))| +
      |((v2 : ℝ) / (scale30Z : ℝ)) * (r2 - ((fs.f2.c : ℝ) + l48 fs.f2 x) / (scale48Z : ℝ))| +
      |((v3 : ℝ) / (scale30Z : ℝ)) * (r3 - ((fs.f3.c : ℝ) + l48 fs.f3 x) / (scale48Z : ℝ))| +
      |((v4 : ℝ) / (scale30Z : ℝ)) * (r4 - ((fs.f4.c : ℝ) + l48 fs.f4 x) / (scale48Z : ℝ))|) ≤
      ((ne / scale30Z + 1 : ℤ) : ℝ) / (scale48Z : ℝ) := by
    have he := add_le_add (add_le_add (add_le_add (add_le_add e0 e1) e2) e3) e4
    refine (he.trans_eq ?_).trans hse
    dsimp [ne]; push_cast; ring
  have htot := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add hb hsumE) hc) g0) g1) g2) g3) g4
  refine htri.trans (htot.trans_eq ?_)
  have he_eq : (base.subComb30 fs v0 v1 v2 v3 v4).e = base.e + (ne / scale30Z + 1) + 6 := rfl
  rw [he_eq]; push_cast; ring

def Form48.subSingle30 (a r : Form48) (d : ℤ) : Form48 :=
  let S := scale30Z
  ⟨a.c - (d * r.c) / S, a.g0 - (d * r.g0) / S, a.g1 - (d * r.g1) / S,
   a.g2 - (d * r.g2) / S, a.g3 - (d * r.g3) / S, a.g4 - (d * r.g4) / S,
   a.e + (d * r.e) / S + 7⟩

def Form48.g (a : Form48) (i : Fin 5) : ℤ :=
  match i.val with
  | 0 => a.g0 | 1 => a.g1 | 2 => a.g2 | 3 => a.g3 | _ => a.g4

def Form48.toRaw (a : Form48) : Lower.NativeKernel.K11Fast.Form48Raw :=
  ⟨a.c, a.g0, a.g1, a.g2, a.g3, a.g4, a.e⟩

def fitFast48 (income : Form48) (fs : Forms48) (n : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  Lower.NativeKernel.K11Fast.fitFast48 income.toRaw fs.f0.toRaw fs.f1.toRaw fs.f2.toRaw fs.f3.toRaw fs.f4.toRaw n

structure Region15 where
  lo0 : ℤ
  lo1 : ℤ
  lo2 : ℤ
  lo3 : ℤ
  lo4 : ℤ
  hi0 : ℤ
  hi1 : ℤ
  hi2 : ℤ
  hi3 : ℤ
  hi4 : ℤ
  deriving DecidableEq, Inhabited

def Region15.initial : Region15 :=
  ⟨-scale15Z, -scale15Z, -scale15Z, -scale15Z, -scale15Z,
    scale15Z,  scale15Z,  scale15Z,  scale15Z,  scale15Z⟩

def Admits15 (b : Region15) (x : Fin 5 → ℝ) : Prop :=
  (b.lo0 : ℝ) ≤ x 0 * (scale15Z : ℝ) ∧ x 0 * (scale15Z : ℝ) ≤ (b.hi0 : ℝ) ∧
  (b.lo1 : ℝ) ≤ x 1 * (scale15Z : ℝ) ∧ x 1 * (scale15Z : ℝ) ≤ (b.hi1 : ℝ) ∧
  (b.lo2 : ℝ) ≤ x 2 * (scale15Z : ℝ) ∧ x 2 * (scale15Z : ℝ) ≤ (b.hi2 : ℝ) ∧
  (b.lo3 : ℝ) ≤ x 3 * (scale15Z : ℝ) ∧ x 3 * (scale15Z : ℝ) ≤ (b.hi3 : ℝ) ∧
  (b.lo4 : ℝ) ≤ x 4 * (scale15Z : ℝ) ∧ x 4 * (scale15Z : ℝ) ≤ (b.hi4 : ℝ)

theorem Admits15_initial {x : Fin 5 → ℝ} (hx : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Unit x) : Admits15 Region15.initial x := by
  have hS : (0 : ℝ) ≤ (scale15Z : ℝ) := by norm_num [scale15Z]
  have bd (i : Fin 5) : -(scale15Z : ℝ) ≤ x i * (scale15Z : ℝ) ∧ x i * (scale15Z : ℝ) ≤ (scale15Z : ℝ) := by
    have hxi := _root_.abs_le.mp (hx i)
    constructor <;> nlinarith only [hxi.1, hxi.2, hS]
  dsimp [Admits15, Region15.initial]; push_cast
  exact ⟨(bd 0).1, (bd 0).2, (bd 1).1, (bd 1).2, (bd 2).1, (bd 2).2, (bd 3).1, (bd 3).2, (bd 4).1, (bd 4).2⟩

def termMax15 (g lo hi : ℤ) : ℤ := if 0 ≤ g then g * hi else g * lo

private theorem termMax15_sound {g lo hi : ℤ} {x : ℝ} (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) :
    (g : ℝ) * x ≤ (termMax15 g lo hi : ℝ) := by
  dsimp [termMax15]
  split_ifs with hg
  · have hgR : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    push_cast; exact mul_le_mul_of_nonneg_left hx.2 hgR
  · have hgR : (g : ℝ) < 0 := by exact_mod_cast Int.not_le.mp hg
    push_cast; exact mul_le_mul_of_nonpos_left hx.1 hgR.le

def clip15 (f : Form48) (b : Region15) : Region15 :=
  let t0 := termMax15 f.g0 b.lo0 b.hi0
  let t1 := termMax15 f.g1 b.lo1 b.hi1
  let t2 := termMax15 f.g2 b.lo2 b.hi2
  let t3 := termMax15 f.g3 b.lo3 b.hi3
  let t4 := termMax15 f.g4 b.lo4 b.hi4
  let ce := (f.c + f.e) * scale15Z
  let rhs0 := -(ce + t1 + t2 + t3 + t4)
  let rhs1 := -(ce + t0 + t2 + t3 + t4)
  let rhs2 := -(ce + t0 + t1 + t3 + t4)
  let rhs3 := -(ce + t0 + t1 + t2 + t4)
  let rhs4 := -(ce + t0 + t1 + t2 + t3)
  let lo0 := if 0 < f.g0 then max b.lo0 (rhs0 / f.g0) else b.lo0
  let lo1 := if 0 < f.g1 then max b.lo1 (rhs1 / f.g1) else b.lo1
  let lo2 := if 0 < f.g2 then max b.lo2 (rhs2 / f.g2) else b.lo2
  let lo3 := if 0 < f.g3 then max b.lo3 (rhs3 / f.g3) else b.lo3
  let lo4 := if 0 < f.g4 then max b.lo4 (rhs4 / f.g4) else b.lo4
  let hi0 := if f.g0 < 0 then min b.hi0 (-(rhs0 / (-f.g0))) else b.hi0
  let hi1 := if f.g1 < 0 then min b.hi1 (-(rhs1 / (-f.g1))) else b.hi1
  let hi2 := if f.g2 < 0 then min b.hi2 (-(rhs2 / (-f.g2))) else b.hi2
  let hi3 := if f.g3 < 0 then min b.hi3 (-(rhs3 / (-f.g3))) else b.hi3
  let hi4 := if f.g4 < 0 then min b.hi4 (-(rhs4 / (-f.g4))) else b.hi4
  ⟨lo0, lo1, lo2, lo3, lo4, hi0, hi1, hi2, hi3, hi4⟩

private theorem clip15_coord {g rhs lo hi : ℤ} {y : ℝ}
    (hy : (lo : ℝ) ≤ y ∧ y ≤ (hi : ℝ)) (hc : (rhs : ℝ) ≤ (g : ℝ) * y) :
    ((if 0 < g then max lo (rhs / g) else lo : ℤ) : ℝ) ≤ y ∧
    y ≤ ((if g < 0 then min hi (-(rhs / (-g))) else hi : ℤ) : ℝ) := by
  constructor
  · split_ifs with hg
    · push_cast; apply max_le hy.1
      have hdiv := Int.mul_ediv_add_emod rhs g
      have hm := Int.emod_nonneg rhs (ne_of_gt hg)
      have hZ : (rhs / g) * g ≤ rhs := by nlinarith only [hdiv, hm]
      have hR : ((rhs / g : ℤ) : ℝ) * (g : ℝ) ≤ (rhs : ℝ) := by exact_mod_cast hZ
      have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
      exact (le_div_iff₀ hgR).mpr hR |>.trans ((div_le_iff₀ hgR).mpr (by linarith only [hc]))
    · exact hy.1
  · split_ifs with hg
    · push_cast; apply le_min hy.2
      have hng : 0 < -g := by omega
      have hdiv := Int.mul_ediv_add_emod rhs (-g)
      have hm := Int.emod_nonneg rhs (ne_of_gt hng)
      have hZ : (rhs / (-g)) * (-g) ≤ rhs := by nlinarith only [hdiv, hm]
      have hR : ((rhs / (-g) : ℤ) : ℝ) * ((-g : ℤ) : ℝ) ≤ (rhs : ℝ) := by exact_mod_cast hZ
      have hngR : (0 : ℝ) < ((-g : ℤ) : ℝ) := by exact_mod_cast hng
      have hgy : ((-g : ℤ) : ℝ) * y ≤ -(rhs : ℝ) := by push_cast at hR ⊢; linarith only [hc]
      have h2 : ((-g : ℤ) : ℝ) * y ≤ ((-g : ℤ) : ℝ) * (-(rhs / (-g) : ℤ) : ℝ) := by
        push_cast at hR hgy ⊢; linarith only [hR, hgy]
      exact le_of_mul_le_mul_left h2 hngR
    · exact hy.2

private theorem clip15_safe {f : Form48} {b : Region15} {x : Fin 5 → ℝ} {s : ℝ}
    (hb : Admits15 b x) (hf : F48Holds f x s) (hs : 0 ≤ s) : Admits15 (clip15 f b) x := by
  have hS15 : (0 : ℝ) < (scale15Z : ℝ) := by norm_num [scale15Z]
  have hS48 : (0 : ℝ) < (scale48 : ℝ) := by norm_num [scale48]
  have hmaj : 0 ≤ ((f.c + f.e : ℤ) : ℝ) + l48 f x := by
    have hhi := (_root_.abs_le.mp hf).2
    have hnn : 0 ≤ ((f.c + f.e : ℤ) : ℝ) / (scale48 : ℝ) + l48 f x / (scale48 : ℝ) := by
      have hsum : ((f.c + f.e : ℤ) : ℝ) / (scale48 : ℝ) + l48 f x / (scale48 : ℝ) =
          ((f.c : ℝ) + l48 f x) / (scale48 : ℝ) + (f.e : ℝ) / (scale48 : ℝ) := by
        push_cast; ring
      rw [hsum]; linarith only [hs, hhi]
    rw [← add_div, le_div_iff₀ hS48, zero_mul] at hnn
    push_cast at hnn ⊢; exact hnn
  have hscaled : 0 ≤ (((f.c + f.e) * scale15Z : ℤ) : ℝ) +
      (f.g0 : ℝ) * (x 0 * (scale15Z : ℝ)) + (f.g1 : ℝ) * (x 1 * (scale15Z : ℝ)) +
      (f.g2 : ℝ) * (x 2 * (scale15Z : ℝ)) + (f.g3 : ℝ) * (x 3 * (scale15Z : ℝ)) +
      (f.g4 : ℝ) * (x 4 * (scale15Z : ℝ)) := by
    have hs' := mul_le_mul_of_nonneg_right hmaj hS15.le
    rw [zero_mul] at hs'
    refine hs'.trans_eq ?_
    dsimp [l48]; push_cast; ring
  rcases hb with ⟨l0, h0, l1, h1, l2, h2, l3, h3, l4, h4⟩
  let t0 := termMax15 f.g0 b.lo0 b.hi0
  let t1 := termMax15 f.g1 b.lo1 b.hi1
  let t2 := termMax15 f.g2 b.lo2 b.hi2
  let t3 := termMax15 f.g3 b.lo3 b.hi3
  let t4 := termMax15 f.g4 b.lo4 b.hi4
  let ce := (f.c + f.e) * scale15Z
  have ht0 : (f.g0 : ℝ) * (x 0 * (scale15Z : ℝ)) ≤ (t0 : ℝ) := termMax15_sound (g := f.g0) ⟨l0, h0⟩
  have ht1 : (f.g1 : ℝ) * (x 1 * (scale15Z : ℝ)) ≤ (t1 : ℝ) := termMax15_sound (g := f.g1) ⟨l1, h1⟩
  have ht2 : (f.g2 : ℝ) * (x 2 * (scale15Z : ℝ)) ≤ (t2 : ℝ) := termMax15_sound (g := f.g2) ⟨l2, h2⟩
  have ht3 : (f.g3 : ℝ) * (x 3 * (scale15Z : ℝ)) ≤ (t3 : ℝ) := termMax15_sound (g := f.g3) ⟨l3, h3⟩
  have ht4 : (f.g4 : ℝ) * (x 4 * (scale15Z : ℝ)) ≤ (t4 : ℝ) := termMax15_sound (g := f.g4) ⟨l4, h4⟩
  have hc0 : ((-(ce + t1 + t2 + t3 + t4) : ℤ) : ℝ) ≤ (f.g0 : ℝ) * (x 0 * (scale15Z : ℝ)) := by
    push_cast; linarith only [hscaled, ht1, ht2, ht3, ht4]
  have hc1 : ((-(ce + t0 + t2 + t3 + t4) : ℤ) : ℝ) ≤ (f.g1 : ℝ) * (x 1 * (scale15Z : ℝ)) := by
    push_cast; linarith only [hscaled, ht0, ht2, ht3, ht4]
  have hc2 : ((-(ce + t0 + t1 + t3 + t4) : ℤ) : ℝ) ≤ (f.g2 : ℝ) * (x 2 * (scale15Z : ℝ)) := by
    push_cast; linarith only [hscaled, ht0, ht1, ht3, ht4]
  have hc3 : ((-(ce + t0 + t1 + t2 + t4) : ℤ) : ℝ) ≤ (f.g3 : ℝ) * (x 3 * (scale15Z : ℝ)) := by
    push_cast; linarith only [hscaled, ht0, ht1, ht2, ht4]
  have hc4 : ((-(ce + t0 + t1 + t2 + t3) : ℤ) : ℝ) ≤ (f.g4 : ℝ) * (x 4 * (scale15Z : ℝ)) := by
    push_cast; linarith only [hscaled, ht0, ht1, ht2, ht3]
  have c0 := clip15_coord ⟨l0, h0⟩ hc0
  have c1 := clip15_coord ⟨l1, h1⟩ hc1
  have c2 := clip15_coord ⟨l2, h2⟩ hc2
  have c3 := clip15_coord ⟨l3, h3⟩ hc3
  have c4 := clip15_coord ⟨l4, h4⟩ hc4
  dsimp only [Admits15, clip15]
  exact ⟨c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2⟩

def projectRows15 (cs : List Form48) (b : Region15) : Region15 :=
  cs.foldl (fun acc f => clip15 f acc) b

private theorem projectRows15_safe {cs : List Form48} {b : Region15} {x : Fin 5 → ℝ}
    (hb : Admits15 b x) (rows : ∀ f ∈ cs, ∃ s : ℝ, F48Holds f x s ∧ 0 ≤ s) :
    Admits15 (projectRows15 cs b) x := by
  induction cs generalizing b with
  | nil => exact hb
  | cons f fs ih =>
    obtain ⟨s, hf, hs⟩ := rows f (by simp)
    exact ih (clip15_safe hb hf hs) (fun a m => rows a (by simp [m]))

def passes15 (cs : List Form48) (b : Region15) : ℕ → Region15
  | 0 => b
  | n + 1 => passes15 cs (projectRows15 cs b) n

theorem passes15_safe {cs : List Form48} {b : Region15} {x : Fin 5 → ℝ}
    (hb : Admits15 b x) (rows : ∀ f ∈ cs, ∃ s : ℝ, F48Holds f x s ∧ 0 ≤ s) (n : ℕ) :
    Admits15 (passes15 cs b n) x := by
  induction n generalizing b with
  | zero => exact hb
  | succ n ih => exact ih (projectRows15_safe hb rows)

def empty15 (b : Region15) : Bool :=
  b.hi0 < b.lo0 || b.hi1 < b.lo1 || b.hi2 < b.lo2 || b.hi3 < b.lo3 || b.hi4 < b.lo4

theorem empty15_excludes {b : Region15} {x : Fin 5 → ℝ} (h : Admits15 b x) (ok : empty15 b = true) :
    False := by
  rcases h with ⟨l0, h0, l1, h1, l2, h2, l3, h3, l4, h4⟩
  unfold empty15 at ok
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (((e0 | e1) | e2) | e3) | e4
  · exact absurd (by exact_mod_cast e0 : (b.hi0 : ℝ) < (b.lo0 : ℝ)) (not_lt_of_ge (l0.trans h0))
  · exact absurd (by exact_mod_cast e1 : (b.hi1 : ℝ) < (b.lo1 : ℝ)) (not_lt_of_ge (l1.trans h1))
  · exact absurd (by exact_mod_cast e2 : (b.hi2 : ℝ) < (b.lo2 : ℝ)) (not_lt_of_ge (l2.trans h2))
  · exact absurd (by exact_mod_cast e3 : (b.hi3 : ℝ) < (b.lo3 : ℝ)) (not_lt_of_ge (l3.trans h3))
  · exact absurd (by exact_mod_cast e4 : (b.hi4 : ℝ) < (b.lo4 : ℝ)) (not_lt_of_ge (l4.trans h4))

def Region15.toRegion (b : Region15) : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Region :=
  ⟨Vector.ofFn (fun i : Fin 5 => match i.val with
    | 0 => (b.lo0 : ℚ) / (scale15Z : ℚ)
    | 1 => (b.lo1 : ℚ) / (scale15Z : ℚ)
    | 2 => (b.lo2 : ℚ) / (scale15Z : ℚ)
    | 3 => (b.lo3 : ℚ) / (scale15Z : ℚ)
    | _ => (b.lo4 : ℚ) / (scale15Z : ℚ)),
   Vector.ofFn (fun i : Fin 5 => match i.val with
    | 0 => (b.hi0 : ℚ) / (scale15Z : ℚ)
    | 1 => (b.hi1 : ℚ) / (scale15Z : ℚ)
    | 2 => (b.hi2 : ℚ) / (scale15Z : ℚ)
    | 3 => (b.hi3 : ℚ) / (scale15Z : ℚ)
    | _ => (b.hi4 : ℚ) / (scale15Z : ℚ))⟩

private theorem Admits15_toRegion {b : Region15} {x : Fin 5 → ℝ} (hb : Admits15 b x) :
    DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Admits b.toRegion x := by
  have hS : (0 : ℝ) < (scale15Z : ℝ) := by norm_num [scale15Z]
  rcases hb with ⟨l0, h0, l1, h1, l2, h2, l3, h3, l4, h4⟩
  intro j
  fin_cases j <;> simp only [Region15.toRegion, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.get_ofFn] <;> push_cast <;>
    exact ⟨(div_le_iff₀ hS).mpr (by first | exact l0 | exact l1 | exact l2 | exact l3 | exact l4),
      (le_div_iff₀ hS).mpr (by first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)⟩

def fromNormal15 (B : FaceBox) (b : Region15) : FaceBox :=
  let span (i : Fin 5) : Bounds :=
    let A := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes B).get i
    let biLo := match i.val with | 0 => b.lo0 | 1 => b.lo1 | 2 => b.lo2 | 3 => b.lo3 | _ => b.lo4
    let biHi := match i.val with | 0 => b.hi0 | 1 => b.hi1 | 2 => b.hi2 | 3 => b.hi3 | _ => b.hi4
    if biLo ≤ -scale15Z && scale15Z ≤ biHi then A
    else
      let lo := max A.lo (line A + width A * ((biLo : ℚ) / (scale15Z : ℚ)))
      let hi := min A.hi (line A + width A * ((biHi : ℚ) / (scale15Z : ℚ)))
      let w := hi - lo
      if w ≤ 0 then ⟨lo, hi⟩
      else
        let shift := min 48 (max 18 (Nat.log2 w.den + 20 - Nat.log2 (max 1 w.num.natAbs)))
        let S : ℕ := Nat.shiftLeft 1 shift
        ⟨roundQ S lo, roundQ S hi + (1 : ℚ) / (S : ℚ)⟩
  ⟨span 0, span 1, span 2, span 3, span 4⟩

theorem fromNormal15_sound {B : FaceBox} {t : Vars} {b : Region15}
    (h : Inside B t) (adm : Admits15 b (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t)) : Inside (fromNormal15 B b) t := by
  have hc := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.physical_contraction h (Admits15_toRegion adm)
  have hslot (i : Fin 5) : Contains ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes (fromNormal15 B b)).get i) ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates t).get i) := by
    have hi0 : Contains ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.fromNormal B b.toRegion)).get i) ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates t).get i) := by
      rcases hc with ⟨a0, a1, a2, a3, a4⟩
      fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4
    have horig : Contains ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes B).get i) ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates t).get i) := by
      rcases h with ⟨h', a', b', u', v'⟩
      fin_cases i <;> first | exact h' | exact a' | exact b' | exact u' | exact v'
    let A := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes B).get i
    let biLo := match i.val with | 0 => b.lo0 | 1 => b.lo1 | 2 => b.lo2 | 3 => b.lo3 | _ => b.lo4
    let biHi := match i.val with | 0 => b.hi0 | 1 => b.hi1 | 2 => b.hi2 | 3 => b.hi3 | _ => b.hi4
    let lo := max A.lo (line A + width A * ((biLo : ℚ) / (scale15Z : ℚ)))
    let hi := min A.hi (line A + width A * ((biHi : ℚ) / (scale15Z : ℚ)))
    have hi1 : Contains ⟨lo, hi⟩ ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates t).get i) := by
      fin_cases i <;>
        (simp only [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.fromNormal, Region15.toRegion, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.get_ofFn] at hi0
         dsimp only [lo, hi, biLo, biHi, A]
         exact hi0)
    have hsp : Contains (if biLo ≤ -scale15Z && scale15Z ≤ biHi then A else
        if hi - lo ≤ 0 then ⟨lo, hi⟩ else
        let shift := min 48 (max 18 (Nat.log2 (hi - lo).den + 20 - Nat.log2 (max 1 (hi - lo).num.natAbs)))
        let S : ℕ := Nat.shiftLeft 1 shift
        ⟨roundQ S lo, roundQ S hi + (1 : ℚ) / (S : ℚ)⟩) ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates t).get i) := by
      split_ifs with hfull hw
      · exact horig
      · exact hi1
      · set shift := min 48 (max 18 (Nat.log2 (hi - lo).den + 20 - Nat.log2 (max 1 (hi - lo).num.natAbs)))
        set S : ℕ := Nat.shiftLeft 1 shift
        have hS : 0 < S := by
          dsimp [S]; rw [Nat.shiftLeft_eq]; positivity
        have h1 := (roundQ_bounds hS lo).1
        have h2 := (roundQ_bounds hS hi).2
        exact ⟨(by exact_mod_cast h1 : (roundQ S lo : ℝ) ≤ lo).trans hi1.1,
          hi1.2.trans (by exact_mod_cast h2 : (hi : ℝ) ≤ ((roundQ S hi + (1 : ℚ) / (S : ℚ) : ℚ) : ℝ))⟩
    fin_cases i <;> exact hsp
  exact ⟨hslot 0, hslot 1, hslot 2, hslot 3, hslot 4⟩

def fitFast (income : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form) (rows : Vector DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Form 5) : ℕ → Vector ℚ 5
  | 0 => Vector.replicate 5 0
  | n + 1 => Id.run do
    let s := fitFast income rows n
    let base := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub income (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sumForms (Vector.ofFn (fun i => DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.times (s.get i) (rows.get i))))
    let mut bestScore := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lower base
    let mut bestS := s
    for i in List.finRange 5 do
      let ri := rows.get i
      for j in List.finRange 5 do
        let g := ri.grad.get j
        if g ≠ 0 then
          let raw := base.grad.get j / g
          if 0 < raw then
            let delta := roundQ scale30 raw
            if 0 < delta then
              let candScore := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.lower (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.sub base (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.times delta ri))
              if bestScore < candScore then
                bestScore := candScore
                bestS := Vector.ofFn (fun k => if k == i then s.get k + delta else s.get k)
    return bestS

def supportsRawFastAux (rawFn : ℕ → ℕ) (L : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.Line) : ℕ → ℕ → Bool
  | _, 0 => true
  | i, f + 1 =>
    let bin : ℤ := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ)
    let mi : ℤ := (rawFn i : ℤ)
    let kj := if 0 ≤ L.slope then i else i + 1
    if mi ≤ L.peak && mi * bin ≤ L.slope * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.knot kj : ℤ) + L.intercept * bin then
      supportsRawFastAux rawFn L (i + 1) f
    else false

def supportsRawFast (rawFn : ℕ → ℕ) (L : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.Line) (B : Bounds) : Bool :=
  decide (L.first ≤ L.last ∧ L.last < 2048 ∧
    DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.point L.first ≤ B.lo ∧ B.hi ≤ DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.point (L.last + 1)) &&
  supportsRawFastAux rawFn L L.first (L.last + 1 - L.first)

private theorem supportsRawFastAux_eq (rawFn : ℕ → ℕ) (L : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.Line) (i f : ℕ) :
    supportsRawFastAux rawFn L i f =
      ((List.range f).map (i + ·)).all (fun j =>
        let mass := fun idx => (rawFn idx : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ)
        decide (mass j ≤ DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.ceiling L ∧
          mass j ≤ DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.rate L * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.point (if 0 ≤ L.slope then j else j + 1) +
            DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.constant L)) := by
  induction f generalizing i with
  | zero => simp [supportsRawFastAux]
  | succ f ih =>
    have hb : (0 : ℚ) < (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ) := by norm_num [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary]
    have hb2 : (0 : ℚ) < (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ) ^ 2 := sq_pos_of_pos hb
    have h1 : (rawFn i : ℤ) ≤ L.peak ↔
        (rawFn i : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ) ≤ DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.ceiling L := by
      unfold DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.ceiling
      rw [div_le_div_iff₀ hb hb]
      have hq : ((rawFn i : ℤ) : ℚ) ≤ (L.peak : ℚ) ↔
          ((rawFn i : ℤ) : ℚ) * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ) ≤ (L.peak : ℚ) * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ) :=
        ⟨fun h => mul_le_mul_of_nonneg_right h hb.le, fun h => le_of_mul_le_mul_right h hb⟩
      exact_mod_cast hq
    have h2 : (rawFn i : ℤ) * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ) ≤
        L.slope * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.knot (if 0 ≤ L.slope then i else i + 1) : ℤ) +
          L.intercept * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ) ↔
        (rawFn i : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ) ≤
          DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.rate L * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.point (if 0 ≤ L.slope then i else i + 1) +
            DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.constant L := by
      unfold DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.rate DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.point DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.constant
      have hLHS : ((rawFn i : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ)) =
          (((rawFn i : ℤ) * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ) : ℤ) : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ) ^ 2 := by
        push_cast; field_simp
      have hRHS : (L.slope : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ) *
            ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.knot (if 0 ≤ L.slope then i else i + 1) : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ)) +
            (L.intercept : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ) =
          (((L.slope * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.knot (if 0 ≤ L.slope then i else i + 1) : ℤ) +
            L.intercept * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ) : ℤ) : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ) ^ 2) := by
        push_cast; field_simp
      rw [hLHS, hRHS, div_le_div_iff₀ hb2 hb2, mul_le_mul_iff_left₀ hb2]
      exact (Int.cast_le (R := ℚ)).symm
    have hmap : ((List.range (f + 1)).map (i + ·)) = i :: ((List.range f).map (i + 1 + ·)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
    rw [hmap, List.all_cons]
    simp only [supportsRawFastAux]
    by_cases hc : ((rawFn i : ℤ) ≤ L.peak &&
        (rawFn i : ℤ) * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ) ≤
          L.slope * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.knot (if 0 ≤ L.slope then i else i + 1) : ℤ) +
            L.intercept * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ)) = true
    · obtain ⟨ha1, ha2⟩ := Bool.and_eq_true_iff.mp hc
      have hdc : decide ((rawFn i : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ) ≤ DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.ceiling L ∧
          (rawFn i : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ) ≤
            DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.rate L * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.point (if 0 ≤ L.slope then i else i + 1) +
              DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.constant L) = true :=
        decide_eq_true ⟨h1.mp (of_decide_eq_true ha1), h2.mp (of_decide_eq_true ha2)⟩
      have hcond : (decide ((rawFn i : ℤ) ≤ L.peak) &&
          decide ((rawFn i : ℤ) * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ) ≤
            L.slope * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.knot (if 0 ≤ L.slope then i else i + 1) : ℤ) +
              L.intercept * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ))) = true := by
        exact Bool.and_eq_true_iff.mpr ⟨ha1, ha2⟩
      simp only [hcond, ite_true, hdc, Bool.true_and, ih (i + 1)]
    · have hdc : decide ((rawFn i : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ) ≤ DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.ceiling L ∧
          (rawFn i : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ) ≤
            DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.rate L * DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.point (if 0 ≤ L.slope then i else i + 1) +
              DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.constant L) = false := by
        by_contra hne
        have htrue := Bool.eq_true_of_not_eq_false hne
        obtain ⟨hb1, hb2⟩ := of_decide_eq_true htrue
        exact hc (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (h1.mpr hb1), decide_eq_true (h2.mpr hb2)⟩)
      have hcond : (decide ((rawFn i : ℤ) ≤ L.peak) &&
          decide ((rawFn i : ℤ) * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ) ≤
            L.slope * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.knot (if 0 ≤ L.slope then i else i + 1) : ℤ) +
              L.intercept * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ))) = false := by
        exact Bool.eq_false_iff.mpr fun h => hc (by simpa [decide_eq_true_eq] using h)
      simp only [hcond, Bool.false_eq_true, ite_false, hdc, Bool.false_and]

theorem supportsRawFast_eq (rawFn : ℕ → ℕ) (L : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.Line) (B : Bounds) :
    supportsRawFast rawFn L B =
      DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.supportsFor (fun i => (rawFn i : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ)) L B := by
  unfold supportsRawFast DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.supportsFor DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.intervals
  rw [supportsRawFastAux_eq]

/-! ### Outward contraction rounding -/

def fromNormalFast (B : FaceBox) (b : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Region) : FaceBox :=
  let span (i : Fin 5) : Bounds :=
    let A := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes B).get i
    let lo := max A.lo (line A + width A * b.lo.get i)
    let hi := min A.hi (line A + width A * b.hi.get i)
    let w := hi - lo
    if w ≤ 0 then ⟨lo, hi⟩
    else
      let shift := min 48 (max 18 (Nat.log2 w.den + 20 - Nat.log2 (max 1 w.num.natAbs)))
      let S : ℕ := Nat.shiftLeft 1 shift
      ⟨roundQ S lo, roundQ S hi + (1 : ℚ) / (S : ℚ)⟩
  ⟨span 0, span 1, span 2, span 3, span 4⟩

theorem fromNormalFast_sound {B : FaceBox} {t : Vars} {b : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Region}
    (h : Inside B t) (adm : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.Admits b (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.normalized B t)) : Inside (fromNormalFast B b) t := by
  have hc := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.physical_contraction h adm
  have hslot (i : Fin 5) : Contains ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes (fromNormalFast B b)).get i) ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates t).get i) := by
    have hi0 : Contains ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.fromNormal B b)).get i) ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates t).get i) := by
      rcases hc with ⟨a0, a1, a2, a3, a4⟩
      fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4
    let A := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.boxes B).get i
    let lo := max A.lo (line A + width A * b.lo.get i)
    let hi := min A.hi (line A + width A * b.hi.get i)
    have hi1 : Contains ⟨lo, hi⟩ ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates t).get i) := by
      fin_cases i <;> exact hi0
    have hsp : Contains (if hi - lo ≤ 0 then ⟨lo, hi⟩ else
        let shift := min 48 (max 18 (Nat.log2 (hi - lo).den + 20 - Nat.log2 (max 1 (hi - lo).num.natAbs)))
        let S : ℕ := Nat.shiftLeft 1 shift
        ⟨roundQ S lo, roundQ S hi + (1 : ℚ) / (S : ℚ)⟩) ((DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.coordinates t).get i) := by
      split_ifs with hw
      · exact hi1
      · set shift := min 48 (max 18 (Nat.log2 (hi - lo).den + 20 - Nat.log2 (max 1 (hi - lo).num.natAbs)))
        set S : ℕ := Nat.shiftLeft 1 shift
        have hS : 0 < S := by
          dsimp [S]; rw [Nat.shiftLeft_eq]; positivity
        have h1 := (roundQ_bounds hS lo).1
        have h2 := (roundQ_bounds hS hi).2
        exact ⟨(by exact_mod_cast h1 : (roundQ S lo : ℝ) ≤ lo).trans hi1.1,
          hi1.2.trans (by exact_mod_cast h2 : (hi : ℝ) ≤ ((roundQ S hi + (1 : ℚ) / (S : ℚ) : ℚ) : ℝ))⟩
    fin_cases i <;> exact hsp
  exact ⟨hslot 0, hslot 1, hslot 2, hslot 3, hslot 4⟩

/-! ### Precomputed array support tables for OriginalLine / AdvanceLine -/

def origRawArr : Array ℕ := (Array.range 2048).map DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.raw
def advCapArr : Array ℕ := (Array.range 2048).map DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.AdvanceLine.capRaw
def knotArr : Array ℕ := (Array.range 2049).map DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.knot
def pointArr : Array ℚ := (Array.range 2049).map DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.point

private theorem origRawArr_size : origRawArr.size = 2048 := by simp [origRawArr]
private theorem advCapArr_size : advCapArr.size = 2048 := by simp [advCapArr]
private theorem knotArr_size : knotArr.size = 2049 := by simp [knotArr]
private theorem pointArr_size : pointArr.size = 2049 := by simp [pointArr]

private theorem origRawArr_get {i : ℕ} (hi : i < 2048) : origRawArr[i]! = DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.raw i := by
  have h1 : i < origRawArr.size := by simpa [origRawArr_size] using hi
  rw [getElem!_pos _ i h1]
  simp only [origRawArr, Array.getElem_map, Array.getElem_range]

private theorem advCapArr_get {i : ℕ} (hi : i < 2048) : advCapArr[i]! = DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.AdvanceLine.capRaw i := by
  have h1 : i < advCapArr.size := by simpa [advCapArr_size] using hi
  rw [getElem!_pos _ i h1]
  simp only [advCapArr, Array.getElem_map, Array.getElem_range]

private theorem knotArr_get {i : ℕ} (hi : i < 2049) : knotArr[i]! = DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.knot i := by
  have h1 : i < knotArr.size := by simpa [knotArr_size] using hi
  rw [getElem!_pos _ i h1]
  simp only [knotArr, Array.getElem_map, Array.getElem_range]

private theorem pointArr_get {i : ℕ} (hi : i < 2049) : pointArr[i]! = DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.point i := by
  have h1 : i < pointArr.size := by simpa [pointArr_size] using hi
  rw [getElem!_pos _ i h1]
  simp only [pointArr, Array.getElem_map, Array.getElem_range]

def searchArr (x : ℚ) (strict : Bool) (lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | n + 1 =>
    let j := (lo + hi + 1) / 2
    if (if strict then pointArr[j]! < x else pointArr[j]! ≤ x) then
      searchArr x strict j hi n
    else searchArr x strict lo (j - 1) n

def foldArrAux (arr : Array ℕ) (s : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ × ℤ
  | _, 0, mI, mP => (mI, mP)
  | i, f + 1, mI, mP =>
    let mi : ℤ := (arr[i]! : ℤ)
    let kj := if 0 ≤ s then i else i + 1
    let lin := (s * (knotArr[kj]! : ℤ)) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ)
    foldArrAux arr s (i + 1) f (max mI (mi - lin)) (max mP mi)

def supportArr (arr : Array ℕ) (B : Bounds) : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.Line :=
  let a := searchArr B.lo false 0 2047 11
  let b := max a (searchArr B.hi true 0 2047 11)
  let s := if a < b then ((arr[b]! : ℤ) - (arr[a]! : ℤ)) * (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ) /
      ((knotArr[b]! : ℤ) - (knotArr[a]! : ℤ)) else 0
  let ma := (arr[a]! : ℤ)
  let kj0 := if 0 ≤ s then a else a + 1
  let lin0 := (s * (knotArr[kj0]! : ℤ)) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ)
  let (ic, pk) := foldArrAux arr s a (b + 1 - a) (ma - lin0) ma
  ⟨a, b, s, ic, pk⟩

def supportsRawArrAux (arr : Array ℕ) (L : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.Line) : ℕ → ℕ → Bool
  | _, 0 => true
  | i, f + 1 =>
    let bin : ℤ := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℤ)
    let mi : ℤ := (arr[i]! : ℤ)
    let kj := if 0 ≤ L.slope then i else i + 1
    if mi ≤ L.peak && mi * bin ≤ L.slope * (knotArr[kj]! : ℤ) + L.intercept * bin then
      supportsRawArrAux arr L (i + 1) f
    else false

def supportsRawArr (arr : Array ℕ) (L : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.Line) (B : Bounds) : Bool :=
  decide (L.first ≤ L.last ∧ L.last < 2048 ∧
    pointArr[L.first]! ≤ B.lo ∧ B.hi ≤ pointArr[L.last + 1]!) &&
  supportsRawArrAux arr L L.first (L.last + 1 - L.first)

private theorem supportsRawArrAux_eq (arr : Array ℕ) (rawFn : ℕ → ℕ)
    (harr : ∀ j < 2048, arr[j]! = rawFn j) (L : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.Line) :
    ∀ i f, i + f ≤ 2048 → supportsRawArrAux arr L i f = supportsRawFastAux rawFn L i f := by
  intro i f hbd
  induction f generalizing i with
  | zero => rfl
  | succ f ih =>
    have hi : i < 2048 := by omega
    have hkj : (if 0 ≤ L.slope then i else i + 1) < 2049 := by split_ifs <;> omega
    have ih' := ih (i + 1) (by omega)
    have hknot : knotArr[if 0 ≤ L.slope then i else i + 1]! = DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.knot (if 0 ≤ L.slope then i else i + 1) :=
      knotArr_get hkj
    unfold supportsRawArrAux supportsRawFastAux
    dsimp only
    rw [harr i hi, hknot, ih']

theorem supportsRawArr_eq (arr : Array ℕ) (rawFn : ℕ → ℕ)
    (harr : ∀ j < 2048, arr[j]! = rawFn j) (L : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.Line) (B : Bounds) :
    supportsRawArr arr L B = DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.supportsFor (fun i => (rawFn i : ℚ) / (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.binary : ℚ)) L B := by
  unfold supportsRawArr
  by_cases hR : L.first ≤ L.last ∧ L.last < 2048 ∧
      pointArr[L.first]! ≤ B.lo ∧ B.hi ≤ pointArr[L.last + 1]!
  · have h1 : L.first < 2049 := by omega
    have h2 : L.last + 1 < 2049 := by omega
    have hR' : L.first ≤ L.last ∧ L.last < 2048 ∧
        DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.point L.first ≤ B.lo ∧ B.hi ≤ DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.point (L.last + 1) := by
      simpa only [pointArr_get h1, pointArr_get h2] using hR
    have hAux := supportsRawArrAux_eq arr rawFn harr L L.first (L.last + 1 - L.first) (by omega)
    rw [← supportsRawFast_eq rawFn L B]
    unfold supportsRawFast
    rw [decide_eq_true hR, decide_eq_true hR', Bool.true_and, Bool.true_and, hAux]
  · have hF : ¬(L.first ≤ L.last ∧ L.last < 2048 ∧
        DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.point L.first ≤ B.lo ∧ B.hi ≤ DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.point (L.last + 1)) := by
      intro h
      apply hR
      have h1 : L.first < 2049 := by omega
      have h2 : L.last + 1 < 2049 := by omega
      simpa only [pointArr_get h1, pointArr_get h2] using h
    rw [← supportsRawFast_eq rawFn L B]
    unfold supportsRawFast
    simp [decide_eq_false hR, decide_eq_false hF]

theorem supportsRawArr_orig_sound {L : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.Line} {B : Bounds}
    (h : supportsRawArr origRawArr L B = true) : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.supports L B = true := by
  have eq := supportsRawArr_eq origRawArr DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.raw (fun j hj => origRawArr_get hj) L B
  exact eq.symm.trans h

theorem supportsRawArr_adv_sound {L : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.Line} {B : Bounds}
    (h : supportsRawArr advCapArr L B = true) : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.supportsFor DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.AdvanceLine.angleMass L B = true := by
  have eq := supportsRawArr_eq advCapArr DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.AdvanceLine.capRaw (fun j hj => advCapArr_get hj) L B
  exact eq.symm.trans h

/-! ### Fast table-assisted arccos oracle & verified checker -/

def cosHi60FromKD (k : ℕ) (d0 : ℤ) : ℤ :=
  let S : ℤ := (scale60 : ℤ)
  let d2 := d0 * d0 / S
  let d3 := d2 * d0 / S
  let d4 := d2 * d2 / S
  let d5 := d4 * d0 / S
  let c4 := S - d2 / 2 + d4 / 24
  let s5 := d0 - d3 / 6 + d5 / 120
  let (cK, sK) := trig256[k]!
  cK * c4 - sK * s5 + 16 * S

def cosHiFast60 (u : ℚ) : ℤ :=
  let k := min 405 (((2 * u.num * 256 + (u.den : ℤ)) / (2 * (u.den : ℤ))).toNat)
  let δ := u - ((k : ℤ) : ℚ) / 256
  cosHi60FromKD k (δ.num * (scale60 : ℤ) / (δ.den : ℤ))

def cosHi40 (u40 : ℤ) : ℤ :=
  let k := min 405 (((u40 + (2 ^ 31 : ℤ)) / (2 ^ 32 : ℤ)).toNat)
  cosHi60FromKD k ((u40 - (k : ℤ) * (2 ^ 32 : ℤ)) * scale20Z)

def acosCheck40Num (cNum cDen u40 : ℤ) : Bool :=
  if cDen ≤ cNum then decide (0 ≤ u40)
  else if u40 < 0 || 8 * scale40Z / 5 < u40 then false
  else
    let k := min 405 (((u40 + (2 ^ 31 : ℤ)) / (2 ^ 32 : ℤ)).toNat)
    let rem := u40 - (k : ℤ) * (2 ^ 32 : ℤ)
    decide (-(2 ^ 31 : ℤ) ≤ rem ∧ rem ≤ (2 ^ 31 : ℤ)) &&
    decide (cosHi40 u40 * cDen ≤ cNum * ((scale60 : ℤ) * (scale60 : ℤ)))

def acosCheckFast (c u : ℚ) : Bool :=
  if 1 ≤ c then decide (0 ≤ u)
  else if u < 0 || 8 / 5 < u then false
  else
    let k := min 405 (((2 * u.num * 256 + (u.den : ℤ)) / (2 * (u.den : ℤ))).toNat)
    let δ := u - ((k : ℤ) : ℚ) / 256
    decide (-(1 / 512) ≤ δ ∧ δ ≤ 1 / 512) &&
    decide (cosHi60FromKD k (δ.num * (scale60 : ℤ) / (δ.den : ℤ)) * (c.den : ℤ) ≤
      c.num * ((scale60 : ℤ) * (scale60 : ℤ)))

private theorem trigTaylor_combine_bound (θ : ℝ) (δ : ℚ) (hδR : |(δ : ℝ)| ≤ 1 / 512)
    (cK sK S : ℤ) (hS0 : 0 < S) (hSinv : (S : ℝ) = 2 ^ 60) (hScale : (scale60 : ℝ) = (S : ℝ))
    (hcK_err : |Real.cos θ - (cK : ℝ) / (S : ℝ)| ≤ 2 / (S : ℝ))
    (hsK_err : |Real.sin θ - (sK : ℝ) / (S : ℝ)| ≤ 2 / (S : ℝ)) :
    let d0 : ℤ := δ.num * S / (δ.den : ℤ)
    let d2 : ℤ := d0 * d0 / S
    let d3 : ℤ := d2 * d0 / S
    let d4 : ℤ := d2 * d2 / S
    let d5 : ℤ := d4 * d0 / S
    let c4 : ℤ := S - d2 / 2 + d4 / 24
    let s5 : ℤ := d0 - d3 / 6 + d5 / 120
    Real.cos (θ + (δ : ℝ)) ≤ (((cK * c4 - sK * s5 + 16 * S : ℤ) : ℝ) / ((S * S : ℤ) : ℝ)) := by
  intro d0 d2 d3 d4 d5 c4 s5
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS0
  have hcK_abs : |(cK : ℝ) / (S : ℝ)| ≤ 1 + 2 / (S : ℝ) := by
    have h1 := Real.abs_cos_le_one θ
    have h2 := abs_sub_abs_le_abs_sub ((cK : ℝ) / (S : ℝ)) (Real.cos θ)
    rw [abs_sub_comm] at h2
    linarith [hcK_err]
  have hsK_abs : |(sK : ℝ) / (S : ℝ)| ≤ 1 + 2 / (S : ℝ) := by
    have h1 := Real.abs_sin_le_one θ
    have h2 := abs_sub_abs_le_abs_sub ((sK : ℝ) / (S : ℝ)) (Real.sin θ)
    rw [abs_sub_comm] at h2
    linarith [hsK_err]
  have hdd : (0 : ℤ) < (δ.den : ℤ) := by exact_mod_cast δ.den_pos
  have hd0_err : |(d0 : ℝ) / (S : ℝ) - (δ : ℝ)| ≤ 1 / (S : ℝ) := by
    have hdiv := ediv_abs_le (δ.num * S) hdd
    have heq : ((δ.num * S : ℤ) : ℝ) / (δ.den : ℝ) / (S : ℝ) = (δ : ℝ) := by
      have hnd : ((δ.num : ℝ) / (δ.den : ℝ)) = (δ : ℝ) := by
        simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
          congrArg (Rat.cast : ℚ → ℝ) δ.num_div_den
      push_cast
      rw [div_div, mul_comm (δ.den : ℝ) (S : ℝ), ← div_div, mul_div_assoc, div_self hSR.ne',
        mul_one]
      exact hnd
    have hsub : (d0 : ℝ) / (S : ℝ) - (δ : ℝ) = ((d0 : ℝ) - ((δ.num * S : ℤ) : ℝ) / (δ.den : ℝ)) / (S : ℝ) := by
      rw [sub_div, heq]
    rw [hsub, abs_div, abs_of_pos hSR]
    exact div_le_div_of_nonneg_right (by simpa [d0] using hdiv) hSR.le
  set r0 : ℝ := (d0 : ℝ) / (S : ℝ)
  have hr0_abs : |r0| ≤ 1 / 512 + 1 / (S : ℝ) := by
    have := abs_sub_abs_le_abs_sub r0 (δ : ℝ)
    linarith [hδR, hd0_err]
  have hr0_bd : |r0| ≤ 1 / 500 := by
    have hSbig : 1 / (S : ℝ) ≤ 1 / 500 - 1 / 512 := by
      rw [hSinv]; norm_num
    linarith
  have hd2_err : |(d2 : ℝ) / (S : ℝ) - r0 ^ 2| ≤ 1 / (S : ℝ) := by
    have hdiv := ediv_abs_le (d0 * d0) hS0
    have heq : ((d0 * d0 : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = r0 ^ 2 := by
      dsimp [r0]; push_cast; ring
    have hsub : (d2 : ℝ) / (S : ℝ) - r0 ^ 2 = ((d2 : ℝ) - ((d0 * d0 : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by
      rw [sub_div, heq]
    rw [hsub, abs_div, abs_of_pos hSR]
    exact div_le_div_of_nonneg_right hdiv hSR.le
  have hd2_abs : |(d2 : ℝ) / (S : ℝ)| ≤ (1 / 500) ^ 2 + 1 / (S : ℝ) := by
    have h1 := abs_sub_abs_le_abs_sub ((d2 : ℝ) / (S : ℝ)) (r0 ^ 2)
    have h2 : |r0 ^ 2| ≤ (1 / 500) ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hr0_bd 2
    linarith [hd2_err]
  have hd3_err : |(d3 : ℝ) / (S : ℝ) - r0 ^ 3| ≤ 2 / (S : ℝ) := by
    have hdiv := ediv_abs_le (d2 * d0) hS0
    have h1 : |(d3 : ℝ) / (S : ℝ) - ((d2 : ℝ) / (S : ℝ)) * r0| ≤ 1 / (S : ℝ) := by
      have heq : ((d2 * d0 : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = ((d2 : ℝ) / (S : ℝ)) * r0 := by
        dsimp [r0]; push_cast; ring
      have hsub : (d3 : ℝ) / (S : ℝ) - ((d2 : ℝ) / (S : ℝ)) * r0 =
          ((d3 : ℝ) - ((d2 * d0 : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by rw [sub_div, heq]
      rw [hsub, abs_div, abs_of_pos hSR]
      exact div_le_div_of_nonneg_right hdiv hSR.le
    have h2 : |((d2 : ℝ) / (S : ℝ)) * r0 - r0 ^ 3| ≤ 1 / (S : ℝ) := by
      rw [show ((d2 : ℝ) / (S : ℝ)) * r0 - r0 ^ 3 = ((d2 : ℝ) / (S : ℝ) - r0 ^ 2) * r0 by ring, abs_mul]
      calc
        _ ≤ (1 / (S : ℝ)) * (1 / 500) := mul_le_mul hd2_err hr0_bd (abs_nonneg _) (by positivity)
        _ ≤ 1 / (S : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (S : ℝ) by positivity]
    calc
      |(d3 : ℝ) / (S : ℝ) - r0 ^ 3|
        = |((d3 : ℝ) / (S : ℝ) - ((d2 : ℝ) / (S : ℝ)) * r0) + (((d2 : ℝ) / (S : ℝ)) * r0 - r0 ^ 3)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 / (S : ℝ) + 1 / (S : ℝ) := add_le_add h1 h2
      _ = 2 / (S : ℝ) := by ring
  have hd4_err : |(d4 : ℝ) / (S : ℝ) - r0 ^ 4| ≤ 2 / (S : ℝ) := by
    have hdiv := ediv_abs_le (d2 * d2) hS0
    have h1 : |(d4 : ℝ) / (S : ℝ) - ((d2 : ℝ) / (S : ℝ)) ^ 2| ≤ 1 / (S : ℝ) := by
      have heq : ((d2 * d2 : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = ((d2 : ℝ) / (S : ℝ)) ^ 2 := by push_cast; ring
      have hsub : (d4 : ℝ) / (S : ℝ) - ((d2 : ℝ) / (S : ℝ)) ^ 2 =
          ((d4 : ℝ) - ((d2 * d2 : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by rw [sub_div, heq]
      rw [hsub, abs_div, abs_of_pos hSR]
      exact div_le_div_of_nonneg_right hdiv hSR.le
    have h2 : |((d2 : ℝ) / (S : ℝ)) ^ 2 - r0 ^ 4| ≤ 1 / (S : ℝ) := by
      rw [show ((d2 : ℝ) / (S : ℝ)) ^ 2 - r0 ^ 4 = ((d2 : ℝ) / (S : ℝ) - r0 ^ 2) * ((d2 : ℝ) / (S : ℝ) + r0 ^ 2) by ring, abs_mul]
      have hsum : |(d2 : ℝ) / (S : ℝ) + r0 ^ 2| ≤ 1 := by
        have ha := abs_add_le ((d2 : ℝ) / (S : ℝ)) (r0 ^ 2)
        have hr2 : |r0 ^ 2| ≤ (1 / 500) ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hr0_bd 2
        have hS1 : 1 / (S : ℝ) ≤ 1 / 2 := by rw [hSinv]; norm_num
        have hd2_abs' : |(d2 : ℝ) / (S : ℝ)| ≤ (1 / 500) ^ 2 + 1 / (S : ℝ) := by
          have := abs_sub_abs_le_abs_sub ((d2 : ℝ) / (S : ℝ)) (r0 ^ 2)
          linarith [hd2_err]
        linarith
      calc
        _ ≤ (1 / (S : ℝ)) * 1 := mul_le_mul hd2_err hsum (abs_nonneg _) (by positivity)
        _ = 1 / (S : ℝ) := mul_one _
    calc
      |(d4 : ℝ) / (S : ℝ) - r0 ^ 4|
        = |((d4 : ℝ) / (S : ℝ) - ((d2 : ℝ) / (S : ℝ)) ^ 2) + (((d2 : ℝ) / (S : ℝ)) ^ 2 - r0 ^ 4)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 / (S : ℝ) + 1 / (S : ℝ) := add_le_add h1 h2
      _ = 2 / (S : ℝ) := by ring
  have hd5_err : |(d5 : ℝ) / (S : ℝ) - r0 ^ 5| ≤ 2 / (S : ℝ) := by
    have hdiv := ediv_abs_le (d4 * d0) hS0
    have h1 : |(d5 : ℝ) / (S : ℝ) - ((d4 : ℝ) / (S : ℝ)) * r0| ≤ 1 / (S : ℝ) := by
      have heq : ((d4 * d0 : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) = ((d4 : ℝ) / (S : ℝ)) * r0 := by
        dsimp [r0]; push_cast; ring
      have hsub : (d5 : ℝ) / (S : ℝ) - ((d4 : ℝ) / (S : ℝ)) * r0 =
          ((d5 : ℝ) - ((d4 * d0 : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by rw [sub_div, heq]
      rw [hsub, abs_div, abs_of_pos hSR]
      exact div_le_div_of_nonneg_right hdiv hSR.le
    have h2 : |((d4 : ℝ) / (S : ℝ)) * r0 - r0 ^ 5| ≤ 1 / (S : ℝ) := by
      rw [show ((d4 : ℝ) / (S : ℝ)) * r0 - r0 ^ 5 = ((d4 : ℝ) / (S : ℝ) - r0 ^ 4) * r0 by ring, abs_mul]
      calc
        _ ≤ (2 / (S : ℝ)) * (1 / 500) := mul_le_mul hd4_err hr0_bd (abs_nonneg _) (by positivity)
        _ = (1 / 250 : ℝ) * (1 / (S : ℝ)) := by ring
        _ ≤ 1 * (1 / (S : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 1 / (S : ℝ) := one_mul _
    calc
      |(d5 : ℝ) / (S : ℝ) - r0 ^ 5|
        = |((d5 : ℝ) / (S : ℝ) - ((d4 : ℝ) / (S : ℝ)) * r0) + (((d4 : ℝ) / (S : ℝ)) * r0 - r0 ^ 5)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 / (S : ℝ) + 1 / (S : ℝ) := add_le_add h1 h2
      _ = 2 / (S : ℝ) := by ring
  have hc4_diff : |cos4R (δ : ℝ) - cos4R r0| ≤ 1 / (S : ℝ) := by
    have heq : cos4R (δ : ℝ) - cos4R r0 =
        ((δ : ℝ) - r0) * (-((δ : ℝ) + r0) / 2 + ((δ : ℝ) ^ 3 + (δ : ℝ) ^ 2 * r0 + (δ : ℝ) * r0 ^ 2 + r0 ^ 3) / 24) := by
      dsimp [cos4R]; ring
    rw [heq, abs_mul]
    have hd500 : |(δ : ℝ)| ≤ 1 / 500 := hδR.trans (by norm_num)
    have hf : |-((δ : ℝ) + r0) / 2 + ((δ : ℝ) ^ 3 + (δ : ℝ) ^ 2 * r0 + (δ : ℝ) * r0 ^ 2 + r0 ^ 3) / 24| ≤ 1 := by
      have ha : |-((δ : ℝ) + r0) / 2| ≤ 1 / 500 := by
        rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc
          |(δ : ℝ) + r0| / 2 ≤ (|(δ : ℝ)| + |r0|) / 2 :=
            div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
          _ ≤ (1 / 500 + 1 / 500) / 2 := by linarith
          _ = 1 / 500 := by norm_num
      have hb : |((δ : ℝ) ^ 3 + (δ : ℝ) ^ 2 * r0 + (δ : ℝ) * r0 ^ 2 + r0 ^ 3) / 24| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
        have hd_le1 : |(δ : ℝ)| ≤ 1 := hd500.trans (by norm_num)
        have hr_le1 : |r0| ≤ 1 := hr0_bd.trans (by norm_num)
        have h30 : |(δ : ℝ) ^ 3| ≤ 1 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hd_le1 3).trans (by norm_num)
        have h21 : |(δ : ℝ) ^ 2 * r0| ≤ 1 := by
          rw [abs_mul, abs_pow]
          exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd_le1 2) hr_le1 (abs_nonneg _) (by positivity)).trans (by norm_num)
        have h12 : |(δ : ℝ) * r0 ^ 2| ≤ 1 := by
          rw [abs_mul, abs_pow]
          exact (mul_le_mul hd_le1 (pow_le_pow_left₀ (abs_nonneg _) hr_le1 2)
            (pow_nonneg (abs_nonneg _) 2) (by positivity)).trans (by norm_num)
        have h03 : |r0 ^ 3| ≤ 1 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hr_le1 3).trans (by norm_num)
        have hsum : |(δ : ℝ) ^ 3 + (δ : ℝ) ^ 2 * r0 + (δ : ℝ) * r0 ^ 2 + r0 ^ 3| ≤ 4 := by
          calc
            _ ≤ |(δ : ℝ) ^ 3 + (δ : ℝ) ^ 2 * r0 + (δ : ℝ) * r0 ^ 2| + |r0 ^ 3| := abs_add_le _ _
            _ ≤ |(δ : ℝ) ^ 3 + (δ : ℝ) ^ 2 * r0| + |(δ : ℝ) * r0 ^ 2| + |r0 ^ 3| := add_le_add (abs_add_le _ _) le_rfl
            _ ≤ |(δ : ℝ) ^ 3| + |(δ : ℝ) ^ 2 * r0| + |(δ : ℝ) * r0 ^ 2| + |r0 ^ 3| :=
                add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
            _ ≤ 4 := by linarith
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    calc
      |(δ : ℝ) - r0| * _ ≤ (1 / (S : ℝ)) * 1 := mul_le_mul (by rw [abs_sub_comm]; exact hd0_err) hf (abs_nonneg _) (by positivity)
      _ = 1 / (S : ℝ) := mul_one _
  have abs_sub' (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    rw [sub_eq_add_neg]; exact (abs_add_le x (-y)).trans (by rw [abs_neg])
  have hs5_diff : |sin5R (δ : ℝ) - sin5R r0| ≤ 3 / (2 * (S : ℝ)) := by
    have heq : sin5R (δ : ℝ) - sin5R r0 =
        ((δ : ℝ) - r0) * (1 - ((δ : ℝ) ^ 2 + (δ : ℝ) * r0 + r0 ^ 2) / 6 +
          ((δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2 + (δ : ℝ) * r0 ^ 3 + r0 ^ 4) / 120) := by
      dsimp [sin5R]; ring
    rw [heq, abs_mul]
    have hd_le1 : |(δ : ℝ)| ≤ 1 := hδR.trans (by norm_num)
    have hr_le1 : |r0| ≤ 1 := hr0_bd.trans (by norm_num)
    have hd12 : |(δ : ℝ)| ≤ 1 / 2 := hδR.trans (by norm_num)
    have hr12 : |r0| ≤ 1 / 2 := hr0_bd.trans (by norm_num)
    have ha : |((δ : ℝ) ^ 2 + (δ : ℝ) * r0 + r0 ^ 2) / 6| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have h1 : |(δ : ℝ) ^ 2| ≤ 1 / 4 := by
        rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hd12 2).trans (by norm_num)
      have h2 : |(δ : ℝ) * r0| ≤ 1 / 4 := by
        rw [abs_mul]; exact (mul_le_mul hd12 hr12 (abs_nonneg _) (by positivity)).trans (by norm_num)
      have h3 : |r0 ^ 2| ≤ 1 / 4 := by
        rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hr12 2).trans (by norm_num)
      have hsum : |(δ : ℝ) ^ 2 + (δ : ℝ) * r0 + r0 ^ 2| ≤ 3 / 4 := by
        calc
          _ ≤ |(δ : ℝ) ^ 2 + (δ : ℝ) * r0| + |r0 ^ 2| := abs_add_le _ _
          _ ≤ |(δ : ℝ) ^ 2| + |(δ : ℝ) * r0| + |r0 ^ 2| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ 3 / 4 := by linarith
      linarith
    have hb : |((δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2 + (δ : ℝ) * r0 ^ 3 + r0 ^ 4) / 120| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
      have m4 {a b : ℝ} (ha1 : |a| ≤ 1) (hb1 : |b| ≤ 1) (m n : ℕ) : |a ^ m * b ^ n| ≤ 1 := by
        rw [abs_mul, abs_pow, abs_pow]
        exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha1 m) (pow_le_pow_left₀ (abs_nonneg _) hb1 n)
          (pow_nonneg (abs_nonneg _) n) (by positivity)).trans (by norm_num)
      have hsum : |(δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2 + (δ : ℝ) * r0 ^ 3 + r0 ^ 4| ≤ 5 := by
        have s40 : |(δ : ℝ) ^ 4| ≤ 1 := by simpa using m4 hd_le1 hr_le1 4 0
        have s31 : |(δ : ℝ) ^ 3 * r0| ≤ 1 := by simpa using m4 hd_le1 hr_le1 3 1
        have s22 : |(δ : ℝ) ^ 2 * r0 ^ 2| ≤ 1 := m4 hd_le1 hr_le1 2 2
        have s13 : |(δ : ℝ) * r0 ^ 3| ≤ 1 := by simpa using m4 hd_le1 hr_le1 1 3
        have s04 : |r0 ^ 4| ≤ 1 := by simpa using m4 hd_le1 hr_le1 0 4
        calc
          _ ≤ |(δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2 + (δ : ℝ) * r0 ^ 3| + |r0 ^ 4| := abs_add_le _ _
          _ ≤ |(δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2| + |(δ : ℝ) * r0 ^ 3| + |r0 ^ 4| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ |(δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0| + |(δ : ℝ) ^ 2 * r0 ^ 2| + |(δ : ℝ) * r0 ^ 3| + |r0 ^ 4| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
          _ ≤ |(δ : ℝ) ^ 4| + |(δ : ℝ) ^ 3 * r0| + |(δ : ℝ) ^ 2 * r0 ^ 2| + |(δ : ℝ) * r0 ^ 3| + |r0 ^ 4| :=
              add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
          _ ≤ 5 := by linarith
      linarith
    have hf : |1 - ((δ : ℝ) ^ 2 + (δ : ℝ) * r0 + r0 ^ 2) / 6 +
        ((δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2 + (δ : ℝ) * r0 ^ 3 + r0 ^ 4) / 120| ≤ 3 / 2 := by
      calc
        _ ≤ |1 - ((δ : ℝ) ^ 2 + (δ : ℝ) * r0 + r0 ^ 2) / 6| +
              |((δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2 + (δ : ℝ) * r0 ^ 3 + r0 ^ 4) / 120| := abs_add_le _ _
        _ ≤ (|(1 : ℝ)| + |((δ : ℝ) ^ 2 + (δ : ℝ) * r0 + r0 ^ 2) / 6|) +
              |((δ : ℝ) ^ 4 + (δ : ℝ) ^ 3 * r0 + (δ : ℝ) ^ 2 * r0 ^ 2 + (δ : ℝ) * r0 ^ 3 + r0 ^ 4) / 120| :=
            add_le_add (abs_sub' _ _) le_rfl
        _ ≤ (1 + 1 / 4) + 1 / 4 := by rw [abs_one]; linarith
        _ = 3 / 2 := by norm_num
    calc
      |(δ : ℝ) - r0| * _ ≤ (1 / (S : ℝ)) * (3 / 2) := mul_le_mul (by rw [abs_sub_comm]; exact hd0_err) hf (abs_nonneg _) (by positivity)
      _ = 3 / (2 * (S : ℝ)) := by ring
  have hd2_2 := ediv_abs_le d2 (by decide : (0 : ℤ) < 2)
  have hd4_24 := ediv_abs_le d4 (by decide : (0 : ℤ) < 24)
  have hd3_6 := ediv_abs_le d3 (by decide : (0 : ℤ) < 6)
  have hd5_120 := ediv_abs_le d5 (by decide : (0 : ℤ) < 120)
  have hc4_int : |(c4 : ℝ) / (S : ℝ) - cos4R r0| ≤ 3 / (S : ℝ) := by
    have hdecomp : (c4 : ℝ) / (S : ℝ) - cos4R r0 =
        (-(((d2 / 2 : ℤ) : ℝ) - (d2 : ℝ) / 2) + (((d4 / 24 : ℤ) : ℝ) - (d4 : ℝ) / 24)) / (S : ℝ) -
          ((d2 : ℝ) / (S : ℝ) - r0 ^ 2) / 2 + ((d4 : ℝ) / (S : ℝ) - r0 ^ 4) / 24 := by
      dsimp [c4, cos4R]; push_cast; field_simp [hSR.ne']; ring
    have h1 : |-(((d2 / 2 : ℤ) : ℝ) - (d2 : ℝ) / 2) + (((d4 / 24 : ℤ) : ℝ) - (d4 : ℝ) / 24)| ≤ 2 := by
      obtain ⟨a1, a2⟩ := _root_.abs_le.mp hd2_2
      obtain ⟨b1, b2⟩ := _root_.abs_le.mp hd4_24
      rw [_root_.abs_le]; constructor <;> linarith
    have h1' : |(-(((d2 / 2 : ℤ) : ℝ) - (d2 : ℝ) / 2) + (((d4 / 24 : ℤ) : ℝ) - (d4 : ℝ) / 24)) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
      rw [abs_div, abs_of_pos hSR]
      exact div_le_div_of_nonneg_right h1 hSR.le
    have h2 : |((d2 : ℝ) / (S : ℝ) - r0 ^ 2) / 2| ≤ 1 / (2 * (S : ℝ)) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        _ ≤ (1 / (S : ℝ)) / 2 := div_le_div_of_nonneg_right hd2_err (by norm_num)
        _ = 1 / (2 * (S : ℝ)) := by ring
    have h3 : |((d4 : ℝ) / (S : ℝ) - r0 ^ 4) / 24| ≤ 1 / (12 * (S : ℝ)) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      calc
        _ ≤ (2 / (S : ℝ)) / 24 := div_le_div_of_nonneg_right hd4_err (by norm_num)
        _ = 1 / (12 * (S : ℝ)) := by ring
    rw [hdecomp]
    calc
      _ ≤ |(-(((d2 / 2 : ℤ) : ℝ) - (d2 : ℝ) / 2) + (((d4 / 24 : ℤ) : ℝ) - (d4 : ℝ) / 24)) / (S : ℝ) -
            ((d2 : ℝ) / (S : ℝ) - r0 ^ 2) / 2| + |((d4 : ℝ) / (S : ℝ) - r0 ^ 4) / 24| := abs_add_le _ _
      _ ≤ |(-(((d2 / 2 : ℤ) : ℝ) - (d2 : ℝ) / 2) + (((d4 / 24 : ℤ) : ℝ) - (d4 : ℝ) / 24)) / (S : ℝ)| +
            |((d2 : ℝ) / (S : ℝ) - r0 ^ 2) / 2| + |((d4 : ℝ) / (S : ℝ) - r0 ^ 4) / 24| :=
        add_le_add (abs_sub' _ _) le_rfl
      _ ≤ 2 / (S : ℝ) + 1 / (2 * (S : ℝ)) + 1 / (12 * (S : ℝ)) := add_le_add (add_le_add h1' h2) h3
      _ ≤ 3 / (S : ℝ) := by
        calc
          2 / (S : ℝ) + 1 / (2 * (S : ℝ)) + 1 / (12 * (S : ℝ))
            = (31 / 12 : ℝ) * (1 / (S : ℝ)) := by ring
          _ ≤ 3 * (1 / (S : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 3 / (S : ℝ) := by ring
  have hs5_int : |(s5 : ℝ) / (S : ℝ) - sin5R r0| ≤ 5 / (2 * (S : ℝ)) := by
    have hdecomp : (s5 : ℝ) / (S : ℝ) - sin5R r0 =
        (-(((d3 / 6 : ℤ) : ℝ) - (d3 : ℝ) / 6) + (((d5 / 120 : ℤ) : ℝ) - (d5 : ℝ) / 120)) / (S : ℝ) -
          ((d3 : ℝ) / (S : ℝ) - r0 ^ 3) / 6 + ((d5 : ℝ) / (S : ℝ) - r0 ^ 5) / 120 := by
      dsimp [s5, sin5R, r0]; push_cast; field_simp [hSR.ne']; ring
    have h1 : |-(((d3 / 6 : ℤ) : ℝ) - (d3 : ℝ) / 6) + (((d5 / 120 : ℤ) : ℝ) - (d5 : ℝ) / 120)| ≤ 2 := by
      obtain ⟨a1, a2⟩ := _root_.abs_le.mp hd3_6
      obtain ⟨b1, b2⟩ := _root_.abs_le.mp hd5_120
      rw [_root_.abs_le]; constructor <;> linarith
    have h1' : |(-(((d3 / 6 : ℤ) : ℝ) - (d3 : ℝ) / 6) + (((d5 / 120 : ℤ) : ℝ) - (d5 : ℝ) / 120)) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
      rw [abs_div, abs_of_pos hSR]
      exact div_le_div_of_nonneg_right h1 hSR.le
    have h2 : |((d3 : ℝ) / (S : ℝ) - r0 ^ 3) / 6| ≤ 1 / (3 * (S : ℝ)) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      calc
        _ ≤ (2 / (S : ℝ)) / 6 := div_le_div_of_nonneg_right hd3_err (by norm_num)
        _ = 1 / (3 * (S : ℝ)) := by ring
    have h3 : |((d5 : ℝ) / (S : ℝ) - r0 ^ 5) / 120| ≤ 1 / (60 * (S : ℝ)) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
      calc
        _ ≤ (2 / (S : ℝ)) / 120 := div_le_div_of_nonneg_right hd5_err (by norm_num)
        _ = 1 / (60 * (S : ℝ)) := by ring
    rw [hdecomp]
    calc
      _ ≤ |(-(((d3 / 6 : ℤ) : ℝ) - (d3 : ℝ) / 6) + (((d5 / 120 : ℤ) : ℝ) - (d5 : ℝ) / 120)) / (S : ℝ) -
            ((d3 : ℝ) / (S : ℝ) - r0 ^ 3) / 6| + |((d5 : ℝ) / (S : ℝ) - r0 ^ 5) / 120| := abs_add_le _ _
      _ ≤ |(-(((d3 / 6 : ℤ) : ℝ) - (d3 : ℝ) / 6) + (((d5 / 120 : ℤ) : ℝ) - (d5 : ℝ) / 120)) / (S : ℝ)| +
            |((d3 : ℝ) / (S : ℝ) - r0 ^ 3) / 6| + |((d5 : ℝ) / (S : ℝ) - r0 ^ 5) / 120| :=
        add_le_add (abs_sub' _ _) le_rfl
      _ ≤ 2 / (S : ℝ) + 1 / (3 * (S : ℝ)) + 1 / (60 * (S : ℝ)) := add_le_add (add_le_add h1' h2) h3
      _ ≤ 5 / (2 * (S : ℝ)) := by
        calc
          2 / (S : ℝ) + 1 / (3 * (S : ℝ)) + 1 / (60 * (S : ℝ))
            = (141 / 60 : ℝ) * (1 / (S : ℝ)) := by ring
          _ ≤ (5 / 2 : ℝ) * (1 / (S : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 5 / (2 * (S : ℝ)) := by ring
  have hcos_d_err : |Real.cos (δ : ℝ) - (c4 : ℝ) / (S : ℝ)| ≤ 5 / (S : ℝ) := by
    have ht1 := cos4_error (δ : ℝ) hδR
    rw [hScale] at ht1
    have h12 := abs_sub_le (Real.cos (δ : ℝ)) (cos4R (δ : ℝ)) (cos4R r0)
    have h123 := abs_sub_le (Real.cos (δ : ℝ)) (cos4R r0) ((c4 : ℝ) / (S : ℝ))
    rw [abs_sub_comm ((c4 : ℝ) / (S : ℝ)) (cos4R r0)] at hc4_int
    have h5 : 1 / (S : ℝ) + 1 / (S : ℝ) + 3 / (S : ℝ) = 5 / (S : ℝ) := by ring
    linarith [ht1, hc4_diff, hc4_int, h12, h123, h5]
  have hsin_d_err : |Real.sin (δ : ℝ) - (s5 : ℝ) / (S : ℝ)| ≤ 5 / (S : ℝ) := by
    have ht1 := sin5_error (δ : ℝ) hδR
    rw [hScale] at ht1
    have h12 := abs_sub_le (Real.sin (δ : ℝ)) (sin5R (δ : ℝ)) (sin5R r0)
    have h123 := abs_sub_le (Real.sin (δ : ℝ)) (sin5R r0) ((s5 : ℝ) / (S : ℝ))
    rw [abs_sub_comm ((s5 : ℝ) / (S : ℝ)) (sin5R r0)] at hs5_int
    have h5 : 1 / (S : ℝ) + 3 / (2 * (S : ℝ)) + 5 / (2 * (S : ℝ)) = 5 / (S : ℝ) := by ring
    linarith [ht1, hs5_diff, hs5_int, h12, h123, h5]
  have hcProd : |Real.cos θ * Real.cos (δ : ℝ) - ((cK : ℝ) / (S : ℝ)) * ((c4 : ℝ) / (S : ℝ))| ≤ 8 / (S : ℝ) := by
    have heq : Real.cos θ * Real.cos (δ : ℝ) - ((cK : ℝ) / (S : ℝ)) * ((c4 : ℝ) / (S : ℝ)) =
        (Real.cos θ - (cK : ℝ) / (S : ℝ)) * Real.cos (δ : ℝ) +
        ((cK : ℝ) / (S : ℝ)) * (Real.cos (δ : ℝ) - (c4 : ℝ) / (S : ℝ)) := by ring
    rw [heq]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have p1 := mul_le_mul hcK_err (Real.abs_cos_le_one (δ : ℝ)) (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul hcK_abs hcos_d_err (abs_nonneg _) (by positivity)
    have hSS : 2 / (S : ℝ) ≤ 1 / 5 := by rw [hSinv]; norm_num
    have h5 : (0 : ℝ) ≤ 5 / (S : ℝ) := by positivity
    have hp2' : |(cK : ℝ) / (S : ℝ)| * |Real.cos (δ : ℝ) - (c4 : ℝ) / (S : ℝ)| ≤ (1 + 1 / 5) * (5 / (S : ℝ)) :=
      p2.trans (mul_le_mul_of_nonneg_right (by linarith) h5)
    calc
      |Real.cos θ - (cK : ℝ) / (S : ℝ)| * |Real.cos (δ : ℝ)| +
          |(cK : ℝ) / (S : ℝ)| * |Real.cos (δ : ℝ) - (c4 : ℝ) / (S : ℝ)|
        ≤ (2 / (S : ℝ)) * 1 + (1 + 1 / 5) * (5 / (S : ℝ)) := add_le_add p1 hp2'
      _ = 8 / (S : ℝ) := by ring
  have hsProd : |Real.sin θ * Real.sin (δ : ℝ) - ((sK : ℝ) / (S : ℝ)) * ((s5 : ℝ) / (S : ℝ))| ≤ 8 / (S : ℝ) := by
    have heq : Real.sin θ * Real.sin (δ : ℝ) - ((sK : ℝ) / (S : ℝ)) * ((s5 : ℝ) / (S : ℝ)) =
        (Real.sin θ - (sK : ℝ) / (S : ℝ)) * Real.sin (δ : ℝ) +
        ((sK : ℝ) / (S : ℝ)) * (Real.sin (δ : ℝ) - (s5 : ℝ) / (S : ℝ)) := by ring
    rw [heq]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have p1 := mul_le_mul hsK_err (Real.abs_sin_le_one (δ : ℝ)) (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul hsK_abs hsin_d_err (abs_nonneg _) (by positivity)
    have hSS : 2 / (S : ℝ) ≤ 1 / 5 := by rw [hSinv]; norm_num
    have h5 : (0 : ℝ) ≤ 5 / (S : ℝ) := by positivity
    have hp2' : |(sK : ℝ) / (S : ℝ)| * |Real.sin (δ : ℝ) - (s5 : ℝ) / (S : ℝ)| ≤ (1 + 1 / 5) * (5 / (S : ℝ)) :=
      p2.trans (mul_le_mul_of_nonneg_right (by linarith) h5)
    calc
      |Real.sin θ - (sK : ℝ) / (S : ℝ)| * |Real.sin (δ : ℝ)| +
          |(sK : ℝ) / (S : ℝ)| * |Real.sin (δ : ℝ) - (s5 : ℝ) / (S : ℝ)|
        ≤ (2 / (S : ℝ)) * 1 + (1 + 1 / 5) * (5 / (S : ℝ)) := add_le_add p1 hp2'
      _ = 8 / (S : ℝ) := by ring
  have h1 := (_root_.abs_le.mp hcProd).2
  have h2 := (_root_.abs_le.mp hsProd).1
  have heqR : (((cK * c4 - sK * s5 + 16 * S : ℤ) : ℝ) / ((S * S : ℤ) : ℝ)) =
      ((cK : ℝ) / (S : ℝ)) * ((c4 : ℝ) / (S : ℝ)) - ((sK : ℝ) / (S : ℝ)) * ((s5 : ℝ) / (S : ℝ)) +
      16 / (S : ℝ) := by
    push_cast; field_simp [hSR.ne']
  have h16 : (8 : ℝ) / (S : ℝ) + 8 / (S : ℝ) = 16 / (S : ℝ) := by ring
  rw [Real.cos_add, heqR]
  linarith [h1, h2, h16]

theorem acosCheckFast_sound {lower angle : ℚ} (h : acosCheckFast lower angle = true)
    {x : ℝ} (hx : (lower : ℝ) ≤ x) : Real.arccos x ≤ (angle : ℝ) := by
  unfold acosCheckFast at h
  split_ifs at h with hlarge hrange
  · have hl : (1 : ℝ) ≤ lower := by exact_mod_cast hlarge
    rw [Real.arccos_of_one_le (hl.trans hx)]
    exact_mod_cast (of_decide_eq_true h : 0 ≤ angle)
  · push Not at hrange
    have hu0 : (0 : ℚ) ≤ angle := not_lt.mp (fun hlt => hrange (by simp [hlt]))
    have hu32 : angle ≤ 8 / 5 := not_lt.mp (fun hlt => hrange (by simp [hlt]))
    obtain ⟨hδb, hcosb⟩ := Bool.and_eq_true_iff.mp h
    have hδ : -(1 / 512 : ℚ) ≤ angle - (((min 405 (((2 * angle.num * 256 + (angle.den : ℤ)) /
        (2 * (angle.den : ℤ))).toNat) : ℕ) : ℤ) : ℚ) / 256 ∧
        angle - (((min 405 (((2 * angle.num * 256 + (angle.den : ℤ)) /
        (2 * (angle.den : ℤ))).toNat) : ℕ) : ℤ) : ℚ) / 256 ≤ 1 / 512 :=
      of_decide_eq_true hδb
    set k : ℕ := min 405 (((2 * angle.num * 256 + (angle.den : ℤ)) / (2 * (angle.den : ℤ))).toNat)
    have hk : k < 406 := Nat.lt_succ_of_le (Nat.min_le_left _ _)
    set δ : ℚ := angle - ((k : ℤ) : ℚ) / 256
    have hδR : |(δ : ℝ)| ≤ 1 / 512 := by
      have h1 : (-(1 / 512 : ℚ) : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ.1
      have h2 : (δ : ℝ) ≤ ((1 / 512 : ℚ) : ℝ) := by exact_mod_cast hδ.2
      rw [_root_.abs_le]; norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h1 h2 ⊢
      exact ⟨h1, h2⟩
    have hcos_lt : Real.cos (angle : ℝ) ≤ (lower : ℝ) := by
      let S : ℤ := (scale60 : ℤ)
      have hS0 : (0 : ℤ) < S := by norm_num [S, scale60]
      have hSinv : (S : ℝ) = (2 ^ 60 : ℝ) := by norm_num [S, scale60]
      have hScale : (scale60 : ℝ) = (S : ℝ) := by dsimp [S]; norm_cast
      let cK := (trig256[k]!).1
      let sK := (trig256[k]!).2
      have hkVal := trig256_get hk
      have hk_range : |(((k : ℤ) : ℚ) / 256)| ≤ 7 := by
        have hk0 : (0 : ℚ) ≤ ((k : ℤ) : ℚ) / 256 := by positivity
        rw [abs_of_nonneg hk0]
        have hku : ((k : ℤ) : ℚ) ≤ 405 := by exact_mod_cast (Nat.min_le_left 405 _ : k ≤ 405)
        linarith
      have hcK_err : |Real.cos ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (cK : ℝ) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
        dsimp [cK]; rw [hkVal]
        simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave, S, scale60] using chord60Mid_bound true (((k : ℤ) : ℚ) / 256) hk_range
      have hsK_err : |Real.sin ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (sK : ℝ) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
        dsimp [sK]; rw [hkVal]
        simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave, S, scale60] using chord60Mid_bound false (((k : ℤ) : ℚ) / 256) hk_range
      have hComb := trigTaylor_combine_bound ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) δ hδR cK sK S hS0 hSinv hScale hcK_err hsK_err
      have hangleEq : (angle : ℝ) = ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) + (δ : ℝ) := by
        dsimp [δ]; push_cast; ring
      have hTot : Real.cos (angle : ℝ) ≤
          (((cosHiFast60 angle : ℤ) : ℝ) / ((S * S : ℤ) : ℝ)) := by
        rw [hangleEq]
        exact hComb
      have hInt : cosHiFast60 angle * (lower.den : ℤ) ≤ lower.num * (S * S) := of_decide_eq_true hcosb
      have hCast : ((cosHiFast60 angle : ℤ) : ℝ) * (lower.den : ℝ) ≤ (lower.num : ℝ) * ((S * S : ℤ) : ℝ) := by
        exact_mod_cast hInt
      have hld : (0 : ℝ) < (lower.den : ℝ) := by exact_mod_cast lower.den_pos
      have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS0
      have hcmp : ((cosHiFast60 angle : ℤ) : ℝ) / ((S * S : ℤ) : ℝ) ≤ (lower : ℝ) := by
        rw [← lower.num_div_den]
        push_cast at hCast ⊢
        rw [div_le_div_iff₀ (mul_pos hSR hSR) hld]
        exact hCast
      exact hTot.trans hcmp
    have hlo : (0 : ℝ) ≤ angle := by exact_mod_cast hu0
    have hhi : (angle : ℝ) ≤ 8 / 5 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hu32
    have hanti := Real.antitone_arccos (hcos_lt.trans hx)
    rwa [Real.arccos_cos hlo (by linarith [Real.pi_gt_three])] at hanti

theorem acosCheck40Num_sound {cNum cDen u40 : ℤ} (hcDen : 0 < cDen)
    (h : acosCheck40Num cNum cDen u40 = true)
    {x : ℝ} (hx : (cNum : ℝ) / (cDen : ℝ) ≤ x) :
    Real.arccos x ≤ (u40 : ℝ) / (scale40Z : ℝ) := by
  have hS40 : (0 : ℤ) < scale40Z := by norm_num [scale40Z]
  have hS40R : (0 : ℝ) < (scale40Z : ℝ) := by exact_mod_cast hS40
  unfold acosCheck40Num at h
  split_ifs at h with hlarge hrange
  · have hcR : (1 : ℝ) ≤ (cNum : ℝ) / (cDen : ℝ) := by
      rw [one_le_div (by exact_mod_cast hcDen)]; exact_mod_cast hlarge
    rw [Real.arccos_of_one_le (hcR.trans hx)]
    have hu : (0 : ℝ) ≤ (u40 : ℝ) := by exact_mod_cast (of_decide_eq_true h : 0 ≤ u40)
    exact div_nonneg hu hS40R.le
  · push Not at hrange
    have hu0 : (0 : ℤ) ≤ u40 := not_lt.mp (fun hlt => hrange (by simp [hlt]))
    have hu32 : u40 ≤ 8 * scale40Z / 5 := not_lt.mp (fun hlt => hrange (by simp [hlt]))
    obtain ⟨hremB, hcosB⟩ := Bool.and_eq_true_iff.mp h
    set k : ℕ := min 405 (((u40 + (2 ^ 31 : ℤ)) / (2 ^ 32 : ℤ)).toNat)
    have hk : k < 406 := Nat.lt_succ_of_le (Nat.min_le_left _ _)
    set rem : ℤ := u40 - (k : ℤ) * (2 ^ 32 : ℤ)
    have hrem : -(2 ^ 31 : ℤ) ≤ rem ∧ rem ≤ (2 ^ 31 : ℤ) := of_decide_eq_true hremB
    set δ : ℚ := (rem : ℚ) / (scale40Z : ℚ)
    have hδR : |(δ : ℝ)| ≤ 1 / 512 := by
      have h1 : -((2 ^ 31 : ℤ) : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hrem.1
      have h2 : (rem : ℝ) ≤ ((2 ^ 31 : ℤ) : ℝ) := by exact_mod_cast hrem.2
      rw [_root_.abs_le]
      have h512 : (scale40Z : ℝ) = 512 * ((2 ^ 31 : ℤ) : ℝ) := by norm_num [scale40Z]
      have hpos : (0 : ℝ) < ((2 ^ 31 : ℤ) : ℝ) := by norm_num
      dsimp [δ]; push_cast; rw [h512]
      constructor
      · rw [le_div_iff₀ (by positivity)]
        have hsimp : -(1 / 512 : ℝ) * (512 * ((2 ^ 31 : ℤ) : ℝ)) = -((2 ^ 31 : ℤ) : ℝ) := by ring
        rw [hsimp]; exact h1
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h2]
    have hcos_lt : Real.cos ((u40 : ℝ) / (scale40Z : ℝ)) ≤ (cNum : ℝ) / (cDen : ℝ) := by
      let S : ℤ := (scale60 : ℤ)
      have hS0 : (0 : ℤ) < S := by norm_num [S, scale60]
      have hSinv : (S : ℝ) = (2 ^ 60 : ℝ) := by norm_num [S, scale60]
      have hScale : (scale60 : ℝ) = (S : ℝ) := by dsimp [S]; norm_cast
      let cK := (trig256[k]!).1
      let sK := (trig256[k]!).2
      have hkVal := trig256_get hk
      have hk_range : |(((k : ℤ) : ℚ) / 256)| ≤ 7 := by
        have hk0 : (0 : ℚ) ≤ ((k : ℤ) : ℚ) / 256 := by positivity
        rw [abs_of_nonneg hk0]
        have hku : ((k : ℤ) : ℚ) ≤ 405 := by exact_mod_cast (Nat.min_le_left 405 _ : k ≤ 405)
        linarith
      have hcK_err : |Real.cos ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (cK : ℝ) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
        dsimp [cK]; rw [hkVal]
        simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave, S, scale60] using chord60Mid_bound true (((k : ℤ) : ℚ) / 256) hk_range
      have hsK_err : |Real.sin ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (sK : ℝ) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
        dsimp [sK]; rw [hkVal]
        simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave, S, scale60] using chord60Mid_bound false (((k : ℤ) : ℚ) / 256) hk_range
      have hComb := trigTaylor_combine_bound ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) δ hδR cK sK S hS0 hSinv hScale hcK_err hsK_err
      have hd0 : δ.num * S / (δ.den : ℤ) = rem * scale20Z := by
        have hq : (δ.num : ℚ) / (δ.den : ℚ) = (rem : ℚ) / (scale40Z : ℚ) := by rw [Rat.num_div_den]
        have hdenQ : ((δ.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast δ.den_nz
        have hS40Q : (scale40Z : ℚ) ≠ 0 := by norm_num [scale40Z]
        have hcrossQ : ((δ.num * scale40Z : ℤ) : ℚ) = ((rem * (δ.den : ℤ) : ℤ) : ℚ) := by
          push_cast; field_simp [hS40Q, hdenQ] at hq; linarith only [hq]
        have hcross : δ.num * scale40Z = rem * (δ.den : ℤ) := Int.cast_injective hcrossQ
        have hSrel : S = scale40Z * scale20Z := by norm_num [S, scale60, scale40Z, scale20Z]
        have hm : δ.num * S = (rem * scale20Z) * (δ.den : ℤ) := by
          calc
            δ.num * S = (δ.num * scale40Z) * scale20Z := by rw [hSrel]; ring
            _ = (rem * (δ.den : ℤ)) * scale20Z := by rw [hcross]
            _ = (rem * scale20Z) * (δ.den : ℤ) := by ring
        rw [hm, Int.mul_ediv_cancel _ (by exact_mod_cast δ.den_nz)]
      have hangleEq : (u40 : ℝ) / (scale40Z : ℝ) = ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) + (δ : ℝ) := by
        dsimp [δ, rem]; push_cast; norm_num [scale40Z]; ring
      have hTot : Real.cos ((u40 : ℝ) / (scale40Z : ℝ)) ≤
          (((cosHi40 u40 : ℤ) : ℝ) / ((S * S : ℤ) : ℝ)) := by
        rw [hangleEq]
        dsimp only [cosHi40, cosHi60FromKD]
        rw [← hd0]
        exact hComb
      have hInt : cosHi40 u40 * cDen ≤ cNum * (S * S) := of_decide_eq_true hcosB
      have hCast : ((cosHi40 u40 : ℤ) : ℝ) * (cDen : ℝ) ≤ (cNum : ℝ) * ((S * S : ℤ) : ℝ) := by
        exact_mod_cast hInt
      have hcdR : (0 : ℝ) < (cDen : ℝ) := by exact_mod_cast hcDen
      have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS0
      have hcmp : ((cosHi40 u40 : ℤ) : ℝ) / ((S * S : ℤ) : ℝ) ≤ (cNum : ℝ) / (cDen : ℝ) := by
        push_cast at hCast ⊢
        rw [div_le_div_iff₀ (mul_pos hSR hSR) hcdR]
        exact hCast
      exact hTot.trans hcmp
    have hlo : (0 : ℝ) ≤ (u40 : ℝ) / (scale40Z : ℝ) :=
      div_nonneg (by exact_mod_cast hu0) hS40R.le
    have hhi : (u40 : ℝ) / (scale40Z : ℝ) ≤ 8 / 5 := by
      have hdiv := Int.mul_ediv_add_emod (8 * scale40Z) 5
      have hm := Int.emod_nonneg (8 * scale40Z) (by decide : (5 : ℤ) ≠ 0)
      have hZ : u40 * 5 ≤ 8 * scale40Z := by nlinarith only [hu32, hdiv, hm]
      have hR : (u40 : ℝ) * 5 ≤ 8 * (scale40Z : ℝ) := by exact_mod_cast hZ
      rw [div_le_div_iff₀ hS40R (by norm_num)]
      linarith only [hR]
    have hanti := Real.antitone_arccos (hcos_lt.trans hx)
    rwa [Real.arccos_cos hlo (by linarith [Real.pi_gt_three])] at hanti

def acosBinSearch (cNum : ℤ) (cDen : ℕ) : ℕ := Id.run do
  let rhs := cNum * (scale60 : ℤ)
  let cd : ℤ := (cDen : ℤ)
  let mut lo : ℕ := 0
  let mut hi : ℕ := 405
  while lo + 1 < hi do
    let mid := (lo + hi) / 2
    let cHi := (trig256[mid]!).1 + 2
    if rhs ≤ cHi * cd then
      lo := mid
    else
      hi := mid
  return lo

def acosUpper40Guess (cNum cDen : ℤ) : ℤ :=
  let S : ℤ := (scale60 : ℤ)
  let s40 : ℤ := scale40Z
  let k := acosBinSearch cNum cDen.toNat
  if k == 0 then
    let num := ((cDen - cNum) * 201 * (s40 * s40) / (cDen * 100) + 1).toNat
    (Nat.sqrt num + 4 : ℕ)
  else
    let (cK, _) := trig256[k]!
    let (cNext, _) := trig256[k + 1]!
    let c60 : ℤ := cNum * S / cDen
    let diff := max 1 (cK - cNext)
    let frac := max 0 (cK - c60)
    let u0num : ℤ := ((k : ℤ) * s40) / 256 + (frac * s40 / 256) / diff
    let k1 := min 405 (((u0num + (2 ^ 31 : ℤ)) / (2 ^ 32 : ℤ)).toNat)
    let d0 : ℤ := (u0num - (k1 : ℤ) * (2 ^ 32 : ℤ)) * scale20Z
    let d2 := d0 * d0 / S
    let d3 := d2 * d0 / S
    let d4 := d2 * d2 / S
    let c4 := S - d2 / 2 + d4 / 24
    let s5 := d0 - d3 / 6
    let (cK1, sK1) := trig256[k1]!
    let cosU0 := (cK1 * c4 - sK1 * s5) / S
    let sinU0 := max (S / 512) ((sK1 * c4 + cK1 * s5) / S)
    let corr := (cosU0 - c60) * s40 / sinU0
    u0num + corr + 64

def acosUpper40Num (cNum cDen : ℤ) : Option ℤ :=
  if cDen ≤ cNum then some 0
  else if cNum * 1000 < -cDen then none
  else
    let u40 := acosUpper40Guess cNum cDen
    if acosCheck40Num cNum cDen u40 then some u40
    else
      let u40' := u40 + (2 ^ 16 : ℤ)
      if acosCheck40Num cNum cDen u40' then some u40' else none

private theorem acosUpper40Num_checks {cNum cDen u40 : ℤ}
    (h : acosUpper40Num cNum cDen = some u40) :
    acosCheck40Num cNum cDen u40 = true := by
  unfold acosUpper40Num at h
  by_cases h1 : cDen ≤ cNum
  · simp only [h1, ite_true] at h
    have hu := Option.some.inj h; subst hu; simp [acosCheck40Num, h1]
  · simp only [h1, ite_false] at h
    by_cases h2 : cNum * 1000 < -cDen
    · simp only [h2, ite_true] at h; cases h
    · simp only [h2, ite_false] at h
      set g := acosUpper40Guess cNum cDen
      by_cases h3 : acosCheck40Num cNum cDen g = true
      · simp only [h3, ite_true] at h; rw [← Option.some.inj h]; exact h3
      · simp only [h3] at h
        by_cases h4 : acosCheck40Num cNum cDen (g + (2 ^ 16 : ℤ)) = true
        · simp only [h4, ite_true] at h; rw [← Option.some.inj h]; exact h4
        · simp only [h4] at h; cases h

theorem acosUpper40Num_sound {cNum cDen u40 : ℤ} (hcDen : 0 < cDen)
    (h : acosUpper40Num cNum cDen = some u40)
    {x : ℝ} (hx : (cNum : ℝ) / (cDen : ℝ) ≤ x) :
    Real.arccos x ≤ (u40 : ℝ) / (scale40Z : ℝ) :=
  acosCheck40Num_sound hcDen (acosUpper40Num_checks h) hx

def acosUpperFast (c : ℚ) : ℚ :=
  match acosUpper40Num c.num (c.den : ℤ) with
  | some u40 => (u40 : ℚ) / (scale40Z : ℚ)
  | none => DiskCovering.N29.Lower.Classification.TenInnerRadial.proposeAngle c

def fastAngleRow (T : Bounds) (R : ℚ) : DiskCovering.N29.Lower.Classification.TenInnerRadial.AngleRow :=
  let ratio (t : ℚ) := (t ^ 2 + R ^ 2 - 1) / (2 * t * R)
  let c := if T.lo ^ 2 ≤ R ^ 2 - 1 ∧ R ^ 2 - 1 ≤ T.hi ^ 2 then DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - 1 / R ^ 2)
           else min (ratio T.lo) (ratio T.hi)
  ⟨c, acosUpperFast c⟩

def fastAngleRowCheck (v : DiskCovering.N29.Lower.Classification.TenInnerRadial.AngleRow) (T : Bounds) (R : ℚ) : Bool :=
  let p := DiskCovering.N29.Lower.Classification.TenInnerRadial.vertex T R v.cosine
  decide (0 < R ∧ 0 < T.lo ∧ 0 ≤ DiskCovering.N29.Lower.Classification.TenInnerRadial.tangent R v.cosine p T.lo ∧
    0 ≤ DiskCovering.N29.Lower.Classification.TenInnerRadial.tangent R v.cosine p T.hi) && acosCheckFast v.cosine v.upper

theorem fastAngleRowCheck_sound (v : DiskCovering.N29.Lower.Classification.TenInnerRadial.AngleRow) {T : Bounds} {R : ℚ} {t : ℝ}
    (hh : fastAngleRowCheck v T R = true) (ht : Contains T t) : DiskCovering.N29.Lower.Classification.TenInnerRadial.beta R t ≤ (v.upper : ℝ) := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hR, hT, hlo, hhi⟩ := of_decide_eq_true ha
  let p : ℝ := DiskCovering.N29.Lower.Classification.TenInnerRadial.vertex T R v.cosine
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hT' : 0 < (T.lo : ℝ) := by exact_mod_cast hT
  have ht' := hT'.trans_le ht.1
  have hlo' : 0 ≤ (2 * p - 2 * (R : ℝ) * v.cosine) * T.lo + (R : ℝ) ^ 2 - 1 - p ^ 2 := by
    unfold DiskCovering.N29.Lower.Classification.TenInnerRadial.tangent at hlo; dsimp [p]; exact_mod_cast hlo
  have hhi' : 0 ≤ (2 * p - 2 * (R : ℝ) * v.cosine) * T.hi + (R : ℝ) ^ 2 - 1 - p ^ 2 := by
    unfold DiskCovering.N29.Lower.Classification.TenInnerRadial.tangent at hhi; dsimp [p]; exact_mod_cast hhi
  have htan : 0 ≤ (2 * p - 2 * (R : ℝ) * v.cosine) * t + (R : ℝ) ^ 2 - 1 - p ^ 2 := by
    by_cases h : 0 ≤ 2 * p - 2 * (R : ℝ) * v.cosine
    · linarith only [hlo', mul_le_mul_of_nonneg_left ht.1 h]
    · linarith only [hhi', mul_le_mul_of_nonpos_left ht.2 (le_of_not_ge h)]
  unfold DiskCovering.N29.Lower.Classification.TenInnerRadial.beta Geometry.Circle.CircleDiskCapacity.width
  rw [div_mul_cancel₀ _ Real.pi_ne_zero]
  apply acosCheckFast_sound hb
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [htan, sq_nonneg (t - p)]

def fastShellCap (T : Bounds) : Bool × ℚ :=
  let r0 := fastAngleRow T (R 0)
  let r1 := fastAngleRow T (R 1)
  (fastAngleRowCheck r0 T (R 0) && fastAngleRowCheck r1 T (R 1),
    w 0 * r0.upper + w 1 * r1.upper)

theorem fastShellCap_sound {T : Bounds} {t : ℝ} (ok : (fastShellCap T).1 = true)
    (ht : Contains T t) : shellPay t ≤ ((fastShellCap T).2 : ℝ) := by
  unfold fastShellCap at ok ⊢
  obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp ok
  have e0 := mul_le_mul_of_nonneg_left (fastAngleRowCheck_sound (fastAngleRow T (R 0)) h0 ht)
    (show 0 ≤ (w 0 : ℝ) by exact_mod_cast (price_checks.1 0).1)
  have e1 := mul_le_mul_of_nonneg_left (fastAngleRowCheck_sound (fastAngleRow T (R 1)) h1 ht)
    (show 0 ≤ (w 1 : ℝ) by exact_mod_cast (price_checks.1 1).1)
  unfold shellPay
  push_cast
  exact add_le_add e0 e1

def fastFixedCap (T : Bounds) : Bool × ℚ :=
  let r0 := fastAngleRow T (R 0)
  let r1 := fastAngleRow T (R 1)
  let r2 := fastAngleRow T (R 2)
  (fastAngleRowCheck r0 T (R 0) && fastAngleRowCheck r1 T (R 1) && fastAngleRowCheck r2 T (R 2),
    w 0 * r0.upper + w 1 * r1.upper + w 2 * r2.upper)

theorem fastFixedCap_sound {T : Bounds} {t : ℝ} (ok : (fastFixedCap T).1 = true)
    (ht : Contains T t) : ownerPay t ≤ ((fastFixedCap T).2 : ℝ) := by
  unfold fastFixedCap at ok ⊢
  obtain ⟨h01, h2⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h01
  have e0 := mul_le_mul_of_nonneg_left (fastAngleRowCheck_sound (fastAngleRow T (R 0)) h0 ht)
    (show 0 ≤ (w 0 : ℝ) by exact_mod_cast (price_checks.1 0).1)
  have e1 := mul_le_mul_of_nonneg_left (fastAngleRowCheck_sound (fastAngleRow T (R 1)) h1 ht)
    (show 0 ≤ (w 1 : ℝ) by exact_mod_cast (price_checks.1 1).1)
  have e2 := mul_le_mul_of_nonneg_left (fastAngleRowCheck_sound (fastAngleRow T (R 2)) h2 ht)
    (show 0 ≤ (w 2 : ℝ) by exact_mod_cast (price_checks.1 2).1)
  unfold ownerPay shellPay
  push_cast
  exact add_le_add (add_le_add e0 e1) e2

def momentBoundLeafFast (T S : Bounds) : Option ℚ :=
  if 0 < S.lo && S.hi ≤ 2 then
    let radIn := radicalIn S
    let rad := radical S
    if CheckSqrt radIn rad then
      let ang := acosUpperFast (S.lo / 2)
      if acosCheckFast (S.lo / 2) ang then
        let ep := fun Y : Bounds => amplitude * (ang + (mulBounds rad (momentBr T S Y)).hi)
        some (max (ep (yLow T S)) (ep (pointBounds (eccentricity ^ 2))))
      else none
    else none
  else none

private theorem momentBoundLeafFast_sound {T B : Bounds} {cap : ℚ} {t s y : ℝ}
    (ck : momentBoundLeafFast T B = some cap) (ht : Contains T t) (hsB : Contains B s)
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2) : markPay t s y ≤ (cap : ℝ) := by
  have amp : 0 < (amplitude : ℝ) := by
    change 0 < ((((279412533 : ℚ) / 10 ^ 8) + ((170031312 : ℚ) / 10 ^ 8) : ℚ) : ℝ)
    norm_num
  unfold momentBoundLeafFast at ck
  by_cases hB : (0 < B.lo && B.hi ≤ 2) = true
  · simp only [hB, ite_true] at ck
    have hB1 : 0 < B.lo := of_decide_eq_true (Bool.and_eq_true_iff.mp hB).1
    by_cases hrt : CheckSqrt (radicalIn B) (radical B)
    · simp only [hrt, ite_true] at ck
      let ang := acosUpperFast (B.lo / 2)
      by_cases hac : acosCheckFast (B.lo / 2) ang = true
      · simp only [ang, hac, ite_true] at ck
        have hcap : max (amplitude * (ang + (mulBounds (radical B) (momentBr T B (yLow T B))).hi))
            (amplitude * (ang + (mulBounds (radical B) (momentBr T B (pointBounds (eccentricity ^ 2)))).hi)) = cap :=
          Option.some.inj ck
        have lower : amplitude * (ang + (mulBounds (radical B) (momentBr T B (yLow T B))).hi) ≤ cap := by
          rw [← hcap]; exact le_max_left _ _
        have upper : amplitude * (ang + (mulBounds (radical B) (momentBr T B (pointBounds (eccentricity ^ 2)))).hi) ≤ cap := by
          rw [← hcap]; exact le_max_right _ _
        have sl : 0 < (B.lo : ℝ) := by exact_mod_cast hB1
        have sp := sl.trans_le hsB.1
        have sq := Exact.Interval.sqrt hrt (x := 1 - s ^ 2 / 4) (by
          constructor <;> dsimp [radicalIn] <;> push_cast <;>
            nlinarith only [pow_le_pow_left₀ sl.le hsB.1 2, pow_le_pow_left₀ sp.le hsB.2 2])
        have ac := acosCheckFast_sound hac (x := s / 2) (by push_cast; linarith only [hsB.1])
        have endAt {Y : Bounds} {v : ℝ}
            (bound : amplitude * (ang + (mulBounds (radical B) (momentBr T B Y)).hi) ≤ cap)
            (hv : Contains Y v) :
            Geometry.Circle.HarmonicCircleMass.capMass linearPart quadraticPart t s v ≤ (cap : ℝ) / (amplitude : ℝ) := by
          have br := bracket_cover hB1 ht hsB hv
          have prod := (mulBounds_contains sq br).2
          have top : (amplitude : ℝ) * ((ang : ℝ) +
              (mulBounds (radical B) (momentBr T B Y)).hi) ≤ (cap : ℝ) := by
            have castBound := Rat.cast_le (K := ℝ).mpr bound
            push_cast at castBound
            exact castBound
          apply (le_div_iff₀ amp).mpr
          calc
            _ = (amplitude : ℝ) * Geometry.Circle.HarmonicCircleMass.capMass linearPart quadraticPart t s v := mul_comm _ _
            _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add ac prod) amp.le).trans top
        have lowBound := endAt lower (show Contains (yLow T B) ((t - s) ^ 2) by
          simpa only [yLow, tSquared, pow_two] using
            (mulBounds_contains (subBounds_contains ht hsB) (subBounds_contains ht hsB)))
        have highBound := endAt upper (show Contains (pointBounds (eccentricity ^ 2)) ((eccentricity : ℝ) ^ 2) by
          rw [← Rat.cast_pow]
          exact pointBounds_contains (eccentricity ^ 2))
        have total := Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints
          (by
            change 0 ≤ (((((279412533 : ℚ) / 10 ^ 8) + (3 / 2) * ((170031312 : ℚ) / 10 ^ 8)) /
              (((279412533 : ℚ) / 10 ^ 8) + ((170031312 : ℚ) / 10 ^ 8)) : ℚ) : ℝ)
            norm_num) sp ⟨low, high⟩ lowBound highBound
        rw [combine, mul_comm (amplitude : ℝ) _]; exact (le_div_iff₀ amp).mp total
      · simp only [ang, hac] at ck; cases ck
    · simp only [hrt, ite_false] at ck; cases ck
  · simp only [hB, Bool.false_eq_true, ite_false] at ck; cases ck

def momentLeafFast (T S : Bounds) (cap : ℚ) : Bool :=
  match momentBoundLeafFast T S with
  | some v => decide (v ≤ cap)
  | none => false

def sqrtPair48 (radIn48 : ℤ × ℤ) : ℤ × ℤ :=
  let radLo := if radIn48.1 ≤ 0 then 0 else (Nat.sqrt ((radIn48.1 * scale48Z).toNat) : ℤ)
  let radHi := if radIn48.2 ≤ 0 then 0 else ((Nat.sqrt ((radIn48.2 * scale48Z).toNat) + 1 : ℕ) : ℤ)
  (radLo, radHi)

private theorem sqrtPair48_sound {radIn48 : ℤ × ℤ} {x : ℝ}
    (hx : 0 ≤ x) (hr : IContains radIn48 (x * (scale48Z : ℝ))) :
    0 ≤ (sqrtPair48 radIn48).1 ∧ IContains (sqrtPair48 radIn48) (Real.sqrt x * (scale48Z : ℝ)) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by exact_mod_cast hS
  refine ⟨?_, ?_, ?_⟩
  · dsimp [sqrtPair48]; split_ifs <;> [exact le_rfl; exact Int.natCast_nonneg _]
  · dsimp [sqrtPair48]; split_ifs with h1
    · rw [Int.cast_zero]; exact mul_nonneg (Real.sqrt_nonneg x) hSR.le
    · set m : ℕ := (radIn48.1 * scale48Z).toNat
      have hpos : 0 < radIn48.1 * scale48Z := mul_pos (not_le.mp h1) hS
      have hm : (m : ℤ) = radIn48.1 * scale48Z := Int.toNat_of_nonneg hpos.le
      have hzN : ((Nat.sqrt m * Nat.sqrt m : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.sqrt_le m
      have hsq : ((Nat.sqrt m : ℤ) : ℝ) ^ 2 ≤ (radIn48.1 : ℝ) * (scale48Z : ℝ) := by
        push_cast at hzN
        have hz : (Nat.sqrt m : ℤ) * (Nat.sqrt m : ℤ) ≤ radIn48.1 * scale48Z := by linarith only [hzN, hm]
        exact_mod_cast (by linear_combination hz : (Nat.sqrt m : ℤ) ^ 2 ≤ radIn48.1 * scale48Z)
      have hle : (((Nat.sqrt m : ℤ) : ℝ) / (scale48Z : ℝ)) ^ 2 ≤ x := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hSR)]
        exact hsq.trans (by nlinarith [hr.1, hSR])
      exact (div_le_iff₀ hSR).mp (Real.le_sqrt_of_sq_le hle)
  · dsimp [sqrtPair48]; split_ifs with h2
    · have hr2 : (radIn48.2 : ℝ) ≤ 0 := by exact_mod_cast h2
      have hx0 : x = 0 := by nlinarith [hr.2, hSR, hx]
      rw [hx0, Real.sqrt_zero, zero_mul, Int.cast_zero]
    · set m : ℕ := (radIn48.2 * scale48Z).toNat
      have hpos : 0 < radIn48.2 * scale48Z := mul_pos (not_le.mp h2) hS
      have hm : (m : ℤ) = radIn48.2 * scale48Z := Int.toNat_of_nonneg hpos.le
      have hlt : m < (Nat.sqrt m + 1) ^ 2 := Nat.lt_succ_sqrt' m
      have hzN : (m : ℤ) ≤ (((Nat.sqrt m + 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast hlt.le
      set rHiN : ℕ := Nat.sqrt m + 1
      change Real.sqrt x * (scale48Z : ℝ) ≤ ((rHiN : ℤ) : ℝ)
      set rHiR : ℝ := ((rHiN : ℤ) : ℝ)
      have hz : radIn48.2 * scale48Z ≤ (rHiN : ℤ) ^ 2 := by
        rw [← hm]; exact_mod_cast hlt.le
      have hsq : (Real.sqrt x * (scale48Z : ℝ)) ^ 2 ≤ rHiR ^ 2 := by
        have hcast : (radIn48.2 : ℝ) * (scale48Z : ℝ) ≤ rHiR ^ 2 := by
          dsimp [rHiR]; exact_mod_cast hz
        calc (Real.sqrt x * (scale48Z : ℝ)) ^ 2 = x * (scale48Z : ℝ) * (scale48Z : ℝ) := by
               rw [mul_pow, Real.sq_sqrt hx]; ring
          _ ≤ (radIn48.2 : ℝ) * (scale48Z : ℝ) := mul_le_mul_of_nonneg_right hr.2 hSR.le
          _ ≤ rHiR ^ 2 := hcast
      have h01 : 0 ≤ Real.sqrt x * (scale48Z : ℝ) := by positivity
      have h02 : 0 ≤ rHiR := by positivity
      by_contra! hbad
      have hprod : 0 < (Real.sqrt x * (scale48Z : ℝ) - rHiR) * (Real.sqrt x * (scale48Z : ℝ) + rHiR) :=
        mul_pos (by linarith only [hbad]) (by linarith only [h01, h02, hbad])
      linarith only [hsq, hprod]

private theorem rat_cast_eq_div (q : ℚ) : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
  conv_lhs => rw [← Rat.num_div_den q]
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]

def invRange48 (S : Bounds) : ℤ × ℤ :=
  ((S.hi.den : ℤ) * scale48Z / S.hi.num, (S.lo.den : ℤ) * scale48Z / S.lo.num + 1)

private theorem invRange48_sound {S : Bounds} {s : ℝ} (hSpos : 0 < S.lo) (hs : Contains S s) :
    IContains (invRange48 S) ((1 / s) * (scale48Z : ℝ)) := by
  have hS48 : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  have hS48R : (0 : ℝ) < (scale48Z : ℝ) := by exact_mod_cast hS48
  have hloR : (0 : ℝ) < (S.lo : ℝ) := by exact_mod_cast hSpos
  have hsPos : 0 < s := hloR.trans_le hs.1
  have hhiPos : 0 < (S.hi : ℝ) := hsPos.trans_le hs.2
  have hloNum : 0 < S.lo.num := Rat.num_pos.mpr hSpos
  have hhiQ : (0 : ℚ) < S.hi := by exact_mod_cast hhiPos
  have hhiNum : 0 < S.hi.num := Rat.num_pos.mpr hhiQ
  constructor
  · have hdiv := Int.mul_ediv_add_emod ((S.hi.den : ℤ) * scale48Z) S.hi.num
    have hm := Int.emod_nonneg ((S.hi.den : ℤ) * scale48Z) (ne_of_gt hhiNum)
    have hZ : ((S.hi.den : ℤ) * scale48Z / S.hi.num) * S.hi.num ≤ (S.hi.den : ℤ) * scale48Z := by
      nlinarith only [hdiv, hm]
    have hR : ((invRange48 S).1 : ℝ) * (S.hi.num : ℝ) ≤ (S.hi.den : ℝ) * (scale48Z : ℝ) := by
      dsimp [invRange48]; exact_mod_cast hZ
    have hhiEq := rat_cast_eq_div S.hi
    have hhd : (0 : ℝ) < (S.hi.den : ℝ) := by exact_mod_cast S.hi.den_pos
    have hhn : (0 : ℝ) < (S.hi.num : ℝ) := by exact_mod_cast hhiNum
    have hinvHi : ((invRange48 S).1 : ℝ) ≤ (1 / (S.hi : ℝ)) * (scale48Z : ℝ) := by
      rw [hhiEq]; field_simp [hhd.ne', hhn.ne']; exact hR
    exact hinvHi.trans (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hsPos hs.2) hS48R.le)
  · have hdiv := Int.mul_ediv_add_emod ((S.lo.den : ℤ) * scale48Z) S.lo.num
    have hm := Int.emod_lt_of_pos ((S.lo.den : ℤ) * scale48Z) hloNum
    have hZ : (S.lo.den : ℤ) * scale48Z ≤ ((S.lo.den : ℤ) * scale48Z / S.lo.num + 1) * S.lo.num := by
      nlinarith only [hdiv, hm]
    have hR : (S.lo.den : ℝ) * (scale48Z : ℝ) ≤ ((invRange48 S).2 : ℝ) * (S.lo.num : ℝ) := by
      dsimp [invRange48]; exact_mod_cast hZ
    have hloEq := rat_cast_eq_div S.lo
    have hld : (0 : ℝ) < (S.lo.den : ℝ) := by exact_mod_cast S.lo.den_pos
    have hln : (0 : ℝ) < (S.lo.num : ℝ) := by exact_mod_cast hloNum
    have hinvLo : (1 / (S.lo : ℝ)) * (scale48Z : ℝ) ≤ ((invRange48 S).2 : ℝ) := by
      rw [hloEq]; field_simp [hld.ne', hln.ne']; linarith only [hR]
    exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hloR hs.1) hS48R.le).trans hinvLo

def momentBr48 (linI quadI t2I sI s2I invSI yI : ℤ × ℤ) : ℤ × ℤ :=
  let z := idivS 2 (imul48 (isub (isub t2I s2I) yI) invSI)
  let z2 := isq48 z
  let yHalf := idivS 2 yI
  iadd (imul48 z linI) (imul48 (imul48 sI (isub z2 yHalf)) quadI)

private theorem momentBr48_sound {linI quadI t2I sI s2I invSI yI : ℤ × ℤ} {t s y : ℝ}
    (hlin : IContains linI ((linearPart : ℝ) * (scale48Z : ℝ)))
    (hquad : IContains quadI ((quadraticPart : ℝ) * (scale48Z : ℝ)))
    (ht2 : IContains t2I (t ^ 2 * (scale48Z : ℝ)))
    (hsI : IContains sI (s * (scale48Z : ℝ)))
    (hs2 : IContains s2I (s ^ 2 * (scale48Z : ℝ)))
    (hinv : IContains invSI ((1 / s) * (scale48Z : ℝ)))
    (hy : IContains yI (y * (scale48Z : ℝ))) :
    let z := (t ^ 2 - s ^ 2 - y) / (2 * s)
    IContains (momentBr48 linI quadI t2I sI s2I invSI yI)
      (((linearPart : ℝ) * z + (quadraticPart : ℝ) * s * (z ^ 2 - y / 2)) * (scale48Z : ℝ)) := by
  intro z
  have hnum : IContains (isub (isub t2I s2I) yI) ((t ^ 2 - s ^ 2 - y) * (scale48Z : ℝ)) := by
    rw [show (t ^ 2 - s ^ 2 - y) * (scale48Z : ℝ) =
      t ^ 2 * (scale48Z : ℝ) - s ^ 2 * (scale48Z : ℝ) - y * (scale48Z : ℝ) by ring]
    exact isub_sound (isub_sound ht2 hs2) hy
  have hprod : IContains (imul48 (isub (isub t2I s2I) yI) invSI) (((t ^ 2 - s ^ 2 - y) / s) * (scale48Z : ℝ)) := by
    rw [show ((t ^ 2 - s ^ 2 - y) / s) * (scale48Z : ℝ) =
      (t ^ 2 - s ^ 2 - y) * (1 / s) * (scale48Z : ℝ) by ring]
    exact imul48_sound hnum hinv
  have hz : IContains (idivS 2 (imul48 (isub (isub t2I s2I) yI) invSI)) (z * (scale48Z : ℝ)) := by
    refine idivS_sound (by decide) ?_
    rw [show z * (scale48Z : ℝ) * ((2 : ℤ) : ℝ) = ((t ^ 2 - s ^ 2 - y) / s) * (scale48Z : ℝ) by
      dsimp [z]; push_cast; ring]
    exact hprod
  have hz2 := isq48_sound hz
  have hy2 : IContains (idivS 2 yI) ((y / 2) * (scale48Z : ℝ)) := by
    refine idivS_sound (by decide) ?_
    rw [show (y / 2) * (scale48Z : ℝ) * ((2 : ℤ) : ℝ) = y * (scale48Z : ℝ) by push_cast; ring]
    exact hy
  have h2 : IContains (isub (isq48 (idivS 2 (imul48 (isub (isub t2I s2I) yI) invSI))) (idivS 2 yI))
      ((z ^ 2 - y / 2) * (scale48Z : ℝ)) := by
    rw [show (z ^ 2 - y / 2) * (scale48Z : ℝ) = z ^ 2 * (scale48Z : ℝ) - (y / 2) * (scale48Z : ℝ) by ring]
    exact isub_sound hz2 hy2
  have hq1 := imul48_sound hsI h2
  have hq2 := imul48_sound hq1 hquad
  have hl1 := imul48_sound hz hlin
  dsimp only [momentBr48]
  rw [show ((linearPart : ℝ) * z + (quadraticPart : ℝ) * s * (z ^ 2 - y / 2)) * (scale48Z : ℝ) =
    z * (linearPart : ℝ) * (scale48Z : ℝ) + s * (z ^ 2 - y / 2) * (quadraticPart : ℝ) * (scale48Z : ℝ) by ring]
  exact iadd_sound hl1 hq2

def momentLeaf48Core (tI t2I linI quadI ecc2I : ℤ × ℤ) (ampMul capRhs : ℤ)
    (S : Bounds) (u40 : ℤ) : Bool :=
  if 0 < S.lo.num && S.hi.num ≤ 2 * (S.hi.den : ℤ) then
    let sI := toIBounds scale48Z S
    let s2I := isq48 sI
    let radI := sqrtPair48 (isub (scale48Z, scale48Z) (idivS 4 s2I))
    let invSI := invRange48 S
    let yLowI := isq48 (isub tI sI)
    let br1 := momentBr48 linI quadI t2I sI s2I invSI yLowI
    let m1 := (imul48 radI br1).2
    let u48 := u40 * 256
    if (u48 + m1) * ampMul ≤ capRhs then
      let br2 := momentBr48 linI quadI t2I sI s2I invSI ecc2I
      let m2 := (imul48 radI br2).2
      decide ((u48 + m2) * ampMul ≤ capRhs)
    else false
  else false

private theorem momentLeaf48Core_sound {T B : Bounds} {cap : ℚ} {t s y : ℝ} {u40 : ℤ}
    (ht : Contains T t) (hsB : Contains B s) (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2)
    (hu : acosCheck40Num B.lo.num (2 * (B.lo.den : ℤ)) u40 = true)
    (ck : momentLeaf48Core (toIBounds scale48Z T) (isq48 (toIBounds scale48Z T))
      (ptIBounds48 linearPart) (ptIBounds48 quadraticPart) (ptIBounds48 (eccentricity ^ 2))
      (amplitude.num * (cap.den : ℤ)) (cap.num * (amplitude.den : ℤ) * scale48Z) B u40 = true) :
    markPay t s y ≤ (cap : ℝ) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by exact_mod_cast hS
  have ampR : (0 : ℝ) < (amplitude : ℝ) := by
    change 0 < ((((279412533 : ℚ) / 10 ^ 8) + ((170031312 : ℚ) / 10 ^ 8) : ℚ) : ℝ)
    norm_num
  have ampQ : (0 : ℚ) < amplitude := by exact_mod_cast ampR
  have haNum : 0 < amplitude.num := Rat.num_pos.mpr ampQ
  have haDenR : (0 : ℝ) < (amplitude.den : ℝ) := by exact_mod_cast amplitude.den_pos
  have hcDenR : (0 : ℝ) < (cap.den : ℝ) := by exact_mod_cast cap.den_pos
  unfold momentLeaf48Core at ck
  by_cases hB : (0 < B.lo.num && B.hi.num ≤ 2 * (B.hi.den : ℤ)) = true
  · simp only [hB, ite_true] at ck
    obtain ⟨hB1n, hB2n⟩ := Bool.and_eq_true_iff.mp hB
    have hB1 : 0 < B.lo := Rat.num_pos.mp (of_decide_eq_true hB1n)
    have hB2 : B.hi ≤ 2 := by
      have hZ : B.hi.num ≤ 2 * (B.hi.den : ℤ) := of_decide_eq_true hB2n
      have hR : (B.hi.num : ℝ) ≤ 2 * (B.hi.den : ℝ) := by exact_mod_cast hZ
      have hd : (0 : ℝ) < (B.hi.den : ℝ) := by exact_mod_cast B.hi.den_pos
      have hR2 : (B.hi : ℝ) ≤ 2 := by rw [← Rat.num_div_den B.hi]; push_cast; rw [div_le_iff₀ hd]; exact hR
      exact_mod_cast hR2
    have sl : (0 : ℝ) < (B.lo : ℝ) := by exact_mod_cast hB1
    have sp : 0 < s := sl.trans_le hsB.1
    have hs2le : s ≤ 2 := hsB.2.trans (by exact_mod_cast hB2)
    have hradNonneg : 0 ≤ 1 - s ^ 2 / 4 := by nlinarith only [sp, hs2le]
    let tIV := toIBounds scale48Z T
    let t2IV := isq48 tIV
    let sIV := toIBounds scale48Z B
    let s2IV := isq48 sIV
    have htI := toIBounds_sound hS ht
    have ht2I := isq48_sound htI
    have hsI := toIBounds_sound hS hsB
    have hs2I := isq48_sound hsI
    have hs2div : IContains (idivS 4 s2IV) ((s ^ 2 / 4) * (scale48Z : ℝ)) := by
      refine idivS_sound (by decide) ?_
      rw [show (s ^ 2 / 4) * (scale48Z : ℝ) * ((4 : ℤ) : ℝ) = s ^ 2 * (scale48Z : ℝ) by push_cast; ring]
      exact hs2I
    have hradIn : IContains (isub (scale48Z, scale48Z) (idivS 4 s2IV)) ((1 - s ^ 2 / 4) * (scale48Z : ℝ)) := by
      rw [show (1 - s ^ 2 / 4) * (scale48Z : ℝ) = (scale48Z : ℝ) - (s ^ 2 / 4) * (scale48Z : ℝ) by ring]
      exact isub_sound ⟨le_rfl, le_rfl⟩ hs2div
    have hrad := (sqrtPair48_sound hradNonneg hradIn).2
    have hinv := invRange48_sound hB1 hsB
    have hlin := ptIBounds48_sound linearPart
    have hquad := ptIBounds48_sound quadraticPart
    have hecc := ptIBounds48_sound (eccentricity ^ 2)
    have hsub : IContains (isub tIV sIV) ((t - s) * (scale48Z : ℝ)) := by
      rw [show (t - s) * (scale48Z : ℝ) = t * (scale48Z : ℝ) - s * (scale48Z : ℝ) by ring]
      exact isub_sound htI hsI
    have hyLow := isq48_sound hsub
    have hden2 : 0 < 2 * (B.lo.den : ℤ) := by positivity
    have hxHalf : ((B.lo.num : ℝ) / ((2 * (B.lo.den : ℤ) : ℤ) : ℝ)) ≤ s / 2 := by
      have hloEq := rat_cast_eq_div B.lo
      have h1 : (B.lo : ℝ) ≤ s := hsB.1
      rw [hloEq] at h1
      push_cast
      rw [show (B.lo.num : ℝ) / (2 * (B.lo.den : ℝ)) = ((B.lo.num : ℝ) / (B.lo.den : ℝ)) / 2 by ring]
      linarith only [h1]
    have ac := acosCheck40Num_sound hden2 hu hxHalf
    set br1 := momentBr48 (ptIBounds48 linearPart) (ptIBounds48 quadraticPart) t2IV sIV s2IV
      (invRange48 B) (isq48 (isub tIV sIV))
    set m1 := (imul48 (sqrtPair48 (isub (scale48Z, scale48Z) (idivS 4 s2IV))) br1).2
    set br2 := momentBr48 (ptIBounds48 linearPart) (ptIBounds48 quadraticPart) t2IV sIV s2IV
      (invRange48 B) (ptIBounds48 (eccentricity ^ 2))
    set m2 := (imul48 (sqrtPair48 (isub (scale48Z, scale48Z) (idivS 4 s2IV))) br2).2
    split_ifs at ck with hm1
    · have hm2 : (u40 * 256 + m2) * (amplitude.num * (cap.den : ℤ)) ≤
          cap.num * (amplitude.den : ℤ) * scale48Z := of_decide_eq_true ck
      have endAt {y0 : ℝ} {yI : ℤ × ℤ} (hy0 : IContains yI (y0 * (scale48Z : ℝ)))
          (hcap : (u40 * 256 + (imul48 (sqrtPair48 (isub (scale48Z, scale48Z) (idivS 4 s2IV)))
            (momentBr48 (ptIBounds48 linearPart) (ptIBounds48 quadraticPart) t2IV sIV s2IV
              (invRange48 B) yI)).2) *
            (amplitude.num * (cap.den : ℤ)) ≤ cap.num * (amplitude.den : ℤ) * scale48Z) :
          Geometry.Circle.HarmonicCircleMass.capMass linearPart quadraticPart t s y0 ≤ (cap : ℝ) / (amplitude : ℝ) := by
        have hbr := momentBr48_sound hlin hquad ht2I hsI hs2I hinv hy0
        have hmul := (imul48_sound hrad hbr).2
        set m := (imul48 (sqrtPair48 (isub (scale48Z, scale48Z) (idivS 4 s2IV)))
          (momentBr48 (ptIBounds48 linearPart) (ptIBounds48 quadraticPart) t2IV sIV s2IV
            (invRange48 B) yI)).2
        have hprod : Real.sqrt (1 - s ^ 2 / 4) * ((linearPart : ℝ) * ((t ^ 2 - s ^ 2 - y0) / (2 * s)) +
            (quadraticPart : ℝ) * s * (((t ^ 2 - s ^ 2 - y0) / (2 * s)) ^ 2 - y0 / 2)) ≤ (m : ℝ) / (scale48Z : ℝ) :=
          (le_div_iff₀ hSR).mpr (by simpa [mul_assoc] using hmul)
        have hsum : Geometry.Circle.HarmonicCircleMass.capMass linearPart quadraticPart t s y0 ≤
            (u40 : ℝ) / (scale40Z : ℝ) + (m : ℝ) / (scale48Z : ℝ) := by
          unfold Geometry.Circle.HarmonicCircleMass.capMass
          exact add_le_add ac hprod
        have hboundR : (u40 : ℝ) / (scale40Z : ℝ) + (m : ℝ) / (scale48Z : ℝ) ≤ (cap : ℝ) / (amplitude : ℝ) := by
          have hSrel : (scale48Z : ℝ) = (scale40Z : ℝ) * 256 := by norm_num [scale48Z, scale40Z]
          have hcast : ((u40 * 256 + m : ℤ) : ℝ) * ((amplitude.num : ℝ) * (cap.den : ℝ)) ≤
              ((cap.num : ℝ) * (amplitude.den : ℝ)) * (scale48Z : ℝ) := by exact_mod_cast hcap
          have hampEq := rat_cast_eq_div amplitude
          have hcapEq := rat_cast_eq_div cap
          have hsumEq : (u40 : ℝ) / (scale40Z : ℝ) + (m : ℝ) / (scale48Z : ℝ) =
              ((u40 * 256 + m : ℤ) : ℝ) / (scale48Z : ℝ) := by
            rw [hSrel]; push_cast; ring
          have hprodR : ((u40 * 256 + m : ℤ) : ℝ) / (scale48Z : ℝ) * ((amplitude.num : ℝ) / (amplitude.den : ℝ)) ≤
              (cap.num : ℝ) / (cap.den : ℝ) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSR haDenR) hcDenR]
            linarith only [hcast]
          rw [← hampEq, ← hcapEq, ← hsumEq] at hprodR
          exact (le_div_iff₀ ampR).mpr hprodR
        exact hsum.trans hboundR
      have lowBound := endAt hyLow (by simpa [m1, br1] using hm1)
      have highBound := endAt (by rw [Rat.cast_pow] at hecc; exact hecc) (by simpa [m2, br2] using hm2)
      have total := Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints
        (by
          change 0 ≤ (((((279412533 : ℚ) / 10 ^ 8) + (3 / 2) * ((170031312 : ℚ) / 10 ^ 8)) /
            (((279412533 : ℚ) / 10 ^ 8) + ((170031312 : ℚ) / 10 ^ 8)) : ℚ) : ℝ)
          norm_num) sp ⟨low, high⟩ lowBound highBound
      rw [combine, mul_comm (amplitude : ℝ) _]; exact (le_div_iff₀ ampR).mp total
  · simp only [hB, Bool.false_eq_true, ite_false] at ck

abbrev BoundCert := Lower.NativeKernel.K11Fast.BoundCert

abbrev decodeBoundCert (arr : Array ℤ) : Option BoundCert :=
  Lower.NativeKernel.K11Fast.decodeBoundCert arr

section NativeCertCheck
open Lower.Classification.NativeBridge Lower.Classification.NativeIntervalBridge

private theorem int_ediv_eq_of_ratio {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d = c * b) (S : ℤ) : a * S / b = c * S / d := by
  have h1 := Int.mul_ediv_add_emod (a * S) b
  have h2 := Int.mul_ediv_add_emod (c * S) d
  have r1a := Int.emod_nonneg (a * S) (ne_of_gt hb)
  have r1b := Int.emod_lt_of_pos (a * S) hb
  have r2a := Int.emod_nonneg (c * S) (ne_of_gt hd)
  have r2b := Int.emod_lt_of_pos (c * S) hd
  have hmul : (a * S) * d = (c * S) * b := by linarith [congrArg (· * S) h]
  have hlt1 : (a * S / b) * (b * d) < ((c * S / d) + 1) * (b * d) := by nlinarith
  have hlt2 : (c * S / d) * (b * d) < ((a * S / b) + 1) * (b * d) := by nlinarith
  have hbd : 0 < b * d := mul_pos hb hd
  have hle1 : a * S / b < c * S / d + 1 := lt_of_mul_lt_mul_right hlt1 hbd.le
  have hle2 : c * S / d < a * S / b + 1 := lt_of_mul_lt_mul_right hlt2 hbd.le
  omega

private theorem q_cross_eq {q : Lower.NativeKernel.Q} (hq : 0 < q.den) :
    q.num * ((toRat q).den : ℤ) = (toRat q).num * (q.den : ℤ) := by
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hq
  have hqd : (0 : ℚ) < ((toRat q).den : ℚ) := by exact_mod_cast (toRat q).den_pos
  have h1 : (q.num : ℚ) / (q.den : ℚ) = ((toRat q).num : ℚ) / ((toRat q).den : ℚ) :=
    (Rat.num_div_den (toRat q)).symm
  have h2 : (q.num : ℚ) * ((toRat q).den : ℚ) = ((toRat q).num : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff hd.ne' hqd.ne').mp h1
  exact_mod_cast h2

private theorem q_num_pos_iff {q : Lower.NativeKernel.Q} (hq : 0 < q.den) :
    (0 < q.num) ↔ (0 < (toRat q).num) := by
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hq
  have h1 : (0 < q.num) ↔ (0 : ℚ) < toRat q := by
    rw [toRat, div_pos_iff_of_pos_right hd]
    exact_mod_cast Iff.rfl
  exact h1.trans Rat.num_pos.symm

private theorem q_le_two_iff {q : Lower.NativeKernel.Q} (hq : 0 < q.den) :
    (q.num ≤ 2 * (q.den : ℤ)) ↔ ((toRat q).num ≤ 2 * ((toRat q).den : ℤ)) := by
  have hcross := q_cross_eq hq
  have hd : (0 : ℤ) < (q.den : ℤ) := by exact_mod_cast hq
  have hqd : (0 : ℤ) < ((toRat q).den : ℤ) := by exact_mod_cast (toRat q).den_pos
  constructor <;> intro h <;> nlinarith

private theorem k11_scale20_eq : Lower.NativeKernel.K11Fast.scale20Z = scale20Z := by decide
private theorem k11_scale40_eq : Lower.NativeKernel.K11Fast.scale40Z = scale40Z := by decide
private theorem k11_scale48_eq : Lower.NativeKernel.K11Fast.scale48Z = scale48Z := by decide
private theorem k11_scale60_eq : Lower.NativeKernel.K11Fast.scale60Z = (scale60 : ℤ) := by decide
private theorem cert_scale48_eq : Lower.NativeKernel.CertOracle.scale48 = scale48Z := by decide

private theorem toIBounds48_native_eq {S : Lower.NativeKernel.Bounds} (hS : ValidB S) :
    Lower.NativeKernel.CertOracle.toIBounds48 S = toIBounds scale48Z (toBounds S) := by
  unfold Lower.NativeKernel.CertOracle.toIBounds48 toIBounds toBounds
  rw [cert_scale48_eq]
  congr 1
  · exact int_ediv_eq_of_ratio (by exact_mod_cast hS.1) (by exact_mod_cast (toRat S.lo).den_pos) (q_cross_eq hS.1) scale48Z
  · congr 1
    exact int_ediv_eq_of_ratio (by exact_mod_cast hS.2) (by exact_mod_cast (toRat S.hi).den_pos) (q_cross_eq hS.2) scale48Z

private theorem bounds_cond_eq {S : Lower.NativeKernel.Bounds} (hS : ValidB S) :
    (0 < S.lo.num && S.hi.num ≤ 2 * (S.hi.den : ℤ)) =
      (0 < (toBounds S).lo.num && (toBounds S).hi.num ≤ 2 * ((toBounds S).hi.den : ℤ)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq, decide_eq_true_eq]
  exact and_congr (q_num_pos_iff hS.1) (q_le_two_iff hS.2)

private theorem invRange48_native_eq {S : Lower.NativeKernel.Bounds} (hS : ValidB S)
    (hlo : 0 < S.lo.num) (hhi : 0 < S.hi.num) :
    Lower.NativeKernel.CertOracle.invRange48 S = invRange48 (toBounds S) := by
  unfold Lower.NativeKernel.CertOracle.invRange48 invRange48 toBounds
  rw [cert_scale48_eq]
  have hloR : 0 < (toRat S.lo).num := (q_num_pos_iff hS.1).mp hlo
  have hhiR : 0 < (toRat S.hi).num := (q_num_pos_iff hS.2).mp hhi
  have hloCross : (S.lo.den : ℤ) * (toRat S.lo).num = ((toRat S.lo).den : ℤ) * S.lo.num := by
    linarith [q_cross_eq hS.1]
  have hhiCross : (S.hi.den : ℤ) * (toRat S.hi).num = ((toRat S.hi).den : ℤ) * S.hi.num := by
    linarith [q_cross_eq hS.2]
  apply Prod.ext
  · exact int_ediv_eq_of_ratio hhi hhiR hhiCross scale48Z
  · exact congrArg (· + 1) (int_ediv_eq_of_ratio hlo hloR hloCross scale48Z)

private theorem acosCheck40Num_native_eq {q : Lower.NativeKernel.Q} (hq : 0 < q.den) (u40 : ℤ) :
    Lower.NativeKernel.K11Fast.acosCheck40Num trig256 q.num (2 * (q.den : ℤ)) u40 =
      acosCheck40Num (toRat q).num (2 * ((toRat q).den : ℤ)) u40 := by
  have hd : (0 : ℤ) < (q.den : ℤ) := by exact_mod_cast hq
  have hqd : (0 : ℤ) < ((toRat q).den : ℤ) := by exact_mod_cast (toRat q).den_pos
  have hcross := q_cross_eq hq
  have hle1 : (2 * (q.den : ℤ) ≤ q.num) ↔ (2 * ((toRat q).den : ℤ) ≤ (toRat q).num) := by
    constructor <;> intro h <;> nlinarith
  have hcosEq : ∀ (k : ℕ) (d0 : ℤ),
      Lower.NativeKernel.K11Fast.cosHi60FromKD trig256 k d0 = cosHi60FromKD k d0 := by
    intro k d0
    unfold Lower.NativeKernel.K11Fast.cosHi60FromKD cosHi60FromKD
    rw [k11_scale60_eq]
    have hget : trig256.getD k (0, 0) = trig256[k]! := by
      rw [Array.getD_eq_getD_getElem?, getElem!_def]; rfl
    rw [hget]
  unfold Lower.NativeKernel.K11Fast.acosCheck40Num acosCheck40Num cosHi40
  rw [k11_scale40_eq, k11_scale20_eq, k11_scale60_eq]
  by_cases h1 : 2 * (q.den : ℤ) ≤ q.num
  · rw [ite_eq_left h1, ite_eq_left (hle1.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt hle1.mpr h1)]
    by_cases h2 : (decide (u40 < 0) || decide (8 * scale40Z / 5 < u40)) = true
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      dsimp only
      rw [hcosEq]
      congr 1
      apply decide_eq_decide.mpr
      generalize cosHi60FromKD (min 405 ((u40 + 2 ^ 31) / 2 ^ 32).toNat)
        ((u40 - ↑(min 405 ((u40 + 2 ^ 31) / 2 ^ 32).toNat) * 2 ^ 32) * scale20Z) = c
      constructor <;> intro h <;> nlinarith

private theorem cert_imul48_eq (a b : ℤ × ℤ) : Lower.NativeKernel.CertOracle.imul48 a b = imul48 a b := by
  unfold Lower.NativeKernel.CertOracle.imul48 imul48; rw [cert_scale48_eq]; rfl

private theorem cert_isq48_eq (a : ℤ × ℤ) : Lower.NativeKernel.CertOracle.isq48 a = isq48 a := by
  unfold Lower.NativeKernel.CertOracle.isq48 isq48; rw [cert_scale48_eq]; rfl

private theorem cert_sqrtPair48_eq (a : ℤ × ℤ) : Lower.NativeKernel.CertOracle.sqrtPair48 a = sqrtPair48 a := by
  unfold Lower.NativeKernel.CertOracle.sqrtPair48 sqrtPair48; rw [cert_scale48_eq]

private theorem cert_momentBr48_eq (linI quadI t2I sI s2I invSI yI : ℤ × ℤ) :
    Lower.NativeKernel.CertOracle.momentBr48 linI quadI t2I sI s2I invSI yI =
      momentBr48 linI quadI t2I sI s2I invSI yI := by
  unfold Lower.NativeKernel.CertOracle.momentBr48 momentBr48
  simp only [cert_imul48_eq, cert_isq48_eq]
  rfl

private theorem momentLeaf48Core_native_eq (tI t2I linI quadI ecc2I : ℤ × ℤ) (ampMul capRhs : ℤ)
    {S : Lower.NativeKernel.Bounds} (hS : ValidB S) (hle : toRat S.lo ≤ toRat S.hi) (u40 : ℤ) :
    Lower.NativeKernel.K11Fast.momentLeaf48Core tI t2I linI quadI ecc2I ampMul capRhs S u40 =
      momentLeaf48Core tI t2I linI quadI ecc2I ampMul capRhs (toBounds S) u40 := by
  unfold Lower.NativeKernel.K11Fast.momentLeaf48Core momentLeaf48Core
  rw [bounds_cond_eq hS]
  by_cases hc : (0 < (toBounds S).lo.num && (toBounds S).hi.num ≤ 2 * ((toBounds S).hi.den : ℤ)) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hlo : 0 < S.lo.num := (q_num_pos_iff hS.1).mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1)
    have hhi : 0 < S.hi.num := (q_num_pos_iff hS.2).mpr (Rat.num_pos.mpr ((Rat.num_pos.mp ((q_num_pos_iff hS.1).mp hlo)).trans_le hle))
    simp only [toIBounds48_native_eq hS, invRange48_native_eq hS hlo hhi, k11_scale48_eq,
      cert_isq48_eq, cert_imul48_eq, cert_sqrtPair48_eq, cert_momentBr48_eq]
    rfl
  · rw [ite_eq_right hc, ite_eq_right hc]

end NativeCertCheck

def checkMomCert (tI t2I linI quadI ecc2I : ℤ × ℤ) (ampMul capRhs : ℤ)
    (S : Bounds) : BoundCert → Bool
  | .leaf u40 =>
    0 < S.lo.num && S.hi.num ≤ 2 * (S.hi.den : ℤ) &&
    acosCheck40Num S.lo.num (2 * (S.lo.den : ℤ)) u40 &&
    momentLeaf48Core tI t2I linI quadI ecc2I ampMul capRhs S u40
  | .split l r =>
    checkMomCert tI t2I linI quadI ecc2I ampMul capRhs (Geometry.Circle.HarmonicCapTree.leftHalf S) l &&
    checkMomCert tI t2I linI quadI ecc2I ampMul capRhs (Geometry.Circle.HarmonicCapTree.rightHalf S) r

@[no_expose] def checkMomCertFast (tI t2I linI quadI ecc2I : ℤ × ℤ) (ampMul capRhs : ℤ)
    (S : Bounds) (cert : BoundCert) : Bool :=
  if S.lo ≤ S.hi then
    Lower.NativeKernel.K11Fast.checkMomCert trig256 tI t2I linI quadI ecc2I ampMul capRhs
      (Lower.Classification.NativeIntervalBridge.ofBounds S) cert
  else checkMomCert tI t2I linI quadI ecc2I ampMul capRhs S cert

private theorem checkMomCert_native_eq (tI t2I linI quadI ecc2I : ℤ × ℤ) (ampMul capRhs : ℤ)
    (S : Lower.NativeKernel.Bounds) (hS : Lower.Classification.NativeIntervalBridge.ValidB S)
    (hle : Lower.Classification.NativeBridge.toRat S.lo ≤ Lower.Classification.NativeBridge.toRat S.hi)
    (cert : BoundCert) :
    Lower.NativeKernel.K11Fast.checkMomCert trig256 tI t2I linI quadI ecc2I ampMul capRhs S cert =
      checkMomCert tI t2I linI quadI ecc2I ampMul capRhs (Lower.Classification.NativeIntervalBridge.toBounds S) cert := by
  induction cert generalizing S with
  | leaf u40 =>
    unfold Lower.NativeKernel.K11Fast.checkMomCert checkMomCert
    rw [bounds_cond_eq hS, acosCheck40Num_native_eq hS.1, momentLeaf48Core_native_eq tI t2I linI quadI ecc2I ampMul capRhs hS hle]
    rfl
  | split l r ihl ihr =>
    unfold Lower.NativeKernel.K11Fast.checkMomCert checkMomCert
    have hlV := Lower.Classification.NativeIntervalBridge.leftHalf_valid hS
    have hrV := Lower.Classification.NativeIntervalBridge.rightHalf_valid hS
    have hlLe : Lower.Classification.NativeBridge.toRat S.leftHalf.lo ≤ Lower.Classification.NativeBridge.toRat S.leftHalf.hi := by
      unfold Lower.NativeKernel.Bounds.leftHalf
      rw [Lower.Classification.NativeIntervalBridge.toRat_mid hS.1 hS.2]; linarith
    have hrLe : Lower.Classification.NativeBridge.toRat S.rightHalf.lo ≤ Lower.Classification.NativeBridge.toRat S.rightHalf.hi := by
      unfold Lower.NativeKernel.Bounds.rightHalf
      rw [Lower.Classification.NativeIntervalBridge.toRat_mid hS.1 hS.2]; linarith
    rw [ihl S.leftHalf hlV hlLe, ihr S.rightHalf hrV hrLe,
        Lower.Classification.NativeIntervalBridge.toBounds_leftHalf hS,
        Lower.Classification.NativeIntervalBridge.toBounds_rightHalf hS]

@[csimp] theorem checkMomCert_eq_fast : @checkMomCert = @checkMomCertFast := by
  funext tI t2I linI quadI ecc2I ampMul capRhs S cert
  unfold checkMomCertFast
  by_cases hle : S.lo ≤ S.hi
  · rw [ite_eq_left hle]
    have hV := Lower.Classification.NativeIntervalBridge.ofBounds_valid S
    have hB := Lower.Classification.NativeIntervalBridge.toBounds_ofBounds S
    have hle' : Lower.Classification.NativeBridge.toRat (Lower.Classification.NativeIntervalBridge.ofBounds S).lo ≤
        Lower.Classification.NativeBridge.toRat (Lower.Classification.NativeIntervalBridge.ofBounds S).hi := by
      simpa [Lower.Classification.NativeIntervalBridge.ofBounds, Lower.Classification.NativeBridge.toRat_ofRat] using hle
    rw [checkMomCert_native_eq tI t2I linI quadI ecc2I ampMul capRhs _ hV hle' cert, hB]
  · rw [ite_eq_right hle]

private theorem checkMomCert_sound {T S : Bounds} {cap : ℚ} {t s y : ℝ}
    (ht : Contains T t) (hs : Contains S s)
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2)
    (cert : BoundCert)
    (ok : checkMomCert (toIBounds scale48Z T) (isq48 (toIBounds scale48Z T))
      (ptIBounds48 linearPart) (ptIBounds48 quadraticPart) (ptIBounds48 (eccentricity ^ 2))
      (amplitude.num * (cap.den : ℤ)) (cap.num * (amplitude.den : ℤ) * scale48Z) S cert = true) :
    markPay t s y ≤ (cap : ℝ) := by
  induction cert generalizing S with
  | leaf u40 =>
    unfold checkMomCert at ok
    obtain ⟨h1, hck⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_, hu⟩ := Bool.and_eq_true_iff.mp h1
    exact momentLeaf48Core_sound ht hs low high hu hck
  | split l r ihl ihr =>
    unfold checkMomCert at ok
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp ok
    rcases Geometry.Circle.HarmonicCapTree.midpoint_cases hs with sL | sR
    · exact ihl sL hl
    · exact ihr sR hr


def trig256I54 : Array (Int64 × Int64) :=
  trig256.map fun (c, s) => (Int64.ofInt (c / 64), Int64.ofInt (s / 64))

private theorem trig256I54_bound {k : ℕ} (hk : k < 406) :
    let p := trig256I54.getD k (0, 0)
    |Real.cos ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (p.1.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 11 / (10 * (2 ^ 54 : ℝ)) ∧
    |Real.sin ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (p.2.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 11 / (10 * (2 ^ 54 : ℝ)) := by
  have hkSz : k < trig256I54.size := by simp [trig256I54, trig256]; exact hk
  have hget : trig256I54.getD k (0, 0) =
      (Int64.ofInt (chord60Mid true (((k : ℤ) : ℚ) / 256) / 64),
       Int64.ofInt (chord60Mid false (((k : ℤ) : ℚ) / 256) / 64)) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkSz]
    simp [trig256I54, trig256]
  rw [hget]
  have hk_range : |(((k : ℤ) : ℚ) / 256)| ≤ 7 := by
    have hk0 : (0 : ℚ) ≤ ((k : ℤ) : ℚ) / 256 := by positivity
    rw [abs_of_nonneg hk0]
    have hku : ((k : ℤ) : ℚ) ≤ 405 := by exact_mod_cast Nat.lt_succ_iff.mp hk
    linarith
  have step (cosine : Bool) :
      |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave cosine (((k : ℤ) : ℚ) / 256) -
        ((Int64.ofInt (chord60Mid cosine (((k : ℤ) : ℚ) / 256) / 64)).toInt : ℝ) / (2 ^ 54 : ℝ)| ≤
      11 / (10 * (2 ^ 54 : ℝ)) := by
    have hb := chord60Mid_bound cosine (((k : ℤ) : ℚ) / 256) hk_range
    set c := chord60Mid cosine (((k : ℤ) : ℚ) / 256)
    have hwave1 : |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave cosine (((k : ℤ) : ℚ) / 256)| ≤ 1 := by
      cases cosine <;> simp [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave, Real.abs_sin_le_one, Real.abs_cos_le_one]
    have hcAbs : |(c : ℝ) / (scale60 : ℝ)| ≤ 1 + 2 / (scale60 : ℝ) := by
      have hsub := abs_sub_abs_le_abs_sub ((c : ℝ) / (scale60 : ℝ))
        (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave cosine (((k : ℤ) : ℚ) / 256))
      rw [abs_sub_comm] at hsub
      have hhb : |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave cosine (((k : ℤ) : ℚ) / 256) -
          (c : ℝ) / (scale60 : ℝ)| ≤ 2 / (scale60 : ℝ) := by
        simpa [c] using hb
      linarith [hsub, hhb, hwave1]
    have hcZ : -(2 ^ 61 : ℤ) ≤ c ∧ c ≤ 2 ^ 61 := by
      have hS60 : (scale60 : ℝ) = 2 ^ 60 := by norm_num [scale60]
      rw [hS60] at hcAbs
      have h1 := (_root_.abs_le.mp hcAbs)
      have hlo : ((- (2 ^ 61 : ℤ) : ℤ) : ℝ) ≤ (c : ℝ) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 60)).mp h1.1
        push_cast; linarith
      have hhi : (c : ℝ) ≤ ((2 ^ 61 : ℤ) : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 60)).mp h1.2
        push_cast; linarith
      exact ⟨Int.cast_le.mp hlo, Int.cast_le.mp hhi⟩
    have hqZ : -(2 ^ 63 : ℤ) ≤ c / 64 ∧ c / 64 < 2 ^ 63 := by omega
    have hof : (Int64.ofInt (c / 64)).toInt = c / 64 := by
      rw [Int64.toInt_ofInt]; change (c / 64).bmod (2 ^ 64) = c / 64; exact Int.bmod_eq_of_le hqZ.1 hqZ.2
    rw [hof]
    have hdiv := Int.mul_ediv_add_emod c 64
    have hm0 := Int.emod_nonneg c (by decide : (64 : ℤ) ≠ 0)
    have hm1 := Int.emod_lt_of_pos c (by decide : (0 : ℤ) < 64)
    have hdivR : 64 * ((c / 64 : ℤ) : ℝ) + ((c % 64 : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast hdiv
    have hm0R : (0 : ℝ) ≤ ((c % 64 : ℤ) : ℝ) := by exact_mod_cast hm0
    have hm1R : ((c % 64 : ℤ) : ℝ) < 64 := by exact_mod_cast hm1
    have hdiff : |(c : ℝ) / (scale60 : ℝ) - ((c / 64 : ℤ) : ℝ) / (2 ^ 54 : ℝ)| ≤ 1 / (2 ^ 54 : ℝ) := by
      have hS60 : (scale60 : ℝ) = 64 * 2 ^ 54 := by norm_num [scale60]
      rw [hS60, ← hdivR]
      have heq : (64 * ((c / 64 : ℤ) : ℝ) + ((c % 64 : ℤ) : ℝ)) / (64 * 2 ^ 54) -
          ((c / 64 : ℤ) : ℝ) / (2 ^ 54 : ℝ) = ((c % 64 : ℤ) : ℝ) / (64 * 2 ^ 54) := by
        generalize (2 ^ 54 : ℝ) = P; ring
      rw [heq, abs_of_nonneg (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htri := abs_sub_le
      (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave cosine (((k : ℤ) : ℚ) / 256))
      ((c : ℝ) / (scale60 : ℝ)) (((c / 64 : ℤ) : ℝ) / (2 ^ 54 : ℝ))
    have hhb : |DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave cosine (((k : ℤ) : ℚ) / 256) -
        (c : ℝ) / (scale60 : ℝ)| ≤ 2 / (scale60 : ℝ) := by simpa [c] using hb
    have h260 : (2 : ℝ) / (scale60 : ℝ) ≤ 1 / (10 * (2 ^ 54 : ℝ)) := by norm_num [scale60]
    linarith [htri, hhb, hdiff, h260]
  exact ⟨by simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using step true,
         by simpa [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.wave] using step false⟩

private theorem trig256I54_tblBound :
    DiskCovering.N29.Lower.B17.K11.U64Proof.TrigTblBound trig256I54 :=
  fun hk => trig256I54_bound hk

private theorem toIBounds_sound' {S : ℤ} (hS : 0 < S) {B : Bounds} {x : ℝ}
    (hx : Contains B x) : DiskCovering.N29.Lower.B17.K11.U64Proof.IContains' (toIBounds S B) (x * (S : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  unfold toIBounds DiskCovering.N29.Lower.B17.K11.U64Proof.IContains'
  constructor
  · have hD : (0 : ℤ) < (B.lo.den : ℤ) := by exact_mod_cast B.lo.den_pos
    have hDR : (0 : ℝ) < (B.lo.den : ℝ) := by exact_mod_cast B.lo.den_pos
    have hmul : (B.lo.num * S / (B.lo.den : ℤ)) * (B.lo.den : ℤ) ≤ B.lo.num * S := Int.ediv_mul_le _ (ne_of_gt hD)
    have hR : ((B.lo.num * S / (B.lo.den : ℤ) : ℤ) : ℝ) * (B.lo.den : ℝ) ≤ (B.lo.num : ℝ) * (S : ℝ) := by exact_mod_cast hmul
    have hlo : (B.lo : ℝ) = (B.lo.num : ℝ) / (B.lo.den : ℝ) := Rat.cast_def B.lo
    have h1 : ((B.lo.num * S / (B.lo.den : ℤ) : ℤ) : ℝ) ≤ (B.lo : ℝ) * (S : ℝ) := by
      rw [hlo, div_mul_eq_mul_div, le_div_iff₀ hDR]; exact hR
    exact h1.trans (mul_le_mul_of_nonneg_right hx.1 hSR.le)
  · have hD : (0 : ℤ) < (B.hi.den : ℤ) := by exact_mod_cast B.hi.den_pos
    have hDR : (0 : ℝ) < (B.hi.den : ℝ) := by exact_mod_cast B.hi.den_pos
    have hmod := Int.mul_ediv_add_emod (B.hi.num * S) (B.hi.den : ℤ)
    have hlt := Int.emod_lt_of_pos (B.hi.num * S) hD
    have hmul : B.hi.num * S ≤ (B.hi.num * S / (B.hi.den : ℤ) + 1) * (B.hi.den : ℤ) := by nlinarith
    have hR : (B.hi.num : ℝ) * (S : ℝ) ≤ (((B.hi.num * S / (B.hi.den : ℤ) + 1 : ℤ)) : ℝ) * (B.hi.den : ℝ) := by exact_mod_cast hmul
    have hhi : (B.hi : ℝ) = (B.hi.num : ℝ) / (B.hi.den : ℝ) := Rat.cast_def B.hi
    have h1 : (B.hi : ℝ) * (S : ℝ) ≤ (((B.hi.num * S / (B.hi.den : ℤ) + 1 : ℤ)) : ℝ) := by
      rw [hhi, div_mul_eq_mul_div, div_le_iff₀ hDR]; exact hR
    exact (mul_le_mul_of_nonneg_right hx.2 hSR.le).trans (by simpa using h1)

private theorem ptIBounds48_sound' (q : ℚ) :
    DiskCovering.N29.Lower.B17.K11.U64Proof.IContains' (ptIBounds48 q) ((q : ℝ) * (scale48Z : ℝ)) :=
  toIBounds_sound' (by norm_num [scale48Z]) (pointBounds_contains q)

private theorem isub_sound' {a b : ℤ × ℤ} {x y : ℝ}
    (ha : DiskCovering.N29.Lower.B17.K11.U64Proof.IContains' a x)
    (hb : DiskCovering.N29.Lower.B17.K11.U64Proof.IContains' b y) :
    DiskCovering.N29.Lower.B17.K11.U64Proof.IContains' (isub a b) (x - y) := by
  unfold isub DiskCovering.N29.Lower.B17.K11.U64Proof.IContains'; push_cast; exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private theorem idivS_sound' {S : ℤ} (hS : 0 < S) {a : ℤ × ℤ} {x : ℝ}
    (ha : DiskCovering.N29.Lower.B17.K11.U64Proof.IContains' a (x * (S : ℝ))) :
    DiskCovering.N29.Lower.B17.K11.U64Proof.IContains' (idivS S a) x := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  unfold idivS DiskCovering.N29.Lower.B17.K11.U64Proof.IContains'; push_cast
  constructor
  · have hmul : (a.1 / S) * S ≤ a.1 := Int.ediv_mul_le a.1 (ne_of_gt hS)
    have hR : ((a.1 / S : ℤ) : ℝ) * (S : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast hmul
    nlinarith [ha.1]
  · have hmod := Int.mul_ediv_add_emod a.2 S
    have hlt := Int.emod_lt_of_pos a.2 hS
    have hmul : a.2 ≤ (a.2 / S + 1) * S := by nlinarith
    have hR : (a.2 : ℝ) ≤ ((a.2 / S : ℤ) + 1) * (S : ℝ) := by exact_mod_cast hmul
    nlinarith [ha.2]

private theorem isq48_sound' {a : ℤ × ℤ} {x : ℝ}
    (ha : DiskCovering.N29.Lower.B17.K11.U64Proof.IContains' a (x * (scale48Z : ℝ))) :
    DiskCovering.N29.Lower.B17.K11.U64Proof.IContains' (isq48 a) (x ^ 2 * (scale48Z : ℝ)) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  refine idivS_sound' hS ?_
  rw [show x ^ 2 * (scale48Z : ℝ) * (scale48Z : ℝ) = (x * (scale48Z : ℝ)) ^ 2 by ring]
  unfold isq DiskCovering.N29.Lower.B17.K11.U64Proof.IContains'
  by_cases h1 : 0 ≤ a.1
  · rw [ite_eq_left h1]; push_cast
    have h1R : (0 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast h1
    exact ⟨by nlinarith [ha.1, h1R], by nlinarith [ha.1, ha.2, h1R]⟩
  · rw [ite_eq_right h1]
    by_cases h2 : a.2 ≤ 0
    · rw [ite_eq_left h2]; push_cast
      have h2R : (a.2 : ℝ) ≤ 0 := by exact_mod_cast h2
      exact ⟨by nlinarith [ha.2, h2R], by nlinarith [ha.1, ha.2, h2R]⟩
    · rw [ite_eq_right h2]; push_cast
      refine ⟨by positivity, ?_⟩
      rcases le_total (x * (scale48Z : ℝ)) 0 with hx | hx
      · exact (by nlinarith [ha.1, hx] : _ ≤ (a.1 : ℝ) * (a.1 : ℝ)).trans (le_max_left _ _)
      · exact (by nlinarith [ha.2, hx] : _ ≤ (a.2 : ℝ) * (a.2 : ℝ)).trans (le_max_right _ _)

private theorem checkMomCertU64_sound {T S : Bounds} {cap : ℚ} {t s y : ℝ}
    (ht : Contains T t) (hs : Contains S s)
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2)
    (cert : BoundCert)
    (ok : Lower.NativeKernel.K11FastExt.checkMomCertU64 trig256I54
      (toIBounds scale48Z T) (isq48 (toIBounds scale48Z T))
      (ptIBounds48 linearPart) (ptIBounds48 quadraticPart) (ptIBounds48 (eccentricity ^ 2))
      (amplitude.num * (cap.den : ℤ)) (cap.num * (amplitude.den : ℤ) * scale48Z)
      S.lo.num S.lo.den S.hi.num S.hi.den cert = true) :
    markPay t s y ≤ (cap : ℝ) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  have hS48 : scale48Z = DiskCovering.N29.Lower.B17.K11.U64Proof.scale48Z := rfl
  have htI' := toIBounds_sound' hS ht
  have ht2I' := isq48_sound' htI'
  have hlin' := ptIBounds48_sound' linearPart
  have hquad' := ptIBounds48_sound' quadraticPart
  have hecc' : DiskCovering.N29.Lower.B17.K11.U64Proof.IContains' (ptIBounds48 (eccentricity ^ 2))
      ((eccentricity : ℝ) ^ 2 * (scale48Z : ℝ)) := by
    have h := ptIBounds48_sound' (eccentricity ^ 2); rwa [Rat.cast_pow] at h
  rw [hS48] at htI' ht2I' hlin' hquad' hecc'
  exact DiskCovering.N29.Lower.B17.K11.U64Proof.checkMomCertU64_sound_gen trig256I54 trig256I54_tblBound
    htI' ht2I' hlin' hquad' hecc' hs low high cert (by simpa only [← hS48] using ok)

def momentRunFast (T : Bounds) (cap : ℚ) (S : Bounds) (fuel : ℕ) : Bool :=
  let tI := toIBounds scale48Z T
  let t2I := isq48 tI
  let linI := ptIBounds48 linearPart
  let quadI := ptIBounds48 quadraticPart
  let ecc2I := ptIBounds48 (eccentricity ^ 2)
  let ampMul := amplitude.num * (cap.den : ℤ)
  let capRhs := cap.num * (amplitude.den : ℤ) * scale48Z
  match decodeBoundCert (Lower.NativeKernel.CertOracle.findMomSplit
      tI.1 tI.2 t2I.1 t2I.2 linI.1 linI.2 quadI.1 quadI.2 ecc2I.1 ecc2I.2
      ampMul capRhs S.lo.num S.lo.den S.hi.num S.hi.den fuel) with
  | some cert =>
    Lower.NativeKernel.K11FastExt.checkMomCertU64 trig256I54 tI t2I linI quadI ecc2I
      ampMul capRhs S.lo.num S.lo.den S.hi.num S.hi.den cert ||
    checkMomCert tI t2I linI quadI ecc2I ampMul capRhs S cert
  | none => false

theorem momentRunFast_sound {T S : Bounds} {cap : ℚ} {t s y : ℝ} (_k : ℕ)
    (ok : momentRunFast T cap S _k = true) (ht : Contains T t) (hs : Contains S s)
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2) :
    markPay t s y ≤ (cap : ℝ) := by
  unfold momentRunFast at ok
  dsimp only at ok
  split at ok
  · rcases Bool.or_eq_true_iff.mp ok with hU64 | hInt
    · exact checkMomCertU64_sound ht hs low high _ hU64
    · exact checkMomCert_sound ht hs low high _ hInt
  · simp at ok

def momentBoundFast (T : Bounds) (goal : ℚ) (S : Bounds) : ℕ → Option ℚ
  | 0 => momentBoundLeafFast T S
  | k + 1 =>
    match momentBoundLeafFast T S with
    | some v =>
      if v ≤ goal then some v
      else
        match momentBoundFast T goal (Geometry.Circle.HarmonicCapTree.leftHalf S) k,
              momentBoundFast T goal (Geometry.Circle.HarmonicCapTree.rightHalf S) k with
        | some a, some b => some (min v (max a b))
        | _, _ => some v
    | none =>
      match momentBoundFast T goal (Geometry.Circle.HarmonicCapTree.leftHalf S) k,
            momentBoundFast T goal (Geometry.Circle.HarmonicCapTree.rightHalf S) k with
      | some a, some b => some (max a b)
      | _, _ => none

theorem momentBoundFast_sound {T S : Bounds} {goal cap : ℚ} {t s y : ℝ} (k : ℕ)
    (ok : momentBoundFast T goal S k = some cap) (ht : Contains T t) (hs : Contains S s)
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2) :
    markPay t s y ≤ (cap : ℝ) := by
  induction k generalizing S cap with
  | zero => exact momentBoundLeafFast_sound ok ht hs low high
  | succ k ih =>
    unfold momentBoundFast at ok
    cases h0 : momentBoundLeafFast T S with
    | some v =>
      simp only [h0] at ok
      by_cases hg : v ≤ goal
      · simp only [hg, ite_true] at ok
        have hc : v = cap := Option.some.inj ok
        exact hc ▸ momentBoundLeafFast_sound h0 ht hs low high
      · simp only [hg, ite_false] at ok
        cases hl : momentBoundFast T goal (Geometry.Circle.HarmonicCapTree.leftHalf S) k with
        | none =>
          simp only [hl] at ok
          have hc : v = cap := Option.some.inj ok
          exact hc ▸ momentBoundLeafFast_sound h0 ht hs low high
        | some a =>
          cases hr : momentBoundFast T goal (Geometry.Circle.HarmonicCapTree.rightHalf S) k with
          | none =>
            simp only [hl, hr] at ok
            have hc : v = cap := Option.some.inj ok
            exact hc ▸ momentBoundLeafFast_sound h0 ht hs low high
          | some b =>
            simp only [hl, hr] at ok
            have hc : min v (max a b) = cap := Option.some.inj ok
            rw [← hc]
            rcases min_cases v (max a b) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin]
              exact momentBoundLeafFast_sound h0 ht hs low high
            · rw [hmin]
              rcases Geometry.Circle.HarmonicCapTree.midpoint_cases hs with l | r
              · exact (ih hl l).trans (by exact_mod_cast le_max_left a b)
              · exact (ih hr r).trans (by exact_mod_cast le_max_right a b)
    | none =>
      simp only [h0] at ok
      cases hl : momentBoundFast T goal (Geometry.Circle.HarmonicCapTree.leftHalf S) k with
      | none => simp only [hl] at ok; cases ok
      | some a =>
        cases hr : momentBoundFast T goal (Geometry.Circle.HarmonicCapTree.rightHalf S) k with
        | none => simp only [hl, hr] at ok; cases ok
        | some b =>
          simp only [hl, hr] at ok
          have hc : max a b = cap := Option.some.inj ok
          rw [← hc]
          rcases Geometry.Circle.HarmonicCapTree.midpoint_cases hs with l | r
          · exact (ih hl l).trans (by exact_mod_cast le_max_left a b)
          · exact (ih hr r).trans (by exact_mod_cast le_max_right a b)

def coverLeafFast (T : Bounds) (sc cap : ℚ) (S : Bounds) : Bool :=
  if eccentricity ≤ T.lo && 0 < S.lo && S.hi ≤ 2 then
    let rad := radical S
    if CheckSqrt (radicalIn S) rad then
      let ang := acosUpperFast (S.lo / 2)
      let pk := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.peak T S
      let up := amplitude * (ang + max (rad.lo * pk) (rad.hi * pk))
      decide (sc + up ≤ cap) && acosCheckFast (S.lo / 2) ang
    else false
  else false

def polyCorner48 (linI quadI : ℤ × ℤ) (kHalf : Bool) (eLo sPt wPt : ℤ) : ℤ :=
  let tLin := (if 0 ≤ wPt then linI.2 * wPt else linI.1 * wPt) / scale48Z + 1
  let w2Hi := if kHalf then (wPt * wPt) / (2 * scale48Z) + 1 else (wPt * wPt) / scale48Z + 1
  let f := w2Hi - eLo
  let tQuad :=
    if 0 ≤ f then ((quadI.2 * sPt / scale48Z + 1) * f) / scale48Z + 1
    else ((quadI.1 * sPt / scale48Z) * f) / scale48Z + 1
  tLin + tQuad

def corners48 (linI quadI : ℤ × ℤ) (kHalf : Bool) (eLo : ℤ) (sI wI : ℤ × ℤ) : ℤ :=
  max (max (polyCorner48 linI quadI kHalf eLo sI.1 wI.1) (polyCorner48 linI quadI kHalf eLo sI.2 wI.1))
      (max (polyCorner48 linI quadI kHalf eLo sI.1 wI.2) (polyCorner48 linI quadI kHalf eLo sI.2 wI.2))

private theorem ediv_S_ub (n S : ℤ) (hS : 0 < S) :
    (n : ℝ) ≤ ((n / S + 1 : ℤ) : ℝ) * (S : ℝ) := by
  have hdiv := Int.mul_ediv_add_emod n S
  have hm := Int.emod_lt_of_pos n hS
  exact_mod_cast (by nlinarith only [hdiv, hm] : n ≤ (n / S + 1) * S)

private theorem ediv_S_lb (n S : ℤ) (hS : 0 < S) :
    ((n / S : ℤ) : ℝ) * (S : ℝ) ≤ (n : ℝ) := by
  have hdiv := Int.mul_ediv_add_emod n S
  have hm := Int.emod_nonneg n (ne_of_gt hS)
  exact_mod_cast (by nlinarith only [hdiv, hm] : (n / S) * S ≤ n)

private theorem polyCorner48_sound {linI quadI : ℤ × ℤ} {kHalf : Bool} {eLo sPt wPt : ℤ} {e : ℝ}
    (hlin : IContains linI ((linearPart : ℝ) * (scale48Z : ℝ)))
    (hquad : IContains quadI ((quadraticPart : ℝ) * (scale48Z : ℝ)))
    (hq0 : 0 ≤ quadI.1) (hsPt : 0 ≤ sPt) (he : (eLo : ℝ) ≤ e * (scale48Z : ℝ)) :
    DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly (linearPart : ℝ) (quadraticPart : ℝ) (if kHalf then (1 / 2 : ℝ) else 1) e
      ((sPt : ℝ) / (scale48Z : ℝ)) ((wPt : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ) ≤
      (polyCorner48 linI quadI kHalf eLo sPt wPt : ℝ) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  have hS2 : (0 : ℤ) < 2 * scale48Z := by norm_num [scale48Z]
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by exact_mod_cast hS
  have hquadNN : 0 ≤ (quadraticPart : ℝ) := by
    have h0 : (0 : ℝ) ≤ (quadI.1 : ℝ) := by exact_mod_cast hq0
    nlinarith [h0, hquad.1, hSR]
  have hs0 : 0 ≤ (sPt : ℝ) / (scale48Z : ℝ) := div_nonneg (by exact_mod_cast hsPt) hSR.le
  have hlinBound : (linearPart : ℝ) * (wPt : ℝ) ≤
      (((if 0 ≤ wPt then linI.2 * wPt else linI.1 * wPt) / scale48Z + 1 : ℤ) : ℝ) := by
    by_cases hw : 0 ≤ wPt
    · simp only [hw, ite_true]
      have hmul : (linearPart : ℝ) * (scale48Z : ℝ) * (wPt : ℝ) ≤ (linI.2 : ℝ) * (wPt : ℝ) :=
        mul_le_mul_of_nonneg_right hlin.2 (by exact_mod_cast hw)
      have hub := ediv_S_ub (linI.2 * wPt) scale48Z hS
      rw [Int.cast_mul] at hub
      rw [show (linearPart : ℝ) * (wPt : ℝ) = ((linearPart : ℝ) * (scale48Z : ℝ) * (wPt : ℝ)) / (scale48Z : ℝ) by
        field_simp [hSR.ne']]
      exact (div_le_iff₀ hSR).mpr (hmul.trans hub)
    · simp only [hw, ite_false]
      have hwn : (wPt : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hw).le
      have hmul : (linearPart : ℝ) * (scale48Z : ℝ) * (wPt : ℝ) ≤ (linI.1 : ℝ) * (wPt : ℝ) :=
        mul_le_mul_of_nonpos_right hlin.1 hwn
      have hub := ediv_S_ub (linI.1 * wPt) scale48Z hS
      rw [Int.cast_mul] at hub
      rw [show (linearPart : ℝ) * (wPt : ℝ) = ((linearPart : ℝ) * (scale48Z : ℝ) * (wPt : ℝ)) / (scale48Z : ℝ) by
        field_simp [hSR.ne']]
      exact (div_le_iff₀ hSR).mpr (hmul.trans hub)
  set w2Hi : ℤ := if kHalf then (wPt * wPt) / (2 * scale48Z) + 1 else (wPt * wPt) / scale48Z + 1
  have hw2 : (if kHalf then (1 / 2 : ℝ) else 1) * ((wPt : ℝ) / (scale48Z : ℝ)) ^ 2 * (scale48Z : ℝ) ≤
      (w2Hi : ℝ) := by
    cases kHalf
    · dsimp [w2Hi]
      have hub := ediv_S_ub (wPt * wPt) scale48Z hS
      rw [Int.cast_mul] at hub
      rw [show (1 : ℝ) * ((wPt : ℝ) / (scale48Z : ℝ)) ^ 2 * (scale48Z : ℝ) =
        ((wPt : ℝ) * (wPt : ℝ)) / (scale48Z : ℝ) by field_simp [hSR.ne']]
      exact (div_le_iff₀ hSR).mpr hub
    · dsimp [w2Hi]
      have hub := ediv_S_ub (wPt * wPt) (2 * scale48Z) hS2
      have h2S : ((2 * scale48Z : ℤ) : ℝ) = 2 * (scale48Z : ℝ) := by push_cast; rfl
      rw [Int.cast_mul, h2S] at hub
      rw [show (1 / 2 : ℝ) * ((wPt : ℝ) / (scale48Z : ℝ)) ^ 2 * (scale48Z : ℝ) =
        ((wPt : ℝ) * (wPt : ℝ)) / (2 * (scale48Z : ℝ)) by field_simp [hSR.ne']]
      exact (div_le_iff₀ (by positivity)).mpr hub
  set f : ℤ := w2Hi - eLo
  have hfBound : ((if kHalf then (1 / 2 : ℝ) else 1) * ((wPt : ℝ) / (scale48Z : ℝ)) ^ 2 - e) *
      (scale48Z : ℝ) ≤ (f : ℝ) := by
    dsimp [f]; push_cast
    nlinarith only [hw2, he]
  have hqsNN : 0 ≤ (quadraticPart : ℝ) * ((sPt : ℝ) / (scale48Z : ℝ)) := mul_nonneg hquadNN hs0
  have hqLo : ((quadI.1 * sPt / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ) ≤
      (quadraticPart : ℝ) * ((sPt : ℝ) / (scale48Z : ℝ)) := by
    have hlb := ediv_S_lb (quadI.1 * sPt) scale48Z hS
    have hmul : (quadI.1 : ℝ) * (sPt : ℝ) ≤ (quadraticPart : ℝ) * (scale48Z : ℝ) * (sPt : ℝ) :=
      mul_le_mul_of_nonneg_right hquad.1 (by exact_mod_cast hsPt)
    rw [Int.cast_mul] at hlb
    rw [div_le_iff₀ hSR]
    calc ((quadI.1 * sPt / scale48Z : ℤ) : ℝ) ≤ (quadI.1 : ℝ) * (sPt : ℝ) / (scale48Z : ℝ) :=
          (le_div_iff₀ hSR).mpr hlb
      _ ≤ (quadraticPart : ℝ) * (scale48Z : ℝ) * (sPt : ℝ) / (scale48Z : ℝ) :=
          div_le_div_of_nonneg_right hmul hSR.le
      _ = (quadraticPart : ℝ) * ((sPt : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ) := by field_simp [hSR.ne']
  have hqHi : (quadraticPart : ℝ) * ((sPt : ℝ) / (scale48Z : ℝ)) ≤
      ((quadI.2 * sPt / scale48Z + 1 : ℤ) : ℝ) / (scale48Z : ℝ) := by
    have hub := ediv_S_ub (quadI.2 * sPt) scale48Z hS
    have hmul : (quadraticPart : ℝ) * (scale48Z : ℝ) * (sPt : ℝ) ≤ (quadI.2 : ℝ) * (sPt : ℝ) :=
      mul_le_mul_of_nonneg_right hquad.2 (by exact_mod_cast hsPt)
    rw [Int.cast_mul] at hub
    rw [le_div_iff₀ hSR]
    calc (quadraticPart : ℝ) * ((sPt : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ)
        = (quadraticPart : ℝ) * (scale48Z : ℝ) * (sPt : ℝ) / (scale48Z : ℝ) := by field_simp [hSR.ne']
      _ ≤ (quadI.2 : ℝ) * (sPt : ℝ) / (scale48Z : ℝ) := div_le_div_of_nonneg_right hmul hSR.le
      _ ≤ ((quadI.2 * sPt / scale48Z + 1 : ℤ) : ℝ) := (div_le_iff₀ hSR).mpr hub
  have hqBound : (quadraticPart : ℝ) * ((sPt : ℝ) / (scale48Z : ℝ)) *
      (((if kHalf then (1 / 2 : ℝ) else 1) * ((wPt : ℝ) / (scale48Z : ℝ)) ^ 2 - e) * (scale48Z : ℝ)) ≤
      ((if 0 ≤ f then ((quadI.2 * sPt / scale48Z + 1) * f) / scale48Z + 1
        else ((quadI.1 * sPt / scale48Z) * f) / scale48Z + 1 : ℤ) : ℝ) := by
    have step1 := mul_le_mul_of_nonneg_left hfBound hqsNN
    by_cases hf : 0 ≤ f
    · simp only [hf, ite_true]
      have hfR : (0 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
      have step2 := mul_le_mul_of_nonneg_right hqHi hfR
      have hub := ediv_S_ub ((quadI.2 * sPt / scale48Z + 1) * f) scale48Z hS
      rw [Int.cast_mul] at hub
      have step3 : ((quadI.2 * sPt / scale48Z + 1 : ℤ) : ℝ) / (scale48Z : ℝ) * (f : ℝ) ≤
          (((quadI.2 * sPt / scale48Z + 1) * f / scale48Z + 1 : ℤ) : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hSR]; exact hub
      exact step1.trans (step2.trans step3)
    · simp only [hf, ite_false]
      have hfR : (f : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hf).le
      have step2 := mul_le_mul_of_nonpos_right hqLo hfR
      have hub := ediv_S_ub ((quadI.1 * sPt / scale48Z) * f) scale48Z hS
      rw [Int.cast_mul] at hub
      have step3 : ((quadI.1 * sPt / scale48Z : ℤ) : ℝ) / (scale48Z : ℝ) * (f : ℝ) ≤
          (((quadI.1 * sPt / scale48Z) * f / scale48Z + 1 : ℤ) : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hSR]; exact hub
      exact step1.trans (step2.trans step3)
  dsimp only [polyCorner48, DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly]
  have halg : ((linearPart : ℝ) * ((wPt : ℝ) / (scale48Z : ℝ)) +
      (quadraticPart : ℝ) * ((sPt : ℝ) / (scale48Z : ℝ)) *
        ((if kHalf then (1 / 2 : ℝ) else 1) * ((wPt : ℝ) / (scale48Z : ℝ)) ^ 2 - e)) * (scale48Z : ℝ) =
      (linearPart : ℝ) * (wPt : ℝ) +
      (quadraticPart : ℝ) * ((sPt : ℝ) / (scale48Z : ℝ)) *
        (((if kHalf then (1 / 2 : ℝ) else 1) * ((wPt : ℝ) / (scale48Z : ℝ)) ^ 2 - e) * (scale48Z : ℝ)) := by
    field_simp [hSR.ne']
  rw [halg, Int.cast_add]
  exact add_le_add hlinBound hqBound

private theorem corners48_sound {linI quadI : ℤ × ℤ} {kHalf : Bool} {eLo : ℤ} {sI wI : ℤ × ℤ} {e s w : ℝ}
    (hlin : IContains linI ((linearPart : ℝ) * (scale48Z : ℝ)))
    (hquad : IContains quadI ((quadraticPart : ℝ) * (scale48Z : ℝ)))
    (hq0 : 0 ≤ quadI.1) (hs0 : 0 ≤ sI.1) (he : (eLo : ℝ) ≤ e * (scale48Z : ℝ))
    (hs : IContains sI (s * (scale48Z : ℝ))) (hw : IContains wI (w * (scale48Z : ℝ))) :
    DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly (linearPart : ℝ) (quadraticPart : ℝ) (if kHalf then (1 / 2 : ℝ) else 1) e s w *
      (scale48Z : ℝ) ≤ (corners48 linI quadI kHalf eLo sI wI : ℝ) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by exact_mod_cast hS
  have hquadNN : 0 ≤ (quadraticPart : ℝ) := by
    have h0 : (0 : ℝ) ≤ (quadI.1 : ℝ) := by exact_mod_cast hq0
    nlinarith [h0, hquad.1, hSR]
  have hsLo : 0 ≤ sI.1 := hs0
  have hsHi : 0 ≤ sI.2 := hs0.trans (by exact_mod_cast ((by exact_mod_cast hs.1.trans hs.2 : (sI.1 : ℝ) ≤ (sI.2 : ℝ))))
  let b : ℝ := linearPart
  let c : ℝ := quadraticPart
  let k : ℝ := if kHalf then (1 / 2 : ℝ) else 1
  have hk0 : 0 ≤ k := by cases kHalf <;> norm_num [k]
  let cap : ℝ := (corners48 linI quadI kHalf eLo sI wI : ℝ) / (scale48Z : ℝ)
  have hsR : Contains ⟨(sI.1 : ℚ) / (scale48Z : ℚ), (sI.2 : ℚ) / (scale48Z : ℚ)⟩ s := by
    constructor <;> push_cast
    · exact (div_le_iff₀ hSR).mpr hs.1
    · exact (le_div_iff₀ hSR).mpr hs.2
  have hwR : Contains ⟨(wI.1 : ℚ) / (scale48Z : ℚ), (wI.2 : ℚ) / (scale48Z : ℚ)⟩ w := by
    constructor <;> push_cast
    · exact (div_le_iff₀ hSR).mpr hw.1
    · exact (le_div_iff₀ hSR).mpr hw.2
  have hs0R : 0 ≤ s := by
    have : (0 : ℝ) ≤ (sI.1 : ℝ) := by exact_mod_cast hs0
    nlinarith [this, hs.1, hSR]
  have ends (wPt : ℤ) (hwPt : wPt = wI.1 ∨ wPt = wI.2) :
      DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly b c k e ((sI.1 : ℝ) / (scale48Z : ℝ)) ((wPt : ℝ) / (scale48Z : ℝ)) ≤ cap ∧
      DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly b c k e ((sI.2 : ℝ) / (scale48Z : ℝ)) ((wPt : ℝ) / (scale48Z : ℝ)) ≤ cap := by
    rcases hwPt with rfl | rfl
    · constructor
      · refine (le_div_iff₀ hSR).mpr ((polyCorner48_sound hlin hquad hq0 hsLo he).trans ?_)
        unfold corners48; push_cast; exact (le_max_left _ _).trans (le_max_left _ _)
      · refine (le_div_iff₀ hSR).mpr ((polyCorner48_sound hlin hquad hq0 hsHi he).trans ?_)
        unfold corners48; push_cast; exact (le_max_right _ _).trans (le_max_left _ _)
    · constructor
      · refine (le_div_iff₀ hSR).mpr ((polyCorner48_sound hlin hquad hq0 hsLo he).trans ?_)
        unfold corners48; push_cast; exact (le_max_left _ _).trans (le_max_right _ _)
      · refine (le_div_iff₀ hSR).mpr ((polyCorner48_sound hlin hquad hq0 hsHi he).trans ?_)
        unfold corners48; push_cast; exact (le_max_right _ _).trans (le_max_right _ _)
  have fix (wPt : ℤ) (hwPt : wPt = wI.1 ∨ wPt = wI.2) :
      DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly b c k e s ((wPt : ℝ) / (scale48Z : ℝ)) ≤ cap := by
    obtain ⟨l, h⟩ := ends wPt hwPt
    unfold DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly at l h ⊢
    by_cases sign : 0 ≤ k * ((wPt : ℝ) / (scale48Z : ℝ)) ^ 2 - e
    · have stop := mul_le_mul_of_nonneg_right hsR.2 (mul_nonneg hquadNN sign)
      dsimp at stop; push_cast at stop; nlinarith only [h, stop]
    · have stop := mul_le_mul_of_nonpos_right hsR.1 (mul_nonpos_of_nonneg_of_nonpos hquadNN (le_of_not_ge sign))
      dsimp at stop; push_cast at stop; nlinarith only [l, stop]
  have low := fix wI.1 (Or.inl rfl)
  have high := fix wI.2 (Or.inr rfl)
  unfold DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly at low high ⊢
  have low' : c * s * k * (((wI.1 : ℚ) / (scale48Z : ℚ) : ℚ) : ℝ) ^ 2 + b * (((wI.1 : ℚ) / (scale48Z : ℚ) : ℚ) : ℝ) -
      c * s * e ≤ cap := by
    push_cast; linarith only [low]
  have high' : c * s * k * (((wI.2 : ℚ) / (scale48Z : ℚ) : ℚ) : ℝ) ^ 2 + b * (((wI.2 : ℚ) / (scale48Z : ℚ) : ℚ) : ℝ) -
      c * s * e ≤ cap := by
    push_cast; linarith only [high]
  have hpeak := Geometry.Circle.HarmonicCapEnvelope.quadratic_le_of_endpoints (a := c * s * k) (b := b) (c := -(c * s * e))
    (bound := cap) (mul_nonneg (mul_nonneg hquadNN hs0R) hk0) hwR
    (by linarith only [low']) (by linarith only [high'])
  exact (le_div_iff₀ hSR).mp (by linarith only [hpeak])

def coverLeaf48Core (tI t2MinusEcc2 linI quadI eccI : ℤ × ℤ) (e1Lo ampMul remRhs : ℤ)
    (S : Bounds) (u40 : ℤ) : Bool :=
  if 0 < S.lo.num && S.hi.num ≤ 2 * (S.hi.den : ℤ) then
    let sI := toIBounds scale48Z S
    let s2I := isq48 sI
    let radI := sqrtPair48 (isub (scale48Z, scale48Z) (idivS 4 s2I))
    let invSI := invRange48 S
    let w0I := (max (-eccI.2) (tI.1 - sI.2), min eccI.2 (tI.2 - sI.1))
    let w1I := isub (idivS 2 (imul48 t2MinusEcc2 invSI)) (idivS 2 sI)
    let pk48 := max (corners48 linI quadI true 0 sI w0I) (corners48 linI quadI false e1Lo sI w1I)
    let m48 := (if 0 ≤ pk48 then radI.2 * pk48 else radI.1 * pk48) / scale48Z + 1
    decide ((u40 * 256 + m48) * ampMul ≤ remRhs)
  else false

private theorem coverLeaf48Core_sound {T B : Bounds} {sc bound : ℚ} {t s y : ℝ} {u40 : ℤ}
    (ht : Contains T t) (hsB : Contains B s) (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2)
    (hShell : shellPay t ≤ (sc : ℝ))
    (hu : acosCheck40Num B.lo.num (2 * (B.lo.den : ℤ)) u40 = true)
    (ck : coverLeaf48Core (toIBounds scale48Z T)
      (isub (isq48 (toIBounds scale48Z T)) (ptIBounds48 (eccentricity ^ 2)))
      (ptIBounds48 linearPart) (ptIBounds48 quadraticPart) (ptIBounds48 eccentricity)
      (idivS 2 (ptIBounds48 (eccentricity ^ 2))).1
      (amplitude.num * ((bound - sc).den : ℤ)) ((bound - sc).num * (amplitude.den : ℤ) * scale48Z) B u40 = true) :
    shellPay t + markPay t s y ≤ (bound : ℝ) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by exact_mod_cast hS
  have ampR : (0 : ℝ) < (amplitude : ℝ) := by
    change 0 < ((((279412533 : ℚ) / 10 ^ 8) + ((170031312 : ℚ) / 10 ^ 8) : ℚ) : ℝ)
    norm_num
  have ampQ : (0 : ℚ) < amplitude := by exact_mod_cast ampR
  have haNum : 0 < amplitude.num := Rat.num_pos.mpr ampQ
  have haDenR : (0 : ℝ) < (amplitude.den : ℝ) := by exact_mod_cast amplitude.den_pos
  have hremDenR : (0 : ℝ) < ((bound - sc).den : ℝ) := by exact_mod_cast (bound - sc).den_pos
  have quad_nn : 0 ≤ (quadraticPart : ℝ) := by
    apply Rat.cast_nonneg.mpr
    have h1 : 0 ≤ m 1 := (price_checks.1 1).2.1
    have h2 : 0 ≤ m 2 := (price_checks.1 2).2.1
    unfold quadraticPart amplitude
    positivity
  have hquadQ : (0 : ℚ) ≤ quadraticPart := by exact_mod_cast quad_nn
  have hq0 : 0 ≤ (ptIBounds48 quadraticPart).1 :=
    Int.ediv_nonneg (mul_nonneg (Rat.num_nonneg.mpr hquadQ) hS.le) (by positivity)
  unfold coverLeaf48Core at ck
  by_cases hB : (0 < B.lo.num && B.hi.num ≤ 2 * (B.hi.den : ℤ)) = true
  · simp only [hB, ite_true] at ck
    obtain ⟨hB1n, hB2n⟩ := Bool.and_eq_true_iff.mp hB
    have hB1 : 0 < B.lo := Rat.num_pos.mp (of_decide_eq_true hB1n)
    have hB2 : B.hi ≤ 2 := by
      have hZ : B.hi.num ≤ 2 * (B.hi.den : ℤ) := of_decide_eq_true hB2n
      have hR : (B.hi.num : ℝ) ≤ 2 * (B.hi.den : ℝ) := by exact_mod_cast hZ
      have hd : (0 : ℝ) < (B.hi.den : ℝ) := by exact_mod_cast B.hi.den_pos
      have hR2 : (B.hi : ℝ) ≤ 2 := by rw [← Rat.num_div_den B.hi]; push_cast; rw [div_le_iff₀ hd]; exact hR
      exact_mod_cast hR2
    have E0 : 0 ≤ (eccentricity : ℝ) := by norm_num [eccentricity, B18.Classification.Eighteen.Chord.q]
    have sl : (0 : ℝ) < (B.lo : ℝ) := by exact_mod_cast hB1
    have ss : 0 < s := sl.trans_le hsB.1
    have hs2le : s ≤ 2 := hsB.2.trans (by exact_mod_cast hB2)
    have hradNonneg : 0 ≤ 1 - s ^ 2 / 4 := by nlinarith only [ss, hs2le]
    let tIV := toIBounds scale48Z T
    let t2IV := isq48 tIV
    let sIV := toIBounds scale48Z B
    let s2IV := isq48 sIV
    let ecc2IV := ptIBounds48 (eccentricity ^ 2)
    have htI := toIBounds_sound hS ht
    have ht2I := isq48_sound htI
    have hsI := toIBounds_sound hS hsB
    have hs2I := isq48_sound hsI
    have hs0I : 0 ≤ sIV.1 :=
      Int.ediv_nonneg (mul_nonneg (Rat.num_pos.mpr hB1).le hS.le) (by positivity)
    have hs2div : IContains (idivS 4 s2IV) ((s ^ 2 / 4) * (scale48Z : ℝ)) := by
      refine idivS_sound (by decide) ?_
      rw [show (s ^ 2 / 4) * (scale48Z : ℝ) * ((4 : ℤ) : ℝ) = s ^ 2 * (scale48Z : ℝ) by push_cast; ring]
      exact hs2I
    have hradIn : IContains (isub (scale48Z, scale48Z) (idivS 4 s2IV)) ((1 - s ^ 2 / 4) * (scale48Z : ℝ)) := by
      rw [show (1 - s ^ 2 / 4) * (scale48Z : ℝ) = (scale48Z : ℝ) - (s ^ 2 / 4) * (scale48Z : ℝ) by ring]
      exact isub_sound ⟨le_rfl, le_rfl⟩ hs2div
    have hrad := (sqrtPair48_sound hradNonneg hradIn).2
    have hinv := invRange48_sound hB1 hsB
    have hlin := ptIBounds48_sound linearPart
    have hquad := ptIBounds48_sound quadraticPart
    have hecc := ptIBounds48_sound eccentricity
    have hecc2 : IContains ecc2IV ((eccentricity : ℝ) ^ 2 * (scale48Z : ℝ)) := by
      have h := ptIBounds48_sound (eccentricity ^ 2); rwa [Rat.cast_pow] at h
    have he1 : IContains (idivS 2 ecc2IV) (((eccentricity : ℝ) ^ 2 / 2) * (scale48Z : ℝ)) := by
      refine idivS_sound (by decide) ?_
      rw [show ((eccentricity : ℝ) ^ 2 / 2) * (scale48Z : ℝ) * ((2 : ℤ) : ℝ) = (eccentricity : ℝ) ^ 2 * (scale48Z : ℝ) by
        push_cast; ring]
      exact hecc2
    have within : -(eccentricity : ℝ) ≤ t - s ∧ t - s ≤ (eccentricity : ℝ) := by
      constructor
      · by_contra! h
        have bad := mul_self_lt_mul_self E0 (show (eccentricity : ℝ) < -(t - s) by linarith)
        nlinarith only [bad, low, high]
      · by_contra! h
        have bad := mul_self_lt_mul_self E0 h
        nlinarith only [bad, low, high]
    have hw0 : IContains (max (-(ptIBounds48 eccentricity).2) (tIV.1 - sIV.2),
        min (ptIBounds48 eccentricity).2 (tIV.2 - sIV.1))
        ((t - s) * (scale48Z : ℝ)) := by
      have hts := isub_sound htI hsI
      dsimp [isub] at hts
      constructor
      · push_cast; exact max_le (by nlinarith [within.1, hecc.2, hSR]) (by linarith [hts.1])
      · push_cast; exact le_min (by nlinarith [within.2, hecc.2, hSR]) (by linarith [hts.2])
    have ht2e : IContains (isub t2IV ecc2IV)
        ((t ^ 2 - (eccentricity : ℝ) ^ 2) * (scale48Z : ℝ)) := by
      rw [show (t ^ 2 - (eccentricity : ℝ) ^ 2) * (scale48Z : ℝ) =
        t ^ 2 * (scale48Z : ℝ) - (eccentricity : ℝ) ^ 2 * (scale48Z : ℝ) by ring]
      exact isub_sound ht2I hecc2
    have hw1 : IContains (isub (idivS 2 (imul48 (isub t2IV ecc2IV) (invRange48 B)))
        (idivS 2 sIV)) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.projection (eccentricity : ℝ) t s * (scale48Z : ℝ)) := by
      have hm1 : IContains (imul48 (isub t2IV ecc2IV) (invRange48 B))
          (((t ^ 2 - (eccentricity : ℝ) ^ 2) / s) * (scale48Z : ℝ)) := by
        rw [show ((t ^ 2 - (eccentricity : ℝ) ^ 2) / s) * (scale48Z : ℝ) =
          (t ^ 2 - (eccentricity : ℝ) ^ 2) * (1 / s) * (scale48Z : ℝ) by ring]
        exact imul48_sound ht2e hinv
      have hd1 : IContains (idivS 2 (imul48 (isub t2IV ecc2IV) (invRange48 B)))
          (((t ^ 2 - (eccentricity : ℝ) ^ 2) / (2 * s)) * (scale48Z : ℝ)) := by
        refine idivS_sound (by decide) ?_
        rw [show ((t ^ 2 - (eccentricity : ℝ) ^ 2) / (2 * s)) * (scale48Z : ℝ) * ((2 : ℤ) : ℝ) =
          ((t ^ 2 - (eccentricity : ℝ) ^ 2) / s) * (scale48Z : ℝ) by push_cast; ring]
        exact hm1
      have hd2 : IContains (idivS 2 sIV) ((s / 2) * (scale48Z : ℝ)) := by
        refine idivS_sound (by decide) ?_
        rw [show (s / 2) * (scale48Z : ℝ) * ((2 : ℤ) : ℝ) = s * (scale48Z : ℝ) by push_cast; ring]
        exact hsI
      have hsub := isub_sound hd1 hd2
      have hproj : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.projection (eccentricity : ℝ) t s =
          (t ^ 2 - (eccentricity : ℝ) ^ 2) / (2 * s) - s / 2 := by
        unfold DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.projection; field_simp [ss.ne']; ring
      rw [hproj, show ((t ^ 2 - (eccentricity : ℝ) ^ 2) / (2 * s) - s / 2) * (scale48Z : ℝ) =
        ((t ^ 2 - (eccentricity : ℝ) ^ 2) / (2 * s)) * (scale48Z : ℝ) - (s / 2) * (scale48Z : ℝ) by ring]
      exact hsub
    have hden2 : 0 < 2 * (B.lo.den : ℤ) := by positivity
    have hxHalf : ((B.lo.num : ℝ) / ((2 * (B.lo.den : ℤ) : ℤ) : ℝ)) ≤ s / 2 := by
      have hloEq := rat_cast_eq_div B.lo
      have h1 : (B.lo : ℝ) ≤ s := hsB.1
      rw [hloEq] at h1
      push_cast
      rw [show (B.lo.num : ℝ) / (2 * (B.lo.den : ℝ)) = ((B.lo.num : ℝ) / (B.lo.den : ℝ)) / 2 by ring]
      linarith only [h1]
    have ac := acosCheck40Num_sound hden2 hu hxHalf
    set radI := sqrtPair48 (isub (scale48Z, scale48Z) (idivS 4 s2IV))
    set w0I := (max (-(ptIBounds48 eccentricity).2) (tIV.1 - sIV.2),
      min (ptIBounds48 eccentricity).2 (tIV.2 - sIV.1))
    set w1I := isub (idivS 2 (imul48 (isub t2IV ecc2IV) (invRange48 B))) (idivS 2 sIV)
    set pk48 := max (corners48 (ptIBounds48 linearPart) (ptIBounds48 quadraticPart) true 0 sIV w0I)
      (corners48 (ptIBounds48 linearPart) (ptIBounds48 quadraticPart) false (idivS 2 ecc2IV).1 sIV w1I)
    set m48 := (if 0 ≤ pk48 then radI.2 * pk48 else radI.1 * pk48) / scale48Z + 1
    have hchk : (u40 * 256 + m48) * (amplitude.num * ((bound - sc).den : ℤ)) ≤
        (bound - sc).num * (amplitude.den : ℤ) * scale48Z := of_decide_eq_true ck
    have H0 := corners48_sound (kHalf := true) hlin hquad hq0 hs0I (by rw [Int.cast_zero, zero_mul]) hsI hw0
    have H1 := corners48_sound (kHalf := false) hlin hquad hq0 hs0I he1.1 hsI hw1
    have hpk0 : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly (linearPart : ℝ) (quadraticPart : ℝ) (1 / 2 : ℝ) 0 s (t - s) ≤
        (pk48 : ℝ) / (scale48Z : ℝ) := by
      refine (le_div_iff₀ hSR).mpr (le_trans (by simpa only [ite_true] using H0) ?_)
      dsimp [pk48]; push_cast; exact le_max_left _ _
    have hpk1 : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly (linearPart : ℝ) (quadraticPart : ℝ) 1 ((eccentricity : ℝ) ^ 2 / 2) s
        (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.projection (eccentricity : ℝ) t s) ≤ (pk48 : ℝ) / (scale48Z : ℝ) := by
      refine (le_div_iff₀ hSR).mpr (le_trans (by simpa only [Bool.false_eq_true, ite_false] using H1) ?_)
      dsimp [pk48]; push_cast; exact le_max_right _ _
    have product {v : ℝ} (hv : v ≤ (pk48 : ℝ) / (scale48Z : ℝ)) :
        Real.sqrt (1 - s ^ 2 / 4) * v ≤ (m48 : ℝ) / (scale48Z : ℝ) := by
      have step := mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg (1 - s ^ 2 / 4))
      by_cases sign : 0 ≤ pk48
      · have sR : 0 ≤ (pk48 : ℝ) / (scale48Z : ℝ) := div_nonneg (by exact_mod_cast sign) hSR.le
        have hub := ediv_S_ub (radI.2 * pk48) scale48Z hS
        rw [Int.cast_mul] at hub
        have h2 : Real.sqrt (1 - s ^ 2 / 4) * ((pk48 : ℝ) / (scale48Z : ℝ)) ≤
            ((radI.2 : ℝ) / (scale48Z : ℝ)) * ((pk48 : ℝ) / (scale48Z : ℝ)) :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀ hSR).mpr hrad.2) sR
        have h3 : ((radI.2 : ℝ) / (scale48Z : ℝ)) * ((pk48 : ℝ) / (scale48Z : ℝ)) ≤
            (m48 : ℝ) / (scale48Z : ℝ) := by
          dsimp [m48]; simp only [sign, ite_true]
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSR hSR) hSR, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hub hSR.le
        exact step.trans (h2.trans h3)
      · have sR : (pk48 : ℝ) / (scale48Z : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (not_le.mp sign).le) hSR.le
        have hub := ediv_S_ub (radI.1 * pk48) scale48Z hS
        rw [Int.cast_mul] at hub
        have h2 : Real.sqrt (1 - s ^ 2 / 4) * ((pk48 : ℝ) / (scale48Z : ℝ)) ≤
            ((radI.1 : ℝ) / (scale48Z : ℝ)) * ((pk48 : ℝ) / (scale48Z : ℝ)) :=
          mul_le_mul_of_nonpos_right ((div_le_iff₀ hSR).mpr hrad.1) sR
        have h3 : ((radI.1 : ℝ) / (scale48Z : ℝ)) * ((pk48 : ℝ) / (scale48Z : ℝ)) ≤
            (m48 : ℝ) / (scale48Z : ℝ) := by
          dsimp [m48]; simp only [sign, ite_false]
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSR hSR) hSR, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hub hSR.le
        exact step.trans (h2.trans h3)
    let bd : ℝ := (u40 : ℝ) / (scale40Z : ℝ) + (m48 : ℝ) / (scale48Z : ℝ)
    have endpoint {z w k e : ℝ} (eq : (t ^ 2 - s ^ 2 - z) / (2 * s) = w) (alg : w ^ 2 - z / 2 = k * w ^ 2 - e)
        (price : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly (linearPart : ℝ) (quadraticPart : ℝ) k e s w ≤ (pk48 : ℝ) / (scale48Z : ℝ)) :
        Geometry.Circle.HarmonicCircleMass.capMass linearPart quadraticPart t s z ≤ bd := by
      unfold Geometry.Circle.HarmonicCircleMass.capMass; rw [eq, alg]; exact add_le_add ac (product price)
    have E := Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints (b := (linearPart : ℝ)) (c := (quadraticPart : ℝ))
      quad_nn ss ⟨low, high⟩ (bound := bd) (t := t)
    have left := endpoint (w := t - s) (z := (t - s) ^ 2) (k := 1 / 2) (e := 0)
      (by field_simp [ss.ne']; ring) (by ring) hpk0
    have right := endpoint (w := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.projection (eccentricity : ℝ) t s) (z := (eccentricity : ℝ) ^ 2)
      (k := 1) (e := (eccentricity : ℝ) ^ 2 / 2) rfl (by ring) hpk1
    have hMark : markPay t s y ≤ (amplitude : ℝ) * bd := by
      rw [combine]
      exact mul_le_mul_of_nonneg_left (E left right) ampR.le
    have hcost : (amplitude : ℝ) * bd ≤ (bound : ℝ) - (sc : ℝ) := by
      have hSrel : (scale48Z : ℝ) = (scale40Z : ℝ) * 256 := by norm_num [scale48Z, scale40Z]
      have hcast : ((u40 * 256 + m48 : ℤ) : ℝ) * ((amplitude.num : ℝ) * ((bound - sc).den : ℝ)) ≤
          (((bound - sc).num : ℝ) * (amplitude.den : ℝ)) * (scale48Z : ℝ) := by exact_mod_cast hchk
      have hampEq := rat_cast_eq_div amplitude
      have hremEq := rat_cast_eq_div (bound - sc)
      have hbdEq : bd = ((u40 * 256 + m48 : ℤ) : ℝ) / (scale48Z : ℝ) := by
        dsimp [bd]; rw [hSrel]; push_cast; ring
      have hdiff : ((bound - sc : ℚ) : ℝ) = (bound : ℝ) - (sc : ℝ) := by push_cast; ring
      rw [← hdiff, hbdEq, hampEq, hremEq]
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos haDenR hSR) hremDenR]
      linarith only [hcast]
    linarith only [hShell, hMark, hcost]
  · simp only [hB, Bool.false_eq_true, ite_false] at ck

def checkCovCert (tI t2MinusEcc2 linI quadI eccI : ℤ × ℤ) (e1Lo ampMul remRhs : ℤ)
    (S : Bounds) : BoundCert → Bool
  | .leaf u40 =>
    0 < S.lo.num && S.hi.num ≤ 2 * (S.hi.den : ℤ) &&
    acosCheck40Num S.lo.num (2 * (S.lo.den : ℤ)) u40 &&
    coverLeaf48Core tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs S u40
  | .split l r =>
    checkCovCert tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs (Geometry.Circle.HarmonicCapTree.leftHalf S) l &&
    checkCovCert tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs (Geometry.Circle.HarmonicCapTree.rightHalf S) r

@[no_expose] def checkCovCertFast (tI t2MinusEcc2 linI quadI eccI : ℤ × ℤ) (e1Lo ampMul remRhs : ℤ)
    (S : Bounds) (cert : BoundCert) : Bool :=
  if S.lo ≤ S.hi then
    Lower.NativeKernel.K11Fast.checkCovCert trig256 tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs
      (Lower.Classification.NativeIntervalBridge.ofBounds S) cert
  else checkCovCert tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs S cert

private theorem cert_polyCorner48_eq (linI quadI : ℤ × ℤ) (kHalf : Bool) (eLo sPt wPt : ℤ) :
    Lower.NativeKernel.CertOracle.polyCorner48 linI quadI kHalf eLo sPt wPt =
      polyCorner48 linI quadI kHalf eLo sPt wPt := by
  unfold Lower.NativeKernel.CertOracle.polyCorner48 polyCorner48
  rw [cert_scale48_eq]

private theorem cert_corners48_eq (linI quadI : ℤ × ℤ) (kHalf : Bool) (eLo : ℤ) (sI wI : ℤ × ℤ) :
    Lower.NativeKernel.CertOracle.corners48 linI quadI kHalf eLo sI wI =
      corners48 linI quadI kHalf eLo sI wI := by
  unfold Lower.NativeKernel.CertOracle.corners48 corners48
  simp only [cert_polyCorner48_eq]

private theorem coverLeaf48Core_native_eq (tI t2MinusEcc2 linI quadI eccI : ℤ × ℤ)
    (e1Lo ampMul remRhs : ℤ) {S : Lower.NativeKernel.Bounds}
    (hS : Lower.Classification.NativeIntervalBridge.ValidB S)
    (hle : Lower.Classification.NativeBridge.toRat S.lo ≤ Lower.Classification.NativeBridge.toRat S.hi) (u40 : ℤ) :
    Lower.NativeKernel.K11Fast.coverLeaf48Core tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs S u40 =
      coverLeaf48Core tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs (Lower.Classification.NativeIntervalBridge.toBounds S) u40 := by
  unfold Lower.NativeKernel.K11Fast.coverLeaf48Core coverLeaf48Core
  rw [bounds_cond_eq hS]
  by_cases hc : (0 < (Lower.Classification.NativeIntervalBridge.toBounds S).lo.num &&
      (Lower.Classification.NativeIntervalBridge.toBounds S).hi.num ≤ 2 * ((Lower.Classification.NativeIntervalBridge.toBounds S).hi.den : ℤ)) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hlo : 0 < S.lo.num := (q_num_pos_iff hS.1).mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1)
    have hhi : 0 < S.hi.num := (q_num_pos_iff hS.2).mpr (Rat.num_pos.mpr ((Rat.num_pos.mp ((q_num_pos_iff hS.1).mp hlo)).trans_le hle))
    simp only [toIBounds48_native_eq hS, invRange48_native_eq hS hlo hhi, k11_scale48_eq,
      cert_isq48_eq, cert_imul48_eq, cert_sqrtPair48_eq, cert_corners48_eq]
    rfl
  · rw [ite_eq_right hc, ite_eq_right hc]

private theorem checkCovCert_native_eq (tI t2MinusEcc2 linI quadI eccI : ℤ × ℤ) (e1Lo ampMul remRhs : ℤ)
    (S : Lower.NativeKernel.Bounds) (hS : Lower.Classification.NativeIntervalBridge.ValidB S)
    (hle : Lower.Classification.NativeBridge.toRat S.lo ≤ Lower.Classification.NativeBridge.toRat S.hi)
    (cert : BoundCert) :
    Lower.NativeKernel.K11Fast.checkCovCert trig256 tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs S cert =
      checkCovCert tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs (Lower.Classification.NativeIntervalBridge.toBounds S) cert := by
  induction cert generalizing S with
  | leaf u40 =>
    unfold Lower.NativeKernel.K11Fast.checkCovCert checkCovCert
    rw [bounds_cond_eq hS, acosCheck40Num_native_eq hS.1, coverLeaf48Core_native_eq tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs hS hle]
    rfl
  | split l r ihl ihr =>
    unfold Lower.NativeKernel.K11Fast.checkCovCert checkCovCert
    have hlV := Lower.Classification.NativeIntervalBridge.leftHalf_valid hS
    have hrV := Lower.Classification.NativeIntervalBridge.rightHalf_valid hS
    have hlLe : Lower.Classification.NativeBridge.toRat S.leftHalf.lo ≤ Lower.Classification.NativeBridge.toRat S.leftHalf.hi := by
      unfold Lower.NativeKernel.Bounds.leftHalf
      rw [Lower.Classification.NativeIntervalBridge.toRat_mid hS.1 hS.2]; linarith
    have hrLe : Lower.Classification.NativeBridge.toRat S.rightHalf.lo ≤ Lower.Classification.NativeBridge.toRat S.rightHalf.hi := by
      unfold Lower.NativeKernel.Bounds.rightHalf
      rw [Lower.Classification.NativeIntervalBridge.toRat_mid hS.1 hS.2]; linarith
    rw [ihl S.leftHalf hlV hlLe, ihr S.rightHalf hrV hrLe,
        Lower.Classification.NativeIntervalBridge.toBounds_leftHalf hS,
        Lower.Classification.NativeIntervalBridge.toBounds_rightHalf hS]

@[csimp] theorem checkCovCert_eq_fast : @checkCovCert = @checkCovCertFast := by
  funext tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs S cert
  unfold checkCovCertFast
  by_cases hle : S.lo ≤ S.hi
  · rw [ite_eq_left hle]
    have hV := Lower.Classification.NativeIntervalBridge.ofBounds_valid S
    have hB := Lower.Classification.NativeIntervalBridge.toBounds_ofBounds S
    have hle' : Lower.Classification.NativeBridge.toRat (Lower.Classification.NativeIntervalBridge.ofBounds S).lo ≤
        Lower.Classification.NativeBridge.toRat (Lower.Classification.NativeIntervalBridge.ofBounds S).hi := by
      simpa [Lower.Classification.NativeIntervalBridge.ofBounds, Lower.Classification.NativeBridge.toRat_ofRat] using hle
    rw [checkCovCert_native_eq tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs _ hV hle' cert, hB]
  · rw [ite_eq_right hle]

private theorem checkCovCert_sound {T S : Bounds} {sc bound : ℚ} {t s y : ℝ}
    (ht : Contains T t) (hs : Contains S s)
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2)
    (hShell : shellPay t ≤ (sc : ℝ)) (cert : BoundCert)
    (ok : checkCovCert (toIBounds scale48Z T)
      (isub (isq48 (toIBounds scale48Z T)) (ptIBounds48 (eccentricity ^ 2)))
      (ptIBounds48 linearPart) (ptIBounds48 quadraticPart) (ptIBounds48 eccentricity)
      (idivS 2 (ptIBounds48 (eccentricity ^ 2))).1
      (amplitude.num * ((bound - sc).den : ℤ))
      ((bound - sc).num * (amplitude.den : ℤ) * scale48Z) S cert = true) :
    shellPay t + markPay t s y ≤ (bound : ℝ) := by
  induction cert generalizing S with
  | leaf u40 =>
    unfold checkCovCert at ok
    obtain ⟨h1, hck⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_, hu⟩ := Bool.and_eq_true_iff.mp h1
    exact coverLeaf48Core_sound ht hs low high hShell hu hck
  | split l r ihl ihr =>
    unfold checkCovCert at ok
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp ok
    rcases Geometry.Circle.HarmonicCapTree.midpoint_cases hs with sL | sR
    · exact ihl sL hl
    · exact ihr sR hr

private theorem checkCovCertU64_sound {T S : Bounds} {sc bound : ℚ} {t s y : ℝ}
    (ht : Contains T t) (hs : Contains S s)
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2)
    (hShell : shellPay t ≤ (sc : ℝ)) (cert : BoundCert)
    (ok : Lower.NativeKernel.K11FastExt.checkCovCertU64 trig256I54
      (toIBounds scale48Z T)
      (isub (isq48 (toIBounds scale48Z T)) (ptIBounds48 (eccentricity ^ 2)))
      (ptIBounds48 linearPart) (ptIBounds48 quadraticPart) (ptIBounds48 eccentricity)
      (idivS 2 (ptIBounds48 (eccentricity ^ 2))).1
      (amplitude.num * ((bound - sc).den : ℤ))
      ((bound - sc).num * (amplitude.den : ℤ) * scale48Z)
      S.lo.num S.lo.den S.hi.num S.hi.den cert = true) :
    shellPay t + markPay t s y ≤ (bound : ℝ) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  have hS48 : scale48Z = DiskCovering.N29.Lower.B17.K11.U64Proof.scale48Z := rfl
  have htI' := toIBounds_sound' hS ht
  have ht2I' := isq48_sound' htI'
  have hecc2' : DiskCovering.N29.Lower.B17.K11.U64Proof.IContains' (ptIBounds48 (eccentricity ^ 2))
      ((eccentricity : ℝ) ^ 2 * (scale48Z : ℝ)) := by
    have h := ptIBounds48_sound' (eccentricity ^ 2); rwa [Rat.cast_pow] at h
  have ht2me' : DiskCovering.N29.Lower.B17.K11.U64Proof.IContains'
      (isub (isq48 (toIBounds scale48Z T)) (ptIBounds48 (eccentricity ^ 2)))
      ((t ^ 2 - (eccentricity : ℝ) ^ 2) * (scale48Z : ℝ)) := by
    rw [show (t ^ 2 - (eccentricity : ℝ) ^ 2) * (scale48Z : ℝ) =
      t ^ 2 * (scale48Z : ℝ) - (eccentricity : ℝ) ^ 2 * (scale48Z : ℝ) by ring]
    exact isub_sound' ht2I' hecc2'
  have hlin' := ptIBounds48_sound' linearPart
  have hquad' := ptIBounds48_sound' quadraticPart
  have hecc' := ptIBounds48_sound' eccentricity
  have he1' : DiskCovering.N29.Lower.B17.K11.U64Proof.IContains'
      (idivS 2 (ptIBounds48 (eccentricity ^ 2))) (((eccentricity : ℝ) ^ 2 / 2) * (scale48Z : ℝ)) := by
    refine idivS_sound' (by decide) ?_
    rw [show ((eccentricity : ℝ) ^ 2 / 2) * (scale48Z : ℝ) * ((2 : ℤ) : ℝ) = (eccentricity : ℝ) ^ 2 * (scale48Z : ℝ) by
      push_cast; ring]
    exact hecc2'
  have he1Lo : ((idivS 2 (ptIBounds48 (eccentricity ^ 2))).1 : ℝ) ≤
      ((eccentricity : ℝ) ^ 2 / 2) * (scale48Z : ℝ) := he1'.1
  rw [hS48] at htI' ht2me' hlin' hquad' hecc' he1Lo
  exact DiskCovering.N29.Lower.B17.K11.U64Proof.checkCovCertU64_sound_gen trig256I54 trig256I54_tblBound
    htI' ht2me' hlin' hquad' hecc' he1Lo hs low high hShell cert (by simpa only [← hS48] using ok)

def coverFast (T : Bounds) (sc cap : ℚ) (S : Bounds) (fuel : ℕ) : Bool :=
  if eccentricity ≤ T.lo then
    let tI := toIBounds scale48Z T
    let ecc2I := ptIBounds48 (eccentricity ^ 2)
    let rem := cap - sc
    let t2me := isub (isq48 tI) ecc2I
    let linI := ptIBounds48 linearPart
    let quadI := ptIBounds48 quadraticPart
    let eccI := ptIBounds48 eccentricity
    let e1Lo := (idivS 2 ecc2I).1
    let ampMul := amplitude.num * (rem.den : ℤ)
    let remRhs := rem.num * (amplitude.den : ℤ) * scale48Z
    match decodeBoundCert (Lower.NativeKernel.CertOracle.findCovSplit
        tI.1 tI.2 t2me.1 t2me.2 linI.1 linI.2 quadI.1 quadI.2 eccI.1 eccI.2 e1Lo
        ampMul remRhs S.lo.num S.lo.den S.hi.num S.hi.den fuel) with
    | some cert =>
      Lower.NativeKernel.K11FastExt.checkCovCertU64 trig256I54 tI t2me linI quadI eccI e1Lo
        ampMul remRhs S.lo.num S.lo.den S.hi.num S.hi.den cert ||
      checkCovCert tI t2me linI quadI eccI e1Lo ampMul remRhs S cert
    | none => false
  else false

theorem coverFast_sound {T S : Bounds} {sc bound : ℚ} {t s y : ℝ}
    (ht : Contains T t) (hs : Contains S s)
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2)
    (hShell : shellPay t ≤ (sc : ℝ)) (_fuel : ℕ)
    (ok : coverFast T sc bound S _fuel = true) : shellPay t + markPay t s y ≤ (bound : ℝ) := by
  unfold coverFast at ok
  dsimp only at ok
  split_ifs at ok
  split at ok
  · rcases Bool.or_eq_true_iff.mp ok with hU64 | hInt
    · exact checkCovCertU64_sound ht hs low high hShell _ hU64
    · exact checkCovCert_sound ht hs low high hShell _ hInt
  · simp at ok

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.FastEval
