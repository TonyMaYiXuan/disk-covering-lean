module

public import DiskCovering.N29.Lower.B17.K11.FastEvalCore
public import DiskCovering.N29.Lower.Classification.NativeBridge
public import DiskCovering.N29.Lower.Classification.NativeIntervalBridge
public import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.B17.K11.FastEvalCore
meta import DiskCovering.N29.Lower.Classification.NativeBridge
meta import DiskCovering.N29.Lower.Classification.NativeIntervalBridge
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.FastEval.CsimpBridge

open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.FastEval
open DiskCovering.N29.Lower.Classification.NativeBridge
open DiskCovering.N29.Lower.Classification.NativeIntervalBridge
open DiskCovering.N29.Lower.NativeKernel
open DiskCovering.N29.Lower.NativeKernel.K11FastExt
open DiskCovering.Exact.Interval

/-! ### Common `NativeKernel.Q` / `Bounds` helpers -/

private theorem int_ediv_eq_of_ratio' {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d)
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

private theorem q_cross_eq' {q : NativeKernel.Q} (hq : 0 < q.den) :
    q.num * ((toRat q).den : ℤ) = (toRat q).num * (q.den : ℤ) := by
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hq
  have hqd : (0 : ℚ) < ((toRat q).den : ℚ) := by exact_mod_cast (toRat q).den_pos
  have h1 : (q.num : ℚ) / (q.den : ℚ) = ((toRat q).num : ℚ) / ((toRat q).den : ℚ) :=
    (Rat.num_div_den (toRat q)).symm
  have h2 : (q.num : ℚ) * ((toRat q).den : ℚ) = ((toRat q).num : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff hd.ne' hqd.ne').mp h1
  exact_mod_cast h2

private theorem q_neg_den_pos {q : NativeKernel.Q} (hq : 0 < q.den) : 0 < (Q.neg q).den := hq

private theorem toRat_neg {q : NativeKernel.Q} : toRat (Q.neg q) = -toRat q := by
  unfold toRat Q.neg; push_cast; ring

private theorem q_num_neg_iff {q : NativeKernel.Q} (hq : 0 < q.den) :
    (q.num < 0) ↔ (toRat q < 0) := by
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hq
  rw [toRat, div_lt_iff₀ hd, zero_mul]
  exact_mod_cast Iff.rfl

private theorem lineQ_den_pos {B : NativeKernel.Bounds} (hB : ValidB B) : 0 < (lineQ B).den :=
  half_den_pos (addRaw_den_pos hB.1 hB.2)

private theorem toRat_lineQ {B : NativeKernel.Bounds} (hB : ValidB B) :
    toRat (lineQ B) = line (toBounds B) := by
  unfold lineQ line toBounds
  rw [toRat_half (addRaw_den_pos hB.1 hB.2), toRat_addRaw hB.1 hB.2]

private theorem widthQ_den_pos {B : NativeKernel.Bounds} (hB : ValidB B) : 0 < (widthQ B).den :=
  half_den_pos (subRaw_den_pos hB.2 hB.1)

private theorem toRat_widthQ {B : NativeKernel.Bounds} (hB : ValidB B) :
    toRat (widthQ B) = width (toBounds B) := by
  unfold widthQ width toBounds
  rw [toRat_half (subRaw_den_pos hB.2 hB.1), toRat_subRaw hB.2 hB.1]

private theorem toIBoundsQ_eq (S : ℤ) {B : NativeKernel.Bounds} (hB : ValidB B) :
    toIBoundsQ S B = toIBounds S (toBounds B) := by
  unfold toIBoundsQ toIBounds toBounds
  congr 1
  · exact int_ediv_eq_of_ratio' (by exact_mod_cast hB.1) (by exact_mod_cast (toRat B.lo).den_pos) (q_cross_eq' hB.1) S
  · congr 1
    exact int_ediv_eq_of_ratio' (by exact_mod_cast hB.2) (by exact_mod_cast (toRat B.hi).den_pos) (q_cross_eq' hB.2) S

private theorem ptIBounds48Q_eq {q : NativeKernel.Q} (hq : 0 < q.den) :
    ptIBounds48Q q = ptIBounds48 (toRat q) := by
  unfold ptIBounds48Q ptIBounds48
  have hS : K11Fast.scale48Z = scale48Z := rfl
  rw [hS]
  have h := int_ediv_eq_of_ratio' (by exact_mod_cast hq) (by exact_mod_cast (toRat q).den_pos) (q_cross_eq' hq) scale48Z
  simp only [h]

private theorem addBoundsRaw_valid {a b : NativeKernel.Bounds} (ha : ValidB a) (hb : ValidB b) :
    ValidB (addBoundsRaw a b) :=
  ⟨addRaw_den_pos ha.1 hb.1, addRaw_den_pos ha.2 hb.2⟩

private theorem toBounds_addBoundsRaw {a b : NativeKernel.Bounds} (ha : ValidB a) (hb : ValidB b) :
    toBounds (addBoundsRaw a b) = addBounds (toBounds a) (toBounds b) := by
  unfold toBounds addBoundsRaw addBounds
  rw [toRat_addRaw ha.1 hb.1, toRat_addRaw ha.2 hb.2]

private theorem subBoundsRaw_valid {a b : NativeKernel.Bounds} (ha : ValidB a) (hb : ValidB b) :
    ValidB (subBoundsRaw a b) :=
  ⟨subRaw_den_pos ha.1 hb.2, subRaw_den_pos ha.2 hb.1⟩

private theorem toBounds_subBoundsRaw {a b : NativeKernel.Bounds} (ha : ValidB a) (hb : ValidB b) :
    toBounds (subBoundsRaw a b) = subBounds (toBounds a) (toBounds b) := by
  unfold toBounds subBoundsRaw subBounds addBounds negBounds
  rw [toRat_subRaw ha.1 hb.2, toRat_subRaw ha.2 hb.1]
  simp only [sub_eq_add_neg]

private theorem mulBoundsRaw_valid {a b : NativeKernel.Bounds} (ha : ValidB a) (hb : ValidB b) :
    ValidB (mulBoundsRaw a b) := by
  refine ⟨min_den_pos (min_den_pos (mulRaw_den_pos ha.1 hb.1) (mulRaw_den_pos ha.1 hb.2))
                      (min_den_pos (mulRaw_den_pos ha.2 hb.1) (mulRaw_den_pos ha.2 hb.2)),
          max_den_pos (max_den_pos (mulRaw_den_pos ha.1 hb.1) (mulRaw_den_pos ha.1 hb.2))
                      (max_den_pos (mulRaw_den_pos ha.2 hb.1) (mulRaw_den_pos ha.2 hb.2))⟩

private theorem toBounds_mulBoundsRaw {a b : NativeKernel.Bounds} (ha : ValidB a) (hb : ValidB b) :
    toBounds (mulBoundsRaw a b) = mulBounds (toBounds a) (toBounds b) := by
  unfold toBounds mulBoundsRaw mulBounds
  dsimp only
  have d1 := mulRaw_den_pos ha.1 hb.1
  have d2 := mulRaw_den_pos ha.1 hb.2
  have d3 := mulRaw_den_pos ha.2 hb.1
  have d4 := mulRaw_den_pos ha.2 hb.2
  rw [toRat_min (min_den_pos d1 d2) (min_den_pos d3 d4),
      toRat_min d1 d2, toRat_min d3 d4,
      toRat_max (max_den_pos d1 d2) (max_den_pos d3 d4),
      toRat_max d1 d2, toRat_max d3 d4,
      toRat_mulRaw ha.1 hb.1, toRat_mulRaw ha.1 hb.2,
      toRat_mulRaw ha.2 hb.1, toRat_mulRaw ha.2 hb.2]

private theorem scaleBoundsRaw_valid {a : NativeKernel.Bounds} {q : NativeKernel.Q}
    (ha : ValidB a) (hq : 0 < q.den) : ValidB (scaleBoundsRaw a q) :=
  mulBoundsRaw_valid ha ⟨hq, hq⟩

private theorem toBounds_scaleBoundsRaw {a : NativeKernel.Bounds} {q : NativeKernel.Q}
    (ha : ValidB a) (hq : 0 < q.den) :
    toBounds (scaleBoundsRaw a q) = scaleBounds (toBounds a) (toRat q) := by
  unfold scaleBoundsRaw scaleBounds
  rw [toBounds_mulBoundsRaw ha ⟨hq, hq⟩]
  rfl

private theorem squareBoundsRaw_valid {a : NativeKernel.Bounds} (ha : ValidB a) :
    ValidB (squareBoundsRaw a) :=
  ⟨max_den_pos (by decide : 0 < Q.zero.den) (mulBoundsRaw_valid ha ha).1,
   (mulBoundsRaw_valid ha ha).2⟩

private theorem toBounds_squareBoundsRaw {a : NativeKernel.Bounds} (ha : ValidB a) :
    toBounds (squareBoundsRaw a) = Bisector.square (toBounds a) := by
  unfold squareBoundsRaw Bisector.square
  have hm := mulBoundsRaw_valid ha ha
  have hmb := toBounds_mulBoundsRaw ha ha
  unfold toBounds at hmb ⊢
  dsimp only
  rw [toRat_max (by decide : 0 < Q.zero.den) hm.1, toRat_zero]
  have hlo : toRat (mulBoundsRaw a a).lo = (mulBounds ⟨toRat a.lo, toRat a.hi⟩ ⟨toRat a.lo, toRat a.hi⟩).lo :=
    congrArg Exact.Interval.Bounds.lo hmb
  have hhi : toRat (mulBoundsRaw a a).hi = (mulBounds ⟨toRat a.lo, toRat a.hi⟩ ⟨toRat a.lo, toRat a.hi⟩).hi :=
    congrArg Exact.Interval.Bounds.hi hmb
  rw [hlo, hhi]

/-! ### 1. `@[csimp]` for `passes15` -/

def regToRaw (b : Region15) : Region15Raw :=
  ⟨b.lo0, b.lo1, b.lo2, b.lo3, b.lo4, b.hi0, b.hi1, b.hi2, b.hi3, b.hi4⟩

def regOfRaw (b : Region15Raw) : Region15 :=
  ⟨b.lo0, b.lo1, b.lo2, b.lo3, b.lo4, b.hi0, b.hi1, b.hi2, b.hi3, b.hi4⟩

@[no_expose] def passes15Native (cs : List Form48) (b : Region15) (n : ℕ) : Region15 :=
  regOfRaw (K11FastExt.passes15 (cs.map Form48.toRaw) (regToRaw b) n)

private theorem clip15_native_eq (f : Form48) (b : Region15) :
    K11FastExt.clip15 f.toRaw (regToRaw b) = regToRaw (clip15 f b) := rfl

private theorem projectRows15_native_eq (cs : List Form48) (b : Region15) :
    K11FastExt.projectRows15 (cs.map Form48.toRaw) (regToRaw b) = regToRaw (projectRows15 cs b) := by
  unfold K11FastExt.projectRows15 projectRows15
  induction cs generalizing b with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.foldl_cons, clip15_native_eq]
    exact ih (clip15 f b)

@[csimp] theorem passes15_eq_native : @FastEval.passes15 = @passes15Native := by
  funext cs b n
  unfold passes15Native
  suffices h : K11FastExt.passes15 (cs.map Form48.toRaw) (regToRaw b) n = regToRaw (FastEval.passes15 cs b n) by
    rw [h]; cases FastEval.passes15 cs b n; rfl
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    unfold K11FastExt.passes15 FastEval.passes15
    rw [projectRows15_native_eq, ih]

/-! ### 2. `@[csimp]` for `polar20Int` (via `cosSin48FastQ` & `trigPair48Q`) -/

private theorem integerTaylor_den_pos' (sine : Bool) (n : ℤ) (d : ℕ) (hd : 0 < d) (k : ℕ) :
    0 < (Trig.integerTaylor sine n d k).2.2 := by
  induction k with
  | zero =>
    cases sine <;> simp [Trig.integerTaylor]
    exact_mod_cast hd
  | succ k ih =>
    simp only [Trig.integerTaylor]
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    have hf : 0 < (Trig.taylorFactor sine k : ℤ) := by
      cases sine <;> simp [Trig.taylorFactor] <;> positivity
    exact mul_pos ih (mul_pos (mul_pos hd' hd') hf)

private theorem integerTaylor_ratio_eq_q (sine : Bool) {x : NativeKernel.Q} (hx : 0 < x.den) (k : ℕ) :
    let (term, sum, den) := Trig.integerTaylor sine x.num x.den k
    ((term : ℚ) / (den : ℚ), (sum : ℚ) / (den : ℚ)) =
      if sine then Exact.Interval.RationalTrig.sinTaylorState (toRat x) k
      else Exact.Interval.RationalTrig.cosTaylorState (toRat x) k := by
  induction k with
  | zero =>
    cases sine <;> simp [Trig.integerTaylor, Exact.Interval.RationalTrig.sinTaylorState,
      Exact.Interval.RationalTrig.cosTaylorState, toRat]
  | succ k ih =>
    set st := Trig.integerTaylor sine x.num x.den k
    have hden : 0 < st.2.2 := integerTaylor_den_pos' sine x.num x.den hx k
    have hden' : (st.2.2 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hden
    have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hx
    have hfpos : 0 < Trig.taylorFactor sine k := by
      unfold Trig.taylorFactor; cases sine <;> simp
    have hf' : (Trig.taylorFactor sine k : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hfpos
    have hxn : (x.num : ℚ) = toRat x * (x.den : ℚ) := (div_eq_iff hxd).mp rfl
    have hstep :
        (((-st.1 * (x.num * x.num) : ℤ) : ℚ) / ((st.2.2 * ((x.den : ℤ) * (x.den : ℤ) * (Trig.taylorFactor sine k : ℤ)) : ℤ) : ℚ),
         ((st.2.1 * ((x.den : ℤ) * (x.den : ℤ) * (Trig.taylorFactor sine k : ℤ)) + -st.1 * (x.num * x.num) : ℤ) : ℚ) /
           ((st.2.2 * ((x.den : ℤ) * (x.den : ℤ) * (Trig.taylorFactor sine k : ℤ)) : ℤ) : ℚ)) =
        (-((st.1 : ℚ) / (st.2.2 : ℚ)) * (toRat x) ^ 2 / (Trig.taylorFactor sine k : ℚ),
          ((st.2.1 : ℚ) / (st.2.2 : ℚ)) + (-((st.1 : ℚ) / (st.2.2 : ℚ)) * (toRat x) ^ 2 / (Trig.taylorFactor sine k : ℚ))) := by
      push_cast; rw [hxn]; exact Prod.ext (by field_simp) (by field_simp)
    cases sine
    · simp only [Bool.false_eq_true, ite_false] at ih ⊢
      rw [Exact.Interval.RationalTrig.cosTaylorState, ← ih]
      simpa only [Trig.integerTaylor, Trig.taylorFactor,
        Bool.false_eq_true, ite_false, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hstep
    · simp only [ite_true] at ih ⊢
      rw [Exact.Interval.RationalTrig.sinTaylorState, ← ih]
      simpa only [Trig.integerTaylor, Trig.taylorFactor,
        ite_true, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hstep

private theorem chord60Q_valid (cosine : Bool) (x : NativeKernel.Q) :
    ValidB (chord60Q cosine x) := by
  unfold chord60Q
  split_ifs
  · dsimp only
    rcases Trig.integerTaylor (!cosine) x.num x.den 24 with ⟨_, s, d⟩
    exact ⟨show 0 < scale60Nat by norm_num [scale60Nat], show 0 < scale60Nat by norm_num [scale60Nat]⟩
  · exact ⟨show 0 < (1 : ℕ) by decide, show 0 < (1 : ℕ) by decide⟩

private theorem chord60Q_toBounds (cosine : Bool) {x : NativeKernel.Q} (hx : 0 < x.den) :
    toBounds (chord60Q cosine x) = chord60 cosine (toRat x) := by
  unfold chord60Q chord60
  have hle : Q.le (Q.abs x) ⟨7, 1⟩ = true ↔ |toRat x| ≤ 7 := by
    rw [q_le_iff (abs_den_pos hx) (by decide : 0 < (⟨7, 1⟩ : NativeKernel.Q).den), toRat_abs hx]
    norm_num [toRat]
  by_cases h : |toRat x| ≤ 7
  · rw [ite_eq_left (hle.mpr h), ite_eq_left h]
    set st1 := Trig.integerTaylor (!cosine) x.num x.den 24
    set st2 := Trig.integerTaylor (!cosine) (toRat x).num (toRat x).den 24
    have hd1 : 0 < st1.2.2 := integerTaylor_den_pos' (!cosine) x.num x.den hx 24
    have hd2 : 0 < st2.2.2 := integerTaylor_den_pos' (!cosine) (toRat x).num (toRat x).den (toRat x).den_pos 24
    have hr1 := congrArg Prod.snd (integerTaylor_ratio_eq_q (!cosine) hx 24)
    have hr2 := congrArg Prod.snd (integerTaylor_ratio_eq_q (!cosine) (ofRat_den_pos (toRat x)) 24)
    rw [toRat_ofRat] at hr2
    have hrat : (st1.2.1 : ℚ) / (st1.2.2 : ℚ) = (st2.2.1 : ℚ) / (st2.2.2 : ℚ) := hr1.trans hr2.symm
    have hcross : st1.2.1 * st2.2.2 = st2.2.1 * st1.2.2 := by
      have hd1q : (st1.2.2 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hd1
      have hd2q : (st2.2.2 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hd2
      exact_mod_cast (div_eq_div_iff hd1q hd2q).mp hrat
    have hS : K11Fast.scale60Z = (scale60 : ℤ) := by norm_num [K11Fast.scale60Z, scale60]
    have hSN : scale60Nat = scale60 := rfl
    have hqeq : st1.2.1 * K11Fast.scale60Z / st1.2.2 = st2.2.1 * (scale60 : ℤ) / st2.2.2 := by
      rw [hS]; exact int_ediv_eq_of_ratio' hd1 hd2 hcross (scale60 : ℤ)
    unfold toBounds toRat
    simp only [hqeq, hSN]
  · rw [ite_eq_right (mt hle.mp h), ite_eq_right h]
    unfold toBounds toRat; norm_num

private theorem cosSin48FastQ_valid (t : Array (Int × Int)) (x : NativeKernel.Q) :
    ValidB (cosSin48FastQ t x).1 ∧ ValidB (cosSin48FastQ t x).2 := by
  unfold cosSin48FastQ
  dsimp only
  by_cases h1 : Q.le (Q.abs x) ⟨8, 5⟩ = true
  · rw [ite_eq_left h1]
    set k := min 405 (((2 * (Q.abs x).num * 256 + ((Q.abs x).den : Int)) / (2 * ((Q.abs x).den : Int))).toNat)
    set δ := Q.subRaw (Q.abs x) ⟨(k : Int), 256⟩
    by_cases h2 : (Q.le ⟨-1, 512⟩ δ && Q.le δ ⟨1, 512⟩) = true
    · rw [ite_eq_left h2]
      dsimp only
      refine ⟨⟨show 0 < scale48Nat by norm_num [scale48Nat], show 0 < scale48Nat by norm_num [scale48Nat]⟩, ?_⟩
      by_cases hx : x.num < 0
      · rw [ite_eq_left hx]
        exact ⟨show 0 < scale48Nat by norm_num [scale48Nat], show 0 < scale48Nat by norm_num [scale48Nat]⟩
      · rw [ite_eq_right hx]
        exact ⟨show 0 < scale48Nat by norm_num [scale48Nat], show 0 < scale48Nat by norm_num [scale48Nat]⟩
    · rw [ite_eq_right h2]
      exact ⟨chord60Q_valid true x, chord60Q_valid false x⟩
  · rw [ite_eq_right h1]
    exact ⟨chord60Q_valid true x, chord60Q_valid false x⟩

private theorem getD_eq_getBang (t : Array (ℤ × ℤ)) (k : ℕ) : t.getD k (0, 0) = t[k]! := by
  rw [Array.getD_eq_getD_getElem?, getElem!_def]; rfl

private theorem getD_unfold_eq_getBang (t : Array (ℤ × ℤ)) (k : ℕ) :
    (if h : k < t.size then t.getInternal k h else (0, 0)) = t[k]! := by
  simpa [Array.getD] using getD_eq_getBang t k

private theorem cosSin48FastQ_toBounds {x : NativeKernel.Q} (hx : 0 < x.den) :
    (toBounds (cosSin48FastQ trig256 x).1, toBounds (cosSin48FastQ trig256 x).2) =
      cosSin48Fast (toRat x) := by
  unfold cosSin48FastQ cosSin48Fast
  set u := Q.abs x
  have huD : 0 < u.den := abs_den_pos hx
  have huR : toRat u = |toRat x| := toRat_abs hx
  have hle85 : Q.le u ⟨8, 5⟩ = true ↔ |toRat x| ≤ 8 / 5 := by
    rw [q_le_iff huD (by decide : 0 < (⟨8, 5⟩ : NativeKernel.Q).den), huR]
    norm_num [toRat]
  by_cases h1 : |toRat x| ≤ 8 / 5
  · rw [ite_eq_left (hle85.mpr h1), ite_eq_left h1]
    have hkInt : (2 * u.num * 256 + (u.den : ℤ)) / (2 * (u.den : ℤ)) =
        (2 * (toRat u).num * 256 + ((toRat u).den : ℤ)) / (2 * ((toRat u).den : ℤ)) := by
      have hcr := q_cross_eq' huD
      have hmul : (2 * u.num * 256 + (u.den : ℤ)) * (2 * ((toRat u).den : ℤ)) =
          (2 * (toRat u).num * 256 + ((toRat u).den : ℤ)) * (2 * (u.den : ℤ)) := by linarith
      have hd1 : (0 : ℤ) < 2 * (u.den : ℤ) := by positivity
      have hd2 : (0 : ℤ) < 2 * ((toRat u).den : ℤ) := by
        have := (toRat u).den_pos; positivity
      have h := int_ediv_eq_of_ratio' hd1 hd2 hmul 1
      simpa only [mul_one] using h
    set k := min 405 (((2 * u.num * 256 + (u.den : ℤ)) / (2 * (u.den : ℤ))).toNat)
    set kR := min 405 (((2 * |toRat x|.num * 256 + (|toRat x|.den : ℤ)) / (2 * (|toRat x|.den : ℤ))).toNat)
    have hkEq : k = kR := by dsimp [k, kR]; rw [← huR, hkInt]
    set δ := Q.subRaw u ⟨(k : ℤ), 256⟩
    have h256D : 0 < (⟨(k : ℤ), 256⟩ : NativeKernel.Q).den := show 0 < (256 : ℕ) by decide
    have hδD : 0 < δ.den := subRaw_den_pos huD h256D
    have hδR : toRat δ = |toRat x| - ((k : ℤ) : ℚ) / 256 := by
      dsimp [δ]; rw [toRat_subRaw huD h256D, huR]; rfl
    have hδB : (Q.le ⟨-1, 512⟩ δ && Q.le δ ⟨1, 512⟩) = true ↔
        -(1 / 512 : ℚ) ≤ |toRat x| - ((k : ℤ) : ℚ) / 256 ∧
        |toRat x| - ((k : ℤ) : ℚ) / 256 ≤ 1 / 512 := by
      rw [Bool.and_eq_true, q_le_iff (by decide) hδD, q_le_iff hδD (by decide), hδR]
      norm_num [toRat]
    have hget := getD_unfold_eq_getBang trig256 k
    dsimp only
    simp only [← hkEq]
    by_cases h2 : -(1 / 512 : ℚ) ≤ |toRat x| - ((k : ℤ) : ℚ) / 256 ∧
        |toRat x| - ((k : ℤ) : ℚ) / 256 ≤ 1 / 512
    · rw [ite_eq_left (hδB.mpr h2), ite_eq_left h2]
      have hS60 : K11Fast.scale60Z = (scale60 : ℤ) := by norm_num [K11Fast.scale60Z, scale60]
      have hS48 : scale48Nat = scale48 := rfl
      have hD72 : d72Z = (2 ^ 72 : ℤ) := rfl
      have hd0Eq : δ.num * K11Fast.scale60Z / (δ.den : ℤ) =
          (|toRat x| - ((k : ℤ) : ℚ) / 256).num * (scale60 : ℤ) / ((|toRat x| - ((k : ℤ) : ℚ) / 256).den : ℤ) := by
        rw [hS60, ← hδR]
        exact int_ediv_eq_of_ratio' (by exact_mod_cast hδD) (by exact_mod_cast (toRat δ).den_pos) (q_cross_eq' hδD) (scale60 : ℤ)
      rw [hget]
      generalize trig256[k]! = csPair
      rcases csPair with ⟨cK, sK⟩
      dsimp only
      dsimp only [δ] at hd0Eq
      rw [hS60] at hd0Eq
      simp only [hS60, hD72, hd0Eq]
      refine Prod.ext ?_ ?_
      · unfold toBounds toRat; simp only [hS48]
      · by_cases hxn : toRat x < 0
        · rw [ite_eq_left ((q_num_neg_iff hx).mpr hxn), ite_eq_left hxn]
          unfold toBounds Q.neg toRat; simp only [hS48]; push_cast; ring_nf
        · rw [ite_eq_right (mt (q_num_neg_iff hx).mp hxn), ite_eq_right hxn]
          unfold toBounds toRat; simp only [hS48]
    · rw [ite_eq_right (mt hδB.mp h2), ite_eq_right h2]
      exact Prod.ext (chord60Q_toBounds true hx) (chord60Q_toBounds false hx)
  · rw [ite_eq_right (mt hle85.mp h1), ite_eq_right h1]
    exact Prod.ext (chord60Q_toBounds true hx) (chord60Q_toBounds false hx)

private theorem trigPair48Q_valid {B : NativeKernel.Bounds} (hB : ValidB B) :
    ValidB (trigPair48Q trig256 B).1 ∧ ValidB (trigPair48Q trig256 B).2 := by
  have hcs := cosSin48FastQ_valid trig256 (lineQ B)
  have hw := widthQ_den_pos hB
  exact ⟨⟨subRaw_den_pos hcs.1.1 hw, addRaw_den_pos hcs.1.2 hw⟩,
         ⟨subRaw_den_pos hcs.2.1 hw, addRaw_den_pos hcs.2.2 hw⟩⟩

private theorem trigPair48Q_toBounds {B : NativeKernel.Bounds} (hB : ValidB B) :
    (toBounds (trigPair48Q trig256 B).1, toBounds (trigPair48Q trig256 B).2) =
      trigPair48 (toBounds B) := by
  unfold trigPair48Q trigPair48
  have hcsV := cosSin48FastQ_valid trig256 (lineQ B)
  have hcs := cosSin48FastQ_toBounds (lineQ_den_pos hB)
  rw [toRat_lineQ hB] at hcs
  have hwD := widthQ_den_pos hB
  have hwR := toRat_widthQ hB
  rcases hq : cosSin48FastQ trig256 (lineQ B) with ⟨cQ, sQ⟩
  rw [hq] at hcsV hcs
  rcases hr : cosSin48Fast (line (toBounds B)) with ⟨cR, sR⟩
  rw [hr] at hcs
  have hc1 : toBounds cQ = cR := congrArg Prod.fst hcs
  have hc2 : toBounds sQ = sR := congrArg Prod.snd hcs
  dsimp only at hcsV hc1 hc2 ⊢
  refine Prod.ext ?_ ?_
  · dsimp only [toBounds]
    rw [toRat_subRaw hcsV.1.1 hwD, toRat_addRaw hcsV.1.2 hwD, hwR,
        ← congrArg Exact.Interval.Bounds.lo hc1, ← congrArg Exact.Interval.Bounds.hi hc1]
    rfl
  · dsimp only [toBounds]
    rw [toRat_subRaw hcsV.2.1 hwD, toRat_addRaw hcsV.2.2 hwD, hwR,
        ← congrArg Exact.Interval.Bounds.lo hc2, ← congrArg Exact.Interval.Bounds.hi hc2]
    rfl

@[no_expose] def polar20IntNative (R A : Exact.Interval.Bounds) : (ℤ × ℤ) × (ℤ × ℤ) :=
  K11FastExt.polar20Int trig256 (ofBounds R) (ofBounds A)

@[csimp] theorem polar20Int_eq_native : @FastEval.polar20Int = @polar20IntNative := by
  funext R A
  unfold FastEval.polar20Int polar20IntNative K11FastExt.polar20Int
  have hS20 : K11Fast.scale20Z = scale20Z := rfl
  have hRV := ofBounds_valid R
  have hAV := ofBounds_valid A
  have hcsV := trigPair48Q_valid hAV
  have hcsE := trigPair48Q_toBounds hAV
  rw [toBounds_ofBounds] at hcsE
  have hc1 : toBounds (trigPair48Q trig256 (ofBounds A)).1 = (trigPair48 A).1 := congrArg Prod.fst hcsE
  have hc2 : toBounds (trigPair48Q trig256 (ofBounds A)).2 = (trigPair48 A).2 := congrArg Prod.snd hcsE
  simp only [hS20, toIBoundsQ_eq scale20Z hRV, toIBoundsQ_eq scale20Z hcsV.1, toIBoundsQ_eq scale20Z hcsV.2,
      toBounds_ofBounds, hc1, hc2]
  rfl

/-! ### 3. `@[csimp]` for `bisectorRejectFast` -/

@[no_expose] def bisectorRejectFastNative (b : FaceBox) (K : Exact.Interval.Bounds) : Bool :=
  K11FastExt.bisectorRejectFast trig256
    (ofBounds b.old) (ofBounds b.new) (ofBounds b.angleOld) (ofBounds b.angleNew) (ofBounds K)

@[csimp] theorem bisectorRejectFast_eq_native :
    @FastEval.bisectorRejectFast = @bisectorRejectFastNative := by
  funext b K
  unfold FastEval.bisectorRejectFast bisectorRejectFastNative K11FastExt.bisectorRejectFast
  dsimp only
  have hoV := ofBounds_valid b.old
  have hnV := ofBounds_valid b.new
  have hauV := ofBounds_valid b.angleOld
  have havV := ofBounds_valid b.angleNew
  have hKV := ofBounds_valid K
  have h0D : 0 < Q.zero.den := by decide
  have h1D : 0 < Q.one.den := by decide
  have h2D : 0 < (⟨2, 1⟩ : NativeKernel.Q).den := by decide
  have h4D : 0 < (⟨4, 1⟩ : NativeKernel.Q).den := by decide
  have hagV := subBoundsRaw_valid havV hauV
  have hagE : toBounds (subBoundsRaw (ofBounds b.angleNew) (ofBounds b.angleOld)) = Bisector.angleGap b := by
    rw [toBounds_subBoundsRaw havV hauV, toBounds_ofBounds, toBounds_ofBounds]; rfl
  have hprodV := mulBoundsRaw_valid hoV hnV
  have hprodE : toBounds (mulBoundsRaw (ofBounds b.old) (ofBounds b.new)) = Bisector.product b := by
    rw [toBounds_mulBoundsRaw hoV hnV, toBounds_ofBounds, toBounds_ofBounds]; rfl
  have hcsV := trigPair48Q_valid hagV
  have hcsE : (toBounds (trigPair48Q trig256 (subBoundsRaw (ofBounds b.angleNew) (ofBounds b.angleOld))).1,
      toBounds (trigPair48Q trig256 (subBoundsRaw (ofBounds b.angleNew) (ofBounds b.angleOld))).2) =
      trigPair48 (Bisector.angleGap b) := by
    rw [trigPair48Q_toBounds hagV, hagE]
  have hcE : toBounds (trigPair48Q trig256 (subBoundsRaw (ofBounds b.angleNew) (ofBounds b.angleOld))).1 =
      (trigPair48 (Bisector.angleGap b)).1 := congrArg Prod.fst hcsE
  have hsE : toBounds (trigPair48Q trig256 (subBoundsRaw (ofBounds b.angleNew) (ofBounds b.angleOld))).2 =
      (trigPair48 (Bisector.angleGap b)).2 := congrArg Prod.snd hcsE
  set cQ := (trigPair48Q trig256 (subBoundsRaw (ofBounds b.angleNew) (ofBounds b.angleOld))).1
  set sQ := (trigPair48Q trig256 (subBoundsRaw (ofBounds b.angleNew) (ofBounds b.angleOld))).2
  set prodQ := mulBoundsRaw (ofBounds b.old) (ofBounds b.new)
  set dQ := addBoundsRaw (squareBoundsRaw (subBoundsRaw (ofBounds b.old) (ofBounds b.new)))
      (scaleBoundsRaw (mulBoundsRaw prodQ (subBoundsRaw ⟨Q.one, Q.one⟩ cQ)) ⟨2, 1⟩)
  have hdV : ValidB dQ :=
    addBoundsRaw_valid (squareBoundsRaw_valid (subBoundsRaw_valid hoV hnV))
      (scaleBoundsRaw_valid (mulBoundsRaw_valid hprodV (subBoundsRaw_valid ⟨h1D, h1D⟩ hcsV.1)) h2D)
  have hdE : toBounds dQ =
      addBounds (Bisector.square (subBounds b.old b.new))
        (scaleBounds (mulBounds (Bisector.product b) (subBounds (pointBounds 1) (trigPair48 (Bisector.angleGap b)).1)) 2) := by
    dsimp [dQ]
    rw [toBounds_addBoundsRaw (squareBoundsRaw_valid (subBoundsRaw_valid hoV hnV))
          (scaleBoundsRaw_valid (mulBoundsRaw_valid hprodV (subBoundsRaw_valid ⟨h1D, h1D⟩ hcsV.1)) h2D),
        toBounds_squareBoundsRaw (subBoundsRaw_valid hoV hnV),
        toBounds_subBoundsRaw hoV hnV, toBounds_ofBounds, toBounds_ofBounds,
        toBounds_scaleBoundsRaw (mulBoundsRaw_valid hprodV (subBoundsRaw_valid ⟨h1D, h1D⟩ hcsV.1)) h2D,
        toBounds_mulBoundsRaw hprodV (subBoundsRaw_valid ⟨h1D, h1D⟩ hcsV.1), hprodE,
        toBounds_subBoundsRaw ⟨h1D, h1D⟩ hcsV.1, hcE]
    have h1B : toBounds ⟨Q.one, Q.one⟩ = pointBounds 1 := by
      unfold toBounds pointBounds; rw [toRat_one]
    have h2R : toRat ⟨2, 1⟩ = (2 : ℚ) := by norm_num [toRat]
    rw [h1B, h2R]
  set lQ := Q.max Q.zero dQ.lo
  set hQ := Q.min ⟨4, 1⟩ dQ.hi
  have hlD : 0 < lQ.den := max_den_pos h0D hdV.1
  have hhD : 0 < hQ.den := min_den_pos h4D hdV.2
  have hlR : toRat lQ = max 0 (toBounds dQ).lo := by
    dsimp [lQ]; rw [toRat_max h0D hdV.1, toRat_zero]; rfl
  have hhR : toRat hQ = min 4 (toBounds dQ).hi := by
    dsimp [hQ]; rw [toRat_min h4D hdV.2]; norm_num [toRat]; rfl
  set jQ := squareBoundsRaw (mulBoundsRaw prodQ sQ)
  have hjV : ValidB jQ := squareBoundsRaw_valid (mulBoundsRaw_valid hprodV hcsV.2)
  have hjE : toBounds jQ = Bisector.square (mulBounds (Bisector.product b) (trigPair48 (Bisector.angleGap b)).2) := by
    dsimp [jQ]
    rw [toBounds_squareBoundsRaw (mulBoundsRaw_valid hprodV hcsV.2),
        toBounds_mulBoundsRaw hprodV hcsV.2, hprodE, hsE]
  set qQ := mulBoundsRaw prodQ cQ
  have hqV : ValidB qQ := mulBoundsRaw_valid hprodV hcsV.1
  have hqE : toBounds qQ = mulBounds (Bisector.product b) (trigPair48 (Bisector.angleGap b)).1 := by
    dsimp [qQ]; rw [toBounds_mulBoundsRaw hprodV hcsV.1, hprodE, hcE]
  set gQ := Q.subRaw (Q.subRaw (ofBounds K).lo Q.one) qQ.hi
  have hgD : 0 < gQ.den := subRaw_den_pos (subRaw_den_pos hKV.1 h1D) hqV.2
  have hgR : toRat gQ = K.lo - 1 - (toBounds qQ).hi := by
    dsimp [gQ]; rw [toRat_subRaw (subRaw_den_pos hKV.1 h1D) hqV.2,
      toRat_subRaw hKV.1 h1D, toRat_one]
    have hKlo : toRat (ofBounds K).lo = K.lo := toRat_ofRat K.lo
    rw [hKlo]; rfl
  set uQ := Q.subRaw (Q.addRaw Q.one qQ.lo) (ofBounds K).hi
  have huD : 0 < uQ.den := subRaw_den_pos (addRaw_den_pos h1D hqV.1) hKV.2
  have huR : toRat uQ = 1 + (toBounds qQ).lo - K.hi := by
    dsimp [uQ]; rw [toRat_subRaw (addRaw_den_pos h1D hqV.1) hKV.2,
      toRat_addRaw h1D hqV.1, toRat_one]
    have hKhi : toRat (ofBounds K).hi = K.hi := toRat_ofRat K.hi
    rw [hKhi]; rfl
  set fmQ := Q.subRaw ⟨4, 1⟩ lQ
  have hfmD : 0 < fmQ.den := subRaw_den_pos h4D hlD
  have hfmR : toRat fmQ = 4 - toRat lQ := by
    dsimp [fmQ]; rw [toRat_subRaw h4D hlD]; norm_num [toRat]
  set diffQ := squareBoundsRaw (subBoundsRaw (squareBoundsRaw (ofBounds b.old)) (squareBoundsRaw (ofBounds b.new)))
  have hdiffV : ValidB diffQ :=
    squareBoundsRaw_valid (subBoundsRaw_valid (squareBoundsRaw_valid hoV) (squareBoundsRaw_valid hnV))
  have hdiffE : toBounds diffQ = Bisector.diffSq b := by
    dsimp [diffQ, Bisector.diffSq]
    rw [toBounds_squareBoundsRaw (subBoundsRaw_valid (squareBoundsRaw_valid hoV) (squareBoundsRaw_valid hnV)),
        toBounds_subBoundsRaw (squareBoundsRaw_valid hoV) (squareBoundsRaw_valid hnV),
        toBounds_squareBoundsRaw hoV, toBounds_squareBoundsRaw hnV,
        toBounds_ofBounds, toBounds_ofBounds]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  rw [q_lt_iff h0D hgD,
      q_lt_iff (mulRaw_den_pos hfmD hjV.2) (mulRaw_den_pos hlD (sqRaw_den_pos hgD)),
      q_lt_iff (mulRaw_den_pos (mulRaw_den_pos h4D hKV.2) hhD) hdiffV.1,
      q_le_iff (mulRaw_den_pos hhD hfmD) (mulRaw_den_pos h4D hjV.1),
      q_lt_iff h0D huD,
      q_lt_iff (mulRaw_den_pos hfmD hjV.2) (mulRaw_den_pos hlD (sqRaw_den_pos huD))]
  rw [toRat_zero,
      toRat_mulRaw hfmD hjV.2, toRat_mulRaw hlD (sqRaw_den_pos hgD), toRat_sqRaw hgD,
      toRat_mulRaw (mulRaw_den_pos h4D hKV.2) hhD, toRat_mulRaw h4D hKV.2,
      toRat_mulRaw hhD hfmD, toRat_mulRaw h4D hjV.1,
      toRat_mulRaw hlD (sqRaw_den_pos huD), toRat_sqRaw huD,
      hfmR, hlR, hhR, hgR, huR, hdE, hqE]
  have hjLo : toRat jQ.lo = (Bisector.square (mulBounds (Bisector.product b) (trigPair48 (Bisector.angleGap b)).2)).lo :=
    congrArg Exact.Interval.Bounds.lo hjE
  have hjHi : toRat jQ.hi = (Bisector.square (mulBounds (Bisector.product b) (trigPair48 (Bisector.angleGap b)).2)).hi :=
    congrArg Exact.Interval.Bounds.hi hjE
  have hdiffLo : toRat diffQ.lo = (Bisector.diffSq b).lo := congrArg Exact.Interval.Bounds.lo hdiffE
  have h4R : toRat ⟨4, 1⟩ = (4 : ℚ) := by norm_num [toRat]
  have hKhi : toRat (ofBounds K).hi = K.hi := toRat_ofRat K.hi
  rw [hjLo, hjHi, hdiffLo, h4R, hKhi]
  simp only [sq, or_assoc, and_assoc]

/-! ### 4. `@[csimp]` for `potBoxFast` -/

private theorem coeff48_native_eq (b : Bool) (i : Fin 10) :
    K11FastExt.coeff48 b i.val = FastEval.coeff48 b i := by
  have hnorm : normalPriceArr[i.val]! = normalPrice.get i := by
    fin_cases i <;> decide
  have hmark : markPriceArr[i.val]! = markPrice.get i := by
    fin_cases i <;> decide
  have h108D : 0 < (100000000 : ℕ) := by norm_num
  cases b
  · change K11FastExt.coeff48F.getD i.val (0, 0) = (Vector.ofFn (fun j => ptIBounds48 (coeff false j))).get i
    rw [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.get_ofFn]
    have hget : K11FastExt.coeff48F.getD i.val (0, 0) =
        ptIBounds48Q ⟨normalPriceArr[i.val]!, 100000000⟩ := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [K11FastExt.coeff48F])]
      simp [K11FastExt.coeff48F, ptIBounds48Q]
    rw [hget, ptIBounds48Q_eq h108D, hnorm]
    exact congrArg ptIBounds48 (by unfold toRat coeff; simp; norm_num)
  · change K11FastExt.coeff48T.getD i.val (0, 0) = (Vector.ofFn (fun j => ptIBounds48 (coeff true j))).get i
    rw [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.get_ofFn]
    have hget : K11FastExt.coeff48T.getD i.val (0, 0) =
        ptIBounds48Q ⟨normalPriceArr[i.val]! + markPriceArr[i.val]!, 100000000⟩ := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [K11FastExt.coeff48T])]
      simp [K11FastExt.coeff48T, ptIBounds48Q]
    rw [hget, ptIBounds48Q_eq h108D, hnorm, hmark]
    exact congrArg ptIBounds48 (by unfold toRat coeff; simp only [ite_true]; norm_num)

private theorem coeff48_eq_n (b : Bool) (n : ℕ) (hn : n < 10) :
    K11FastExt.coeff48 b n = FastEval.coeff48 b ⟨n, hn⟩ :=
  coeff48_native_eq b ⟨n, hn⟩

private theorem curve48_native_eq (b : Bool) (x y z : ℤ × ℤ) :
    K11FastExt.curve48 b x y z = FastEval.curve48 b x y z := by
  unfold K11FastExt.curve48 FastEval.curve48
  have hS : CertOracle.scale48 = scale48Z := rfl
  have hmul : ∀ u v, CertOracle.imul48 u v = imul48 u v := fun u v => by
    unfold CertOracle.imul48 imul48; rw [hS]; rfl
  have hsq : ∀ u, CertOracle.isq48 u = isq48 u := fun u => by
    unfold CertOracle.isq48 isq48; rw [hS]; rfl
  rw [coeff48_eq_n b 4 (by omega), coeff48_eq_n b 5 (by omega), coeff48_eq_n b 6 (by omega),
      coeff48_eq_n b 7 (by omega), coeff48_eq_n b 8 (by omega), coeff48_eq_n b 9 (by omega)]
  simp only [hmul, hsq]
  rfl

private theorem poly48_native_eq (b : Bool) (x y z : ℤ × ℤ) :
    K11FastExt.poly48 b x y z = FastEval.poly48 b x y z := by
  unfold K11FastExt.poly48 FastEval.poly48
  have hS : CertOracle.scale48 = scale48Z := rfl
  have hmul : ∀ u v, CertOracle.imul48 u v = imul48 u v := fun u v => by
    unfold CertOracle.imul48 imul48; rw [hS]; rfl
  rw [coeff48_eq_n b 0 (by omega), coeff48_eq_n b 1 (by omega),
      coeff48_eq_n b 2 (by omega), coeff48_eq_n b 3 (by omega), curve48_native_eq]
  simp only [hmul]
  rfl

private theorem qMinus3_toRat : toRat qMinus3 = B18.Classification.Eighteen.Chord.q - 3 := by
  norm_num [toRat, qMinus3, B18.Classification.Eighteen.Chord.q]

private theorem qMinus1_toRat : toRat qMinus1 = B18.Classification.Eighteen.Chord.q - 1 := by
  norm_num [toRat, qMinus1, B18.Classification.Eighteen.Chord.q]

private theorem oneThird_toRat : toRat oneThird = (1 / 3 : ℚ) := by
  norm_num [toRat, oneThird]

private theorem scaleZ_toRat : toRat scaleZ = (100 / 61 : ℚ) := by
  norm_num [toRat, scaleZ]

@[no_expose] def potBoxFastNative (b : Bool) (S V A : Exact.Interval.Bounds) : Exact.Interval.Bounds :=
  let p := K11FastExt.potBoxFast30 b (ofBounds S) (ofBounds V) (ofBounds A)
  ⟨(p.1 : ℚ) / (2 ^ 30 : ℚ), (p.2 : ℚ) / (2 ^ 30 : ℚ)⟩

@[csimp] theorem potBoxFast_eq_native : @FastEval.potBoxFast = @potBoxFastNative := by
  funext b S V A
  unfold FastEval.potBoxFast potBoxFastNative K11FastExt.potBoxFast30 toBounds30
  have hS48 : K11Fast.scale48Z = scale48Z := rfl
  have hSV := ofBounds_valid S
  have hVV := ofBounds_valid V
  have hAV := ofBounds_valid A
  have hq3D : 0 < qMinus3.den := by norm_num [qMinus3]
  have hq1D : 0 < qMinus1.den := by norm_num [qMinus1]
  have h13D : 0 < oneThird.den := by norm_num [oneThird]
  have hszD : 0 < scaleZ.den := by norm_num [scaleZ]
  have hxV := scaleBoundsRaw_valid (subBoundsRaw_valid hSV (⟨hq3D, hq3D⟩ : ValidB ⟨qMinus3, qMinus3⟩)) h13D
  have hyV := subBoundsRaw_valid hVV (⟨hq1D, hq1D⟩ : ValidB ⟨qMinus1, qMinus1⟩)
  have hzV := scaleBoundsRaw_valid hAV hszD
  have hxE : toBounds (scaleBoundsRaw (subBoundsRaw (ofBounds S) ⟨qMinus3, qMinus3⟩) oneThird) =
      scaleBounds (subBounds S (pointBounds (B18.Classification.Eighteen.Chord.q - 3))) (1 / 3) := by
    rw [toBounds_scaleBoundsRaw (subBoundsRaw_valid hSV (⟨hq3D, hq3D⟩ : ValidB ⟨qMinus3, qMinus3⟩)) h13D,
        toBounds_subBoundsRaw hSV (⟨hq3D, hq3D⟩ : ValidB ⟨qMinus3, qMinus3⟩), toBounds_ofBounds, oneThird_toRat]
    have : toBounds ⟨qMinus3, qMinus3⟩ = pointBounds (B18.Classification.Eighteen.Chord.q - 3) := by
      unfold toBounds pointBounds; rw [qMinus3_toRat]
    rw [this]
  have hyE : toBounds (subBoundsRaw (ofBounds V) ⟨qMinus1, qMinus1⟩) =
      subBounds V (pointBounds (B18.Classification.Eighteen.Chord.q - 1)) := by
    rw [toBounds_subBoundsRaw hVV (⟨hq1D, hq1D⟩ : ValidB ⟨qMinus1, qMinus1⟩), toBounds_ofBounds]
    have : toBounds ⟨qMinus1, qMinus1⟩ = pointBounds (B18.Classification.Eighteen.Chord.q - 1) := by
      unfold toBounds pointBounds; rw [qMinus1_toRat]
    rw [this]
  have hzE : toBounds (scaleBoundsRaw (ofBounds A) scaleZ) = scaleBounds A (100 / 61) := by
    rw [toBounds_scaleBoundsRaw hAV hszD, toBounds_ofBounds, scaleZ_toRat]
  simp only [hS48, toIBoundsQ_eq scale48Z hxV, toIBoundsQ_eq scale48Z hyV, toIBoundsQ_eq scale48Z hzV,
      hxE, hyE, hzE, poly48_native_eq]
  rfl

/-! ### 5. `@[csimp]` for `incomeFormFast48` -/

private theorem gx48_native_eq (b : Bool) (x y z : ℤ × ℤ) :
    K11FastExt.gx48 b x y z = FastEval.gx48 b x y z := by
  unfold K11FastExt.gx48 FastEval.gx48
  have hS : CertOracle.scale48 = scale48Z := rfl
  have hmul : ∀ u v, CertOracle.imul48 u v = imul48 u v := fun u v => by
    unfold CertOracle.imul48 imul48; rw [hS]; rfl
  rw [coeff48_eq_n b 1 (by omega), coeff48_eq_n b 4 (by omega),
      coeff48_eq_n b 7 (by omega), coeff48_eq_n b 8 (by omega)]
  simp only [hmul]
  rfl

private theorem gy48_native_eq (b : Bool) (x y z : ℤ × ℤ) :
    K11FastExt.gy48 b x y z = FastEval.gy48 b x y z := by
  unfold K11FastExt.gy48 FastEval.gy48
  have hS : CertOracle.scale48 = scale48Z := rfl
  have hmul : ∀ u v, CertOracle.imul48 u v = imul48 u v := fun u v => by
    unfold CertOracle.imul48 imul48; rw [hS]; rfl
  rw [coeff48_eq_n b 2 (by omega), coeff48_eq_n b 5 (by omega),
      coeff48_eq_n b 7 (by omega), coeff48_eq_n b 9 (by omega)]
  simp only [hmul]
  rfl

private theorem gz48_native_eq (b : Bool) (x y z : ℤ × ℤ) :
    K11FastExt.gz48 b x y z = FastEval.gz48 b x y z := by
  unfold K11FastExt.gz48 FastEval.gz48
  have hS : CertOracle.scale48 = scale48Z := rfl
  have hmul : ∀ u v, CertOracle.imul48 u v = imul48 u v := fun u v => by
    unfold CertOracle.imul48 imul48; rw [hS]; rfl
  rw [coeff48_eq_n b 3 (by omega), coeff48_eq_n b 6 (by omega),
      coeff48_eq_n b 8 (by omega), coeff48_eq_n b 9 (by omega)]
  simp only [hmul]
  rfl

private theorem expand48_native_eq (b : Bool) {S V A : NativeKernel.Bounds}
    (hS : ValidB S) (hV : ValidB V) (hA : ValidB A) :
    K11FastExt.expand48 b S V A = FastEval.expand48 b (toBounds S) (toBounds V) (toBounds A) := by
  unfold K11FastExt.expand48 FastEval.expand48
  have hq3D : 0 < qMinus3.den := by norm_num [qMinus3]
  have hq1D : 0 < qMinus1.den := by norm_num [qMinus1]
  have h13D : 0 < oneThird.den := by norm_num [oneThird]
  have hszD : 0 < scaleZ.den := by norm_num [scaleZ]
  have hxD := mulRaw_den_pos (subRaw_den_pos (lineQ_den_pos hS) hq3D) h13D
  have hyD := subRaw_den_pos (lineQ_den_pos hV) hq1D
  have hzD := mulRaw_den_pos (lineQ_den_pos hA) hszD
  have hwxD := mulRaw_den_pos (widthQ_den_pos hS) h13D
  have hwyD := widthQ_den_pos hV
  have hwzD := mulRaw_den_pos (widthQ_den_pos hA) hszD
  rw [ptIBounds48Q_eq hxD, ptIBounds48Q_eq hyD, ptIBounds48Q_eq hzD,
      ptIBounds48Q_eq hwxD, ptIBounds48Q_eq hwyD, ptIBounds48Q_eq hwzD,
      toRat_mulRaw (subRaw_den_pos (lineQ_den_pos hS) hq3D) h13D,
      toRat_subRaw (lineQ_den_pos hS) hq3D, toRat_lineQ hS, qMinus3_toRat, oneThird_toRat,
      toRat_subRaw (lineQ_den_pos hV) hq1D, toRat_lineQ hV, qMinus1_toRat,
      toRat_mulRaw (lineQ_den_pos hA) hszD, toRat_lineQ hA, scaleZ_toRat,
      toRat_mulRaw (widthQ_den_pos hS) h13D, toRat_widthQ hS, oneThird_toRat,
      toRat_widthQ hV,
      toRat_mulRaw (widthQ_den_pos hA) hszD, toRat_widthQ hA, scaleZ_toRat]
  have hS48 : CertOracle.scale48 = scale48Z := rfl
  have hmul : ∀ u v, CertOracle.imul48 u v = imul48 u v := fun u v => by
    unfold CertOracle.imul48 imul48; rw [hS48]; rfl
  simp only [poly48_native_eq, gx48_native_eq, gy48_native_eq, gz48_native_eq,
    curve48_native_eq, hmul]

def Form48.ofRaw (r : K11Fast.Form48Raw) : Form48 :=
  ⟨r.c, r.g0, r.g1, r.g2, r.g3, r.g4, r.e⟩

def kindTagNat : Kind → Nat
  | .ordinary => 0
  | .shell => 1
  | .jump => 2

@[no_expose] def incomeFormFast48Native (k : Kind) (p q : Bool) (B : FaceBox) : Form48 :=
  Form48.ofRaw (K11FastExt.incomeFormFast48 (kindTagNat k) p q
    (ofBounds B.hold) (ofBounds B.old) (ofBounds B.new) (ofBounds B.angleOld) (ofBounds B.angleNew))

private theorem costQ_toRat (k : Kind) : toRat (costQ (kindTagNat k)) = cost (tag k) := by
  have h0 : facePrice.get 0 = 257556279 := rfl
  have h1 : facePrice.get 1 = 364569130 := rfl
  have h2 : facePrice.get 2 = 380533087 := rfl
  cases k
  · unfold costQ kindTagNat cost tag toRat; rw [h0]; norm_num
  · unfold costQ kindTagNat cost tag toRat; rw [h1]; norm_num
  · unfold costQ kindTagNat cost tag toRat; rw [h2]; norm_num

private theorem advQ_toRat : toRat advQ = adv := by
  norm_num [toRat, advQ, adv, advancePrice]

@[csimp] theorem incomeFormFast48_eq_native :
    @FastEval.incomeFormFast48 = @incomeFormFast48Native := by
  funext k p q B
  unfold FastEval.incomeFormFast48 incomeFormFast48Native K11FastExt.incomeFormFast48
  have hhV := ofBounds_valid B.hold
  have hoV := ofBounds_valid B.old
  have hnV := ofBounds_valid B.new
  have hauV := ofBounds_valid B.angleOld
  have havV := ofBounds_valid B.angleNew
  cases k with
  | shell =>
    simp only [kindTagNat, beq_self_eq_true, ite_true]
    rw [expand48_native_eq p hoV hhV hauV, expand48_native_eq q hnV hhV havV,
        toBounds_ofBounds, toBounds_ofBounds, toBounds_ofBounds, toBounds_ofBounds, toBounds_ofBounds,
        ptIBounds48Q_eq (by norm_num [costQ] : 0 < (costQ 1).den)]
    have hc1 : toRat (costQ 1) = cost 1 := costQ_toRat .shell
    rw [hc1]
    rfl
  | ordinary =>
    simp only [kindTagNat, beq_iff_eq, show (0 : Nat) ≠ 1 by decide,
      show Kind.ordinary ≠ Kind.shell by decide, ite_false]
    have hadvD : 0 < advQ.den := by norm_num [advQ]
    have hc0D : 0 < (costQ 0).den := by norm_num [costQ]
    have hadjD := subRaw_den_pos hc0D (mulRaw_den_pos hadvD (subRaw_den_pos (lineQ_den_pos havV) (lineQ_den_pos hauV)))
    have hauD := mulRaw_den_pos hadvD (widthQ_den_pos hauV)
    have havD := mulRaw_den_pos hadvD (widthQ_den_pos havV)
    rw [expand48_native_eq p hhV hoV hauV, expand48_native_eq p hhV hnV havV,
        ptIBounds48Q_eq hadjD, ptIBounds48Q_eq hauD, ptIBounds48Q_eq havD,
        toRat_subRaw hc0D (mulRaw_den_pos hadvD (subRaw_den_pos (lineQ_den_pos havV) (lineQ_den_pos hauV))),
        toRat_mulRaw hadvD (subRaw_den_pos (lineQ_den_pos havV) (lineQ_den_pos hauV)),
        toRat_subRaw (lineQ_den_pos havV) (lineQ_den_pos hauV),
        toRat_mulRaw hadvD (widthQ_den_pos hauV), toRat_mulRaw hadvD (widthQ_den_pos havV),
        toRat_lineQ havV, toRat_lineQ hauV, toRat_widthQ hauV, toRat_widthQ havV,
        toBounds_ofBounds, toBounds_ofBounds, toBounds_ofBounds, toBounds_ofBounds, toBounds_ofBounds,
        advQ_toRat]
    have hc0 : toRat (costQ 0) = cost (tag .ordinary) := costQ_toRat .ordinary
    rw [hc0]
    rfl
  | jump =>
    simp only [kindTagNat, beq_iff_eq, show (2 : Nat) ≠ 1 by decide,
      show Kind.jump ≠ Kind.shell by decide, ite_false]
    have hadvD : 0 < advQ.den := by norm_num [advQ]
    have hc2D : 0 < (costQ 2).den := by norm_num [costQ]
    have hadjD := subRaw_den_pos hc2D (mulRaw_den_pos hadvD (subRaw_den_pos (lineQ_den_pos havV) (lineQ_den_pos hauV)))
    have hauD := mulRaw_den_pos hadvD (widthQ_den_pos hauV)
    have havD := mulRaw_den_pos hadvD (widthQ_den_pos havV)
    rw [expand48_native_eq p hhV hoV hauV, expand48_native_eq p hhV hnV havV,
        ptIBounds48Q_eq hadjD, ptIBounds48Q_eq hauD, ptIBounds48Q_eq havD,
        toRat_subRaw hc2D (mulRaw_den_pos hadvD (subRaw_den_pos (lineQ_den_pos havV) (lineQ_den_pos hauV))),
        toRat_mulRaw hadvD (subRaw_den_pos (lineQ_den_pos havV) (lineQ_den_pos hauV)),
        toRat_subRaw (lineQ_den_pos havV) (lineQ_den_pos hauV),
        toRat_mulRaw hadvD (widthQ_den_pos hauV), toRat_mulRaw hadvD (widthQ_den_pos havV),
        toRat_lineQ havV, toRat_lineQ hauV, toRat_widthQ hauV, toRat_widthQ havV,
        toBounds_ofBounds, toBounds_ofBounds, toBounds_ofBounds, toBounds_ofBounds, toBounds_ofBounds,
        advQ_toRat]
    have hc2 : toRat (costQ 2) = cost (tag .jump) := costQ_toRat .jump
    rw [hc2]
    rfl

/-! ### 6. `@[csimp]` for `formsFast48` -/

private theorem cosSin48TaylorVals_native_eq (k : ℕ) (δ48 : ℤ) :
    K11FastExt.cosSin48TaylorVals trig256 k δ48 = FastEval.cosSin48TaylorVals k δ48 := by
  unfold K11FastExt.cosSin48TaylorVals FastEval.cosSin48TaylorVals
  have hS60 : K11Fast.scale60Z = (scale60 : ℤ) := by norm_num [K11Fast.scale60Z, scale60]
  have hD72 : d72Z = (2 ^ 72 : ℤ) := rfl
  have htab : trig256.getD k (0, 0) = trig256[k]! := getD_eq_getBang trig256 k
  rw [hS60, hD72, htab]

private theorem cosSin48Int_native_eq (x48 : ℤ) :
    K11FastExt.cosSin48Int trig256 x48 = FastEval.cosSin48Int x48 := by
  unfold K11FastExt.cosSin48Int FastEval.cosSin48Int
  set u48 : ℤ := (x48.natAbs : ℤ)
  set k := min 405 ((u48 + (2 ^ 39 : ℤ)) / (2 ^ 40 : ℤ)).toNat
  set δ48 := u48 - (k : ℤ) * (2 ^ 40 : ℤ)
  have hcond : (decide (-(2 ^ 39 : ℤ) ≤ δ48) && decide (δ48 ≤ (2 ^ 39 : ℤ))) = true ↔
      -(2 ^ 39 : ℤ) ≤ δ48 ∧ δ48 ≤ (2 ^ 39 : ℤ) := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  by_cases hδ : -(2 ^ 39 : ℤ) ≤ δ48 ∧ δ48 ≤ (2 ^ 39 : ℤ)
  · rw [ite_eq_left (hcond.mpr hδ), ite_eq_left hδ]
    unfold FastEval.cosSin48Taylor
    rw [cosSin48TaylorVals_native_eq]
    rfl
  · rw [ite_eq_right (mt hcond.mp hδ), ite_eq_right hδ]
    have hqD : 0 < (⟨x48, scale48Nat⟩ : NativeKernel.Q).den := show 0 < scale48Nat by norm_num [scale48Nat]
    have hcsV := cosSin48FastQ_valid trig256 ⟨x48, scale48Nat⟩
    have hcsE := cosSin48FastQ_toBounds hqD
    have hS48 : K11Fast.scale48Z = scale48Z := rfl
    have hS48N : scale48Nat = scale48 := rfl
    have htoR : toRat ⟨x48, scale48Nat⟩ = (x48 : ℚ) / (scale48 : ℚ) := by
      unfold toRat; rw [hS48N]
    rw [htoR] at hcsE
    rcases hq : cosSin48FastQ trig256 ⟨x48, scale48Nat⟩ with ⟨cQ, sQ⟩
    rcases hr : FastEval.cosSin48Fast ((x48 : ℚ) / (scale48 : ℚ)) with ⟨cR, sR⟩
    rw [hq] at hcsV hcsE
    rw [hr] at hcsE
    dsimp only at hcsV hcsE ⊢
    rw [hS48, toIBoundsQ_eq scale48Z hcsV.1, toIBoundsQ_eq scale48Z hcsV.2,
        (Prod.mk.inj hcsE).1, (Prod.mk.inj hcsE).2]

private theorem anglePair48Int_native_eq (a : Form48) :
    K11FastExt.anglePair48Int trig256 a.toRaw =
      ((FastEval.anglePair48Int a).1.toRaw, (FastEval.anglePair48Int a).2.toRaw) := by
  unfold K11FastExt.anglePair48Int FastEval.anglePair48Int FastEval.anglePair48IntAux
  have hS48 : K11Fast.scale48Z = scale48Z := rfl
  dsimp only [Form48.toRaw]
  rw [cosSin48Int_native_eq a.c]
  rcases FastEval.cosSin48Int a.c with ⟨cI, sI⟩
  unfold K11FastExt.mkAngleForm FastEval.mkAngleForm f48Rad48 f48AbsG Form48.rad48 Form48.absG
  simp only [hS48]

private theorem f48Add_eq (a b : Form48) : f48Add a.toRaw b.toRaw = (a.add b).toRaw := rfl
private theorem f48Sub_eq (a b : Form48) : f48Sub a.toRaw b.toRaw = (a.sub b).toRaw := rfl
private theorem f48TimesZ_eq (k : ℤ) (a : Form48) : f48TimesZ k a.toRaw = (a.timesZ k).toRaw := rfl
private theorem f48ValZ_eq (n : ℤ) : f48ValZ n = (Form48.valZ n).toRaw := by
  have hS48 : K11Fast.scale48Z = scale48Z := rfl
  unfold f48ValZ Form48.valZ Form48.toRaw; rw [hS48]
private theorem f48Prod_eq (a b : Form48) : f48Prod a.toRaw b.toRaw = (a.prod b).toRaw := by
  have hS48 : K11Fast.scale48Z = scale48Z := rfl
  unfold f48Prod Form48.prod Form48.toRaw f48Rad48 f48AbsG Form48.rad48 Form48.absG
  simp only [hS48]
private theorem sideF48_eq (x y c : Form48) :
    K11FastExt.sideF48 x.toRaw y.toRaw c.toRaw = (FastEval.sideF48 x y c).toRaw := by
  unfold K11FastExt.sideF48 FastEval.sideF48
  simp only [f48Sub_eq, f48Prod_eq, f48TimesZ_eq, f48ValZ_eq, f48Add_eq]
private theorem crossF48_eq (h a b U S V T : Form48) :
    K11FastExt.crossF48 h.toRaw a.toRaw b.toRaw U.toRaw S.toRaw V.toRaw T.toRaw =
      (FastEval.crossF48 h a b U S V T).toRaw := by
  unfold K11FastExt.crossF48 FastEval.crossF48
  simp only [f48Sub_eq, f48Prod_eq]

private theorem input48_native_eq (B : FaceBox) (i : Fin 5) :
    let A := match i.val with
      | 0 => ofBounds B.hold | 1 => ofBounds B.old | 2 => ofBounds B.new
      | 3 => ofBounds B.angleOld | _ => ofBounds B.angleNew
    K11FastExt.input48 A i.val = (Form48.input48 B i).toRaw := by
  fin_cases i <;>
    (dsimp only [K11FastExt.input48, Form48.input48, Form48.toRaw, Jet.boxes, Vector.get]
     simp only []
     rw [ptIBounds48Q_eq (lineQ_den_pos (ofBounds_valid _)),
         ptIBounds48Q_eq (widthQ_den_pos (ofBounds_valid _)),
         toRat_lineQ (ofBounds_valid _), toRat_widthQ (ofBounds_valid _),
         toBounds_ofBounds]
     rfl)

@[no_expose] def formsFast48Native (B : FaceBox) : Forms48 :=
  let (f0, f1, f2, f3, f4) := K11FastExt.formsFast48 trig256
    (ofBounds B.hold) (ofBounds B.old) (ofBounds B.new) (ofBounds B.angleOld) (ofBounds B.angleNew)
  ⟨Form48.ofRaw f0, Form48.ofRaw f1, Form48.ofRaw f2, Form48.ofRaw f3, Form48.ofRaw f4⟩

private theorem formsFast48_congr (h a b : Form48) (pU pV pD : Form48 × Form48) :
    (let X := K11FastExt.sideF48 h.toRaw a.toRaw pU.1.toRaw
     let Y := K11FastExt.sideF48 h.toRaw b.toRaw pV.1.toRaw
     let Z := K11FastExt.sideF48 a.toRaw b.toRaw pD.1.toRaw
     let cr := K11FastExt.crossF48 h.toRaw a.toRaw b.toRaw pU.1.toRaw pU.2.toRaw pV.1.toRaw pV.2.toRaw
     (⟨Form48.ofRaw (f48Sub (f48ValZ 4) X), Form48.ofRaw (f48Sub (f48ValZ 4) Y),
       Form48.ofRaw (f48Sub (f48ValZ 4) Z), Form48.ofRaw cr,
       Form48.ofRaw (f48Sub (f48TimesZ 4 (f48Prod cr cr)) (f48Prod (f48Prod X Y) Z))⟩ : Forms48)) =
    (let X := FastEval.sideF48 h a pU.1
     let Y := FastEval.sideF48 h b pV.1
     let Z := FastEval.sideF48 a b pD.1
     let cr := FastEval.crossF48 h a b pU.1 pU.2 pV.1 pV.2
     ⟨(Form48.valZ 4).sub X, (Form48.valZ 4).sub Y, (Form48.valZ 4).sub Z,
      cr, ((cr.prod cr).timesZ 4).sub ((X.prod Y).prod Z)⟩) := by
  have hof : ∀ f : Form48, Form48.ofRaw f.toRaw = f := fun f => by cases f; rfl
  dsimp only
  rw [sideF48_eq, sideF48_eq, sideF48_eq, crossF48_eq,
      f48ValZ_eq, f48Sub_eq, f48Sub_eq, f48Sub_eq, f48Prod_eq, f48TimesZ_eq,
      f48Prod_eq, f48Prod_eq, f48Sub_eq, hof, hof, hof, hof, hof]

@[csimp] theorem formsFast48_eq_native : @FastEval.formsFast48 = @formsFast48Native := by
  funext B
  unfold FastEval.formsFast48 formsFast48Native K11FastExt.formsFast48
  have h0 : K11FastExt.input48 (ofBounds B.hold) 0 = (Form48.input48 B 0).toRaw := input48_native_eq B 0
  have h1 : K11FastExt.input48 (ofBounds B.old) 1 = (Form48.input48 B 1).toRaw := input48_native_eq B 1
  have h2 : K11FastExt.input48 (ofBounds B.new) 2 = (Form48.input48 B 2).toRaw := input48_native_eq B 2
  have h3 : K11FastExt.input48 (ofBounds B.angleOld) 3 = (Form48.input48 B 3).toRaw := input48_native_eq B 3
  have h4 : K11FastExt.input48 (ofBounds B.angleNew) 4 = (Form48.input48 B 4).toRaw := input48_native_eq B 4
  have hbody : ∀ (h a b u v : Form48),
      (let (U, S) := K11FastExt.anglePair48Int trig256 u.toRaw
       let (V, T) := K11FastExt.anglePair48Int trig256 v.toRaw
       let (D, _) := K11FastExt.anglePair48Int trig256 (f48Sub v.toRaw u.toRaw)
       let X := K11FastExt.sideF48 h.toRaw a.toRaw U
       let Y := K11FastExt.sideF48 h.toRaw b.toRaw V
       let Z := K11FastExt.sideF48 a.toRaw b.toRaw D
       let cr := K11FastExt.crossF48 h.toRaw a.toRaw b.toRaw U S V T
       (⟨Form48.ofRaw (f48Sub (f48ValZ 4) X), Form48.ofRaw (f48Sub (f48ValZ 4) Y),
         Form48.ofRaw (f48Sub (f48ValZ 4) Z), Form48.ofRaw cr,
         Form48.ofRaw (f48Sub (f48TimesZ 4 (f48Prod cr cr)) (f48Prod (f48Prod X Y) Z))⟩ : Forms48)) =
      (let U := (FastEval.anglePair48Int u).1
       let S := (FastEval.anglePair48Int u).2
       let V := (FastEval.anglePair48Int v).1
       let T := (FastEval.anglePair48Int v).2
       let X := FastEval.sideF48 h a U
       let Y := FastEval.sideF48 h b V
       let Z := FastEval.sideF48 a b (FastEval.anglePair48Int (v.sub u)).1
       let cr := FastEval.crossF48 h a b U S V T
       ⟨(Form48.valZ 4).sub X, (Form48.valZ 4).sub Y, (Form48.valZ 4).sub Z,
        cr, ((cr.prod cr).timesZ 4).sub ((X.prod Y).prod Z)⟩) := by
    intro h a b u v
    dsimp only
    rw [anglePair48Int_native_eq u, anglePair48Int_native_eq v, f48Sub_eq, anglePair48Int_native_eq (v.sub u)]
    exact formsFast48_congr h a b (FastEval.anglePair48Int u) (FastEval.anglePair48Int v) (FastEval.anglePair48Int (v.sub u))
  dsimp only
  rw [h0, h1, h2, h3, h4]
  exact (hbody (Form48.input48 B 0) (Form48.input48 B 1) (Form48.input48 B 2) (Form48.input48 B 3) (Form48.input48 B 4)).symm


end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.FastEval.CsimpBridge
