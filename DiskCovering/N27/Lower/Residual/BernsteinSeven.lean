module

public import DiskCovering.Energy.Analytic.AnchoredTaylorSeventh
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N27.Lower.NativeKernel

@[expose] public section

/-! Exact seventh-degree Bernstein support on the COMPLETE closed shift
interval. Each of [lo,0] and [0,hi] has sixteen closed subintervals. Every
coefficient is checked at all four corners of the rational cosine/sine
rectangle. The global eighth/ninth tail is the original Taylor tail.

All data and checkers are rational; no continuous proposition is stored
in a certificate. The continuous theorem derives the polynomial bound,
all subdivision endpoints, and the same anchored remainder inequality. -/
namespace DiskCovering.N27.Lower.Residual.BernsteinSeven

open Exact.Interval
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The exact power coefficients of AnchoredTaylorSeventh.seventh. -/
def power {K : Type*} [Field K] (c s : K) : Fin 8 → K :=
  ![c,-s/3,-c/12,s/60,c/360,-s/2520,-c/20160,s/181440]

/-- Power coefficients after t=a+(b-a)u. -/
def shiftedPower {K : Type*} [Field K] (c s a b : K) (k : Fin 8) : K :=
  ∑ l : Fin 8, if k.val ≤ l.val then
    power c s l * (Nat.choose l.val k.val : K) * a^(l.val-k.val) * (b-a)^k.val
  else 0

/-- Power-to-Bernstein conversion, at degree exactly seven. -/
def coefficient {K : Type*} [Field K] (c s a b : K) (j : Fin 8) : K :=
  ∑ k : Fin 8, if k.val ≤ j.val then
    shiftedPower c s a b k * (Nat.choose j.val k.val : K) / (Nat.choose 7 k.val : K)
  else 0

def endpoint (I : Bounds) (upper : Bool) : ℚ := if upper then I.hi else I.lo
def cut (a b : ℚ) (i : ℕ) : ℚ := a+(b-a)*(i : ℚ)/16
def sideLo (shift : Bounds) (right : Bool) : ℚ := if right then 0 else shift.lo
def sideHi (shift : Bounds) (right : Bool) : ℚ := if right then shift.hi else 0
def piece (shift : Bounds) (right : Bool) (i : Fin 16) : Bounds :=
  ⟨cut (sideLo shift right) (sideHi shift right) i.val,
   cut (sideLo shift right) (sideHi shift right) (i.val+1)⟩

def width (shift : Bounds) : ℚ := max (-shift.lo) shift.hi
def error (cosine sine shift : Bounds) : ℚ :=
  absUpper cosine * (width shift)^8 / 1814400 +
  absUpper sine * (width shift)^9 / 19958400

abbrev Index := Bool × Fin 16 × Bool × Bool × Fin 8

def value (cosine sine shift : Bounds) (i : Index) : ℚ :=
  coefficient (endpoint cosine i.2.2.1) (endpoint sine i.2.2.2.1)
    (piece shift i.1 i.2.1).lo (piece shift i.1 i.2.1).hi i.2.2.2.2

def values (cosine sine shift : Bounds) : Finset ℚ :=
  Finset.univ.image (value cosine sine shift)

theorem values_nonempty (cosine sine shift : Bounds) : (values cosine sine shift).Nonempty :=
  Finset.image_nonempty.mpr Finset.univ_nonempty

/-- Computable proposal; no list of 1024 expanded coefficients is stored. -/
def minorant (cosine sine shift : Bounds) : ℚ :=
  (values cosine sine shift).min' (values_nonempty cosine sine shift)-error cosine sine shift

def check (cosine sine shift : Bounds) (m : ℚ) : Bool := decide
  (shift.lo ≤ 0 ∧ 0 ≤ shift.hi ∧
    ∀ i : Index, m+error cosine sine shift ≤ value cosine sine shift i)

theorem minorant_checked (cosine sine shift : Bounds)
    (hlo : shift.lo ≤ 0) (hhi : 0 ≤ shift.hi) :
    check cosine sine shift (minorant cosine sine shift)=true := by
  apply decide_eq_true
  refine ⟨hlo,hhi,?_⟩
  intro i
  simp only [minorant,sub_add_cancel]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

noncomputable section

def basis (u : ℝ) (j : Fin 8) : ℝ :=
  (Nat.choose 7 j.val : ℝ)*u^j.val*(1-u)^(7-j.val)

/-- The entire degree-seven identity, proved algebraically. -/
theorem representation (c s a b u : ℝ) :
    Energy.Analytic.AnchoredTaylorSeventh.seventh c s (a+(b-a)*u) =
      ∑ j : Fin 8, coefficient c s a b j * basis u j := by
  simp only [Energy.Analytic.AnchoredTaylorSeventh.seventh,coefficient,shiftedPower,power,basis,
    Fin.sum_univ_succ,Fin.reduceSucc,Matrix.cons_val,Nat.choose]
  norm_num ; ring

theorem coefficient_linear (c s a b : ℝ) (j : Fin 8) :
    coefficient c s a b j =
      c*coefficient 1 0 a b j+s*coefficient 0 1 a b j := by
  fin_cases j <;>
    simp only [coefficient,shiftedPower,power,Fin.sum_univ_succ,
      Fin.reduceSucc,Matrix.cons_val,Nat.choose] <;>
    norm_num <;> ring

theorem coefficient_cast (c s a b : ℚ) (j : Fin 8) :
    ((coefficient c s a b j : ℚ) : ℝ) =
      coefficient (c : ℝ) (s : ℝ) (a : ℝ) (b : ℝ) j := by
  fin_cases j <;>
    norm_num [coefficient,shiftedPower,power,Fin.sum_univ_succ,Fin.reduceFinMk,Fin.reduceSucc,Matrix.cons_val,Nat.choose]

theorem basis_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (j : Fin 8) :
    0 ≤ basis u j := by
  unfold basis
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))
    (pow_nonneg (sub_nonneg.mpr h1) _)

theorem basis_sum (u : ℝ) : (∑ j : Fin 8, basis u j)=1 := by
  norm_num [basis,Fin.sum_univ_succ,Fin.reduceFinMk,Fin.reduceSucc,Matrix.cons_val,Nat.choose] ; ring

theorem linear_rectangle_lower {cl ch sl sh c s A B m : ℝ}
    (hc : cl ≤ c ∧ c ≤ ch) (hs : sl ≤ s ∧ s ≤ sh)
    (h00 : m ≤ cl*A+sl*B) (h01 : m ≤ cl*A+sh*B)
    (h10 : m ≤ ch*A+sl*B) (h11 : m ≤ ch*A+sh*B) : m ≤ c*A+s*B := by
  by_cases hA : 0 ≤ A
  · have hca := mul_le_mul_of_nonneg_right hc.1 hA
    by_cases hB : 0 ≤ B
    · have hsb := mul_le_mul_of_nonneg_right hs.1 hB
      linarith
    · have hsb := mul_le_mul_of_nonpos_right hs.2 (le_of_not_ge hB)
      linarith
  · have hca := mul_le_mul_of_nonpos_right hc.2 (le_of_not_ge hA)
    by_cases hB : 0 ≤ B
    · have hsb := mul_le_mul_of_nonneg_right hs.1 hB
      linarith
    · have hsb := mul_le_mul_of_nonpos_right hs.2 (le_of_not_ge hB)
      linarith

theorem coefficient_rectangle (cosine sine : Bounds) (a b m : ℚ) (j : Fin 8)
    (h : ∀ pc ps : Bool, m ≤ coefficient (endpoint cosine pc) (endpoint sine ps) a b j)
    {c s : ℝ} (hc : Contains cosine c) (hs : Contains sine s) :
    (m : ℝ) ≤ coefficient c s (a : ℝ) (b : ℝ) j := by
  have cast_h (pc ps : Bool) :
      (m : ℝ) ≤ coefficient (endpoint cosine pc : ℝ) (endpoint sine ps : ℝ)
        (a : ℝ) (b : ℝ) j := by
    rw [←coefficient_cast]
    exact_mod_cast h pc ps
  have h00 := cast_h false false
  have h01 := cast_h false true
  have h10 := cast_h true false
  have h11 := cast_h true true
  simp only [endpoint,ite_true] at h00 h01 h10 h11
  rw [coefficient_linear] at h00 h01 h10 h11 ⊢
  exact linear_rectangle_lower hc hs h00 h01 h10 h11

/-- Closed intervals, including a=b, admit a unit affine parameter. -/
theorem unit_parameter {a b t : ℝ} (ht : a ≤ t ∧ t ≤ b) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ t=a+(b-a)*u := by
  rcases lt_or_eq_of_le (ht.1.trans ht.2) with hab | rfl
  · have hd : 0 < b-a := sub_pos.mpr hab
    refine ⟨(t-a)/(b-a),div_nonneg (sub_nonneg.mpr ht.1) hd.le,?_,?_⟩
    · exact (div_le_one hd).mpr (by linarith)
    · field_simp [ne_of_gt hd]
      ring
  · have he : t=a := le_antisymm ht.2 ht.1
    exact ⟨0,le_rfl,by norm_num,by simp only [he,sub_self,zero_mul,add_zero]⟩

theorem segment_lower (cosine sine : Bounds) (a b m : ℚ)
    (h : ∀ (pc ps : Bool) (j : Fin 8),
      m ≤ coefficient (endpoint cosine pc) (endpoint sine ps) a b j)
    {c s t : ℝ} (hc : Contains cosine c) (hs : Contains sine s)
    (ht : (a : ℝ) ≤ t ∧ t ≤ (b : ℝ)) :
    (m : ℝ) ≤ Energy.Analytic.AnchoredTaylorSeventh.seventh c s t := by
  obtain ⟨u,hu0,hu1,he⟩ := unit_parameter ht
  have hj (j : Fin 8) : (m : ℝ) ≤ coefficient c s (a : ℝ) (b : ℝ) j :=
    coefficient_rectangle cosine sine a b m j (fun pc ps => h pc ps j) hc hs
  rw [he,representation]
  calc
    (m : ℝ) = ∑ j : Fin 8, (m : ℝ)*basis u j := by
      rw [←Finset.mul_sum,basis_sum,mul_one]
    _ ≤ ∑ j : Fin 8, coefficient c s (a : ℝ) (b : ℝ) j*basis u j :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hj j) (basis_nonneg hu0 hu1 j))

def cutR (a b : ℝ) (i : ℕ) : ℝ := a+(b-a)*(i : ℝ)/16

theorem cut_cast (a b : ℚ) (i : ℕ) : (cut a b i : ℝ)=cutR a b i := by
  unfold cut cutR
  push_cast
  rfl

/-- Every shared subdivision endpoint is in a closed piece. The proof
uses only the first and last bounds; no strict middle boundary is lost. -/
theorem sixteen_cover {a b t : ℝ} (ht : a ≤ t ∧ t ≤ b) :
    ∃ i : Fin 16, cutR a b i.val ≤ t ∧ t ≤ cutR a b (i.val+1) := by
  by_contra h
  have step (i : Fin 16) (hi : cutR a b i.val ≤ t) : cutR a b (i.val+1)<t := by
    exact lt_of_not_ge (fun hu => h ⟨i,hi,hu⟩)
  have hlow (k : ℕ) : k ≤ 15 → cutR a b k ≤ t := by
    induction k with
    | zero =>
        intro _
        simpa only [cutR,Nat.cast_zero,mul_zero,zero_div,add_zero] using ht.1
    | succ k ih =>
        intro hk
        exact (step ⟨k,by omega⟩ (ih (by omega))).le
  have hlast : cutR a b 16 < t := step (15 : Fin 16) (hlow 15 le_rfl)
  have hend : cutR a b 16 = b := by
    dsimp only [cutR]
    ring
  rw [hend] at hlast
  exact (not_lt_of_ge ht.2) hlast

theorem piece_cover (shift : Bounds) {t : ℝ} (ht : Contains shift t) :
    ∃ (right : Bool) (i : Fin 16), Contains (piece shift right i) t := by
  by_cases ht0 : t ≤ 0
  · obtain ⟨i,hi⟩ := sixteen_cover (a := (shift.lo : ℝ)) (b := 0) ⟨ht.1,ht0⟩
    refine ⟨false,i,?_⟩
    simpa [Contains,piece,sideLo,sideHi,cut_cast] using hi
  · obtain ⟨i,hi⟩ := sixteen_cover (a := 0) (b := (shift.hi : ℝ)) ⟨(le_of_not_ge ht0),ht.2⟩
    refine ⟨true,i,?_⟩
    simpa [Contains,piece,sideLo,sideHi,cut_cast] using hi

theorem width_sound (shift : Bounds) {t : ℝ} (ht : Contains shift t) :
    |t| ≤ (width shift : ℝ) := by
  have hlo : -width shift ≤ shift.lo := by
    dsimp [width]
    linarith [le_max_left (-shift.lo) shift.hi]
  have hhi : shift.hi ≤ width shift := le_max_right _ _
  exact Exact.Interval.abs_le ht (by exact_mod_cast hlo) (by exact_mod_cast hhi)

theorem error_sound (cosine sine shift : Bounds) {c s t : ℝ}
    (hc : Contains cosine c) (hs : Contains sine s) (ht : Contains shift t) :
    |c| *(width shift : ℝ)^8/1814400+|s| *(width shift : ℝ)^9/19958400 ≤
      (error cosine sine shift : ℝ) := by
  have hT : 0 ≤ (width shift : ℝ) := (abs_nonneg t).trans (width_sound shift ht)
  have h8 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (absUpper_sound hc) (pow_nonneg hT 8))
      (by norm_num : (0 : ℝ) ≤ 1814400)
  have h9 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (absUpper_sound hs) (pow_nonneg hT 9))
      (by norm_num : (0 : ℝ) ≤ 19958400)
  simpa only [error,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
    using add_le_add h8 h9

/-- Pure checker soundness for arbitrary actual c,s,t in the supplied
rational rectangles and complete closed shift interval. -/
theorem check_sound_general (cosine sine shift : Bounds) (m : ℚ)
    (hcheck : check cosine sine shift m=true) {c s t : ℝ}
    (hc : Contains cosine c) (hs : Contains sine s) (ht : Contains shift t) :
    (m : ℝ)*t^2 ≤ c*(2*(1-Real.cos t))+s*(2*(Real.sin t-t)) := by
  obtain ⟨right,i,hi⟩ := piece_cover shift ht
  have hall := (of_decide_eq_true hcheck).2.2
  have hpoly := segment_lower cosine sine (piece shift right i).lo (piece shift right i).hi
    (m+error cosine sine shift)
      (fun pc ps j => hall (right,i,pc,ps,j)) hc hs hi
  have herr := error_sound cosine sine shift hc hs ht
  have hm : (m : ℝ) ≤ Energy.Analytic.AnchoredTaylorSeventh.seventh c s t-
      (|c| *(width shift : ℝ)^8/1814400+|s| *(width shift : ℝ)^9/19958400) := by
    push_cast at hpoly
    linarith
  exact (mul_le_mul_of_nonneg_right hm (sq_nonneg t)).trans
    (Energy.Analytic.AnchoredTaylorSeventh.remainder_seventh_lower (width_sound shift ht))

/-- Direct consumer API: cosine and sine bounds come from the original
reference certificate; no new reference circle or geometric frame is
selected. The two inequalities retain all closed endpoints and t=0. -/
theorem check_sound (cosine sine shift : Bounds) (m : ℚ)
    (hcheck : check cosine sine shift m=true) {a t : ℝ}
    (hc : Contains cosine (Real.cos a)) (hs : Contains sine (Real.sin a))
    (ht : Contains shift t) :
    (m : ℝ)*t^2 ≤ Energy.Analytic.AnchoredTaylor.remainder a t := by
  rw [Energy.Analytic.AnchoredTaylor.remainder_identity]
  exact check_sound_general cosine sine shift m hcheck hc hs ht

theorem minorant_sound (cosine sine shift : Bounds)
    (hlo : shift.lo ≤ 0) (hhi : 0 ≤ shift.hi) {a t : ℝ}
    (hc : Contains cosine (Real.cos a)) (hs : Contains sine (Real.sin a))
    (ht : Contains shift t) :
    (minorant cosine sine shift : ℝ)*t^2 ≤ Energy.Analytic.AnchoredTaylor.remainder a t :=
  check_sound cosine sine shift _ (minorant_checked cosine sine shift hlo hhi) hc hs ht

end

/-! ## Soundness bridge to `NativeKernel.bernsteinSevenCheck` -/

private theorem rle_eq (a b : ℚ) : DiskCovering.N27.Lower.NativeKernel.rle a b = decide (a ≤ b) := by
  unfold DiskCovering.N27.Lower.NativeKernel.rle
  by_cases h : b < a
  · have h1 : ¬(a ≤ b) := not_le.mpr h
    have h2 : Rat.blt b a = true := by change decide (b < a) = true; simp [h]
    simp [h1, h2]
  · have h1 : a ≤ b := not_lt.mp h
    have h2 : Rat.blt b a = false := by change decide (b < a) = false; simp [h]
    simp [h1, h2]

private theorem rmax_eq (a b : ℚ) : DiskCovering.N27.Lower.NativeKernel.rmax a b = max a b := by
  unfold DiskCovering.N27.Lower.NativeKernel.rmax
  by_cases h : b < a
  · have h2 : Rat.blt b a = true := by change decide (b < a) = true; simp [h]
    simp [h2, max_eq_left h.le]
  · have h2 : Rat.blt b a = false := by change decide (b < a) = false; simp [h]
    simp [h2, max_eq_right (not_lt.mp h)]

private theorem rabs_eq (a : ℚ) : DiskCovering.N27.Lower.NativeKernel.rabs a = |a| := by
  unfold DiskCovering.N27.Lower.NativeKernel.rabs
  by_cases h : a < 0
  · have h2 : Rat.blt a 0 = true := by change decide (a < 0) = true; simp [h]
    simp [abs_of_neg h, h2]; rfl
  · have h2 : Rat.blt a 0 = false := by change decide (a < 0) = false; simp [h]
    simp [abs_of_nonneg (not_lt.mp h), h2]

private theorem rbAbsUpper_eq (I : Bounds) :
    DiskCovering.N27.Lower.NativeKernel.rbAbsUpper ⟨I.lo, I.hi⟩ = absUpper I := by
  simp [DiskCovering.N27.Lower.NativeKernel.rbAbsUpper, absUpper, rmax_eq, rabs_eq]

private theorem coefficient_linearQ (c s a b : ℚ) (j : Fin 8) :
    coefficient c s a b j =
      c * coefficient 1 0 a b j + s * coefficient 0 1 a b j := by
  fin_cases j <;>
    simp only [coefficient, shiftedPower, power, Fin.sum_univ_succ,
      Fin.reduceSucc, Matrix.cons_val, Nat.choose] <;>
    norm_num <;> ring

private theorem buildPows8_get (x : ℚ) (i : Fin 8) :
    (DiskCovering.N27.Lower.NativeKernel.buildPows8 x)[i.val]! = x ^ i.val := by
  fin_cases i
  · change (1 : ℚ) = x ^ 0; ring
  · change x = x ^ 1; ring
  · change x * x = x ^ 2; ring
  · change x * x * x = x ^ 3; ring
  · change x * x * x * x = x ^ 4; ring
  · change x * x * x * x * x = x ^ 5; ring
  · change x * x * x * x * x * x = x ^ 6; ring
  · change x * x * x * x * x * x * x = x ^ 7; ring

private theorem chooseTable_get : ∀ (l k : Fin 8),
    k.val ≤ l.val →
      (DiskCovering.N27.Lower.NativeKernel.chooseTable[l.val]!)[k.val]! = (Nat.choose l.val k.val : ℚ) := by
  decide +kernel

private theorem choose7_get : ∀ (k : Fin 8),
    DiskCovering.N27.Lower.NativeKernel.choose7[k.val]! = (Nat.choose 7 k.val : ℚ) := by
  decide +kernel

private theorem bernsteinPowerC_get : ∀ (l : Fin 8),
    DiskCovering.N27.Lower.NativeKernel.bernsteinPowerC[l.val]! = power (1 : ℚ) 0 l := by
  decide +kernel

private theorem bernsteinPowerS_get : ∀ (l : Fin 8),
    DiskCovering.N27.Lower.NativeKernel.bernsteinPowerS[l.val]! = power (0 : ℚ) 1 l := by
  decide +kernel

private theorem bernsteinShiftedLoop_eq (powTable : Array ℚ) (pf : Fin 8 → ℚ)
    (hp : ∀ l : Fin 8, powTable[l.val]! = pf l) (a b : ℚ) (k : Fin 8) (l : Nat)
    (hkl : k.val ≤ l) (acc : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.bernsteinShiftedLoop powTable
      (DiskCovering.N27.Lower.NativeKernel.buildPows8 a)
      (DiskCovering.N27.Lower.NativeKernel.buildPows8 (b - a)) k.val l acc =
    acc + ∑ j : Fin 8, if l ≤ j.val then
      pf j * (Nat.choose j.val k.val : ℚ) * a ^ (j.val - k.val) * (b - a) ^ k.val else 0 := by
  unfold DiskCovering.N27.Lower.NativeKernel.bernsteinShiftedLoop
  split
  · rename_i hl
    let lf : Fin 8 := ⟨l, hl⟩
    dsimp only
    rw [hp lf]
    have hstep :
        (if pf lf == 0 then acc
         else Rat.add acc (Rat.mul (Rat.mul (Rat.mul (pf lf)
           ((DiskCovering.N27.Lower.NativeKernel.chooseTable[l]!)[k.val]!))
           ((DiskCovering.N27.Lower.NativeKernel.buildPows8 a)[l - k.val]!))
           ((DiskCovering.N27.Lower.NativeKernel.buildPows8 (b - a))[k.val]!))) =
        acc + pf lf * (Nat.choose l k.val : ℚ) * a ^ (l - k.val) * (b - a) ^ k.val := by
      by_cases hz : pf lf = 0
      · simp [hz]
      · simp only [beq_iff_eq, hz, ↓reduceIte]
        have hch := chooseTable_get lf k hkl
        have ha := buildPows8_get a ⟨l - k.val, by omega⟩
        have hd := buildPows8_get (b - a) k
        dsimp only at hch ha hd
        rw [hch, ha, hd]; rfl
    rw [hstep, bernsteinShiftedLoop_eq powTable pf hp a b k (l + 1) (by omega)]
    have hsplit : (∑ j : Fin 8, if l ≤ j.val then
          pf j * (Nat.choose j.val k.val : ℚ) * a ^ (j.val - k.val) * (b - a) ^ k.val else 0) =
        pf lf * (Nat.choose l k.val : ℚ) * a ^ (l - k.val) * (b - a) ^ k.val +
        ∑ j : Fin 8, if l + 1 ≤ j.val then
          pf j * (Nat.choose j.val k.val : ℚ) * a ^ (j.val - k.val) * (b - a) ^ k.val else 0 := by
      have hfun : (fun j : Fin 8 => if l ≤ j.val then
            pf j * (Nat.choose j.val k.val : ℚ) * a ^ (j.val - k.val) * (b - a) ^ k.val else 0) =
          fun j : Fin 8 =>
            (if j = lf then pf j * (Nat.choose j.val k.val : ℚ) * a ^ (j.val - k.val) * (b - a) ^ k.val else 0) +
            (if l + 1 ≤ j.val then pf j * (Nat.choose j.val k.val : ℚ) * a ^ (j.val - k.val) * (b - a) ^ k.val else 0) := by
        funext j
        by_cases hj : j = lf
        · subst hj; simp [lf]
        · have hne : j.val ≠ l := fun h => hj (Fin.ext h)
          by_cases hle : l ≤ j.val
          · simp [hj, hle, show l + 1 ≤ j.val by omega]
          · simp [hj, hle, show ¬(l + 1 ≤ j.val) by omega]
      rw [hfun, Finset.sum_add_distrib]
      simp [lf]
    rw [hsplit, add_assoc]
  · rename_i hl
    have hzero : (∑ j : Fin 8, if l ≤ j.val then
          pf j * (Nat.choose j.val k.val : ℚ) * a ^ (j.val - k.val) * (b - a) ^ k.val else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hnot : ¬(l ≤ j.val) := by omega
      simp [hnot]
    rw [hzero, add_zero]
termination_by 8 - l

private theorem bernsteinShifted_C (a b : ℚ) (k : Fin 8) :
    DiskCovering.N27.Lower.NativeKernel.bernsteinShiftedLoop
      DiskCovering.N27.Lower.NativeKernel.bernsteinPowerC
      (DiskCovering.N27.Lower.NativeKernel.buildPows8 a)
      (DiskCovering.N27.Lower.NativeKernel.buildPows8 (b - a)) k.val k.val 0 =
      shiftedPower (1 : ℚ) 0 a b k := by
  rw [bernsteinShiftedLoop_eq _ (power 1 0) bernsteinPowerC_get a b k k.val le_rfl 0, zero_add]
  rfl

private theorem bernsteinShifted_S (a b : ℚ) (k : Fin 8) :
    DiskCovering.N27.Lower.NativeKernel.bernsteinShiftedLoop
      DiskCovering.N27.Lower.NativeKernel.bernsteinPowerS
      (DiskCovering.N27.Lower.NativeKernel.buildPows8 a)
      (DiskCovering.N27.Lower.NativeKernel.buildPows8 (b - a)) k.val k.val 0 =
      shiftedPower (0 : ℚ) 1 a b k := by
  rw [bernsteinShiftedLoop_eq _ (power 0 1) bernsteinPowerS_get a b k k.val le_rfl 0, zero_add]
  rfl

private theorem bernsteinBuildSp_spec (a b : ℚ) (k : Nat) (spC spS : Array ℚ)
    (hszC : spC.size = k) (hszS : spS.size = k)
    (hC : ∀ i : Fin 8, i.val < k → spC[i.val]! = shiftedPower 1 0 a b i)
    (hS : ∀ i : Fin 8, i.val < k → spS[i.val]! = shiftedPower 0 1 a b i) :
    let res := DiskCovering.N27.Lower.NativeKernel.bernsteinBuildSp
      (DiskCovering.N27.Lower.NativeKernel.buildPows8 a)
      (DiskCovering.N27.Lower.NativeKernel.buildPows8 (b - a)) k spC spS
    (∀ i : Fin 8, res.1[i.val]! = shiftedPower 1 0 a b i) ∧
    (∀ i : Fin 8, res.2[i.val]! = shiftedPower 0 1 a b i) := by
  unfold DiskCovering.N27.Lower.NativeKernel.bernsteinBuildSp
  split
  · rename_i hk
    let kf : Fin 8 := ⟨k, hk⟩
    have h1 := bernsteinShifted_C a b kf
    have h2 := bernsteinShifted_S a b kf
    rw [h1, h2]
    apply bernsteinBuildSp_spec a b (k + 1) _ _ (by simp [hszC]) (by simp [hszS])
    · intro i hi
      have hlt : i.val < (spC.push (shiftedPower 1 0 a b kf)).size := by simp [hszC]; omega
      rw [getElem!_pos (spC.push (shiftedPower 1 0 a b kf)) i.val hlt, Array.getElem_push]
      by_cases hlt' : i.val < spC.size
      · rw [dite_eq_left hlt', ← getElem!_pos spC i.val hlt']
        exact hC i (by omega)
      · rw [dite_eq_right hlt']
        have : i = kf := Fin.ext (by dsimp [kf]; omega)
        subst this; rfl
    · intro i hi
      have hlt : i.val < (spS.push (shiftedPower 0 1 a b kf)).size := by simp [hszS]; omega
      rw [getElem!_pos (spS.push (shiftedPower 0 1 a b kf)) i.val hlt, Array.getElem_push]
      by_cases hlt' : i.val < spS.size
      · rw [dite_eq_left hlt', ← getElem!_pos spS i.val hlt']
        exact hS i (by omega)
      · rw [dite_eq_right hlt']
        have : i = kf := Fin.ext (by dsimp [kf]; omega)
        subst this; rfl
  · rename_i hk
    exact ⟨fun i => hC i (by omega), fun i => hS i (by omega)⟩
termination_by 8 - k

private theorem bernsteinCoeffLoop_eq (a b : ℚ) (spC spS : Array ℚ)
    (hC : ∀ i : Fin 8, spC[i.val]! = shiftedPower 1 0 a b i)
    (hS : ∀ i : Fin 8, spS[i.val]! = shiftedPower 0 1 a b i)
    (j : Fin 8) (k : Nat) (accC accS : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.bernsteinCoeffLoop spC spS
      (DiskCovering.N27.Lower.NativeKernel.chooseTable[j.val]!) j.val k accC accS =
    (accC + ∑ i : Fin 8, if k ≤ i.val ∧ i.val ≤ j.val then
        shiftedPower 1 0 a b i * (Nat.choose j.val i.val : ℚ) / (Nat.choose 7 i.val : ℚ) else 0,
     accS + ∑ i : Fin 8, if k ≤ i.val ∧ i.val ≤ j.val then
        shiftedPower 0 1 a b i * (Nat.choose j.val i.val : ℚ) / (Nat.choose 7 i.val : ℚ) else 0) := by
  unfold DiskCovering.N27.Lower.NativeKernel.bernsteinCoeffLoop
  split
  · rename_i hkj
    let kf : Fin 8 := ⟨k, by omega⟩
    dsimp only
    have hch := chooseTable_get j kf hkj
    have h7 := choose7_get kf
    rw [hch, h7, hC kf, hS kf]
    rw [bernsteinCoeffLoop_eq a b spC spS hC hS j (k + 1)]
    have hsplit {f : Fin 8 → ℚ} :
        (∑ i : Fin 8, if k ≤ i.val ∧ i.val ≤ j.val then f i else 0) =
        f kf + ∑ i : Fin 8, if k + 1 ≤ i.val ∧ i.val ≤ j.val then f i else 0 := by
      have hfun : (fun i : Fin 8 => if k ≤ i.val ∧ i.val ≤ j.val then f i else 0) =
          fun i : Fin 8 => (if i = kf then f i else 0) +
            (if k + 1 ≤ i.val ∧ i.val ≤ j.val then f i else 0) := by
        funext i
        by_cases hi : i = kf
        · subst hi; simp [kf, hkj]
        · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
          by_cases hle : k ≤ i.val ∧ i.val ≤ j.val
          · simp only [hi, ↓reduceIte, hle, show k + 1 ≤ i.val ∧ i.val ≤ j.val by omega, zero_add]
          · simp only [hi, ↓reduceIte, hle, show ¬(k + 1 ≤ i.val ∧ i.val ≤ j.val) by omega, zero_add]
      rw [hfun, Finset.sum_add_distrib]
      simp [kf]
    apply Prod.ext
    · rw [hsplit (f := fun i => shiftedPower 1 0 a b i * (Nat.choose j.val i.val : ℚ) / (Nat.choose 7 i.val : ℚ))]
      change (accC + shiftedPower 1 0 a b kf * ((Nat.choose j.val k : ℚ) / (Nat.choose 7 k : ℚ))) + _ =
        accC + (shiftedPower 1 0 a b kf * (Nat.choose j.val k : ℚ) / (Nat.choose 7 k : ℚ) + _)
      ring
    · rw [hsplit (f := fun i => shiftedPower 0 1 a b i * (Nat.choose j.val i.val : ℚ) / (Nat.choose 7 i.val : ℚ))]
      change (accS + shiftedPower 0 1 a b kf * ((Nat.choose j.val k : ℚ) / (Nat.choose 7 k : ℚ))) + _ =
        accS + (shiftedPower 0 1 a b kf * (Nat.choose j.val k : ℚ) / (Nat.choose 7 k : ℚ) + _)
      ring
  · rename_i hkj
    have hzero {f : Fin 8 → ℚ} :
        (∑ i : Fin 8, if k ≤ i.val ∧ i.val ≤ j.val then f i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hnot : ¬(k ≤ i.val ∧ i.val ≤ j.val) := by omega
      simp only [hnot, ↓reduceIte]
    rw [hzero, hzero, add_zero, add_zero]
termination_by j.val + 1 - k

private theorem bernsteinCheckPiece_iff (cosine sine : Bounds) (thr a b : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.bernsteinCheckPiece ⟨cosine.lo, cosine.hi⟩ ⟨sine.lo, sine.hi⟩
      thr a b = true ↔
    ∀ (pc ps : Bool) (j : Fin 8),
      thr ≤ coefficient (endpoint cosine pc) (endpoint sine ps) a b j := by
  let aPows := DiskCovering.N27.Lower.NativeKernel.buildPows8 a
  let dPows := DiskCovering.N27.Lower.NativeKernel.buildPows8 (b - a)
  have hbuild := bernsteinBuildSp_spec a b 0 (Array.mkEmpty 8) (Array.mkEmpty 8)
    (by simp) (by simp) (fun i hi => by omega) (fun i hi => by omega)
  set built := DiskCovering.N27.Lower.NativeKernel.bernsteinBuildSp aPows dPows 0
    (Array.mkEmpty 8) (Array.mkEmpty 8)
  have hcoeff (j : Fin 8) :
      DiskCovering.N27.Lower.NativeKernel.bernsteinCoeffLoop built.1 built.2
        (DiskCovering.N27.Lower.NativeKernel.chooseTable[j.val]!) j.val 0 0 0 =
      (coefficient 1 0 a b j, coefficient 0 1 a b j) := by
    rw [bernsteinCoeffLoop_eq a b built.1 built.2 hbuild.1 hbuild.2 j 0 0 0]
    simp [coefficient]
  have hfour (j : Fin 8) :
      (DiskCovering.N27.Lower.NativeKernel.rle thr (Rat.add (Rat.mul cosine.lo (coefficient 1 0 a b j))
          (Rat.mul sine.lo (coefficient 0 1 a b j))) &&
       DiskCovering.N27.Lower.NativeKernel.rle thr (Rat.add (Rat.mul cosine.lo (coefficient 1 0 a b j))
          (Rat.mul sine.hi (coefficient 0 1 a b j))) &&
       DiskCovering.N27.Lower.NativeKernel.rle thr (Rat.add (Rat.mul cosine.hi (coefficient 1 0 a b j))
          (Rat.mul sine.lo (coefficient 0 1 a b j))) &&
       DiskCovering.N27.Lower.NativeKernel.rle thr (Rat.add (Rat.mul cosine.hi (coefficient 1 0 a b j))
          (Rat.mul sine.hi (coefficient 0 1 a b j)))) = true ↔
      ∀ pc ps : Bool, thr ≤ coefficient (endpoint cosine pc) (endpoint sine ps) a b j := by
    simp only [Bool.and_eq_true, rle_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩ pc ps
      rw [coefficient_linearQ]
      cases pc <;> cases ps <;> simpa [endpoint] using
        (by assumption : thr ≤ _ * coefficient 1 0 a b j + _ * coefficient 0 1 a b j)
    · intro h
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · have h0 := h false false; rw [coefficient_linearQ] at h0; exact h0
      · have h0 := h false true; rw [coefficient_linearQ] at h0; exact h0
      · have h0 := h true false; rw [coefficient_linearQ] at h0; exact h0
      · have h0 := h true true; rw [coefficient_linearQ] at h0; exact h0
  unfold DiskCovering.N27.Lower.NativeKernel.bernsteinCheckPiece
  change DiskCovering.N27.Lower.NativeKernel.bernsteinCheckJLoop ⟨cosine.lo, cosine.hi⟩ ⟨sine.lo, sine.hi⟩
    thr built.1 built.2 0 = true ↔ _
  have hloop : ∀ k : Nat,
      DiskCovering.N27.Lower.NativeKernel.bernsteinCheckJLoop ⟨cosine.lo, cosine.hi⟩ ⟨sine.lo, sine.hi⟩
        thr built.1 built.2 k = true ↔
      ∀ j : Fin 8, k ≤ j.val →
        ∀ pc ps : Bool, thr ≤ coefficient (endpoint cosine pc) (endpoint sine ps) a b j := by
    intro k
    induction hrem : 8 - k generalizing k with
    | zero =>
      have hk : ¬(k < 8) := by omega
      unfold DiskCovering.N27.Lower.NativeKernel.bernsteinCheckJLoop
      simp only [hk, ↓reduceIte, true_iff]
      intro j hj; omega
    | succ d ih =>
      have hk : k < 8 := by omega
      unfold DiskCovering.N27.Lower.NativeKernel.bernsteinCheckJLoop
      simp only [hk, ↓reduceIte]
      have hc := hcoeff ⟨k, hk⟩
      dsimp only at hc
      rw [hc]
      dsimp only
      have hf := hfour ⟨k, hk⟩
      split
      · rename_i hcond
        rw [ih (k + 1) (by omega)]
        constructor
        · intro hrest j hle pc ps
          rcases Nat.eq_or_lt_of_le hle with rfl | hgt
          · exact hf.mp hcond pc ps
          · exact hrest j hgt pc ps
        · intro hall j hgt pc ps
          exact hall j (by omega) pc ps
      · rename_i hcond
        simp only [Bool.false_eq_true, false_iff]
        intro hall
        exact hcond (hf.mpr (hall ⟨k, hk⟩ le_rfl))
  rw [hloop 0]
  constructor
  · intro h pc ps j; exact h j (Nat.zero_le _) pc ps
  · intro h j _ pc ps; exact h pc ps j

private theorem bernsteinSideLoop_iff (cosine sine : Bounds) (thr lo hi : ℚ) (i : Nat) :
    DiskCovering.N27.Lower.NativeKernel.bernsteinSideLoop ⟨cosine.lo, cosine.hi⟩ ⟨sine.lo, sine.hi⟩
      thr lo hi i = true ↔
    ∀ k : Fin 16, i ≤ k.val →
      ∀ (pc ps : Bool) (j : Fin 8),
        thr ≤ coefficient (endpoint cosine pc) (endpoint sine ps)
          (cut lo hi k.val) (cut lo hi (k.val + 1)) j := by
  unfold DiskCovering.N27.Lower.NativeKernel.bernsteinSideLoop
  split
  · rename_i hi16
    have ha : Rat.add lo (Rat.div (Rat.mul (Rat.sub hi lo) (DiskCovering.N27.Lower.NativeKernel.rnat i))
        (DiskCovering.N27.Lower.NativeKernel.rnat 16)) = cut lo hi i := by
      unfold cut DiskCovering.N27.Lower.NativeKernel.rnat; rfl
    have hb : Rat.add lo (Rat.div (Rat.mul (Rat.sub hi lo) (DiskCovering.N27.Lower.NativeKernel.rnat (i + 1)))
        (DiskCovering.N27.Lower.NativeKernel.rnat 16)) = cut lo hi (i + 1) := by
      unfold cut DiskCovering.N27.Lower.NativeKernel.rnat
      change lo + (hi - lo) * ((i + 1 : Nat) : ℚ) / 16 = _
      push_cast; ring
    dsimp only
    rw [ha, hb]
    have hp := bernsteinCheckPiece_iff cosine sine thr (cut lo hi i) (cut lo hi (i + 1))
    have ih := bernsteinSideLoop_iff cosine sine thr lo hi (i + 1)
    split
    · rename_i hcond
      rw [ih]
      constructor
      · intro hrest k hle pc ps j
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact hp.mp hcond pc ps j
        · exact hrest k hgt pc ps j
      · intro hall k hgt pc ps j
        exact hall k (by omega) pc ps j
    · rename_i hcond
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hcond (hp.mpr (hall ⟨i, hi16⟩ le_rfl))
  · rename_i hi16
    simp only [true_iff]
    intro k hle; omega
termination_by 16 - i

@[no_expose, noinline] def checkFast (cosine sine shift : Bounds) (m : ℚ) : Bool :=
  DiskCovering.N27.Lower.NativeKernel.bernsteinSevenCheck
    ⟨cosine.lo, cosine.hi⟩ ⟨sine.lo, sine.hi⟩ ⟨shift.lo, shift.hi⟩ m

theorem checkFast_eq (cosine sine shift : Bounds) (m : ℚ) :
    checkFast cosine sine shift m = check cosine sine shift m := by
  rw [Bool.eq_iff_iff]
  unfold checkFast DiskCovering.N27.Lower.NativeKernel.bernsteinSevenCheck check
  rw [decide_eq_true_eq]
  simp only [rle_eq]
  by_cases hbounds : shift.lo ≤ 0 ∧ 0 ≤ shift.hi
  · simp only [hbounds.1, hbounds.2, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, true_and]
    have hw : DiskCovering.N27.Lower.NativeKernel.rmax (Rat.neg shift.lo) shift.hi = width shift := by
      rw [rmax_eq]; rfl
    have herr : Rat.add
        (Rat.div (Rat.mul (DiskCovering.N27.Lower.NativeKernel.rbAbsUpper ⟨cosine.lo, cosine.hi⟩)
          (Rat.mul (Rat.mul (Rat.mul (width shift) (width shift)) (Rat.mul (width shift) (width shift)))
            (Rat.mul (Rat.mul (width shift) (width shift)) (Rat.mul (width shift) (width shift)))))
          (DiskCovering.N27.Lower.NativeKernel.rnat 1814400))
        (Rat.div (Rat.mul (DiskCovering.N27.Lower.NativeKernel.rbAbsUpper ⟨sine.lo, sine.hi⟩)
          (Rat.mul (Rat.mul (Rat.mul (Rat.mul (width shift) (width shift)) (Rat.mul (width shift) (width shift)))
            (Rat.mul (Rat.mul (width shift) (width shift)) (Rat.mul (width shift) (width shift))))
            (width shift)))
          (DiskCovering.N27.Lower.NativeKernel.rnat 19958400)) = error cosine sine shift := by
      rw [rbAbsUpper_eq, rbAbsUpper_eq]
      unfold error DiskCovering.N27.Lower.NativeKernel.rnat
      change absUpper cosine * (((width shift * width shift) * (width shift * width shift)) *
          ((width shift * width shift) * (width shift * width shift))) / 1814400 +
        absUpper sine * ((((width shift * width shift) * (width shift * width shift)) *
          ((width shift * width shift) * (width shift * width shift))) * width shift) / 19958400 = _
      ring
    rw [hw, herr]
    change (DiskCovering.N27.Lower.NativeKernel.bernsteinSideLoop _ _ (m + error cosine sine shift)
        shift.lo 0 0 &&
      DiskCovering.N27.Lower.NativeKernel.bernsteinSideLoop _ _ (m + error cosine sine shift)
        0 shift.hi 0) = true ↔ _
    rw [Bool.and_eq_true, bernsteinSideLoop_iff, bernsteinSideLoop_iff]
    constructor
    · rintro ⟨hL, hR⟩ ⟨right, i, pc, ps, j⟩
      cases right
      · simpa [value, piece, sideLo, sideHi] using hL i (Nat.zero_le _) pc ps j
      · simpa [value, piece, sideLo, sideHi] using hR i (Nat.zero_le _) pc ps j
    · intro hall
      constructor
      · intro i _ pc ps j
        simpa [value, piece, sideLo, sideHi] using hall (false, i, pc, ps, j)
      · intro i _ pc ps j
        simpa [value, piece, sideLo, sideHi] using hall (true, i, pc, ps, j)
  · have hbf : (decide (shift.lo ≤ 0) && decide (0 ≤ shift.hi)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      exact hbounds h
    simp only [hbf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro h
    exact hbounds ⟨h.1, h.2.1⟩

@[csimp] theorem check_csimp : @check = @checkFast := by
  funext cosine sine shift m
  exact (checkFast_eq cosine sine shift m).symm

end DiskCovering.N27.Lower.Residual.BernsteinSeven
