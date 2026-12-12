module

import DiskCovering.N24.Lower.Exact.SortedArraySearch
public import DiskCovering.N24.Lower.B15.Circle.RadialCheck
public import DiskCovering.N24.Lower.NativeKernel
meta import DiskCovering.N24.Lower.B15.Circle.RadialCheck
meta import DiskCovering.N24.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.RadMinPayBridge
open DiskCovering.N24.Lower.NativeKernel
open scoped BigOperators

/-! ### Exact rational operation bridges -/

theorem ratLe_eq (a b : ℚ) : ratLe a b = decide (a ≤ b) := by
  unfold ratLe
  have hblt : b.blt a = decide (b < a) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact Iff.rfl
  rw [hblt]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt]

theorem ratLt_eq (a b : ℚ) : ratLt a b = decide (a < b) := by
  unfold ratLt
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact Iff.rfl

theorem ratMin_eq (a b : ℚ) : ratMin a b = min a b := by
  unfold ratMin
  rw [ratLe_eq, min_def]
  by_cases h : a ≤ b <;> simp [h]

theorem ratMax_eq (a b : ℚ) : ratMax a b = max a b := by
  unfold ratMax
  rw [ratLe_eq, max_def]
  by_cases h : a ≤ b <;> simp [h]

theorem ratAbs_eq (a : ℚ) : ratAbs a = |a| := by
  unfold ratAbs
  rw [ratLe_eq]
  by_cases h : 0 ≤ a
  · simp [h, abs_of_nonneg h]
  · have hlt : a < 0 := lt_of_not_ge h
    simp [h, abs_of_neg hlt]

theorem ratCeil_eq (q : ℚ) : ratCeil q = ⌈q⌉ := by
  symm
  rw [Int.ceil_eq_iff]
  unfold ratCeil
  set d : Int := Int.ofNat q.den
  have hd_pos : (0 : Int) < d := Int.natCast_pos.mpr q.den_pos
  have hne : d ≠ 0 := ne_of_gt hd_pos
  set z : Int := Int.ediv (q.num + d - 1) d
  set r : Int := Int.emod (q.num + d - 1) d
  have hdiv : d * z + r = q.num + d - 1 := Int.mul_ediv_add_emod (q.num + d - 1) d
  have hr0 : 0 ≤ r := Int.emod_nonneg (q.num + d - 1) hne
  have hrlt : r < d := Int.emod_lt_of_pos (q.num + d - 1) hd_pos
  have h1 : d * (z - 1) < q.num := by nlinarith
  have h2 : q.num ≤ d * z := by linarith
  have hd_q : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hd_cast : ((d : ℚ)) = (q.den : ℚ) := by simp [d]
  constructor
  · rw [hq, lt_div_iff₀ hd_q]
    have h1q : ((d * (z - 1) : Int) : ℚ) < (q.num : ℚ) := Int.cast_lt.mpr h1
    push_cast at h1q
    rw [hd_cast] at h1q
    linarith
  · rw [hq, div_le_iff₀ hd_q]
    have h2q : (q.num : ℚ) ≤ ((d * z : Int) : ℚ) := Int.cast_le.mpr h2
    push_cast at h2q
    rw [hd_cast] at h2q
    linarith

theorem upRat_eq (c : Int) (q : ℚ) :
    upRat c q = (⌈q * (c : ℚ)⌉ : ℚ) / (c : ℚ) := by
  unfold upRat
  rw [Rat.divInt_eq_div, Rat.ofInt_eq_cast, ratCeil_eq]

/-! ### Binomial rank bridge -/

theorem chooseNat_eq (n k : Nat) : chooseNat n k = n.choose k := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => rfl
      | succ k => rfl
  | succ n ih =>
      cases k with
      | zero => rfl
      | succ k =>
          simp only [chooseNat, Nat.choose_succ_succ, ih]

theorem rank5_eq (a b c d e : Nat) :
    rank5 a b c d e =
      a.choose 1 + (b + 1).choose 2 + (c + 2).choose 3 +
        (d + 3).choose 4 + (e + 4).choose 5 := by
  unfold rank5
  simp only [chooseNat_eq]

/-! ### Exact `radMinPay` bridge via discrete convexity of `RadiusPrice.lo` -/

def loTable : Array Rat := Array.ofFn (n := 512) fun k => DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo k
def hiTable : Array Rat := Array.ofFn (n := 512) fun k => DiskCovering.N24.Lower.B15.Circle.RadiusPrice.hi k

private theorem getD_ofFn {α : Type*} {n : Nat} (f : Fin n → α) (k : Fin n) (d : α) :
    (Array.ofFn f).getD k.val d = f k := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [k.isLt]

private theorem loTable_getD (k : DiskCovering.N24.Lower.B15.Circle.RadiusPrice.Bin) :
    loTable.getD k.val 0 = DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo k :=
  getD_ofFn (n := 512) (fun k => DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo k) k 0

private theorem hiTable_getD (k : DiskCovering.N24.Lower.B15.Circle.RadiusPrice.Bin) :
    hiTable.getD k.val 0 = DiskCovering.N24.Lower.B15.Circle.RadiusPrice.hi k :=
  getD_ofFn (n := 512) (fun k => DiskCovering.N24.Lower.B15.Circle.RadiusPrice.hi k) k 0

theorem radCost_eq (q h : ℚ) (k : DiskCovering.N24.Lower.B15.Circle.RadiusPrice.Bin) :
    radCost loTable hiTable q h k.val = DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h k := by
  unfold radCost DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost
  rw [ratLe_eq, loTable_getD, hiTable_getD]
  by_cases h0 : 0 ≤ h <;> simp [h0]

private theorem lo_slope_mono_adj :
    ∀ k : Fin 510,
      DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨k.val + 1, by omega⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨k.val, by omega⟩ ≤
        DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨k.val + 2, by omega⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨k.val + 1, by omega⟩ := by
  native_decide

private theorem lo_slope_mono {a b : Nat} (hab : a ≤ b) (hb : b + 1 < 512) :
    DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨a + 1, by omega⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨a, by omega⟩ ≤
      DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨b + 1, by omega⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨b, by omega⟩ := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; exact le_rfl
  | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact le_rfl
      · exact (ih (by omega) (by omega)).trans (lo_slope_mono_adj ⟨b, by omega⟩)

private theorem lo_convex_right {i j : Nat} (hij : i ≤ j) (hj : j < 512) :
    ((j - i : Nat) : ℚ) *
      (DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨min 511 (i + 1), by omega⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨i, by omega⟩) ≤
        DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨j, hj⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨i, by omega⟩ := by
  induction j with
  | zero =>
      have hi : i = 0 := by omega
      subst hi; simp
  | succ j ih =>
      by_cases heq : i = j + 1
      · subst heq; simp
      · have hle : i ≤ j := by omega
        have hstep := ih hle (by omega)
        have hmin : min 511 (i + 1) = i + 1 := by omega
        have hslope :
            DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨i + 1, by omega⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨i, by omega⟩ ≤
              DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨j + 1, hj⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨j, by omega⟩ :=
          lo_slope_mono hle hj
        have hcast : (((j + 1 - i : Nat) : ℚ)) = ((j - i : Nat) : ℚ) + 1 := by
          have : j + 1 - i = (j - i) + 1 := by omega
          rw [this]; push_cast; ring
        rw [hcast]
        simp only [hmin] at hstep ⊢
        linarith

private theorem lo_convex_left {i j : Nat} (hji : j ≤ i) (hi : i < 512) :
    ((i - j : Nat) : ℚ) *
      (DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨i - 1, by omega⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨i, hi⟩) ≤
        DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨j, by omega⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨i, hi⟩ := by
  induction hd : i - j generalizing j with
  | zero =>
      have heq : j = i := by omega
      subst heq; simp
  | succ d ih =>
      have hjlt : j < i := by omega
      have hstep := ih (j := j + 1) (by omega) (by omega)
      have hslope :
          DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨j + 1, by omega⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨j, by omega⟩ ≤
            DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨i, hi⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.lo ⟨i - 1, by omega⟩ := by
        have h := lo_slope_mono (a := j) (b := i - 1) (by omega) (by omega)
        have hiEq : (⟨i - 1 + 1, by omega⟩ : DiskCovering.N24.Lower.B15.Circle.RadiusPrice.Bin) = ⟨i, hi⟩ := by
          apply Fin.ext; dsimp; omega
        rwa [hiEq] at h
      have hcast : ((d + 1 : Nat) : ℚ) = (d : ℚ) + 1 := by push_cast; ring
      rw [hcast]
      linarith

private theorem hi_linear (i j : DiskCovering.N24.Lower.B15.Circle.RadiusPrice.Bin) :
    (if i ≤ j then ((j.val - i.val : Nat) : ℚ) *
        (DiskCovering.N24.Lower.B15.Circle.RadiusPrice.hi ⟨min 511 (i.val + 1), by omega⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.hi i)
      else ((i.val - j.val : Nat) : ℚ) *
        (DiskCovering.N24.Lower.B15.Circle.RadiusPrice.hi ⟨i.val - 1, by omega⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.hi i)) =
      DiskCovering.N24.Lower.B15.Circle.RadiusPrice.hi j - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.hi i := by
  unfold DiskCovering.N24.Lower.B15.Circle.RadiusPrice.hi
  split
  · next hle =>
      by_cases heq : i.val = j.val
      · simp [heq]
      · have hle' : i.val ≤ j.val := Fin.le_iff_val_le_val.mp hle
        have hmin : min 511 (i.val + 1) = i.val + 1 := by omega
        have hsub : ((j.val - i.val : Nat) : ℚ) = (j.val : ℚ) - (i.val : ℚ) :=
          Nat.cast_sub hle'
        simp only [hmin, hsub]
        push_cast
        ring
  · next hnot =>
      have hlt : j.val < i.val := Nat.lt_of_not_ge (fun h => hnot (Fin.le_iff_val_le_val.mpr h))
      have hsub1 : ((i.val - j.val : Nat) : ℚ) = (i.val : ℚ) - (j.val : ℚ) :=
        Nat.cast_sub (Nat.le_of_lt hlt)
      have hsub2 : ((i.val - 1 : Nat) : ℚ) = (i.val : ℚ) - 1 :=
        Nat.cast_sub (by omega)
      simp only [hsub1, hsub2]
      ring

private theorem radBestBin_lt (q h : ℚ) :
    ∀ d a b, a < 512 → b < 512 → radBestBin loTable hiTable q h d a b < 512 := by
  intro d
  induction d with
  | zero =>
      intro a b ha _
      unfold radBestBin
      exact ha
  | succ d ih =>
      intro a b ha hb
      unfold radBestBin
      dsimp only
      split
      · exact ih a ((a + b) / 2) ha (by omega)
      · exact ih (min 511 ((a + b) / 2 + 1)) b (by omega) hb

private theorem radLocalMin_global {q h : ℚ} {i : DiskCovering.N24.Lower.B15.Circle.RadiusPrice.Bin}
    (hloc : radLocalMin loTable hiTable q h i.val = true) (j : DiskCovering.N24.Lower.B15.Circle.RadiusPrice.Bin) :
    DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h i ≤ DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h j := by
  unfold radLocalMin at hloc
  dsimp only at hloc
  simp only [Bool.and_eq_true, ratLe_eq, decide_eq_true_eq] at hloc
  have hR : DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h i ≤ DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h ⟨min 511 (i.val + 1), by omega⟩ := by
    have := hloc.1
    rwa [radCost_eq q h i, radCost_eq q h ⟨min 511 (i.val + 1), by omega⟩] at this
  have hL : DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h i ≤ DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h ⟨i.val - 1, by omega⟩ := by
    have := hloc.2
    rwa [radCost_eq q h i, radCost_eq q h ⟨i.val - 1, by omega⟩] at this
  have hlin := hi_linear i j
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte] at hlin
    have hstep : 0 ≤ ((j.val - i.val : Nat) : ℚ) := Nat.cast_nonneg _
    have hnear : 0 ≤ ((j.val - i.val : Nat) : ℚ) *
        (DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h ⟨min 511 (i.val + 1), by omega⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h i) :=
      mul_nonneg hstep (sub_nonneg.mpr hR)
    have hlo := lo_convex_right (Fin.le_iff_val_le_val.mp hij) j.isLt
    by_cases h0 : 0 ≤ h
    · simp only [DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost, h0, ↓reduceIte] at hnear ⊢
      have hw := mul_nonneg (show (0 : ℚ) ≤ 2 * h by linarith) (sub_nonneg.mpr hlo)
      linarith [congrArg (q * ·) hlin]
    · simp only [DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost, h0, ↓reduceIte] at hnear ⊢
      linarith [congrArg (q * ·) hlin]
  · simp only [hij, ↓reduceIte] at hlin
    have hji : j.val ≤ i.val := Nat.le_of_lt (Nat.lt_of_not_ge (fun h => hij (Fin.le_iff_val_le_val.mpr h)))
    have hstep : 0 ≤ ((i.val - j.val : Nat) : ℚ) := Nat.cast_nonneg _
    have hnear : 0 ≤ ((i.val - j.val : Nat) : ℚ) *
        (DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h ⟨i.val - 1, by omega⟩ - DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h i) :=
      mul_nonneg hstep (sub_nonneg.mpr hL)
    have hlo := lo_convex_left hji i.isLt
    by_cases h0 : 0 ≤ h
    · simp only [DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost, h0, ↓reduceIte] at hnear ⊢
      have hw := mul_nonneg (show (0 : ℚ) ≤ 2 * h by linarith) (sub_nonneg.mpr hlo)
      linarith [congrArg (q * ·) hlin]
    · simp only [DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost, h0, ↓reduceIte] at hnear ⊢
      linarith [congrArg (q * ·) hlin]

private theorem radFoldMinAux_le (q h : ℚ) :
    ∀ r ≤ 512, ∀ acc : ℚ,
      radFoldMinAux loTable hiTable q h r acc ≤ acc ∧
      ∀ k : DiskCovering.N24.Lower.B15.Circle.RadiusPrice.Bin, k.val < r →
        radFoldMinAux loTable hiTable q h r acc ≤ DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h k := by
  intro r hr
  induction r with
  | zero =>
      intro acc
      exact ⟨le_rfl, fun k hk => by omega⟩
  | succ r ih =>
      intro acc
      unfold radFoldMinAux
      dsimp only
      rw [ratMin_eq]
      obtain ⟨hacc, hprev⟩ := ih (by omega) (min (radCost loTable hiTable q h r) acc)
      refine ⟨hacc.trans (min_le_right _ _), ?_⟩
      intro k hk
      by_cases heq : k.val = r
      · have hkf : k = ⟨r, by omega⟩ := Fin.ext heq
        rw [hkf]
        have hrc := radCost_eq q h ⟨r, by omega⟩
        exact hacc.trans ((min_le_left _ _).trans_eq hrc)
      · exact hprev k (by omega)

private theorem le_radFoldMinAux (q h : ℚ) (x : ℚ)
    (hx : ∀ k : DiskCovering.N24.Lower.B15.Circle.RadiusPrice.Bin, x ≤ DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h k) :
    ∀ r ≤ 512, ∀ acc : ℚ, x ≤ acc → x ≤ radFoldMinAux loTable hiTable q h r acc := by
  intro r hr
  induction r with
  | zero => intro acc hacc; exact hacc
  | succ r ih =>
      intro acc hacc
      unfold radFoldMinAux
      dsimp only
      rw [ratMin_eq]
      apply ih (by omega)
      refine le_min ?_ hacc
      rw [radCost_eq q h ⟨r, by omega⟩]
      exact hx ⟨r, by omega⟩

private theorem radMinPay_le_cost (q h : ℚ) (j : DiskCovering.N24.Lower.B15.Circle.RadiusPrice.Bin) :
    radMinPay loTable hiTable q h ≤ DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h j := by
  unfold radMinPay
  dsimp only
  have hi0 : radBestBin loTable hiTable q h 9 0 511 < 512 :=
    radBestBin_lt q h 9 0 511 (by decide) (by decide)
  generalize radBestBin loTable hiTable q h 9 0 511 = i at hi0 ⊢
  split
  · next hloc =>
      have hrc := radCost_eq q h ⟨i, hi0⟩
      rw [hrc]
      exact radLocalMin_global (i := ⟨i, hi0⟩) hloc j
  · exact (radFoldMinAux_le q h 512 (le_refl _) _).2 j j.isLt

private theorem le_foldr_min {α : Type*} (f : α → ℚ) (x c : ℚ) (l : List α)
    (hc : x ≤ c) (hl : ∀ a ∈ l, x ≤ f a) :
    x ≤ l.foldr (fun k acc => min (f k) acc) c := by
  induction l with
  | nil => exact hc
  | cons a l ih =>
      exact le_min (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem a hb))

theorem radMinPay_eq (q h : ℚ) :
    radMinPay loTable hiTable q h = DiskCovering.N24.Lower.B15.Circle.RadiusPrice.minPay q h := by
  apply le_antisymm
  · unfold DiskCovering.N24.Lower.B15.Circle.RadiusPrice.minPay
    dsimp only
    split
    · exact radMinPay_le_cost q h _
    · exact le_foldr_min (DiskCovering.N24.Lower.B15.Circle.RadiusPrice.cost q h) _ _ (List.finRange 512)
        (radMinPay_le_cost q h 0) (fun k _ => radMinPay_le_cost q h k)
  · unfold radMinPay
    dsimp only
    have hi0 : radBestBin loTable hiTable q h 9 0 511 < 512 :=
      radBestBin_lt q h 9 0 511 (by decide) (by decide)
    generalize radBestBin loTable hiTable q h 9 0 511 = i at hi0 ⊢
    split
    · have hrc := radCost_eq q h ⟨i, hi0⟩
      rw [hrc]
      exact DiskCovering.N24.Lower.B15.Circle.RadiusPrice.minPay_le q h ⟨i, hi0⟩
    · apply le_radFoldMinAux q h (DiskCovering.N24.Lower.B15.Circle.RadiusPrice.minPay q h) (DiskCovering.N24.Lower.B15.Circle.RadiusPrice.minPay_le q h) 512 (le_refl _)
      have hrc := radCost_eq q h 0
      change DiskCovering.N24.Lower.B15.Circle.RadiusPrice.minPay q h ≤ radCost loTable hiTable q h (0 : DiskCovering.N24.Lower.B15.Circle.RadiusPrice.Bin).val
      rw [hrc]
      exact DiskCovering.N24.Lower.B15.Circle.RadiusPrice.minPay_le q h 0

/-! ### Generic strictly-sorted `DiskCovering.N24.Lower.Exact.SortedArraySearch.search` equivalence -/

theorem strict_sorted_of_adj (arr : Array Int) (div : Nat)
    (hadj : (List.range (arr.size - 1)).all (fun i =>
      decide ((arr.getD i 0).toNat / div < (arr.getD (i + 1) 0).toNat / div)) = true) :
    ∀ i j, (hij : i < j) → (hj : j < arr.size) →
      (arr[i]'(by omega)).toNat / div < arr[j].toNat / div := by
  have hstep : ∀ k, (hk : k + 1 < arr.size) →
      (arr[k]'(by omega)).toNat / div < arr[k + 1].toNat / div := by
    intro k hk
    have hmem : k ∈ List.range (arr.size - 1) := List.mem_range.mpr (by omega)
    have h := of_decide_eq_true (List.all_eq_true.mp hadj k hmem)
    simpa [Array.getD, show k < arr.size by omega, hk] using h
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
      by_cases hEq : i = j
      · subst hEq; exact hstep i hj
      · exact Nat.lt_trans (ih (by omega) (by omega)) (hstep j hj)

private theorem array_binSearchAux_eq_some_of_mem {α : Type} (keyOf : α → Nat)
    (as : Array α) (target : α)
    (hStrict : ∀ i j, (hij : i < j) → (hj : j < as.size) → keyOf (as[i]'(by omega)) < keyOf as[j])
    (idx : Nat) (hidx : idx < as.size) (hKey : keyOf as[idx] = keyOf target)
    (lo : Fin (as.size + 1)) (hi : Fin as.size) (hle : lo.val ≤ hi.val)
    (hLo : lo.val ≤ idx) (hHi : idx ≤ hi.val) :
    DiskCovering.N24.Lower.Exact.SortedArraySearch.searchRange (fun x y => decide (keyOf x < keyOf y)) as target lo hi hle =
      some as[idx] := by
  induction hd : hi.val - lo.val using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
      rw [DiskCovering.N24.Lower.Exact.SortedArraySearch.searchRange.eq_1]
      split
      · next hltD =>
          have hlt : keyOf as[(lo.val + hi.val) / 2] < keyOf target := of_decide_eq_true hltD
          have hm_lt : (lo.val + hi.val) / 2 < as.size := by omega
          have hmid_lt : (lo.val + hi.val) / 2 < idx := by
            by_contra hge
            have hle' : idx ≤ (lo.val + hi.val) / 2 := Nat.le_of_not_lt hge
            rcases Nat.eq_or_lt_of_le hle' with heq | hlt'
            · simp only [← heq] at hlt; rw [hKey] at hlt; exact Nat.lt_irrefl _ hlt
            · have hst := hStrict idx ((lo.val + hi.val) / 2) hlt' hm_lt
              rw [hKey] at hst
              exact Nat.lt_asymm hlt hst
          have h' : (lo.val + hi.val) / 2 + 1 ≤ hi.val := by omega
          simp only [h', ↓reduceDIte]
          exact ih (hi.val - ((lo.val + hi.val) / 2 + 1)) (by omega)
            ⟨(lo.val + hi.val) / 2 + 1, by omega⟩ hi h' (by dsimp only; omega) hHi rfl
      · next hnotlt =>
          have hle1 : keyOf target ≤ keyOf as[(lo.val + hi.val) / 2] :=
            Nat.le_of_not_lt (fun h => hnotlt (decide_eq_true h))
          have hm_lt : (lo.val + hi.val) / 2 < as.size := by omega
          split
          · next hgtD =>
              have hgt : keyOf target < keyOf as[(lo.val + hi.val) / 2] := of_decide_eq_true hgtD
              have hidx_lt : idx < (lo.val + hi.val) / 2 := by
                by_contra hge
                have hle' : (lo.val + hi.val) / 2 ≤ idx := Nat.le_of_not_lt hge
                rcases Nat.eq_or_lt_of_le hle' with heq | hlt'
                · simp only [heq] at hgt; rw [hKey] at hgt; exact Nat.lt_irrefl _ hgt
                · have hst := hStrict ((lo.val + hi.val) / 2) idx hlt' hidx
                  rw [hKey] at hst
                  exact Nat.lt_asymm hgt hst
              have hnot : ¬ ((lo.val + hi.val) / 2 = 0 ∨ (lo.val + hi.val) / 2 - 1 < lo.val) := by omega
              simp only [hnot, ↓reduceDIte]
              exact ih (((lo.val + hi.val) / 2 - 1) - lo.val) (by omega)
                lo ⟨(lo.val + hi.val) / 2 - 1, by omega⟩ (by dsimp only; omega) hLo (by dsimp only; omega) rfl
          · next hnotgt =>
              have hle2 : keyOf as[(lo.val + hi.val) / 2] ≤ keyOf target :=
                Nat.le_of_not_lt (fun h => hnotgt (decide_eq_true h))
              have hEqKey : keyOf as[(lo.val + hi.val) / 2] = keyOf as[idx] := by omega
              have hEqIdx : (lo.val + hi.val) / 2 = idx := by
                rcases Nat.lt_trichotomy ((lo.val + hi.val) / 2) idx with hlt' | heq | hgt'
                · exact False.elim (Nat.ne_of_lt (hStrict _ idx hlt' hidx) hEqKey)
                · exact heq
                · exact False.elim (Nat.ne_of_gt (hStrict idx _ hgt' hm_lt) hEqKey)
              congr 1
              simp only [hEqIdx]

private theorem array_binSearchAux_eq_none_of_not_mem {α : Type} (keyOf : α → Nat)
    (as : Array α) (target : α)
    (lo : Fin (as.size + 1)) (hi : Fin as.size) (hle : lo.val ≤ hi.val)
    (hNo : ∀ idx, (hidx : idx < as.size) → lo.val ≤ idx → idx ≤ hi.val → keyOf as[idx] ≠ keyOf target) :
    DiskCovering.N24.Lower.Exact.SortedArraySearch.searchRange (fun x y => decide (keyOf x < keyOf y)) as target lo hi hle = none := by
  induction hd : hi.val - lo.val using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
      rw [DiskCovering.N24.Lower.Exact.SortedArraySearch.searchRange.eq_1]
      split
      · next _ =>
          split
          · next h' =>
              exact ih (hi.val - ((lo.val + hi.val) / 2 + 1)) (by omega)
                ⟨(lo.val + hi.val) / 2 + 1, by omega⟩ hi h'
                (fun idx hidx h1 h2 => hNo idx hidx (by dsimp only at h1; omega) h2) rfl
          · rfl
      · next hnotlt =>
          split
          · next _ =>
              split
              · rfl
              · next hnot =>
                  exact ih (((lo.val + hi.val) / 2 - 1) - lo.val) (by omega)
                    lo ⟨(lo.val + hi.val) / 2 - 1, by omega⟩ (by dsimp only; omega)
                    (fun idx hidx h1 h2 => hNo idx hidx h1 (by dsimp only at h2; omega)) rfl
          · next hnotgt =>
              have hle1 : keyOf target ≤ keyOf as[(lo.val + hi.val) / 2] :=
                Nat.le_of_not_lt (fun h => hnotlt (decide_eq_true h))
              have hle2 : keyOf as[(lo.val + hi.val) / 2] ≤ keyOf target :=
                Nat.le_of_not_lt (fun h => hnotgt (decide_eq_true h))
              have hne := hNo ((lo.val + hi.val) / 2) (by omega) (by omega) (by omega)
              omega

private theorem array_binSearch_eq_some_of_mem (arr : Array Int) (div key : Nat) (hdiv : 0 < div)
    (hStrict : ∀ i j, (hij : i < j) → (hj : j < arr.size) →
      (arr[i]'(by omega)).toNat / div < arr[j].toNat / div)
    (idx : Nat) (hidx : idx < arr.size) (hKey : arr[idx].toNat / div = key) :
    DiskCovering.N24.Lower.Exact.SortedArraySearch.search arr (Int.ofNat (key * div)) (fun a b => decide (a.toNat / div < b.toNat / div)) =
      some arr[idx] := by
  unfold DiskCovering.N24.Lower.Exact.SortedArraySearch.search
  have hpos : 0 < arr.size := by omega
  simp only [hpos, ↓reduceDIte]
  have hkeyEq : arr[idx].toNat / div = (Int.ofNat (key * div)).toNat / div := by
    rw [hKey]
    change key = (key * div) / div
    exact (Nat.mul_div_left key hdiv).symm
  exact array_binSearchAux_eq_some_of_mem (fun x : Int => x.toNat / div)
    arr (Int.ofNat (key * div)) hStrict idx hidx hkeyEq _ _ _
    (by dsimp only; omega) (by dsimp only; omega)

private theorem array_binSearch_eq_none_of_not_mem (arr : Array Int) (div key : Nat) (hdiv : 0 < div)
    (hNo : ∀ idx, (hidx : idx < arr.size) → arr[idx].toNat / div ≠ key) :
    DiskCovering.N24.Lower.Exact.SortedArraySearch.search arr (Int.ofNat (key * div)) (fun a b => decide (a.toNat / div < b.toNat / div)) =
      none := by
  unfold DiskCovering.N24.Lower.Exact.SortedArraySearch.search
  by_cases hpos : 0 < arr.size
  · simp only [hpos, ↓reduceDIte]
    apply array_binSearchAux_eq_none_of_not_mem (fun x : Int => x.toNat / div)
    intro idx hidx _ _
    have hkeyEq : (Int.ofNat (key * div)).toNat / div = key := by
      change (key * div) / div = key
      exact Nat.mul_div_left key hdiv
    rw [hkeyEq]
    exact hNo idx hidx
  · simp only [hpos, ↓reduceDIte]

private theorem sixEnvBinSearch_go_spec (arr : Array Int) (target : Nat)
    (hStrict : ∀ i j, (hij : i < j) → (hj : j < arr.size) →
      (arr[i]'(by omega)).toNat / 200000 < arr[j].toNat / 200000) :
    ∀ fuel lo hi, hi < arr.size → (hi < lo ∨ hi - lo + 1 < 2 ^ fuel) →
      (∀ idx, (hidx : idx < arr.size) → lo ≤ idx → idx ≤ hi →
        arr[idx].toNat / 200000 = target →
        sixEnvBinSearch.go arr target lo hi fuel = some arr[idx]) ∧
      ((∀ idx, (hidx : idx < arr.size) → lo ≤ idx → idx ≤ hi →
        arr[idx].toNat / 200000 ≠ target) →
        sixEnvBinSearch.go arr target lo hi fuel = none) := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi _ hspan
      have hgt : hi < lo := by
        rcases hspan with h | h
        · exact h
        · simp at h
      exact ⟨fun idx _ h1 h2 _ => by omega, fun _ => by simp [sixEnvBinSearch.go]⟩
  | succ fuel ih =>
      intro lo hi hhi hspan
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
      by_cases hlt : hi < lo
      · refine ⟨fun idx _ h1 h2 _ => by omega, fun _ => ?_⟩
        unfold sixEnvBinSearch.go
        simp [hlt]
      · have hle : lo ≤ hi := Nat.le_of_not_lt hlt
        have hlen : hi - lo + 1 < 2 * 2 ^ fuel := by
          rcases hspan with h | h
          · omega
          · rwa [hpow] at h
        have hmid : (lo + hi) / 2 < arr.size := by omega
        have hget : arr.getD ((lo + hi) / 2) 0 = arr[(lo + hi) / 2] := by simp [Array.getD, hmid]
        constructor
        · intro idx hidx hLo hHi hKey
          unfold sixEnvBinSearch.go
          dsimp only
          simp only [hlt, ↓reduceIte, hget]
          by_cases heq : arr[(lo + hi) / 2].toNat / 200000 = target
          · have heqB : (arr[(lo + hi) / 2].toNat / 200000 == target) = true := beq_iff_eq.mpr heq
            simp only [heqB, ↓reduceIte]
            have hidxEq : (lo + hi) / 2 = idx := by
              rcases Nat.lt_trichotomy ((lo + hi) / 2) idx with h1 | h2 | h3
              · exact False.elim (Nat.ne_of_lt (hStrict _ idx h1 hidx) (heq.trans hKey.symm))
              · exact h2
              · exact False.elim (Nat.ne_of_gt (hStrict idx _ h3 hmid) (heq.trans hKey.symm))
            congr 1; simp only [hidxEq]
          · have heqB : (arr[(lo + hi) / 2].toNat / 200000 == target) = false := beq_false_of_ne heq
            simp only [heqB, Bool.false_eq_true, ↓reduceIte]
            by_cases hltK : arr[(lo + hi) / 2].toNat / 200000 < target
            · simp only [hltK, ↓reduceIte]
              have hmid_lt : (lo + hi) / 2 < idx := by
                by_contra hge
                have hle' : idx ≤ (lo + hi) / 2 := Nat.le_of_not_lt hge
                rcases Nat.eq_or_lt_of_le hle' with h2 | h3
                · simp only [← h2] at hltK; rw [hKey] at hltK; exact Nat.lt_irrefl _ hltK
                · have hst := hStrict idx _ h3 hmid
                  rw [hKey] at hst
                  exact Nat.lt_asymm hltK hst
              exact (ih ((lo + hi) / 2 + 1) hi hhi (Or.inr (by omega))).1 idx hidx (by omega) hHi hKey
            · simp only [hltK, ↓reduceIte]
              have hgtK : target < arr[(lo + hi) / 2].toNat / 200000 := by omega
              have hidx_lt : idx < (lo + hi) / 2 := by
                by_contra hge
                have hle' : (lo + hi) / 2 ≤ idx := Nat.le_of_not_lt hge
                rcases Nat.eq_or_lt_of_le hle' with h2 | h3
                · simp only [h2] at hgtK; rw [hKey] at hgtK; exact Nat.lt_irrefl _ hgtK
                · have hst := hStrict _ idx h3 hidx
                  rw [hKey] at hst
                  exact Nat.lt_asymm hgtK hst
              have hmid0 : ((lo + hi) / 2 == 0) = false := beq_false_of_ne (by omega)
              simp only [hmid0, Bool.false_eq_true, ↓reduceIte]
              exact (ih lo ((lo + hi) / 2 - 1) (by omega) (Or.inr (by omega))).1 idx hidx hLo (by omega) hKey
        · intro hNo
          unfold sixEnvBinSearch.go
          dsimp only
          simp only [hlt, ↓reduceIte, hget]
          have hne : arr[(lo + hi) / 2].toNat / 200000 ≠ target := hNo _ hmid (by omega) (by omega)
          have heqB : (arr[(lo + hi) / 2].toNat / 200000 == target) = false := beq_false_of_ne hne
          simp only [heqB, Bool.false_eq_true, ↓reduceIte]
          by_cases hltK : arr[(lo + hi) / 2].toNat / 200000 < target
          · simp only [hltK, ↓reduceIte]
            apply (ih ((lo + hi) / 2 + 1) hi hhi (by by_cases h : hi < (lo + hi) / 2 + 1; exact Or.inl h; exact Or.inr (by omega))).2
            intro idx hidx h1 h2; exact hNo idx hidx (by omega) h2
          · simp only [hltK, ↓reduceIte]
            by_cases hm0 : (lo + hi) / 2 = 0
            · simp [hm0]
            · have hm0B : ((lo + hi) / 2 == 0) = false := beq_false_of_ne hm0
              simp only [hm0B, Bool.false_eq_true, ↓reduceIte]
              apply (ih lo ((lo + hi) / 2 - 1) (by omega) (by by_cases h : (lo + hi) / 2 - 1 < lo; exact Or.inl h; exact Or.inr (by omega))).2
              intro idx hidx h1 h2; exact hNo idx hidx h1 (by omega)

theorem sixEnvBinSearch_eq_binSearch (arr : Array Int) (key : Nat)
    (hStrict : ∀ i j, (hij : i < j) → (hj : j < arr.size) →
      (arr[i]'(by omega)).toNat / 200000 < arr[j].toNat / 200000)
    (hSize : arr.size < 2 ^ 30) :
    sixEnvBinSearch arr key =
      DiskCovering.N24.Lower.Exact.SortedArraySearch.search arr (Int.ofNat (key * 200000))
        (fun a b => decide (a.toNat / 200000 < b.toNat / 200000)) := by
  unfold sixEnvBinSearch
  by_cases h0 : arr.size = 0
  · have h0B : (arr.size == 0) = true := beq_iff_eq.mpr h0
    simp only [h0B, ↓reduceIte]
    symm
    exact array_binSearch_eq_none_of_not_mem arr 200000 key (by decide) (fun idx hidx => by omega)
  · have h0B : (arr.size == 0) = false := beq_false_of_ne h0
    simp only [h0B, Bool.false_eq_true, ↓reduceIte]
    have hspec := sixEnvBinSearch_go_spec arr key hStrict 30 0 (arr.size - 1) (by omega)
      (Or.inr (by omega))
    by_cases hex : ∃ idx : Nat, ∃ _ : idx < arr.size, arr[idx].toNat / 200000 = key
    · obtain ⟨idx, hidx, hKey⟩ := hex
      rw [hspec.1 idx hidx (Nat.zero_le _) (by omega) hKey,
        array_binSearch_eq_some_of_mem arr 200000 key (by decide) hStrict idx hidx hKey]
    · have hNo : ∀ idx, (hidx : idx < arr.size) → arr[idx].toNat / 200000 ≠ key :=
        fun idx hidx h => hex ⟨idx, hidx, h⟩
      rw [hspec.2 (fun idx hidx _ _ => hNo idx hidx),
        array_binSearch_eq_none_of_not_mem arr 200000 key (by decide) hNo]

private theorem splitSeedBinSearch_go_spec (arr : Array Int) (target : Nat)
    (hStrict : ∀ i j, (hij : i < j) → (hj : j < arr.size) →
      (arr[i]'(by omega)).toNat / splitDigits < arr[j].toNat / splitDigits) :
    ∀ fuel lo hi, hi < arr.size → (hi < lo ∨ hi - lo + 1 < 2 ^ fuel) →
      (∀ idx, (hidx : idx < arr.size) → lo ≤ idx → idx ≤ hi →
        arr[idx].toNat / splitDigits = target →
        splitSeedBinSearch.go arr target lo hi fuel = some arr[idx]) ∧
      ((∀ idx, (hidx : idx < arr.size) → lo ≤ idx → idx ≤ hi →
        arr[idx].toNat / splitDigits ≠ target) →
        splitSeedBinSearch.go arr target lo hi fuel = none) := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi _ hspan
      have hgt : hi < lo := by
        rcases hspan with h | h
        · exact h
        · simp at h
      exact ⟨fun idx _ h1 h2 _ => by omega, fun _ => by simp [splitSeedBinSearch.go]⟩
  | succ fuel ih =>
      intro lo hi hhi hspan
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
      by_cases hlt : hi < lo
      · refine ⟨fun idx _ h1 h2 _ => by omega, fun _ => ?_⟩
        unfold splitSeedBinSearch.go
        simp [hlt]
      · have hle : lo ≤ hi := Nat.le_of_not_lt hlt
        have hlen : hi - lo + 1 < 2 * 2 ^ fuel := by
          rcases hspan with h | h
          · omega
          · rwa [hpow] at h
        have hmid : (lo + hi) / 2 < arr.size := by omega
        have hget : arr.getD ((lo + hi) / 2) 0 = arr[(lo + hi) / 2] := by simp [Array.getD, hmid]
        constructor
        · intro idx hidx hLo hHi hKey
          unfold splitSeedBinSearch.go
          dsimp only
          simp only [hlt, ↓reduceIte, hget]
          by_cases heq : arr[(lo + hi) / 2].toNat / splitDigits = target
          · have heqB : (arr[(lo + hi) / 2].toNat / splitDigits == target) = true := beq_iff_eq.mpr heq
            simp only [heqB, ↓reduceIte]
            have hidxEq : (lo + hi) / 2 = idx := by
              rcases Nat.lt_trichotomy ((lo + hi) / 2) idx with h1 | h2 | h3
              · exact False.elim (Nat.ne_of_lt (hStrict _ idx h1 hidx) (heq.trans hKey.symm))
              · exact h2
              · exact False.elim (Nat.ne_of_gt (hStrict idx _ h3 hmid) (heq.trans hKey.symm))
            congr 1; simp only [hidxEq]
          · have heqB : (arr[(lo + hi) / 2].toNat / splitDigits == target) = false := beq_false_of_ne heq
            simp only [heqB, Bool.false_eq_true, ↓reduceIte]
            by_cases hltK : arr[(lo + hi) / 2].toNat / splitDigits < target
            · simp only [hltK, ↓reduceIte]
              have hmid_lt : (lo + hi) / 2 < idx := by
                by_contra hge
                have hle' : idx ≤ (lo + hi) / 2 := Nat.le_of_not_lt hge
                rcases Nat.eq_or_lt_of_le hle' with h2 | h3
                · simp only [← h2] at hltK; rw [hKey] at hltK; exact Nat.lt_irrefl _ hltK
                · have hst := hStrict idx _ h3 hmid
                  rw [hKey] at hst
                  exact Nat.lt_asymm hltK hst
              exact (ih ((lo + hi) / 2 + 1) hi hhi (Or.inr (by omega))).1 idx hidx (by omega) hHi hKey
            · simp only [hltK, ↓reduceIte]
              have hgtK : target < arr[(lo + hi) / 2].toNat / splitDigits := by omega
              have hidx_lt : idx < (lo + hi) / 2 := by
                by_contra hge
                have hle' : (lo + hi) / 2 ≤ idx := Nat.le_of_not_lt hge
                rcases Nat.eq_or_lt_of_le hle' with h2 | h3
                · simp only [h2] at hgtK; rw [hKey] at hgtK; exact Nat.lt_irrefl _ hgtK
                · have hst := hStrict _ idx h3 hidx
                  rw [hKey] at hst
                  exact Nat.lt_asymm hgtK hst
              have hmid0 : ((lo + hi) / 2 == 0) = false := beq_false_of_ne (by omega)
              simp only [hmid0, Bool.false_eq_true, ↓reduceIte]
              exact (ih lo ((lo + hi) / 2 - 1) (by omega) (Or.inr (by omega))).1 idx hidx hLo (by omega) hKey
        · intro hNo
          unfold splitSeedBinSearch.go
          dsimp only
          simp only [hlt, ↓reduceIte, hget]
          have hne : arr[(lo + hi) / 2].toNat / splitDigits ≠ target := hNo _ hmid (by omega) (by omega)
          have heqB : (arr[(lo + hi) / 2].toNat / splitDigits == target) = false := beq_false_of_ne hne
          simp only [heqB, Bool.false_eq_true, ↓reduceIte]
          by_cases hltK : arr[(lo + hi) / 2].toNat / splitDigits < target
          · simp only [hltK, ↓reduceIte]
            apply (ih ((lo + hi) / 2 + 1) hi hhi (by by_cases h : hi < (lo + hi) / 2 + 1; exact Or.inl h; exact Or.inr (by omega))).2
            intro idx hidx h1 h2; exact hNo idx hidx (by omega) h2
          · simp only [hltK, ↓reduceIte]
            by_cases hm0 : (lo + hi) / 2 = 0
            · simp [hm0]
            · have hm0B : ((lo + hi) / 2 == 0) = false := beq_false_of_ne hm0
              simp only [hm0B, Bool.false_eq_true, ↓reduceIte]
              apply (ih lo ((lo + hi) / 2 - 1) (by omega) (by by_cases h : (lo + hi) / 2 - 1 < lo; exact Or.inl h; exact Or.inr (by omega))).2
              intro idx hidx h1 h2; exact hNo idx hidx h1 (by omega)

theorem splitSeedBinSearch_eq_binSearch (arr : Array Int) (key : Nat)
    (hStrict : ∀ i j, (hij : i < j) → (hj : j < arr.size) →
      (arr[i]'(by omega)).toNat / splitDigits < arr[j].toNat / splitDigits)
    (hSize : arr.size < 2 ^ 20) :
    splitSeedBinSearch arr key =
      DiskCovering.N24.Lower.Exact.SortedArraySearch.search arr (Int.ofNat (key * splitDigits))
        (fun a b => decide (a.toNat / splitDigits < b.toNat / splitDigits)) := by
  have hdivPos : 0 < splitDigits := by unfold splitDigits; positivity
  unfold splitSeedBinSearch
  by_cases h0 : arr.size = 0
  · have h0B : (arr.size == 0) = true := beq_iff_eq.mpr h0
    simp only [h0B, ↓reduceIte]
    symm
    exact array_binSearch_eq_none_of_not_mem arr splitDigits key hdivPos (fun idx hidx => by omega)
  · have h0B : (arr.size == 0) = false := beq_false_of_ne h0
    simp only [h0B, Bool.false_eq_true, ↓reduceIte]
    have hspec := splitSeedBinSearch_go_spec arr key hStrict 20 0 (arr.size - 1) (by omega)
      (Or.inr (by omega))
    by_cases hex : ∃ idx : Nat, ∃ _ : idx < arr.size, arr[idx].toNat / splitDigits = key
    · obtain ⟨idx, hidx, hKey⟩ := hex
      rw [hspec.1 idx hidx (Nat.zero_le _) (by omega) hKey,
        array_binSearch_eq_some_of_mem arr splitDigits key hdivPos hStrict idx hidx hKey]
    · have hNo : ∀ idx, (hidx : idx < arr.size) → arr[idx].toNat / splitDigits ≠ key :=
        fun idx hidx h => hex ⟨idx, hidx, h⟩
      rw [hspec.2 (fun idx hidx _ _ => hNo idx hidx),
        array_binSearch_eq_none_of_not_mem arr splitDigits key hdivPos hNo]

end DiskCovering.N24.Lower.B15.Circle.RadMinPayBridge
