module

public import DiskCovering.N29.Lower.NativeKernel
public import DiskCovering.Exact.Matrix.RationalLDL
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.NativeBridge

open scoped BigOperators Matrix

/-! ### 1. Structural range and fold helpers -/

theorem allRangeFrom_eq_true (lo len : Nat) (p : Nat → Bool) :
    NativeKernel.Simplex.allRangeFrom lo len p = true ↔
      ∀ i, lo ≤ i → i < lo + len → p i = true := by
  induction len generalizing lo with
  | zero =>
    simp only [NativeKernel.Simplex.allRangeFrom, true_iff]
    intro i h1 h2; omega
  | succ k ih =>
    simp only [NativeKernel.Simplex.allRangeFrom, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hlo hhi
      by_cases heq : i = lo
      · subst heq; exact h0
      · exact hrest i (by omega) (by omega)
    · intro h
      exact ⟨h lo (le_refl _) (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

theorem sumIntRange_eq_sum (n : Nat) (f : Nat → Int) :
    NativeKernel.Matrix.sumIntRange n f = ∑ i : Fin n, f i.val := by
  suffices h : ∀ k : Nat, NativeKernel.Matrix.sumIntRange k f = ∑ i ∈ Finset.range k, f i by
    rw [h n, Fin.sum_univ_eq_sum_range f n]
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [NativeKernel.Matrix.sumIntRange, ih, Finset.sum_range_succ]

theorem array_foldl_add {α : Type*} (arr : Array α) (f : α → Int) (init : Int) :
    arr.foldl (fun s x => s + f x) init = init + ∑ i : Fin arr.size, f arr[i.val] := by
  rw [← Array.foldl_toList]
  have hlen : arr.toList.length = arr.size := Array.length_toList
  suffices h : ∀ (l : List α) (a : Int),
      l.foldl (fun s x => s + f x) a = a + ∑ i : Fin l.length, f l[i.val] by
    rw [h arr.toList init]
    exact congrArg (init + ·) (Finset.sum_equiv (finCongr hlen) (fun _ => by simp) (fun _ _ => rfl))
  intro l
  induction l with
  | nil => intro a; simp
  | cons x xs ih =>
    intro a
    rw [List.foldl_cons, ih (a + f x)]
    have hsum : (∑ i : Fin (x :: xs).length, f (x :: xs)[i.val]) =
        f x + ∑ i : Fin xs.length, f xs[i.val] := by
      change (∑ i : Fin (xs.length + 1), f (x :: xs)[i.val]) = _
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsum]
    omega

/-! ### 2. `NativeKernel.Q` ↔ `ℚ` bridge -/

def toRat (q : NativeKernel.Q) : ℚ := (q.num : ℚ) / (q.den : ℚ)

def ofRat (x : ℚ) : NativeKernel.Q := ⟨x.num, x.den⟩

theorem toRat_ofRat (x : ℚ) : toRat (ofRat x) = x := by
  unfold toRat ofRat
  exact x.num_div_den

theorem ofRat_den_pos (x : ℚ) : 0 < (ofRat x).den := x.den_pos

theorem toRat_zero : toRat NativeKernel.Q.zero = 0 := by
  simp [toRat, NativeKernel.Q.zero]

theorem toRat_one : toRat NativeKernel.Q.one = 1 := by
  simp [toRat, NativeKernel.Q.one]

theorem toRat_mkNorm (n : Int) (d : Nat) (hd : 0 < d) :
    toRat (NativeKernel.Q.mkNorm n d) = (n : ℚ) / (d : ℚ) := by
  unfold NativeKernel.Q.mkNorm
  have hd0 : (d == 0) = false := by simp [Nat.ne_of_gt hd]
  rw [hd0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hn : n = 0
  · subst hn; simp [toRat]
  · have hn0 : (n == 0) = false := by simp [hn]
    rw [hn0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    set g := Nat.gcd n.natAbs d
    by_cases hg : g ≤ 1
    · rw [ite_eq_left hg]; rfl
    · rw [ite_eq_right hg]
      unfold toRat
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
      have hgd : g ∣ d := Nat.gcd_dvd_right _ _
      have hgn : (g : Int) ∣ n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hdiv_d : ((d / g : Nat) : ℚ) * (g : ℚ) = (d : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hgd
      have hdiv_n : ((n.tdiv (g : Int) : Int) : ℚ) * (g : ℚ) = (n : ℚ) := by
        have h1 : n.tdiv (g : Int) * (g : Int) = n := by
          rw [Int.tdiv_eq_ediv_of_dvd hgn, Int.ediv_mul_cancel hgn]
        exact_mod_cast h1
      have hgne : (g : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hgpos
      have hdne : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
      have hdgne : ((d / g : Nat) : ℚ) ≠ 0 := by
        intro h0
        have := congrArg (· * (g : ℚ)) h0
        rw [zero_mul, hdiv_d] at this
        exact hdne this
      rw [div_eq_div_iff hdgne hdne]
      calc ((n.tdiv (g : Int) : Int) : ℚ) * (d : ℚ)
          = ((n.tdiv (g : Int) : Int) : ℚ) * (((d / g : Nat) : ℚ) * (g : ℚ)) := by rw [hdiv_d]
        _ = (((n.tdiv (g : Int) : Int) : ℚ) * (g : ℚ)) * ((d / g : Nat) : ℚ) := by ring
        _ = (n : ℚ) * ((d / g : Nat) : ℚ) := by rw [hdiv_n]

theorem mkNorm_den_pos (n : Int) (d : Nat) : 0 < (NativeKernel.Q.mkNorm n d).den := by
  unfold NativeKernel.Q.mkNorm
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have h1 : (d == 0) = false := by simp [hd0]
    rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have h2 : (n == 0) = false := by simp [hn0]
      rw [h2]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · dsimp only; omega
      · exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.gcd_dvd_right _ _))
          (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hd0))

theorem add_den_pos (a b : NativeKernel.Q) : 0 < (NativeKernel.Q.add a b).den := by
  unfold NativeKernel.Q.add; split_ifs <;> exact mkNorm_den_pos _ _

theorem sub_den_pos (a b : NativeKernel.Q) : 0 < (NativeKernel.Q.sub a b).den := by
  unfold NativeKernel.Q.sub; split_ifs <;> exact mkNorm_den_pos _ _

theorem mul_den_pos (a b : NativeKernel.Q) : 0 < (NativeKernel.Q.mul a b).den := by
  unfold NativeKernel.Q.mul
  split_ifs
  · decide
  · exact mkNorm_den_pos _ _

theorem toRat_add {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    toRat (NativeKernel.Q.add a b) = toRat a + toRat b := by
  unfold NativeKernel.Q.add
  have ha' : (a.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hb' : (b.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  split_ifs with h
  · have heq : a.den = b.den := by simpa using h
    rw [toRat_mkNorm _ _ ha, toRat, toRat, heq]; push_cast; ring
  · rw [toRat_mkNorm _ _ (Nat.mul_pos ha hb), toRat, toRat]
    push_cast; field_simp

theorem toRat_sub {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    toRat (NativeKernel.Q.sub a b) = toRat a - toRat b := by
  unfold NativeKernel.Q.sub
  have ha' : (a.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hb' : (b.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  split_ifs with h
  · have heq : a.den = b.den := by simpa using h
    rw [toRat_mkNorm _ _ ha, toRat, toRat, heq]; push_cast; ring
  · rw [toRat_mkNorm _ _ (Nat.mul_pos ha hb), toRat, toRat]
    push_cast; field_simp

theorem toRat_mul {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    toRat (NativeKernel.Q.mul a b) = toRat a * toRat b := by
  unfold NativeKernel.Q.mul
  by_cases hz : a.num = 0 ∨ b.num = 0
  · have hcond : (a.num == 0 || b.num == 0) = true := by
      rcases hz with h | h <;> simp [h]
    rw [hcond, ite_eq_left rfl, toRat_zero]
    rcases hz with h | h <;> simp [toRat, h]
  · push Not at hz
    have hcond : (a.num == 0 || b.num == 0) = false := by simp [hz.1, hz.2]
    rw [hcond, ite_eq_right Bool.false_ne_true, toRat_mkNorm _ _ (Nat.mul_pos ha hb), toRat, toRat]
    push_cast; ring

theorem q_le_iff {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    NativeKernel.Q.le a b = true ↔ toRat a ≤ toRat b := by
  unfold NativeKernel.Q.le toRat
  have ha' : (0 : ℚ) < (a.den : ℚ) := by exact_mod_cast ha
  have hb' : (0 : ℚ) < (b.den : ℚ) := by exact_mod_cast hb
  rw [decide_eq_true_eq, div_le_div_iff₀ ha' hb']
  exact_mod_cast Iff.rfl

theorem q_eq_iff {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    NativeKernel.Q.eq a b = true ↔ toRat a = toRat b := by
  unfold NativeKernel.Q.eq toRat
  have ha' : (a.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hb' : (b.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  rw [beq_iff_eq, div_eq_div_iff ha' hb']
  exact_mod_cast Iff.rfl

theorem q_floor_eq {a : NativeKernel.Q} (ha : 0 < a.den) :
    NativeKernel.Q.floor a = ⌊toRat a⌋ := by
  unfold NativeKernel.Q.floor toRat
  have ha0 : (a.den == 0) = false := by simp [Nat.ne_of_gt ha]
  rw [ha0, ite_eq_right Bool.false_ne_true]
  have hd : (0 : ℚ) < (a.den : ℚ) := by exact_mod_cast ha
  have hpos : (0 : Int) < (a.den : Int) := by exact_mod_cast ha
  symm
  rw [Int.floor_eq_iff]
  have h1 : Int.fdiv a.num (a.den : Int) * (a.den : Int) ≤ a.num := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (le_of_lt hpos)]
    exact Int.ediv_mul_le a.num (ne_of_gt hpos)
  have h2 : a.num < (Int.fdiv a.num (a.den : Int) + 1) * (a.den : Int) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (le_of_lt hpos)]
    exact Int.lt_ediv_add_one_mul_self a.num hpos
  constructor
  · rw [le_div_iff₀ hd]; exact_mod_cast h1
  · rw [div_lt_iff₀ hd]; exact_mod_cast h2

/-! ### 3. Soundness for `Simplex.checkSymInt{2,3,4,2WithMat}` -/

private theorem foldl_sym2_comm (entries : Array (Nat × Nat × Int × Int × Int)) (u v : Nat) :
    entries.foldl (fun s (i, j, v0, v1, v2) =>
      let c := (if i ≤ u && u < j then 1 else 0) + (if i ≤ v && v < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0 =
    entries.foldl (fun s (i, j, v0, v1, v2) =>
      let c := (if i ≤ v && v < j then 1 else 0) + (if i ≤ u && u < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0 := by
  congr 1; funext s ⟨i, j, v0, v1, v2⟩
  dsimp only
  rw [Nat.add_comm (if i ≤ u && u < j then 1 else 0)]

theorem checkSymInt2_sound (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int)) (thresh : Int)
    (h : NativeKernel.Simplex.checkSymInt2 n entries thresh = true) (u v : Fin n) :
    thresh ≤ entries.foldl (fun s (i, j, v0, v1, v2) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) + (if i ≤ v.val && v.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0 := by
  unfold NativeKernel.Simplex.checkSymInt2 at h
  rw [allRangeFrom_eq_true] at h
  by_cases huv : u.val ≤ v.val
  · have h1 := (allRangeFrom_eq_true u.val (n - u.val) _).mp (h u.val (Nat.zero_le _) (by omega))
      v.val huv (by omega)
    exact of_decide_eq_true h1
  · have hvu : v.val ≤ u.val := by omega
    have h1 := (allRangeFrom_eq_true v.val (n - v.val) _).mp (h v.val (Nat.zero_le _) (by omega))
      u.val hvu (by omega)
    rw [foldl_sym2_comm]
    exact of_decide_eq_true h1

private theorem sort3_exists (a b c : Nat) :
    ∃ x y z, x ≤ y ∧ y ≤ z ∧
      ∀ p : Nat → Nat, p a + p b + p c = p x + p y + p z := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact ⟨a, b, c, hab, hbc, fun _ => rfl⟩
    · by_cases hac : a ≤ c
      · exact ⟨a, c, b, hac, by omega, fun p => by omega⟩
      · exact ⟨c, a, b, by omega, hab, fun p => by omega⟩
  · by_cases hac : a ≤ c
    · exact ⟨b, a, c, by omega, hac, fun p => by omega⟩
    · by_cases hbc : b ≤ c
      · exact ⟨b, c, a, hbc, by omega, fun p => by omega⟩
      · exact ⟨c, b, a, by omega, by omega, fun p => by omega⟩

theorem checkSymInt3_sound (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int × Int)) (thresh : Int)
    (h : NativeKernel.Simplex.checkSymInt3 n entries thresh = true) (u v w : Fin n) :
    thresh ≤ entries.foldl (fun s (i, j, v0, v1, v2, v3) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) +
               (if i ≤ v.val && v.val < j then 1 else 0) +
               (if i ≤ w.val && w.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else if c == 2 then v2 else v3)) 0 := by
  unfold NativeKernel.Simplex.checkSymInt3 at h
  rw [allRangeFrom_eq_true] at h
  obtain ⟨a, b, c, hab, hbc, hperm⟩ := sort3_exists u.val v.val w.val
  have hmax : ∀ x, x = a ∨ x = b ∨ x = c → x < n := by
    have h3 : (if a < n then 0 else 1) + (if b < n then 0 else 1) + (if c < n then 0 else 1) = 0 := by
      rw [← hperm (fun x => if x < n then 0 else 1)]
      simp [u.isLt, v.isLt, w.isLt]
    intro x hx
    rcases hx with rfl | rfl | rfl <;> (by_contra hn; simp [hn] at h3)
  have ha : a < n := hmax a (Or.inl rfl)
  have hb : b < n := hmax b (Or.inr (Or.inl rfl))
  have hc : c < n := hmax c (Or.inr (Or.inr rfl))
  have h1 := (allRangeFrom_eq_true a (n - a) _).mp (h a (Nat.zero_le _) (by omega)) b hab (by omega)
  have h2 := (allRangeFrom_eq_true b (n - b) _).mp h1 c hbc (by omega)
  have hok := of_decide_eq_true h2
  convert hok using 2
  funext s ⟨i, j, v0, v1, v2, v3⟩
  dsimp only
  rw [hperm (fun x => if i ≤ x && x < j then 1 else 0)]

private theorem sort4_exists (a b c d : Nat) :
    ∃ x y z w, x ≤ y ∧ y ≤ z ∧ z ≤ w ∧
      ∀ p : Nat → Nat, p a + p b + p c + p d = p x + p y + p z + p w := by
  obtain ⟨u, v, t, huv, hvt, h3⟩ := sort3_exists a b c
  by_cases hd1 : d ≤ u
  · exact ⟨d, u, v, t, hd1, huv, hvt, fun p => by have := h3 p; omega⟩
  · by_cases hd2 : d ≤ v
    · exact ⟨u, d, v, t, by omega, hd2, hvt, fun p => by have := h3 p; omega⟩
    · by_cases hd3 : d ≤ t
      · exact ⟨u, v, d, t, huv, by omega, hd3, fun p => by have := h3 p; omega⟩
      · exact ⟨u, v, t, d, huv, hvt, by omega, fun p => by have := h3 p; omega⟩

theorem checkSymInt4_sound (n : Nat)
    (entries : Array (Nat × Nat × Int × Int × Int × Int × Int)) (thresh : Int)
    (h : NativeKernel.Simplex.checkSymInt4 n entries thresh = true) (u v w x : Fin n) :
    thresh ≤ entries.foldl (fun s (i, j, v0, v1, v2, v3, v4) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) +
               (if i ≤ v.val && v.val < j then 1 else 0) +
               (if i ≤ w.val && w.val < j then 1 else 0) +
               (if i ≤ x.val && x.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else if c == 2 then v2
           else if c == 3 then v3 else v4)) 0 := by
  unfold NativeKernel.Simplex.checkSymInt4 at h
  rw [allRangeFrom_eq_true] at h
  obtain ⟨a, b, c, d, hab, hbc, hcd, hperm⟩ := sort4_exists u.val v.val w.val x.val
  have hmax : a < n ∧ b < n ∧ c < n ∧ d < n := by
    have h4 : (if a < n then 0 else 1) + (if b < n then 0 else 1) +
        (if c < n then 0 else 1) + (if d < n then 0 else 1) = 0 := by
      rw [← hperm (fun t => if t < n then 0 else 1)]
      simp [u.isLt, v.isLt, w.isLt, x.isLt]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (by_contra hn; simp [hn] at h4)
  obtain ⟨ha, hb, hc, hd⟩ := hmax
  have h1 := (allRangeFrom_eq_true a (n - a) _).mp (h a (Nat.zero_le _) (by omega)) b hab (by omega)
  have h2 := (allRangeFrom_eq_true b (n - b) _).mp h1 c hbc (by omega)
  have h3 := (allRangeFrom_eq_true c (n - c) _).mp h2 d hcd (by omega)
  have hok := of_decide_eq_true h3
  convert hok using 2
  funext s ⟨i, j, v0, v1, v2, v3, v4⟩
  dsimp only
  rw [hperm (fun t => if i ≤ t && t < j then 1 else 0)]

theorem checkSymInt2WithMat_sound (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int))
    (mat : Array (Array Int)) (thresh : Int)
    (h : NativeKernel.Simplex.checkSymInt2WithMat n entries mat thresh = true) (u v : Fin n) :
    thresh + (mat.getD u.val #[]).getD v.val 0 ≤ entries.foldl (fun s (i, j, v0, v1, v2) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) + (if i ≤ v.val && v.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0 := by
  unfold NativeKernel.Simplex.checkSymInt2WithMat at h
  rw [allRangeFrom_eq_true] at h
  have h1 := (allRangeFrom_eq_true 0 n _).mp (h u.val (Nat.zero_le _) (by omega)) v.val (Nat.zero_le _) (by omega)
  exact of_decide_eq_true h1

theorem checkSymInt2_iff (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int)) (thresh : Int) :
    NativeKernel.Simplex.checkSymInt2 n entries thresh = true ↔
      ∀ u v : Fin n, thresh ≤ entries.foldl (fun s (i, j, v0, v1, v2) =>
        let c := (if i ≤ u.val && u.val < j then 1 else 0) + (if i ≤ v.val && v.val < j then 1 else 0)
        s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0 := by
  refine ⟨checkSymInt2_sound n entries thresh, fun hall => ?_⟩
  unfold NativeKernel.Simplex.checkSymInt2
  rw [allRangeFrom_eq_true]
  intro u _ hu
  rw [allRangeFrom_eq_true]
  intro v _ hv
  exact decide_eq_true (hall ⟨u, by omega⟩ ⟨v, by omega⟩)

theorem checkSymInt3_iff (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int × Int)) (thresh : Int) :
    NativeKernel.Simplex.checkSymInt3 n entries thresh = true ↔
      ∀ u v w : Fin n, thresh ≤ entries.foldl (fun s (i, j, v0, v1, v2, v3) =>
        let c := (if i ≤ u.val && u.val < j then 1 else 0) +
                 (if i ≤ v.val && v.val < j then 1 else 0) +
                 (if i ≤ w.val && w.val < j then 1 else 0)
        s + (if c == 0 then v0 else if c == 1 then v1 else if c == 2 then v2 else v3)) 0 := by
  refine ⟨checkSymInt3_sound n entries thresh, fun hall => ?_⟩
  unfold NativeKernel.Simplex.checkSymInt3
  rw [allRangeFrom_eq_true]; intro u _ hu
  rw [allRangeFrom_eq_true]; intro v _ hv
  rw [allRangeFrom_eq_true]; intro w _ hw
  exact decide_eq_true (hall ⟨u, by omega⟩ ⟨v, by omega⟩ ⟨w, by omega⟩)

theorem checkSymInt4_iff (n : Nat)
    (entries : Array (Nat × Nat × Int × Int × Int × Int × Int)) (thresh : Int) :
    NativeKernel.Simplex.checkSymInt4 n entries thresh = true ↔
      ∀ u v w x : Fin n, thresh ≤ entries.foldl (fun s (i, j, v0, v1, v2, v3, v4) =>
        let c := (if i ≤ u.val && u.val < j then 1 else 0) +
                 (if i ≤ v.val && v.val < j then 1 else 0) +
                 (if i ≤ w.val && w.val < j then 1 else 0) +
                 (if i ≤ x.val && x.val < j then 1 else 0)
        s + (if c == 0 then v0 else if c == 1 then v1 else if c == 2 then v2
             else if c == 3 then v3 else v4)) 0 := by
  refine ⟨checkSymInt4_sound n entries thresh, fun hall => ?_⟩
  unfold NativeKernel.Simplex.checkSymInt4
  rw [allRangeFrom_eq_true]; intro u _ hu
  rw [allRangeFrom_eq_true]; intro v _ hv
  rw [allRangeFrom_eq_true]; intro w _ hw
  rw [allRangeFrom_eq_true]; intro x _ hx
  exact decide_eq_true (hall ⟨u, by omega⟩ ⟨v, by omega⟩ ⟨w, by omega⟩ ⟨x, by omega⟩)

theorem checkSymInt2WithMat_iff (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int))
    (mat : Array (Array Int)) (thresh : Int) :
    NativeKernel.Simplex.checkSymInt2WithMat n entries mat thresh = true ↔
      ∀ u v : Fin n, thresh + (mat.getD u.val #[]).getD v.val 0 ≤
        entries.foldl (fun s (i, j, v0, v1, v2) =>
          let c := (if i ≤ u.val && u.val < j then 1 else 0) + (if i ≤ v.val && v.val < j then 1 else 0)
          s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0 := by
  refine ⟨checkSymInt2WithMat_sound n entries mat thresh, fun hall => ?_⟩
  unfold NativeKernel.Simplex.checkSymInt2WithMat
  rw [allRangeFrom_eq_true]; intro u _ hu
  rw [allRangeFrom_eq_true]; intro v _ hv
  exact decide_eq_true (hall ⟨u, by omega⟩ ⟨v, by omega⟩)

/-! ### 4. General exact-`Int` Cholesky + Gershgorin PD certificate → `RationalLDL.check` -/

theorem ldl_check_of_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hSym : ∀ i j, A i j = A j i)
    (hPD : ∀ x : Fin n → ℚ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * A i j * x j) :
    Exact.Matrix.RationalLDL.check A = true := by
  let Inv (k : ℕ) (s : Exact.Matrix.RationalLDL.State n) : Prop :=
    Exact.Matrix.FiniteMatrixCertificate.UnitLower s.lower ∧
    (∀ i j : Fin n, k ≤ j.val → s.lower i j = if i = j then 1 else 0) ∧
    (∀ j : Fin n, j.val < k → 0 < s.pivots j) ∧
    (∀ i j : Fin n, j.val < k →
      A i j = ∑ t : Fin n, if t.val < k then s.lower i t * s.pivots t * s.lower j t else 0)
  have hInv : ∀ k, k ≤ n → Inv k (Exact.Matrix.RationalLDL.run A k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⟨fun i => by simp [Exact.Matrix.RationalLDL.run, Exact.Matrix.RationalLDL.initial],
        fun i j hij => by simp [Exact.Matrix.RationalLDL.run, Exact.Matrix.RationalLDL.initial, ne_of_lt hij]⟩,
        fun i j _ => by simp [Exact.Matrix.RationalLDL.run, Exact.Matrix.RationalLDL.initial, Matrix.one_apply],
        fun j hj => by omega,
        fun i j hj => by omega⟩
    | succ k ih =>
      intro hkn
      have hk : k < n := by omega
      obtain ⟨hUnit, hTail, hPos, hFact⟩ := ih (by omega)
      let s := Exact.Matrix.RationalLDL.run A k
      let k' : Fin n := ⟨k, hk⟩
      have hk'val : k'.val = k := rfl
      have hStepEq : Exact.Matrix.RationalLDL.run A (k + 1) = Exact.Matrix.RationalLDL.step A s k' := by
        simp [Exact.Matrix.RationalLDL.run, hk, s, k']
      rw [hStepEq]
      let piv : ℚ := A k' k' - ∑ j : Fin n, if j.val < k then s.lower k' j * s.lower k' j * s.pivots j else 0
      have hUnitL : IsUnit s.lower := Exact.Matrix.RationalLDL.unitLower_isUnit s.lower hUnit
      have hUnitLT : IsUnit s.lower.transpose := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hUnitL
      let x : Fin n → ℚ := s.lower.transpose⁻¹.mulVec (Pi.single k' (1 : ℚ))
      have hLTx : s.lower.transpose.mulVec x = Pi.single k' (1 : ℚ) := by
        simp only [x, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnitLT), Matrix.one_mulVec]
      have hx_ne : x ≠ 0 := by
        intro hx0
        have h0 : (s.lower.transpose.mulVec x) k' = 0 := by simp [hx0]
        rw [hLTx] at h0; simp at h0
      have hx_tail : ∀ j : Fin n, k ≤ j.val → x j = if j = k' then 1 else 0 := by
        intro j hj
        have h1 := congrFun hLTx j
        have h2 : (s.lower.transpose.mulVec x) j = x j := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          rw [Finset.sum_eq_single j]
          · rw [hTail j j hj, ite_eq_left rfl, one_mul]
          · intro b _ hbj; rw [hTail b j hj, ite_eq_right hbj, zero_mul]
          · intro hmem; exact (hmem (Finset.mem_univ j)).elim
        rw [h2] at h1
        simpa [Pi.single_apply, eq_comm] using h1
      have hxk : x k' = 1 := by simpa using hx_tail k' (le_refl k)
      have hx_lt_zero : ∀ t : Fin n, t.val < k → ∑ i : Fin n, s.lower i t * x i = 0 := by
        intro t ht
        have h1 := congrFun hLTx t
        have hne : t ≠ k' := fun h => by subst h; omega
        rw [Pi.single_eq_of_ne hne] at h1
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using h1
      have hQuadEq : ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j = piv := by
        have hTerm (i j : Fin n) :
            x i * A i j * x j =
              (if i = k' ∧ j = k' then A k' k' - ∑ t : Fin n, if t.val < k then s.lower k' t * s.pivots t * s.lower k' t else 0 else 0) +
              ∑ t : Fin n, if t.val < k then (s.lower i t * x i) * s.pivots t * (s.lower j t * x j) else 0 := by
          by_cases hik : k < i.val
          · have hxi : x i = 0 := by
              have h := hx_tail i (by omega)
              have hne : i ≠ k' := fun heq => by have := congrArg Fin.val heq; omega
              rwa [ite_eq_right hne] at h
            have hne : i ≠ k' := fun heq => by have := congrArg Fin.val heq; omega
            simp [hxi, hne]
          · by_cases hjk : k < j.val
            · have hxj : x j = 0 := by
                have h := hx_tail j (by omega)
                have hne : j ≠ k' := fun heq => by have := congrArg Fin.val heq; omega
                rwa [ite_eq_right hne] at h
              have hne : j ≠ k' := fun heq => by have := congrArg Fin.val heq; omega
              simp [hxj, hne]
            · by_cases hjk' : j.val < k
              · have hne : j ≠ k' := fun heq => by have := congrArg Fin.val heq; omega
                rw [ite_eq_right (fun h => hne h.2), zero_add, hFact i j hjk',
                  Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun t _ => ?_
                split_ifs <;> ring
              · have hj_eq : j = k' := Fin.ext (by omega)
                by_cases hik' : i.val < k
                · have hne : i ≠ k' := fun heq => by have := congrArg Fin.val heq; omega
                  rw [ite_eq_right (fun h => hne h.1), zero_add, hSym i j, hFact j i hik',
                    Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  split_ifs <;> ring
                · have hi_eq : i = k' := Fin.ext (by omega)
                  subst hi_eq; subst hj_eq
                  rw [ite_eq_left ⟨rfl, rfl⟩, hxk]
                  simp only [one_mul, mul_one]
                  linarith
        simp_rw [hTerm, Finset.sum_add_distrib]
        have hFirst : (∑ i : Fin n, ∑ j : Fin n,
            if i = k' ∧ j = k' then A k' k' - ∑ t : Fin n, if t.val < k then s.lower k' t * s.pivots t * s.lower k' t else 0 else 0) = piv := by
          rw [Finset.sum_eq_single k']
          · rw [Finset.sum_eq_single k']
            · simp only [true_and, ite_true, piv]
              congr 1; refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> ring
            · intro j _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ k')).elim
          · intro i _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ k')).elim
        have hSecond : (∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n,
            if t.val < k then (s.lower i t * x i) * s.pivots t * (s.lower j t * x j) else 0) = 0 := by
          rw [Finset.sum_comm]
          have hSwap : (∑ j : Fin n, ∑ i : Fin n, ∑ t : Fin n,
              if t.val < k then (s.lower i t * x i) * s.pivots t * (s.lower j t * x j) else 0) =
              ∑ t : Fin n, if t.val < k then (∑ i : Fin n, s.lower i t * x i) * s.pivots t * (∑ j : Fin n, s.lower j t * x j) else 0 := by
            conv_lhs =>
              arg 2; ext j
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases htk : t.val < k
            · simp only [ite_eq_left htk, Finset.sum_mul, Finset.mul_sum]
            · simp [htk]
          rw [hSwap]
          refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs with htk
          · rw [hx_lt_zero t htk]; ring
          · rfl
        rw [hFirst, hSecond, add_zero]
      have hPivPos : 0 < piv := hQuadEq ▸ hPD x hx_ne
      have hPivNe : piv ≠ 0 := ne_of_gt hPivPos
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · by_cases hik : i = k'
          · subst hik; simp [Exact.Matrix.RationalLDL.step]
          · simp only [Exact.Matrix.RationalLDL.step, hik, ite_false]
            exact hUnit.1 i
        · by_cases hjk : j = k'
          · subst hjk
            have hne : i ≠ k' := ne_of_lt hij
            have hnotlt : ¬k' < i := not_lt.mpr (le_of_lt hij)
            simp [Exact.Matrix.RationalLDL.step, hne, hnotlt]
          · simp only [Exact.Matrix.RationalLDL.step, hjk, ite_false]
            exact hUnit.2 i j hij
      · intro i j hj
        have hjk : j ≠ k' := fun h => by subst h; omega
        simp only [Exact.Matrix.RationalLDL.step, hjk, ite_false]
        exact hTail i j (by omega)
      · intro j hj
        by_cases hjk : j = k'
        · subst hjk
          change 0 < Function.update s.pivots k' piv k'
          simpa using hPivPos
        · have hjlt : j.val < k := by
            have : j.val ≠ k := fun h => hjk (Fin.ext h)
            omega
          simpa [Exact.Matrix.RationalLDL.step, Function.update_of_ne hjk] using hPos j hjlt
      · intro i j hj
        by_cases hjk : j.val < k
        · rw [hFact i j hjk]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases htk' : t = k'
          · subst htk'
            have hnot : ¬k'.val < k := by rw [hk'val]; omega
            have hlt1 : k'.val < k + 1 := by rw [hk'val]; omega
            have hLjk : (Exact.Matrix.RationalLDL.step A s k').lower j k' = 0 := by
              have hne : j ≠ k' := fun h => by subst h; omega
              have hnotlt : ¬k' < j := by show ¬k'.val < j.val; omega
              simp [Exact.Matrix.RationalLDL.step, hne, hnotlt]
            rw [ite_eq_right hnot, ite_eq_left hlt1, hLjk, mul_zero]
          · have hlt_iff : t.val < k + 1 ↔ t.val < k := by
              have hne : t.val ≠ k := fun h => htk' (Fin.ext h)
              omega
            by_cases htk : t.val < k
            · have htk1 : t.val < k + 1 := hlt_iff.mpr htk
              simp only [Exact.Matrix.RationalLDL.step, htk', htk, htk1, ite_true, ite_false]
              rw [Function.update_of_ne htk']
            · have htk1 : ¬t.val < k + 1 := fun h => htk (hlt_iff.mp h)
              simp [htk, htk1]
        · have hjeq : j = k' := Fin.ext (by omega)
          subst hjeq
          have hSplit :
              (∑ t : Fin n, if t.val < k + 1 then
                (Exact.Matrix.RationalLDL.step A s k').lower i t * (Exact.Matrix.RationalLDL.step A s k').pivots t * (Exact.Matrix.RationalLDL.step A s k').lower k' t else 0) =
              (∑ t : Fin n, if t.val < k then s.lower i t * s.pivots t * s.lower k' t else 0) +
                (Exact.Matrix.RationalLDL.step A s k').lower i k' * piv * 1 := by
            have hTermEq (t : Fin n) :
                (if t.val < k + 1 then
                  (Exact.Matrix.RationalLDL.step A s k').lower i t * (Exact.Matrix.RationalLDL.step A s k').pivots t * (Exact.Matrix.RationalLDL.step A s k').lower k' t else 0) =
                (if t.val < k then s.lower i t * s.pivots t * s.lower k' t else 0) +
                (if t = k' then (Exact.Matrix.RationalLDL.step A s k').lower i k' * piv * 1 else 0) := by
              by_cases htk' : t = k'
              · subst htk'
                have hLkk : (Exact.Matrix.RationalLDL.step A s k').lower k' k' = 1 := by simp [Exact.Matrix.RationalLDL.step]
                have hPkk : (Exact.Matrix.RationalLDL.step A s k').pivots k' = piv := by
                  change Function.update s.pivots k' piv k' = piv; simp
                have hnot : ¬k'.val < k := by rw [hk'val]; omega
                have hlt1 : k'.val < k + 1 := by rw [hk'val]; omega
                simp [hLkk, hPkk, hnot, hlt1]
              · have hlt_iff : t.val < k + 1 ↔ t.val < k := by
                  have hne : t.val ≠ k := fun h => htk' (Fin.ext h)
                  omega
                by_cases htk : t.val < k
                · have htk1 : t.val < k + 1 := hlt_iff.mpr htk
                  simp only [Exact.Matrix.RationalLDL.step, htk', htk, htk1, ite_true, ite_false, add_zero]
                  rw [Function.update_of_ne htk']
                · have htk1 : ¬t.val < k + 1 := fun h => htk (hlt_iff.mp h)
                  simp [htk, htk1, htk']
            simp_rw [hTermEq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [hSplit]
          by_cases hij : i = k'
          · subst hij
            have hLii : (Exact.Matrix.RationalLDL.step A s k').lower k' k' = 1 := by simp [Exact.Matrix.RationalLDL.step]
            rw [hLii]
            dsimp only [piv]
            have hComm : (∑ t : Fin n, if t.val < k then s.lower k' t * s.pivots t * s.lower k' t else 0) =
                ∑ t : Fin n, if t.val < k then s.lower k' t * s.lower k' t * s.pivots t else 0 := by
              refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> ring
            linarith [hComm]
          · by_cases hlt : k' < i
            · have hLij : (Exact.Matrix.RationalLDL.step A s k').lower i k' =
                  (A i k' - ∑ t : Fin n, if t.val < k then s.lower i t * s.lower k' t * s.pivots t else 0) / piv := by
                change (if k' = k' then if i = k' then 1 else if k' < i then
                  (A i k' - ∑ j, if j.val < k'.val then s.lower i j * s.lower k' j * s.pivots j else 0) / piv
                  else 0 else s.lower i k') = _
                simp only [ite_true, hij, ite_false, hlt, hk'val]
              rw [hLij, mul_one, div_mul_cancel₀ _ hPivNe]
              have hComm : (∑ t : Fin n, if t.val < k then s.lower i t * s.pivots t * s.lower k' t else 0) =
                  ∑ t : Fin n, if t.val < k then s.lower i t * s.lower k' t * s.pivots t else 0 := by
                refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> ring
              linarith [hComm]
            · have hilt : i.val < k := by
                have hne : i.val ≠ k := fun h => hij (Fin.ext h)
                have hle : i.val ≤ k := Nat.not_lt.mp hlt
                omega
              have hLij : (Exact.Matrix.RationalLDL.step A s k').lower i k' = 0 := by
                simp [Exact.Matrix.RationalLDL.step, hij, hlt]
              rw [hLij, zero_mul, zero_mul, add_zero, hSym i k', hFact k' i hilt]
              refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> ring
  obtain ⟨hUnit, _, hPos, hFact⟩ := hInv n (le_refl n)
  unfold Exact.Matrix.RationalLDL.check Exact.Matrix.RationalLDL.final
  simp only [Bool.and_eq_true]
  refine ⟨⟨(Exact.Matrix.FiniteMatrixCertificate.unitLowerCheck_eq_true_iff _).mpr hUnit,
    (Exact.Matrix.FiniteMatrixCertificate.matrixEqb_eq_true_iff _ _).mpr ?_⟩,
    (Exact.Matrix.FiniteMatrixCertificate.allFin_eq_true_iff _).mpr fun i => hPos i i.isLt⟩
  ext i j
  rw [hFact i j j.isLt]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [t.isLt]

theorem certifyIntPD_sound (n : Nat) (S : Int) (hS : 0 < S) (B C : Array (Array Int))
    (h : NativeKernel.Matrix.certifyIntPD n S B C = true) :
    (∀ i j : Fin n, (B.getD i.val #[]).getD j.val 0 = (B.getD j.val #[]).getD i.val 0) ∧
    (∀ x : Fin n → ℚ, x ≠ 0 →
      0 < ∑ i : Fin n, ∑ j : Fin n, x i * (((B.getD i.val #[]).getD j.val 0 : Int) : ℚ) * x j) := by
  unfold NativeKernel.Matrix.certifyIntPD at h
  obtain ⟨hSymB, hDomB⟩ := Bool.and_eq_true_iff.mp h
  have hSym : ∀ i j : Fin n, (B.getD i.val #[]).getD j.val 0 = (B.getD j.val #[]).getD i.val 0 := by
    intro i j
    have h1 := (allRangeFrom_eq_true 0 n _).mp hSymB i.val (Nat.zero_le _) (by omega)
    have h2 := (allRangeFrom_eq_true 0 n _).mp h1 j.val (Nat.zero_le _) (by omega)
    exact beq_iff_eq.mp h2
  refine ⟨hSym, ?_⟩
  let E : Fin n → Fin n → ℚ := fun i j =>
    ((S * S : Int) : ℚ) * (((B.getD i.val #[]).getD j.val 0 : Int) : ℚ) -
      ∑ k : Fin n, (((C.getD i.val #[]).getD k.val 0 : Int) : ℚ) *
        (((C.getD j.val #[]).getD k.val 0 : Int) : ℚ)
  have hEsym : ∀ i j : Fin n, E i j = E j i := by
    intro i j; dsimp only [E]; rw [hSym i j]
    congr 1; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hDom : ∀ i : Fin n, (∑ j : Fin n, if j = i then 0 else |E i j|) < E i i := by
    intro i
    have hi := (allRangeFrom_eq_true 0 n _).mp hDomB i.val (Nat.zero_le _) (by omega)
    have hlt := of_decide_eq_true hi
    rw [sumIntRange_eq_sum, sumIntRange_eq_sum] at hlt
    have hltQ : (((∑ j : Fin n, if j.val == i.val then (0 : Int) else
        Int.ofNat (S * S * (B.getD i.val #[]).getD j.val 0 -
          NativeKernel.Matrix.sumIntRange n (fun k =>
            (C.getD i.val #[]).getD k 0 * (C.getD j.val #[]).getD k 0)).natAbs) : Int) : ℚ) <
        ((S * S * (B.getD i.val #[]).getD i.val 0 -
          ∑ k : Fin n, (C.getD i.val #[]).getD k.val 0 * (C.getD i.val #[]).getD k.val 0 : Int) : ℚ) := by
      exact_mod_cast hlt
    have hRhs : ((S * S * (B.getD i.val #[]).getD i.val 0 -
        ∑ k : Fin n, (C.getD i.val #[]).getD k.val 0 * (C.getD i.val #[]).getD k.val 0 : Int) : ℚ) = E i i := by
      dsimp only [E]; push_cast; rfl
    have hLhs : (((∑ j : Fin n, if j.val == i.val then (0 : Int) else
        Int.ofNat (S * S * (B.getD i.val #[]).getD j.val 0 -
          NativeKernel.Matrix.sumIntRange n (fun k =>
            (C.getD i.val #[]).getD k 0 * (C.getD j.val #[]).getD k 0)).natAbs) : Int) : ℚ) =
        ∑ j : Fin n, if j = i then 0 else |E i j| := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp
      · have hval : (j.val == i.val) = false := by simp [Fin.ext_iff] at hji; simp [hji]
        rw [hval, ite_eq_right Bool.false_ne_true, ite_eq_right hji]
        rw [sumIntRange_eq_sum]
        have hEqE : ((S * S * (B.getD i.val #[]).getD j.val 0 -
            ∑ k : Fin n, (C.getD i.val #[]).getD k.val 0 * (C.getD j.val #[]).getD k.val 0 : Int) : ℚ) = E i j := by
          dsimp only [E]; push_cast; rfl
        rw [← hEqE, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [hLhs, hRhs] at hltQ
    exact hltQ
  intro x hx
  have hDecomp :
      ((S * S : Int) : ℚ) * (∑ i : Fin n, ∑ j : Fin n, x i * (((B.getD i.val #[]).getD j.val 0 : Int) : ℚ) * x j) =
      (∑ k : Fin n, (∑ i : Fin n, (((C.getD i.val #[]).getD k.val 0 : Int) : ℚ) * x i) ^ 2) +
      (∑ i : Fin n, ∑ j : Fin n, x i * E i j * x j) := by
    have hSOS : (∑ k : Fin n, (∑ i : Fin n, (((C.getD i.val #[]).getD k.val 0 : Int) : ℚ) * x i) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          x i * ((((C.getD i.val #[]).getD k.val 0 : Int) : ℚ) *
            (((C.getD j.val #[]).getD k.val 0 : Int) : ℚ)) * x j := by
      have h1 : ∀ k : Fin n,
          (∑ i : Fin n, (((C.getD i.val #[]).getD k.val 0 : Int) : ℚ) * x i) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n,
            x i * ((((C.getD i.val #[]).getD k.val 0 : Int) : ℚ) *
              (((C.getD j.val #[]).getD k.val 0 : Int) : ℚ)) * x j := by
        intro k
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hSOS, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [E]
    rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    ring
  have hSOS : 0 ≤ ∑ k : Fin n, (∑ i : Fin n, (((C.getD i.val #[]).getD k.val 0 : Int) : ℚ) * x i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGersh : (∑ i : Fin n, (E i i - ∑ j : Fin n, if j = i then 0 else |E i j|) * x i ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, x i * E i j * x j := by
    have hPair (i j : Fin n) (hij : i ≠ j) :
        -(|E i j| / 2) * x i ^ 2 + -(|E i j| / 2) * x j ^ 2 ≤ x i * E i j * x j := by
      have h1 : |x i * E i j * x j| = |E i j| * |x i| * |x j| := by
        rw [abs_mul, abs_mul]; ring
      have h2 : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
        have := sq_nonneg (|x i| - |x j|)
        have hxi : |x i| ^ 2 = x i ^ 2 := sq_abs _
        have hxj : |x j| ^ 2 = x j ^ 2 := sq_abs _
        nlinarith
      have h3 : |E i j| * (|x i| * |x j|) ≤ |E i j| * ((x i ^ 2 + x j ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h4 : -(x i * E i j * x j) ≤ |x i * E i j * x j| := neg_le_abs _
      nlinarith
    have hSum1 : (∑ i : Fin n, ∑ j : Fin n,
        if j = i then E i i * x i ^ 2 else -(|E i j| / 2) * x i ^ 2 + -(|E i j| / 2) * x j ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n, x i * E i j * x j := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp only [ite_true]; ring_nf; exact le_refl _
      · rw [ite_eq_right hji]; exact hPair i j (Ne.symm hji)
    have hLHS : (∑ i : Fin n, ∑ j : Fin n,
        if j = i then E i i * x i ^ 2 else -(|E i j| / 2) * x i ^ 2 + -(|E i j| / 2) * x j ^ 2) =
        ∑ i : Fin n, (E i i - ∑ j : Fin n, if j = i then 0 else |E i j|) * x i ^ 2 := by
      have hSplit : ∀ i : Fin n, (∑ j : Fin n,
          if j = i then E i i * x i ^ 2 else -(|E i j| / 2) * x i ^ 2 + -(|E i j| / 2) * x j ^ 2) =
          E i i * x i ^ 2 + (∑ j : Fin n, if j = i then 0 else -(|E i j| / 2) * x i ^ 2) +
            (∑ j : Fin n, if j = i then 0 else -(|E i j| / 2) * x j ^ 2) := by
        intro i
        have h1 : ∀ j : Fin n,
            (if j = i then E i i * x i ^ 2 else -(|E i j| / 2) * x i ^ 2 + -(|E i j| / 2) * x j ^ 2) =
            (if j = i then E i i * x i ^ 2 else 0) +
            (if j = i then 0 else -(|E i j| / 2) * x i ^ 2) +
            (if j = i then 0 else -(|E i j| / 2) * x j ^ 2) := by
          intro j; split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [hSplit, Finset.sum_add_distrib]
      have hRight : (∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else -(|E i j| / 2) * x j ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else -(|E i j| / 2) * x i ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij, hEsym i j]
      rw [hRight, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_assoc, ← Finset.sum_add_distrib]
      have hRow : (∑ j : Fin n, ((if j = i then 0 else -(|E i j| / 2) * x i ^ 2) +
          (if j = i then 0 else -(|E i j| / 2) * x i ^ 2))) =
          -(∑ j : Fin n, (if j = i then 0 else |E i j|) * x i ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [hRow, ← sub_eq_add_neg]
      conv_rhs => rw [sub_mul, Finset.sum_mul]
    linarith [hSum1, hLHS]
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, x i0 ≠ 0 := Function.ne_iff.mp hx
  have hPosTerm : 0 < (E i0 i0 - ∑ j : Fin n, if j = i0 then 0 else |E i0 j|) * x i0 ^ 2 :=
    mul_pos (sub_pos.mpr (hDom i0)) (sq_pos_of_ne_zero hi0)
  have hNonnegTerm (i : Fin n) :
      0 ≤ (E i i - ∑ j : Fin n, if j = i then 0 else |E i j|) * x i ^ 2 :=
    mul_nonneg (le_of_lt (sub_pos.mpr (hDom i))) (sq_nonneg _)
  have hEpos : 0 < ∑ i : Fin n, ∑ j : Fin n, x i * E i j * x j :=
    lt_of_lt_of_le (lt_of_lt_of_le hPosTerm
      (Finset.single_le_sum (fun i _ => hNonnegTerm i) (Finset.mem_univ i0))) hGersh
  have hSpos : (0 : ℚ) < ((S * S : Int) : ℚ) := by
    have : (0 : Int) < S * S := mul_pos hS hS
    exact_mod_cast this
  nlinarith [hDecomp, hSOS, hEpos, hSpos]

/-- Fast compiled integer-Cholesky PD check that implies `RationalLDL.check A = true`. -/
@[no_expose] def checkIntPD (n : Nat) (S : Int) (B : Array (Array Int)) : Bool :=
  NativeKernel.Matrix.certifyIntPD n S B (NativeKernel.Matrix.approxCholInt n S B)

theorem ldl_check_of_intPD {n : Nat} (A : Matrix (Fin n) (Fin n) ℚ)
    (Qden S : Int) (hQ : 0 < Qden) (hS : 0 < S) (B : Array (Array Int))
    (hB : ∀ i j : Fin n, (((B.getD i.val #[]).getD j.val 0 : Int) : ℚ) = (Qden : ℚ) * A i j)
    (hok : checkIntPD n S B = true) :
    Exact.Matrix.RationalLDL.check A = true := by
  unfold checkIntPD at hok
  obtain ⟨hSymB, hPDB⟩ := certifyIntPD_sound n S hS B _ hok
  have hQpos : (0 : ℚ) < (Qden : ℚ) := by exact_mod_cast hQ
  have hSymA : ∀ i j : Fin n, A i j = A j i := by
    intro i j
    have h1 := hB i j
    have h2 := hB j i
    have h3 : (((B.getD i.val #[]).getD j.val 0 : Int) : ℚ) =
        (((B.getD j.val #[]).getD i.val 0 : Int) : ℚ) := by exact_mod_cast hSymB i j
    nlinarith
  have hPDA : ∀ x : Fin n → ℚ, x ≠ 0 → 0 < ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j := by
    intro x hx
    have hpos := hPDB x hx
    have hEq : ∑ i : Fin n, ∑ j : Fin n, x i * (((B.getD i.val #[]).getD j.val 0 : Int) : ℚ) * x j =
        (Qden : ℚ) * ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hB i j]; ring
    rw [hEq] at hpos
    nlinarith
  exact ldl_check_of_posDef A hSymA hPDA

end DiskCovering.N29.Lower.Classification.NativeBridge
