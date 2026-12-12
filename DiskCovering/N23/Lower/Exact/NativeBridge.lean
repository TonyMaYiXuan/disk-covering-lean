module

public import DiskCovering.N23.Lower.NativeKernel
public import DiskCovering.Energy.Graph.RoundedSchur
public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.Exact.Matrix.RationalLDL
public import DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix

@[expose] public section

namespace DiskCovering.N23.Lower.Exact.NativeBridge

open scoped BigOperators Matrix
open DiskCovering.N23.Lower.NativeKernel

/-! ### Array helpers -/

private theorem getD_ofFn {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) (d : α) :
    (Array.ofFn f).getD i.val d = f i := by
  simp [Array.getD_eq_getD_getElem?, i.isLt]

private theorem getD_replicate {n : Nat} {α : Type} (x d : α) (i : Nat) :
    (Array.replicate n x).getD i d = if i < n then x else d := by
  by_cases h : i < n <;> simp [Array.getD_eq_getD_getElem?, h]

private theorem getD_setIfInBounds {α : Type} (a : Array α) (k j : Nat) (v d : α) :
    (a.setIfInBounds k v).getD j d = if j = k ∧ k < a.size then v else a.getD j d := by
  by_cases hk : k < a.size
  · by_cases hjk : j = k
    · subst hjk
      simp [Array.getD_eq_getD_getElem?, hk]
    · simp [Array.getD_eq_getD_getElem?, hk, hjk, Ne.symm hjk]
  · simp [Array.getD_eq_getD_getElem?, Array.setIfInBounds, hk]

private theorem sum_fin_split_ge {n : Nat} {M : Type*} [AddCommMonoid M]
    (f : Fin n → M) (j : Nat) (hjn : j < n) :
    (∑ m : Fin n, if j ≤ m.val then f m else 0) =
      f ⟨j, hjn⟩ + ∑ m : Fin n, if j + 1 ≤ m.val then f m else 0 := by
  have hsingle : ∀ m : Fin n,
      (if j ≤ m.val then f m else 0) =
        (if m = ⟨j, hjn⟩ then f m else 0) + (if j + 1 ≤ m.val then f m else 0) := by
    intro m
    by_cases hmj : m = ⟨j, hjn⟩
    · subst hmj; simp
    · have hne : m.val ≠ j := fun h => hmj (Fin.ext h)
      by_cases hle : j ≤ m.val
      · have hgt : j + 1 ≤ m.val := by omega
        simp [hmj, hle, hgt]
      · have hgt : ¬(j + 1 ≤ m.val) := by omega
        simp [hmj, hle, hgt]
  simp_rw [hsingle, Finset.sum_add_distrib]
  simp

private theorem sum_fin_split_lt {n : Nat} {M : Type*} [AddCommMonoid M]
    (f : Fin n → M) (j k : Nat) (hjk : j < k) (hkn : k ≤ n) :
    (∑ m : Fin n, if j ≤ m.val ∧ m.val < k then f m else 0) =
      f ⟨j, by omega⟩ + ∑ m : Fin n, if j + 1 ≤ m.val ∧ m.val < k then f m else 0 := by
  have hjn : j < n := by omega
  have hsingle : ∀ m : Fin n,
      (if j ≤ m.val ∧ m.val < k then f m else 0) =
        (if m = ⟨j, hjn⟩ then f m else 0) + (if j + 1 ≤ m.val ∧ m.val < k then f m else 0) := by
    intro m
    by_cases hmj : m = ⟨j, hjn⟩
    · subst hmj; simp [hjk]
    · have hne : m.val ≠ j := fun h => hmj (Fin.ext h)
      by_cases h1 : j ≤ m.val ∧ m.val < k
      · have h2 : j + 1 ≤ m.val ∧ m.val < k := by omega
        simp [hmj, h1, h2]
      · have h2 : ¬(j + 1 ≤ m.val ∧ m.val < k) := by omega
        simp only [hmj, ite_false, h1, h2, add_zero]
  simp_rw [hsingle, Finset.sum_add_distrib]
  simp

end DiskCovering.N23.Lower.Exact.NativeBridge

section QBridge
open DiskCovering.N23.Lower.NativeKernel

/-! ### Exact rational `Q` bridge -/

def _root_.DiskCovering.N23.Lower.NativeKernel.Q.valid (q : Q) : Prop := 0 < q.den

def _root_.DiskCovering.N23.Lower.NativeKernel.Q.toRat (q : Q) : ℚ := (q.num : ℚ) / (q.den : ℚ)

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.zero_valid : Q.zero.valid := Nat.zero_lt_one
theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.one_valid : Q.one.valid := Nat.zero_lt_one
theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.ofInt_valid (_z : Int) : (Q.ofInt _z).valid := Nat.zero_lt_one
theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.ofNat_valid (_n : Nat) : (Q.ofNat _n).valid := Nat.zero_lt_one

@[simp] theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.zero_toRat : Q.zero.toRat = 0 := by simp [Q.zero, Q.toRat]
@[simp] theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.one_toRat : Q.one.toRat = 1 := by simp [Q.one, Q.toRat]
@[simp] theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.ofInt_toRat (z : Int) : (Q.ofInt z).toRat = (z : ℚ) := by simp [Q.ofInt, Q.toRat]
@[simp] theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.ofNat_toRat (n : Nat) : (Q.ofNat n).toRat = (n : ℚ) := by simp [Q.ofNat, Q.toRat]

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.norm_valid (num : Int) (den : Nat) : (Q.norm num den).valid := by
  unfold Q.norm Q.valid
  by_cases hd : den = 0
  · simp [hd]
  · by_cases hn : num = 0
    · simp [hd, hn]
    · simp only [beq_iff_eq, hd, hn, ↓reduceIte]
      have hpos : 0 < den := Nat.pos_of_ne_zero hd
      have hgpos : 0 < Nat.gcd num.natAbs den := Nat.gcd_pos_of_pos_right _ hpos
      have hgle : Nat.gcd num.natAbs den ≤ den := Nat.le_of_dvd hpos (Nat.gcd_dvd_right _ _)
      exact Nat.div_pos hgle hgpos

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.norm_toRat (num : Int) (den : Nat) (hden : den ≠ 0) :
    (Q.norm num den).toRat = (num : ℚ) / (den : ℚ) := by
  unfold Q.norm Q.toRat
  by_cases hn : num = 0
  · simp [hden, hn]
  · simp only [beq_iff_eq, hden, hn, ↓reduceIte]
    set g := Nat.gcd num.natAbs den
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hden)
    have hgle : g ≤ den := Nat.le_of_dvd (Nat.pos_of_ne_zero hden) (Nat.gcd_dvd_right _ _)
    have hdpos : 0 < den / g := Nat.div_pos hgle hgpos
    have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hgpos)
    have hdgq : ((den / g : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdpos)
    have hdq : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden
    have hnum_dvd : (g : Int) ∣ num := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hden_dvd : g ∣ den := Nat.gcd_dvd_right _ _
    have hnum_mul : ((num / (g : Int) : Int) : ℚ) * (g : ℚ) = (num : ℚ) := by
      have h := Int.ediv_mul_cancel hnum_dvd
      have hq := congrArg ((↑) : Int → ℚ) h
      simpa only [Int.cast_mul, Int.cast_natCast] using hq
    have hden_mul : ((den / g : Nat) : ℚ) * (g : ℚ) = (den : ℚ) := by
      have h := Nat.div_mul_cancel hden_dvd
      have hq := congrArg ((↑) : Nat → ℚ) h
      simpa only [Nat.cast_mul] using hq
    rw [div_eq_div_iff hdgq hdq]
    apply mul_right_cancel₀ hgq
    calc
      ((num / (g : Int) : Int) : ℚ) * (den : ℚ) * (g : ℚ)
          = (((num / (g : Int) : Int) : ℚ) * (g : ℚ)) * (den : ℚ) := by ring
      _ = (num : ℚ) * (den : ℚ) := by rw [hnum_mul]
      _ = (num : ℚ) * (((den / g : Nat) : ℚ) * (g : ℚ)) := by rw [hden_mul]
      _ = (num : ℚ) * ((den / g : Nat) : ℚ) * (g : ℚ) := by ring

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.neg_valid {a : Q} (ha : a.valid) : (Q.neg a).valid := ha

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.neg_toRat (a : Q) : (Q.neg a).toRat = -a.toRat := by
  simp [Q.neg, Q.toRat, neg_div]

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.add_valid {a b : Q} (ha : a.valid) (hb : b.valid) : (Q.add a b).valid := by
  unfold Q.add
  split_ifs
  · exact hb
  · exact ha
  · exact Q.norm_valid _ _
  · exact Q.norm_valid _ _

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.add_toRat {a b : Q} (ha : a.valid) (hb : b.valid) :
    (Q.add a b).toRat = a.toRat + b.toRat := by
  unfold Q.add
  have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  split_ifs with h1 h2 h3
  · have h1' : a.num = 0 := by simpa using h1
    simp [Q.toRat, h1']
  · have h2' : b.num = 0 := by simpa using h2
    simp [Q.toRat, h2']
  · have h3' : a.den = b.den := by simpa using h3
    rw [Q.norm_toRat _ _ (Nat.ne_of_gt ha)]
    simp only [Q.toRat, h3', Int.cast_add, add_div]
  · rw [Q.norm_toRat _ _ (Nat.mul_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt hb))]
    simp only [Q.toRat, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [div_add_div _ _ ha0 hb0]
    ring

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.sub_valid {a b : Q} (ha : a.valid) : (Q.sub a b).valid := by
  unfold Q.sub
  split_ifs
  · exact ha
  · exact Q.norm_valid _ _
  · exact Q.norm_valid _ _

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.sub_toRat {a b : Q} (ha : a.valid) (hb : b.valid) :
    (Q.sub a b).toRat = a.toRat - b.toRat := by
  unfold Q.sub
  have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  split_ifs with h1 h2
  · have h1' : b.num = 0 := by simpa using h1
    simp [Q.toRat, h1']
  · have h2' : a.den = b.den := by simpa using h2
    rw [Q.norm_toRat _ _ (Nat.ne_of_gt ha)]
    simp only [Q.toRat, h2', Int.cast_sub, sub_div]
  · rw [Q.norm_toRat _ _ (Nat.mul_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt hb))]
    simp only [Q.toRat, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [div_sub_div _ _ ha0 hb0]
    ring

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.mul_valid (a b : Q) : (Q.mul a b).valid := by
  unfold Q.mul
  split_ifs
  · exact Q.zero_valid
  · exact Q.norm_valid _ _

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.mul_toRat {a b : Q} (ha : a.valid) (hb : b.valid) :
    (Q.mul a b).toRat = a.toRat * b.toRat := by
  unfold Q.mul
  split_ifs with h
  · rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · have h1' : a.num = 0 := by simpa using h1
      simp [Q.toRat, h1']
    · have h2' : b.num = 0 := by simpa using h2
      simp [Q.toRat, h2']
  · rw [Q.norm_toRat _ _ (Nat.mul_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt hb))]
    simp only [Q.toRat, Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.div_valid (a b : Q) : (Q.div a b).valid := by
  unfold Q.div
  split_ifs
  · exact Q.zero_valid
  · exact Q.norm_valid _ _
  · exact Q.norm_valid _ _

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.div_toRat {a b : Q} (ha : a.valid) (hb : b.valid) :
    (Q.div a b).toRat = a.toRat / b.toRat := by
  unfold Q.div
  split_ifs with h hneg
  · rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · have h1' : a.num = 0 := by simpa using h1
      simp [Q.toRat, h1']
    · have h2' : b.num = 0 := by simpa using h2
      simp [Q.toRat, h2']
  · have hbne : b.num ≠ 0 := by omega
    have hnat : b.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hbne
    have habs : (b.num.natAbs : ℚ) = -(b.num : ℚ) := by
      have hi : (b.num.natAbs : Int) = -b.num := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      have hq := congrArg ((↑) : Int → ℚ) hi
      simpa only [Int.cast_natCast, Int.cast_neg] using hq
    rw [Q.norm_toRat _ _ (Nat.mul_ne_zero (Nat.ne_of_gt ha) hnat)]
    simp only [Q.toRat, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Nat.cast_mul, habs]
    have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
    have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
    have hbn : (b.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hbne
    field_simp [ha0, hb0, hbn]
  · have hbn0 : b.num ≠ 0 := by
      intro h0
      exact h (Bool.or_eq_true_iff.mpr (Or.inr (by simp [h0])))
    have hpos : 0 ≤ b.num := by omega
    have hnat : b.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hbn0
    have habs : (b.num.natAbs : ℚ) = (b.num : ℚ) := by
      have hi : (b.num.natAbs : Int) = b.num := Int.natAbs_of_nonneg hpos
      have hq := congrArg ((↑) : Int → ℚ) hi
      simpa only [Int.cast_natCast] using hq
    rw [Q.norm_toRat _ _ (Nat.mul_ne_zero (Nat.ne_of_gt ha) hnat)]
    simp only [Q.toRat, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, habs]
    have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
    have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
    have hbn : (b.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hbn0
    field_simp [ha0, hb0, hbn]

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.eqb_iff {a b : Q} (ha : a.valid) (hb : b.valid) :
    Q.eqb a b = true ↔ a.toRat = b.toRat := by
  have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  unfold Q.eqb Q.toRat
  rw [beq_iff_eq, div_eq_div_iff ha0 hb0]
  constructor
  · intro h
    have hq := congrArg ((↑) : Int → ℚ) h
    simpa only [Int.cast_mul, Int.cast_natCast] using hq
  · intro h
    exact_mod_cast h

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.isPos_iff {a : Q} (ha : a.valid) : Q.isPos a = true ↔ 0 < a.toRat := by
  have ha0 : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr ha
  unfold Q.isPos Q.toRat
  rw [decide_eq_true_eq, div_pos_iff_of_pos_right ha0]
  exact_mod_cast Iff.rfl

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.isNonneg_iff {a : Q} (ha : a.valid) : Q.isNonneg a = true ↔ 0 ≤ a.toRat := by
  have ha0 : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr ha
  unfold Q.isNonneg Q.toRat
  rw [decide_eq_true_eq, div_nonneg_iff]
  constructor
  · intro h
    exact Or.inl ⟨by exact_mod_cast h, le_of_lt ha0⟩
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact_mod_cast h
    · linarith

theorem _root_.DiskCovering.N23.Lower.NativeKernel.Q.num_eq_zero_iff {a : Q} (ha : a.valid) : (a.num == 0) = true ↔ a.toRat = 0 := by
  have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  unfold Q.toRat
  rw [beq_iff_eq, div_eq_zero_iff]
  simp [ha0]

end QBridge

namespace DiskCovering.N23.Lower.Exact.NativeBridge

open scoped BigOperators Matrix
open DiskCovering.N23.Lower.NativeKernel

/-! ### Engine 1 bridge: RoundedSchur -/

private def natTableSized (n : Nat) (t : NatTable) : Prop :=
  t.size = n ∧ ∀ i < n, (t.getD i #[]).size = n

private theorem zeroNatTable_sized (n : Nat) : natTableSized n (zeroNatTable n) := by
  refine ⟨by simp [zeroNatTable], fun i hi => ?_⟩
  simp [zeroNatTable, hi]

private theorem addNatEntry_sized {n : Nat} {t : NatTable} (hs : natTableSized n t) (i j w : Nat) :
    natTableSized n (addNatEntry t i j w) := by
  unfold addNatEntry
  split
  · rename_i hi
    refine ⟨by simp [hs.1], fun r hr => ?_⟩
    by_cases hri : r = i
    · subst hri
      have hsz := hs.2 r hr
      simp [Array.getD_eq_getD_getElem?, hi] at hsz ⊢
      exact hsz
    · have hsz := hs.2 r hr
      simp [Array.getD_eq_getD_getElem?, hr, hs.1, Ne.symm hri] at hsz ⊢
      exact hsz
  · exact hs

private theorem addNatEntry_getD {n : Nat} {t : NatTable} (hs : natTableSized n t)
    (u v w : Nat) (i j : Fin n) :
    ((addNatEntry t u v w).getD i.val #[]).getD j.val 0 =
      (t.getD i.val #[]).getD j.val 0 + if u = i.val ∧ v = j.val then w else 0 := by
  unfold addNatEntry
  split
  · rename_i hu
    have hu' : u < n := hs.1 ▸ hu
    by_cases hui : u = i.val
    · subst hui
      have hr : (t[i.val]'(hs.1 ▸ i.isLt)).size = n := by
        have h := hs.2 i.val i.isLt
        simpa [Array.getD_eq_getD_getElem?, hs.1, i.isLt] using h
      have hrow : (t.set i.val ((t[i.val]'hu).setIfInBounds v ((t[i.val]'hu).getD v 0 + w)) hu).getD i.val #[] =
          (t[i.val]'hu).setIfInBounds v ((t[i.val]'hu).getD v 0 + w) := by
        simp [Array.getD_eq_getD_getElem?, hu]
      rw [hrow, getD_setIfInBounds]
      by_cases hvj : v = j.val
      · subst hvj
        have hv : j.val < (t[i.val]'hu).size := hr.symm ▸ j.isLt
        simp [hv, Array.getD_eq_getD_getElem?, hu]
      · simp [hvj, Ne.symm hvj, Array.getD_eq_getD_getElem?, hu]
    · have hrow : (t.set u ((t[u]'hu).setIfInBounds v ((t[u]'hu).getD v 0 + w)) hu).getD i.val #[] =
          t.getD i.val #[] := by
        simp [Array.getD_eq_getD_getElem?, hs.1, i.isLt, hui]
      rw [hrow]
      simp [hui]
  · rename_i hu
    have hui : u ≠ i.val := fun h => hu (hs.1.symm ▸ h.symm ▸ i.isLt)
    simp [hui]

private theorem addSymRod_sized {n : Nat} {t : NatTable} (hs : natTableSized n t) (u v w : Nat) :
    natTableSized n (addSymRod n t u v w) := by
  unfold addSymRod
  split
  · exact addNatEntry_sized (addNatEntry_sized hs u v w) v u w
  · exact hs

private theorem addSymRod_getD {n : Nat} {t : NatTable} (hs : natTableSized n t)
    (u v w : Nat) (i j : Fin n) :
    ((addSymRod n t u v w).getD i.val #[]).getD j.val 0 =
      (t.getD i.val #[]).getD j.val 0 +
        if i = j then 0
        else if (u = i.val ∧ v = j.val) ∨ (u = j.val ∧ v = i.val) then w else 0 := by
  unfold addSymRod
  by_cases hcond : (u < n && v < n && u != v && w != 0) = true
  · rw [ite_eq_left hcond]
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
    rcases hcond with ⟨⟨⟨hun, hvn⟩, huv⟩, hw⟩
    rw [addNatEntry_getD (addNatEntry_sized hs u v w) v u w i j, addNatEntry_getD hs u v w i j]
    by_cases hij : i = j
    · subst hij
      have h1 : ¬(u = i.val ∧ v = i.val) := fun h => huv (h.1.trans h.2.symm)
      have h2 : ¬(v = i.val ∧ u = i.val) := fun h => huv (h.2.trans h.1.symm)
      simp [h1, h2]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases h1 : u = i.val ∧ v = j.val
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hij, hne]
      · by_cases h2 : v = i.val ∧ u = j.val
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hij, hne]
        · have h2' : ¬(u = j.val ∧ v = i.val) := fun h => h2 ⟨h.2, h.1⟩
          simp only [hij, ite_false, h1, h2, h2', or_self, add_zero]
  · rw [ite_eq_right hcond]
    by_cases hij : i = j
    · simp [hij]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hpair : (u = i.val ∧ v = j.val) ∨ (u = j.val ∧ v = i.val)
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hw : w = 0
          · simp [hij, hw]
          · exfalso
            apply hcond
            simp [i.isLt, j.isLt, hne, hw]
        · by_cases hw : w = 0
          · simp [hij, hw]
          · exfalso
            apply hcond
            simp [i.isLt, j.isLt, Ne.symm hne, hw]
      · simp [hij, hpair]

private theorem buildInputTableAux_getD {n : Nat} (ps : List ((Nat × Nat) × Nat))
    (t : NatTable) (hs : natTableSized n t) (i j : Fin n) :
    ((buildInputTableAux n ps t).getD i.val #[]).getD j.val 0 =
      (t.getD i.val #[]).getD j.val 0 +
        if i = j then 0
        else (ps.map fun p =>
          if (p.1.1 = i.val ∧ p.1.2 = j.val) ∨ (p.1.1 = j.val ∧ p.1.2 = i.val) then p.2 else 0).sum := by
  induction ps generalizing t with
  | nil => simp [buildInputTableAux]
  | cons p rest ih =>
    rcases p with ⟨⟨u, v⟩, w⟩
    simp only [buildInputTableAux]
    rw [ih _ (addSymRod_sized hs u v w), addSymRod_getD hs u v w i j]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false, List.map_cons, List.sum_cons]
      omega

theorem buildInputTable_view (n : Nat) (rods : List (Nat × Nat)) (weights : List Nat)
    (i j : Fin n) :
    Energy.Graph.RoundedSchur.tableView (n := n) (buildInputTable n rods weights) i j =
      if i = j then 0 else
        ((rods.zip weights).map fun p =>
          if (p.1.1 = i.val ∧ p.1.2 = j.val) ∨ (p.1.1 = j.val ∧ p.1.2 = i.val) then p.2 else 0).sum := by
  unfold Energy.Graph.RoundedSchur.tableView buildInputTable
  rw [buildInputTableAux_getD _ _ (zeroNatTable_sized n) i j]
  simp [zeroNatTable, i.isLt, j.isLt]

theorem natRowSum_eq (row : Array Nat) (j n acc : Nat) :
    natRowSum row j n acc =
      acc + ∑ m : Fin n, if j ≤ m.val then row.getD m.val 0 else 0 := by
  unfold natRowSum
  split
  · rename_i hjn
    rw [natRowSum_eq row (j + 1) n, sum_fin_split_ge (fun m : Fin n => row.getD m.val 0) j hjn]
    dsimp only
    omega
  · rename_i hge
    have h0 : (∑ m : Fin n, if j ≤ m.val then row.getD m.val 0 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      have : ¬(j ≤ m.val) := by omega
      simp [this]
    rw [h0, Nat.add_zero]
termination_by n - j

private theorem schurElimRow_getD {n : Nat} (p : Fin n) (total : Nat) (t : NatTable)
    (i j : Fin n) :
    (schurElimRow n p.val total t (t.getD p.val #[]) i.val).getD j.val 0 =
      if i = p ∨ j = p ∨ i = j then 0
      else Energy.Graph.RoundedSchur.tableView (n := n) t i j +
        Energy.Graph.RoundedSchur.tableView (n := n) t i p *
          Energy.Graph.RoundedSchur.tableView (n := n) t p j / total := by
  unfold schurElimRow Energy.Graph.RoundedSchur.tableView
  by_cases hip : i = p
  · subst hip
    simp [j.isLt]
  · have hipv : (i.val == p.val) = false := beq_false_of_ne (fun h => hip (Fin.ext h))
    simp only [hipv, Bool.false_eq_true, ite_false]
    by_cases hwip : (t.getD i.val #[]).getD p.val 0 = 0
    · simp only [hwip, beq_self_eq_true, ite_true, getD_ofFn, Nat.zero_mul, Nat.zero_div, Nat.add_zero]
      by_cases hjp : j = p
      · subst hjp; simp [hip]
      · by_cases hij : i = j
        · subst hij; simp [hip]
        · have hjpv : (j.val == p.val) = false := beq_false_of_ne (fun h => hjp (Fin.ext h))
          have hjiv : (j.val == i.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h.symm))
          simp [hip, hjp, hij, hjpv, hjiv]
    · have hwipv : ((t.getD i.val #[]).getD p.val 0 == 0) = false := beq_false_of_ne hwip
      simp only [hwipv, Bool.false_eq_true, ite_false, getD_ofFn]
      by_cases hjp : j = p
      · subst hjp; simp [hip]
      · by_cases hij : i = j
        · subst hij; simp [hip]
        · have hjpv : (j.val == p.val) = false := beq_false_of_ne (fun h => hjp (Fin.ext h))
          have hjiv : (j.val == i.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h.symm))
          simp [hip, hjp, hij, hjpv, hjiv]

theorem runRoundedSchur_eq {n : Nat} (ps : List Nat) (t : NatTable) :
    (runRoundedSchur n ps t).map (Energy.Graph.RoundedSchur.tableView (n := n)) =
      Energy.Graph.RoundedSchur.runIndices ps (Energy.Graph.RoundedSchur.tableView (n := n) t) := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
    unfold runRoundedSchur Energy.Graph.RoundedSchur.runIndices
    by_cases hp : p < n
    · simp only [hp, ↓reduceIte, ↓reduceDIte]
      have htot : natRowSum (t.getD p #[]) 0 n 0 =
          Energy.Graph.RoundedSchur.total (Energy.Graph.RoundedSchur.tableView (n := n) t) ⟨p, hp⟩ := by
        rw [natRowSum_eq, Nat.zero_add]
        simp [Energy.Graph.RoundedSchur.total, Energy.Graph.RoundedSchur.tableView]
      rw [htot]
      by_cases hpos : 0 < Energy.Graph.RoundedSchur.total (Energy.Graph.RoundedSchur.tableView (n := n) t) ⟨p, hp⟩
      · simp only [hpos, ↓reduceIte, Energy.Graph.RoundedSchur.cache_eq]
        rw [ih]
        congr 1
        funext i j
        have hget : Energy.Graph.RoundedSchur.tableView (n := n)
            (Array.ofFn fun r : Fin n =>
              schurElimRow n p (Energy.Graph.RoundedSchur.total (Energy.Graph.RoundedSchur.tableView (n := n) t) ⟨p, hp⟩)
                t (t.getD p #[]) r.val) i j =
            (schurElimRow n p (Energy.Graph.RoundedSchur.total (Energy.Graph.RoundedSchur.tableView (n := n) t) ⟨p, hp⟩)
              t (t.getD p #[]) i.val).getD j.val 0 := by
          simp only [Energy.Graph.RoundedSchur.tableView, getD_ofFn]
        rw [hget, schurElimRow_getD ⟨p, hp⟩]
        rfl
      · simp [hpos]
    · simp [hp]

private theorem tableSumAux_eq (n i acc : Nat) (t : NatTable) :
    tableSumAux n i acc t =
      acc + ∑ r : Fin n, if i ≤ r.val then ∑ c : Fin n, Energy.Graph.RoundedSchur.tableView (n := n) t r c else 0 := by
  unfold tableSumAux
  split
  · rename_i hin
    rw [tableSumAux_eq n (i + 1) _ t, natRowSum_eq, Nat.zero_add,
      sum_fin_split_ge (fun r : Fin n => ∑ c : Fin n, Energy.Graph.RoundedSchur.tableView (n := n) t r c) i hin]
    have hrow : (∑ m : Fin n, if 0 ≤ m.val then (t.getD i #[]).getD m.val 0 else 0) =
        ∑ c : Fin n, Energy.Graph.RoundedSchur.tableView (n := n) t ⟨i, hin⟩ c := by
      simp [Energy.Graph.RoundedSchur.tableView]
    rw [hrow]
    omega
  · rename_i hge
    have h0 : (∑ r : Fin n, if i ≤ r.val then ∑ c : Fin n, Energy.Graph.RoundedSchur.tableView (n := n) t r c else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      have : ¬(i ≤ r.val) := by omega
      simp [this]
    rw [h0, Nat.add_zero]
termination_by n - i

theorem tableSum_eq (n : Nat) (t : NatTable) :
    tableSum n t = ∑ i : Fin n, ∑ j : Fin n, Energy.Graph.RoundedSchur.tableView (n := n) t i j := by
  unfold tableSum
  rw [tableSumAux_eq, Nat.zero_add]
  simp

private theorem checkWellFormedRow_iff (n i j : Nat) (hi : i < n) (t : NatTable) :
    checkWellFormedRow n i j t (t.getD i #[]) = true ↔
      ∀ c : Fin n, j ≤ c.val →
        if i = c.val then Energy.Graph.RoundedSchur.tableView (n := n) t ⟨i, hi⟩ c = 0
        else Energy.Graph.RoundedSchur.tableView (n := n) t ⟨i, hi⟩ c =
          Energy.Graph.RoundedSchur.tableView (n := n) t c ⟨i, hi⟩ := by
  unfold checkWellFormedRow
  split
  · rename_i hjn
    dsimp only
    by_cases hok : (if (i == j) = true then ((t.getD i #[]).getD j 0 == 0)
        else ((t.getD i #[]).getD j 0 == (t.getD j #[]).getD i 0)) = true
    · rw [ite_eq_left hok, checkWellFormedRow_iff n i (j + 1) hi t]
      constructor
      · intro hrest c hjc
        by_cases hcj : c.val = j
        · have heq : c = ⟨j, hjn⟩ := Fin.ext hcj
          subst heq
          by_cases hij : i = j
          · simp only [hij, beq_self_eq_true, ite_true, beq_iff_eq] at hok ⊢
            exact hok
          · simp only [hij, beq_eq_false_iff_ne.mpr hij, Bool.false_eq_true, ite_false, beq_iff_eq] at hok ⊢
            exact hok
        · exact hrest c (by omega)
      · intro hall c hjc
        exact hall c (by omega)
    · rw [ite_eq_right hok]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      have hcur := hall ⟨j, hjn⟩ le_rfl
      apply hok
      by_cases hij : i = j
      · simp only [hij, beq_self_eq_true, ite_true, beq_iff_eq] at hcur ⊢
        exact hcur
      · simp only [hij, beq_eq_false_iff_ne.mpr hij, Bool.false_eq_true, ite_false, beq_iff_eq] at hcur ⊢
        exact hcur
  · rename_i hge
    simp only [true_iff]
    intro c hc; omega
termination_by n - j

private theorem checkWellFormedAux_iff (n i : Nat) (t : NatTable) :
    checkWellFormedAux n i t = true ↔
      ∀ r c : Fin n, i ≤ r.val →
        if r.val = c.val then Energy.Graph.RoundedSchur.tableView (n := n) t r c = 0
        else Energy.Graph.RoundedSchur.tableView (n := n) t r c =
          Energy.Graph.RoundedSchur.tableView (n := n) t c r := by
  unfold checkWellFormedAux
  split
  · rename_i hin
    by_cases hrow : checkWellFormedRow n i 0 t (t.getD i #[]) = true
    · rw [ite_eq_left hrow, checkWellFormedAux_iff n (i + 1) t]
      have hrow' := (checkWellFormedRow_iff n i 0 hin t).mp hrow
      constructor
      · intro hrest r c hir
        by_cases hri : r.val = i
        · have heq : r = ⟨i, hin⟩ := Fin.ext hri
          subst heq
          exact hrow' c (Nat.zero_le _)
        · exact hrest r c (by omega)
      · intro hall r c hir
        exact hall r c (by omega)
    · rw [ite_eq_right hrow]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hrow ((checkWellFormedRow_iff n i 0 hin t).mpr fun c _ => hall ⟨i, hin⟩ c le_rfl)
  · rename_i hge
    simp only [true_iff]
    intro r _ hr; omega
termination_by n - i

theorem checkWellFormed_iff (n : Nat) (t : NatTable) :
    checkWellFormed n t = true ↔
      Energy.Graph.RoundedSchur.WellFormed (Energy.Graph.RoundedSchur.tableView (n := n) t) := by
  unfold checkWellFormed Energy.Graph.RoundedSchur.WellFormed
  rw [checkWellFormedAux_iff]
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · by_cases hij : i = j
      · subst hij; rfl
      · have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
        simpa [hne] using h i j (Nat.zero_le _)
    · simpa using h i i (Nat.zero_le _)
  · rintro ⟨hsym, hdiag⟩ r c _
    by_cases hrc : r.val = c.val
    · have heq : r = c := Fin.ext hrc
      subst heq
      simp [hdiag r]
    · simp [hrc, hsym r c]

private def boolTableSized (n : Nat) (m : Array (Array Bool)) : Prop :=
  m.size = n ∧ ∀ i < n, (m.getD i #[]).size = n

private theorem setBoolEntry_sized {n : Nat} {m : Array (Array Bool)} (hs : boolTableSized n m)
    (i j : Nat) : boolTableSized n (setBoolEntry m i j) := by
  unfold setBoolEntry
  split
  · rename_i hi
    refine ⟨by simp [hs.1], fun r hr => ?_⟩
    by_cases hri : r = i
    · subst hri
      have hsz := hs.2 r hr
      simp [Array.getD_eq_getD_getElem?, hi] at hsz ⊢
      exact hsz
    · have hsz := hs.2 r hr
      simp [Array.getD_eq_getD_getElem?, hr, hs.1, Ne.symm hri] at hsz ⊢
      exact hsz
  · exact hs

private theorem setBoolEntry_getD {n : Nat} {m : Array (Array Bool)} (hs : boolTableSized n m)
    (u v : Nat) (i j : Fin n) :
    ((setBoolEntry m u v).getD i.val #[]).getD j.val false =
      (decide (u = i.val ∧ v = j.val) || (m.getD i.val #[]).getD j.val false) := by
  unfold setBoolEntry
  split
  · rename_i hu
    by_cases hui : u = i.val
    · subst hui
      have hr : (m[i.val]'hu).size = n := by
        have h := hs.2 i.val i.isLt
        simpa [Array.getD_eq_getD_getElem?, hs.1, i.isLt] using h
      have hrow : (m.set i.val ((m[i.val]'hu).setIfInBounds v true) hu).getD i.val #[] =
          (m[i.val]'hu).setIfInBounds v true := by
        simp [Array.getD_eq_getD_getElem?, hu]
      rw [hrow, getD_setIfInBounds]
      by_cases hvj : v = j.val
      · subst hvj
        have hv : j.val < (m[i.val]'hu).size := hr.symm ▸ j.isLt
        simp [hv]
      · simp [hvj, Ne.symm hvj, Array.getD_eq_getD_getElem?, hu]
    · have hrow : (m.set u ((m[u]'hu).setIfInBounds v true) hu).getD i.val #[] =
          m.getD i.val #[] := by
        simp [Array.getD_eq_getD_getElem?, hs.1, i.isLt, hui]
      rw [hrow]
      simp [hui]
  · rename_i hu
    have hui : u ≠ i.val := fun h => hu (hs.1.symm ▸ h.symm ▸ i.isLt)
    simp [hui]

private theorem buildRodMaskAux_getD {n : Nat} (rods : List (Nat × Nat))
    (m : Array (Array Bool)) (hs : boolTableSized n m) (i j : Fin n) :
    ((buildRodMaskAux n rods m).getD i.val #[]).getD j.val false = true ↔
      ((i.val, j.val) ∈ rods ∨ (j.val, i.val) ∈ rods ∨
        (m.getD i.val #[]).getD j.val false = true) := by
  induction rods generalizing m with
  | nil => simp [buildRodMaskAux]
  | cons r rest ih =>
    rcases r with ⟨u, v⟩
    simp only [buildRodMaskAux]
    by_cases hcond : (u < n && v < n) = true
    · rw [ite_eq_left hcond]
      rw [ih _ (setBoolEntry_sized (setBoolEntry_sized hs u v) v u)]
      rw [setBoolEntry_getD (setBoolEntry_sized hs u v) v u i j, setBoolEntry_getD hs u v i j]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, Prod.mk.injEq]
      tauto
    · rw [ite_eq_right hcond, ih _ hs]
      simp only [List.mem_cons, Prod.mk.injEq]
      have hbad : ¬(i.val = u ∧ j.val = v) ∧ ¬(j.val = u ∧ i.val = v) := by
        constructor <;> rintro ⟨rfl, rfl⟩ <;> exact hcond (by simp [i.isLt, j.isLt])
      tauto

private theorem buildRodMask_getD (n : Nat) (rods : List (Nat × Nat)) (i j : Fin n) :
    ((buildRodMask n rods).getD i.val #[]).getD j.val false = true ↔
      (i.val, j.val) ∈ rods ∨ (j.val, i.val) ∈ rods := by
  have hs : boolTableSized n (Array.replicate n (Array.replicate n false)) :=
    ⟨by simp, fun r hr => by simp [hr]⟩
  unfold buildRodMask
  rw [buildRodMaskAux_getD rods _ hs i j]
  simp [i.isLt, j.isLt]

private theorem checkSupportRow_iff (n j : Nat) (rowT : Array Nat) (rowM : Array Bool) :
    checkSupportRow n j rowT rowM = true ↔
      ∀ c : Fin n, j ≤ c.val → rowT.getD c.val 0 ≠ 0 → rowM.getD c.val false = true := by
  unfold checkSupportRow
  split
  · rename_i hjn
    by_cases hok : (rowT.getD j 0 == 0 || rowM.getD j false) = true
    · rw [ite_eq_left hok, checkSupportRow_iff n (j + 1) rowT rowM]
      constructor
      · intro hrest c hjc hne
        by_cases hcj : c.val = j
        · rw [hcj] at hne ⊢
          rcases Bool.or_eq_true_iff.mp hok with h0 | hm
          · exact absurd (beq_iff_eq.mp h0) hne
          · exact hm
        · exact hrest c (by omega) hne
      · intro hall c hjc hne
        exact hall c (by omega) hne
    · rw [ite_eq_right hok]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      apply hok
      by_cases h0 : rowT.getD j 0 = 0
      · simp [h0]
      · simp [hall ⟨j, hjn⟩ le_rfl h0]
  · rename_i hge
    simp only [true_iff]
    intro c hc; omega
termination_by n - j

private theorem checkSupportAux_iff (n i : Nat) (t : NatTable) (mask : Array (Array Bool)) :
    checkSupportAux n i t mask = true ↔
      ∀ r c : Fin n, i ≤ r.val →
        Energy.Graph.RoundedSchur.tableView (n := n) t r c ≠ 0 →
        (mask.getD r.val #[]).getD c.val false = true := by
  unfold checkSupportAux
  split
  · rename_i hin
    by_cases hrow : checkSupportRow n 0 (t.getD i #[]) (mask.getD i #[]) = true
    · rw [ite_eq_left hrow, checkSupportAux_iff n (i + 1) t mask]
      have hrow' := (checkSupportRow_iff n 0 _ _).mp hrow
      constructor
      · intro hrest r c hir hne
        by_cases hri : r.val = i
        · have heq : r = ⟨i, hin⟩ := Fin.ext hri
          subst heq
          exact hrow' c (Nat.zero_le _) hne
        · exact hrest r c (by omega) hne
      · intro hall r c hir hne
        exact hall r c (by omega) hne
    · rw [ite_eq_right hrow]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hrow ((checkSupportRow_iff n 0 _ _).mpr fun c _ hne => hall ⟨i, hin⟩ c le_rfl hne)
  · rename_i hge
    simp only [true_iff]
    intro r _ hr; omega
termination_by n - i

theorem checkSupport_iff (n : Nat) (t : NatTable) (rods : List (Nat × Nat)) :
    checkSupport n t rods = true ↔
      ∀ i j : Fin n, Energy.Graph.RoundedSchur.tableView (n := n) t i j ≠ 0 →
        (i.val, j.val) ∈ rods ∨ (j.val, i.val) ∈ rods := by
  unfold checkSupport
  rw [checkSupportAux_iff]
  constructor
  · intro h i j hne
    exact (buildRodMask_getD n rods i j).mp (h i j (Nat.zero_le _) hne)
  · intro h i j _ hne
    exact (buildRodMask_getD n rods i j).mpr (h i j hne)

private theorem checkTerminalZeroRow_iff (n boundary i j : Nat) (rowI : Array Nat) :
    checkTerminalZeroRow n boundary i j rowI = true ↔
      ∀ c : Fin n, j ≤ c.val → (boundary ≤ i ∨ boundary ≤ c.val) → rowI.getD c.val 0 = 0 := by
  unfold checkTerminalZeroRow
  split
  · rename_i hjn
    by_cases hbad : ((decide (boundary ≤ i) || decide (boundary ≤ j)) && rowI.getD j 0 != 0) = true
    · rw [ite_eq_left hbad]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hbad
      exact hbad.2 (hall ⟨j, hjn⟩ le_rfl hbad.1)
    · rw [ite_eq_right hbad, checkTerminalZeroRow_iff n boundary i (j + 1) rowI]
      constructor
      · intro hrest c hjc hbd
        by_cases hcj : c.val = j
        · rw [hcj] at hbd ⊢
          by_contra hne
          exact hbad (by
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
            exact ⟨hbd, hne⟩)
        · exact hrest c (by omega) hbd
      · intro hall c hjc hbd
        exact hall c (by omega) hbd
  · rename_i hge
    simp only [true_iff]
    intro c hc; omega
termination_by n - j

private theorem checkTerminalZeroAux_iff (n boundary i : Nat) (t : NatTable) :
    checkTerminalZeroAux n boundary i t = true ↔
      ∀ r c : Fin n, i ≤ r.val → (boundary ≤ r.val ∨ boundary ≤ c.val) →
        Energy.Graph.RoundedSchur.tableView (n := n) t r c = 0 := by
  unfold checkTerminalZeroAux
  split
  · rename_i hin
    by_cases hrow : checkTerminalZeroRow n boundary i 0 (t.getD i #[]) = true
    · rw [ite_eq_left hrow, checkTerminalZeroAux_iff n boundary (i + 1) t]
      have hrow' := (checkTerminalZeroRow_iff n boundary i 0 _).mp hrow
      constructor
      · intro hrest r c hir hbd
        by_cases hri : r.val = i
        · have heq : r = ⟨i, hin⟩ := Fin.ext hri
          subst heq
          exact hrow' c (Nat.zero_le _) hbd
        · exact hrest r c (by omega) hbd
      · intro hall r c hir hbd
        exact hall r c (by omega) hbd
    · rw [ite_eq_right hrow]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hrow ((checkTerminalZeroRow_iff n boundary i 0 _).mpr fun c _ hbd =>
        hall ⟨i, hin⟩ c le_rfl hbd)
  · rename_i hge
    simp only [true_iff]
    intro r _ hr; omega
termination_by n - i

theorem checkTerminalZero_iff (n boundary : Nat) (t : NatTable) :
    checkTerminalZero n boundary t = true ↔
      ∀ i j : Fin n, (boundary ≤ i.val ∨ boundary ≤ j.val) →
        Energy.Graph.RoundedSchur.tableView (n := n) t i j = 0 := by
  unfold checkTerminalZero
  rw [checkTerminalZeroAux_iff]
  exact ⟨fun h i j => h i j (Nat.zero_le _), fun h i j _ => h i j⟩

/-! ### Engine 2 bridge: Exact rational LDL and Gram domination -/

def qVecValid (n : Nat) (v : Array Q) : Prop :=
  ∀ i : Fin n, (v.getD i.val Q.zero).valid

def qTableValid (n : Nat) (A : QTable) : Prop :=
  ∀ i j : Fin n, ((A.getD i.val #[]).getD j.val Q.zero).valid

def qVecView (n : Nat) (v : Array Q) : Fin n → ℚ :=
  fun i => (v.getD i.val Q.zero).toRat

def qTableView (n : Nat) (A : QTable) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => ((A.getD i.val #[]).getD j.val Q.zero).toRat

private def qTableSized (n : Nat) (A : QTable) : Prop :=
  A.size = n ∧ ∀ i < n, (A.getD i #[]).size = n

private theorem qDotLT_valid (rowA rowB pivs : Array Q) (j k : Nat) (acc : Q) (hacc : acc.valid) :
    (qDotLT rowA rowB pivs j k acc).valid := by
  unfold qDotLT
  split
  · rename_i hjk
    apply qDotLT_valid
    split_ifs
    · exact hacc
    · exact Q.add_valid hacc (Q.mul_valid _ _)
  · exact hacc
termination_by k - j

private theorem qDotLT_toRat {n : Nat} (rowA rowB pivs : Array Q) (j k : Nat) (hkn : k ≤ n)
    (acc : Q) (hacc : acc.valid)
    (hA : qVecValid n rowA) (hB : qVecValid n rowB) (hP : qVecValid n pivs) :
    (qDotLT rowA rowB pivs j k acc).toRat =
      acc.toRat + ∑ m : Fin n, if j ≤ m.val ∧ m.val < k then
        qVecView n rowA m * qVecView n rowB m * qVecView n pivs m else 0 := by
  unfold qDotLT
  split
  · rename_i hjk
    have hjn : j < n := by omega
    let fj : Fin n := ⟨j, hjn⟩
    have hacc' : (if ((rowA.getD j Q.zero).num == 0 || (rowB.getD j Q.zero).num == 0) = true
        then acc
        else Q.add acc (Q.mul (Q.mul (rowA.getD j Q.zero) (rowB.getD j Q.zero))
          (pivs.getD j Q.zero))).valid := by
      split_ifs
      · exact hacc
      · exact Q.add_valid hacc (Q.mul_valid _ _)
    rw [qDotLT_toRat rowA rowB pivs (j + 1) k hkn _ hacc' hA hB hP,
      sum_fin_split_lt _ j k hjk hkn]
    have hstep : (if ((rowA.getD j Q.zero).num == 0 || (rowB.getD j Q.zero).num == 0) = true
        then acc
        else Q.add acc (Q.mul (Q.mul (rowA.getD j Q.zero) (rowB.getD j Q.zero))
          (pivs.getD j Q.zero))).toRat =
        acc.toRat + qVecView n rowA fj * qVecView n rowB fj * qVecView n pivs fj := by
      split_ifs with h0
      · rcases Bool.or_eq_true_iff.mp h0 with ha0 | hb0
        · have h := (Q.num_eq_zero_iff (hA fj)).mp ha0
          change acc.toRat = acc.toRat + (rowA.getD j Q.zero).toRat * _ * _
          rw [h]; ring
        · have h := (Q.num_eq_zero_iff (hB fj)).mp hb0
          change acc.toRat = acc.toRat + _ * (rowB.getD j Q.zero).toRat * _
          rw [h]; ring
      · rw [Q.add_toRat hacc (Q.mul_valid _ _), Q.mul_toRat (Q.mul_valid _ _) (hP fj),
          Q.mul_toRat (hA fj) (hB fj)]
        rfl
    rw [hstep]
    ring
  · rename_i hge
    have h0 : (∑ m : Fin n, if j ≤ m.val ∧ m.val < k then
        qVecView n rowA m * qVecView n rowB m * qVecView n pivs m else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      have : ¬(j ≤ m.val ∧ m.val < k) := by omega
      simp [this]
    rw [h0, add_zero]
termination_by k - j

private theorem ldlInitL_sized (n : Nat) : qTableSized n (ldlInitL n) := by
  refine ⟨by simp [ldlInitL], fun i hi => ?_⟩
  have hget : (ldlInitL n).getD i #[] = Array.ofFn (n := n) (fun j => if i == j.val then Q.one else Q.zero) := by
    simpa [ldlInitL] using getD_ofFn (fun r : Fin n => Array.ofFn (n := n) fun c => if r.val == c.val then Q.one else Q.zero) ⟨i, hi⟩ #[]
  rw [hget]
  simp

private theorem ldlInitL_valid (n : Nat) : qTableValid n (ldlInitL n) := by
  intro i j
  simp only [ldlInitL, getD_ofFn]
  split_ifs
  · exact Q.one_valid
  · exact Q.zero_valid

private theorem ldlInitL_toRat (n : Nat) :
    qTableView n (ldlInitL n) = (1 : Matrix (Fin n) (Fin n) ℚ) := by
  ext i j
  simp only [qTableView, ldlInitL, getD_ofFn, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    simp [hij, hne]

private theorem ldlStep_inv {n : Nat} (A L : QTable) (pivs : Array Q) (k : Fin n)
    (hAv : qTableValid n A) (hLs : qTableSized n L) (hLv : qTableValid n L)
    (hPs : pivs.size = n) (hPv : qVecValid n pivs) :
    let st := ldlStep n A L pivs k.val
    qTableSized n st.1 ∧ qTableValid n st.1 ∧ st.2.size = n ∧ qVecValid n st.2 ∧
      qTableView n st.1 = (Exact.Matrix.RationalLDL.step (qTableView n A) ⟨qTableView n L, qVecView n pivs⟩ k).lower ∧
      qVecView n st.2 = (Exact.Matrix.RationalLDL.step (qTableView n A) ⟨qTableView n L, qVecView n pivs⟩ k).pivots := by
  dsimp only [ldlStep]
  have hLk_v : qVecValid n (L.getD k.val #[]) := fun j => hLv k j
  have hdot_k_v : (qDotLT (L.getD k.val #[]) (L.getD k.val #[]) pivs 0 k.val Q.zero).valid :=
    qDotLT_valid _ _ _ 0 k.val Q.zero Q.zero_valid
  have hpiv_v : (Q.sub ((A.getD k.val #[]).getD k.val Q.zero)
      (qDotLT (L.getD k.val #[]) (L.getD k.val #[]) pivs 0 k.val Q.zero)).valid :=
    Q.sub_valid (hAv k k)
  have hpiv_rat : (Q.sub ((A.getD k.val #[]).getD k.val Q.zero)
      (qDotLT (L.getD k.val #[]) (L.getD k.val #[]) pivs 0 k.val Q.zero)).toRat =
      qTableView n A k k - ∑ j : Fin n, if j.val < k.val then
        qTableView n L k j * qTableView n L k j * qVecView n pivs j else 0 := by
    rw [Q.sub_toRat (hAv k k) hdot_k_v,
      qDotLT_toRat _ _ pivs 0 k.val (le_of_lt k.isLt) Q.zero Q.zero_valid hLk_v hLk_v hPv]
    simp [qTableView, qVecView]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp, fun i hi => ?_⟩
    have hget := getD_ofFn (fun r : Fin n =>
      let rowLi := L.getD r.val #[]
      if r.val < k.val then rowLi.setIfInBounds k.val Q.zero
      else if r.val == k.val then rowLi.setIfInBounds k.val Q.one
      else
        let num := Q.sub ((A.getD r.val #[]).getD k.val Q.zero)
          (qDotLT rowLi (L.getD k.val #[]) pivs 0 k.val Q.zero)
        rowLi.setIfInBounds k.val (Q.div num (Q.sub ((A.getD k.val #[]).getD k.val Q.zero)
          (qDotLT (L.getD k.val #[]) (L.getD k.val #[]) pivs 0 k.val Q.zero)))) ⟨i, hi⟩ #[]
    rw [hget]
    split_ifs <;> (rw [Array.size_setIfInBounds]; exact hLs.2 i hi)
  · intro i j
    simp only [getD_ofFn]
    have hri : (L.getD i.val #[]).size = n := hLs.2 i.val i.isLt
    split_ifs <;> rw [getD_setIfInBounds] <;> split_ifs
    · exact Q.zero_valid
    · exact hLv i j
    · exact Q.one_valid
    · exact hLv i j
    · exact Q.div_valid _ _
    · exact hLv i j
  · simp [hPs]
  · intro i
    rw [getD_setIfInBounds]
    split_ifs
    · exact hpiv_v
    · exact hPv i
  · ext i j
    simp only [qTableView, getD_ofFn, Exact.Matrix.RationalLDL.step]
    have hri : (L.getD i.val #[]).size = n := hLs.2 i.val i.isLt
    have hkn : k.val < (L.getD i.val #[]).size := hri.symm ▸ k.isLt
    by_cases hjk : j = k
    · subst hjk
      by_cases hik : i = j
      · subst hik
        have hlt : ¬(i.val < i.val) := Nat.lt_irrefl _
        rw [ite_eq_right hlt, ite_eq_left (beq_self_eq_true _), getD_setIfInBounds, ite_eq_left ⟨rfl, hkn⟩, Q.one_toRat]
        simp only [↓reduceIte]
      · by_cases hlt : i.val < j.val
        · have hnotgt : ¬(j < i) := by intro h; exact absurd hlt (not_lt.mpr (le_of_lt h))
          rw [ite_eq_left hlt, getD_setIfInBounds, ite_eq_left ⟨rfl, hkn⟩, Q.zero_toRat]
          simp only [hik, hnotgt, ↓reduceIte]
        · have hgt : j < i := lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hik)
          have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hik (Fin.ext h))
          have hLi_v : qVecValid n (L.getD i.val #[]) := fun c => hLv i c
          have hdot_i_v : (qDotLT (L.getD i.val #[]) (L.getD j.val #[]) pivs 0 j.val Q.zero).valid :=
            qDotLT_valid _ _ _ 0 j.val Q.zero Q.zero_valid
          have hnum_v : (Q.sub ((A.getD i.val #[]).getD j.val Q.zero)
              (qDotLT (L.getD i.val #[]) (L.getD j.val #[]) pivs 0 j.val Q.zero)).valid :=
            Q.sub_valid (hAv i j)
          simp only [hlt, hne, Bool.false_eq_true, ite_false, getD_setIfInBounds, hkn, and_self,
            ite_true, hik, hgt]
          rw [Q.div_toRat hnum_v hpiv_v, Q.sub_toRat (hAv i j) hdot_i_v,
            qDotLT_toRat _ _ pivs 0 j.val (le_of_lt j.isLt) Q.zero Q.zero_valid hLi_v hLk_v hPv,
            hpiv_rat]
          simp [qTableView, qVecView]
    · have hjkv : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      simp only [hjk, ite_false]
      split_ifs <;> rw [getD_setIfInBounds] <;> simp only [hjkv, false_and, ↓reduceIte]
  · funext i
    simp only [qVecView, getD_setIfInBounds, Exact.Matrix.RationalLDL.step, Function.update]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left ⟨rfl, hPs.symm ▸ i.isLt⟩, dite_eq_left rfl, hpiv_rat]
      rfl
    · have hikv : i.val ≠ k.val := fun h => hik (Fin.ext h)
      simp [hik, hikv]

private theorem ldlRunAux_inv {n : Nat} (A : QTable) (hAv : qTableValid n A) (k : Nat) :
    let st := ldlRunAux n A k
    qTableSized n st.1 ∧ qTableValid n st.1 ∧ st.2.size = n ∧ qVecValid n st.2 ∧
      qTableView n st.1 = (Exact.Matrix.RationalLDL.run (qTableView n A) k).lower ∧
      qVecView n st.2 = (Exact.Matrix.RationalLDL.run (qTableView n A) k).pivots := by
  induction k with
  | zero =>
    dsimp only [ldlRunAux]
    refine ⟨ldlInitL_sized n, ldlInitL_valid n, by simp, fun i => ?_, ldlInitL_toRat n, ?_⟩
    · simp [i.isLt, Q.zero_valid]
    · funext i; simp [qVecView, i.isLt, Exact.Matrix.RationalLDL.run, Exact.Matrix.RationalLDL.initial]
  | succ k ih =>
    rcases ih with ⟨hLs, hLv, hPs, hPv, hLrat, hPrat⟩
    unfold ldlRunAux Exact.Matrix.RationalLDL.run
    by_cases hk : k < n
    · simp only [hk, ↓reduceIte, ↓reduceDIte]
      have hst := ldlStep_inv A (ldlRunAux n A k).1 (ldlRunAux n A k).2 ⟨k, hk⟩
        hAv hLs hLv hPs hPv
      rcases hst with ⟨h1, h2, h3, h4, h5, h6⟩
      have hstate : (⟨qTableView n (ldlRunAux n A k).1, qVecView n (ldlRunAux n A k).2⟩ :
          Exact.Matrix.RationalLDL.State n) = Exact.Matrix.RationalLDL.run (qTableView n A) k := by
        cases hrun : Exact.Matrix.RationalLDL.run (qTableView n A) k with
        | mk l p =>
          rw [hrun] at hLrat hPrat
          exact congrArg₂ Exact.Matrix.RationalLDL.State.mk hLrat hPrat
      rw [hstate] at h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    · simp only [hk, ↓reduceIte, ↓reduceDIte]
      exact ⟨hLs, hLv, hPs, hPv, hLrat, hPrat⟩

theorem ldlFinal_inv {n : Nat} (A : QTable) (hAv : qTableValid n A) :
    let st := ldlFinal n A
    qTableValid n st.1 ∧ qVecValid n st.2 ∧
      qTableView n st.1 = (Exact.Matrix.RationalLDL.final (qTableView n A)).lower ∧
      qVecView n st.2 = (Exact.Matrix.RationalLDL.final (qTableView n A)).pivots := by
  have h := ldlRunAux_inv A hAv n
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

private theorem gramDot_valid (rowLi rowLj pivs : Array Q) (k n : Nat) (acc : Q) (hacc : acc.valid) :
    (gramDot rowLi rowLj pivs k n acc).valid := by
  unfold gramDot
  split
  · apply gramDot_valid
    split_ifs
    · exact hacc
    · exact Q.add_valid hacc (Q.mul_valid _ _)
  · exact hacc
termination_by n - k

private theorem gramDot_toRat {n : Nat} (rowLi rowLj pivs : Array Q) (k : Nat) (acc : Q)
    (hacc : acc.valid) (hLi : qVecValid n rowLi) (hLj : qVecValid n rowLj) (hP : qVecValid n pivs) :
    (gramDot rowLi rowLj pivs k n acc).toRat =
      acc.toRat + ∑ m : Fin n, if k ≤ m.val then
        qVecView n pivs m * qVecView n rowLi m * qVecView n rowLj m else 0 := by
  unfold gramDot
  split
  · rename_i hkn
    let fk : Fin n := ⟨k, hkn⟩
    have hacc' : (if ((rowLi.getD k Q.zero).num == 0 || (rowLj.getD k Q.zero).num == 0) = true
        then acc
        else Q.add acc (Q.mul (Q.mul (pivs.getD k Q.zero) (rowLi.getD k Q.zero))
          (rowLj.getD k Q.zero))).valid := by
      split_ifs
      · exact hacc
      · exact Q.add_valid hacc (Q.mul_valid _ _)
    rw [gramDot_toRat rowLi rowLj pivs (k + 1) _ hacc' hLi hLj hP,
      sum_fin_split_ge _ k hkn]
    have hstep : (if ((rowLi.getD k Q.zero).num == 0 || (rowLj.getD k Q.zero).num == 0) = true
        then acc
        else Q.add acc (Q.mul (Q.mul (pivs.getD k Q.zero) (rowLi.getD k Q.zero))
          (rowLj.getD k Q.zero))).toRat =
        acc.toRat + qVecView n pivs fk * qVecView n rowLi fk * qVecView n rowLj fk := by
      split_ifs with h0
      · rcases Bool.or_eq_true_iff.mp h0 with ha0 | hb0
        · have h := (Q.num_eq_zero_iff (hLi fk)).mp ha0
          change acc.toRat = acc.toRat + _ * (rowLi.getD k Q.zero).toRat * _
          rw [h]; ring
        · have h := (Q.num_eq_zero_iff (hLj fk)).mp hb0
          change acc.toRat = acc.toRat + _ * _ * (rowLj.getD k Q.zero).toRat
          rw [h]; ring
      · rw [Q.add_toRat hacc (Q.mul_valid _ _), Q.mul_toRat (Q.mul_valid _ _) (hLj fk),
          Q.mul_toRat (hP fk) (hLi fk)]
        rfl
    rw [hstep]
    ring
  · rename_i hge
    have h0 : (∑ m : Fin n, if k ≤ m.val then
        qVecView n pivs m * qVecView n rowLi m * qVecView n rowLj m else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      have : ¬(k ≤ m.val) := by omega
      simp [this]
    rw [h0, add_zero]
termination_by n - k

private theorem gramCheckRow_iff {n : Nat} (i : Fin n) (j : Nat) (A L : QTable) (pivs : Array Q)
    (hAv : qTableValid n A) (hLv : qTableValid n L) (hPv : qVecValid n pivs) :
    gramCheckRow n i.val j A L pivs (A.getD i.val #[]) (L.getD i.val #[]) = true ↔
      ∀ c : Fin n, j ≤ c.val →
        qTableView n A i c = ∑ k : Fin n, qVecView n pivs k * qTableView n L i k * qTableView n L c k := by
  unfold gramCheckRow
  split
  · rename_i hjn
    let fc : Fin n := ⟨j, hjn⟩
    have hdot_v : (gramDot (L.getD i.val #[]) (L.getD j #[]) pivs 0 n Q.zero).valid :=
      gramDot_valid _ _ _ 0 n Q.zero Q.zero_valid
    have hdot_r : (gramDot (L.getD i.val #[]) (L.getD j #[]) pivs 0 n Q.zero).toRat =
        ∑ k : Fin n, qVecView n pivs k * qTableView n L i k * qTableView n L fc k := by
      rw [gramDot_toRat _ _ pivs 0 Q.zero Q.zero_valid (fun k => hLv i k) (fun k => hLv fc k) hPv]
      simp [qTableView, qVecView]
    by_cases heq : Q.eqb ((A.getD i.val #[]).getD j Q.zero)
        (gramDot (L.getD i.val #[]) (L.getD j #[]) pivs 0 n Q.zero) = true
    · rw [ite_eq_left heq, gramCheckRow_iff i (j + 1) A L pivs hAv hLv hPv]
      have hcur : qTableView n A i fc =
          ∑ k : Fin n, qVecView n pivs k * qTableView n L i k * qTableView n L fc k := by
        rw [← hdot_r]
        exact (Q.eqb_iff (hAv i fc) hdot_v).mp heq
      constructor
      · intro hrest c hjc
        by_cases hcj : c.val = j
        · have hc : c = fc := Fin.ext hcj
          subst hc; exact hcur
        · exact hrest c (by omega)
      · intro hall c hjc
        exact hall c (by omega)
    · rw [ite_eq_right heq]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact heq ((Q.eqb_iff (hAv i fc) hdot_v).mpr (by rw [hdot_r]; exact hall fc le_rfl))
  · rename_i hge
    simp only [true_iff]
    intro c hc; omega
termination_by n - j

private theorem gramCheckEntries_iff {n : Nat} (i : Nat) (A L : QTable) (pivs : Array Q)
    (hAv : qTableValid n A) (hLv : qTableValid n L) (hPv : qVecValid n pivs) :
    gramCheckEntries n i A L pivs = true ↔
      ∀ r c : Fin n, i ≤ r.val →
        qTableView n A r c = ∑ k : Fin n, qVecView n pivs k * qTableView n L r k * qTableView n L c k := by
  unfold gramCheckEntries
  split
  · rename_i hin
    let fr : Fin n := ⟨i, hin⟩
    by_cases hrow : gramCheckRow n i 0 A L pivs (A.getD i #[]) (L.getD i #[]) = true
    · rw [ite_eq_left hrow, gramCheckEntries_iff (i + 1) A L pivs hAv hLv hPv]
      have hrow' := (gramCheckRow_iff fr 0 A L pivs hAv hLv hPv).mp hrow
      constructor
      · intro hrest r c hir
        by_cases hri : r.val = i
        · have hr : r = fr := Fin.ext hri
          subst hr; exact hrow' c (Nat.zero_le _)
        · exact hrest r c (by omega)
      · intro hall r c hir
        exact hall r c (by omega)
    · rw [ite_eq_right hrow]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hrow ((gramCheckRow_iff fr 0 A L pivs hAv hLv hPv).mpr fun c _ => hall fr c le_rfl)
  · rename_i hge
    simp only [true_iff]
    intro r _ hr; omega
termination_by n - i

private theorem checkPivotsNonneg_iff {n : Nat} (k : Nat) (pivs : Array Q) (hPv : qVecValid n pivs) :
    checkPivotsNonneg n k pivs = true ↔ ∀ i : Fin n, k ≤ i.val → 0 ≤ qVecView n pivs i := by
  unfold checkPivotsNonneg
  split
  · rename_i hkn
    let fk : Fin n := ⟨k, hkn⟩
    by_cases hok : Q.isNonneg (pivs.getD k Q.zero) = true
    · rw [ite_eq_left hok, checkPivotsNonneg_iff (k + 1) pivs hPv]
      have hcur : 0 ≤ qVecView n pivs fk := (Q.isNonneg_iff (hPv fk)).mp hok
      constructor
      · intro hrest i hki
        by_cases hik : i.val = k
        · have hi : i = fk := Fin.ext hik
          subst hi; exact hcur
        · exact hrest i (by omega)
      · intro hall i hki
        exact hall i (by omega)
    · rw [ite_eq_right hok]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hok ((Q.isNonneg_iff (hPv fk)).mpr (hall fk le_rfl))
  · rename_i hge
    simp only [true_iff]
    intro i hi; omega
termination_by n - k

private theorem checkPivotsPos_iff {n : Nat} (k : Nat) (pivs : Array Q) (hPv : qVecValid n pivs) :
    checkPivotsPos n k pivs = true ↔ ∀ i : Fin n, k ≤ i.val → 0 < qVecView n pivs i := by
  unfold checkPivotsPos
  split
  · rename_i hkn
    let fk : Fin n := ⟨k, hkn⟩
    by_cases hok : Q.isPos (pivs.getD k Q.zero) = true
    · rw [ite_eq_left hok, checkPivotsPos_iff (k + 1) pivs hPv]
      have hcur : 0 < qVecView n pivs fk := (Q.isPos_iff (hPv fk)).mp hok
      constructor
      · intro hrest i hki
        by_cases hik : i.val = k
        · have hi : i = fk := Fin.ext hik
          subst hi; exact hcur
        · exact hrest i (by omega)
      · intro hall i hki
        exact hall i (by omega)
    · rw [ite_eq_right hok]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hok ((Q.isPos_iff (hPv fk)).mpr (hall fk le_rfl))
  · rename_i hge
    simp only [true_iff]
    intro i hi; omega
termination_by n - k

private theorem checkUnitLowerRow_iff {n : Nat} (i : Fin n) (j : Nat) (L : QTable)
    (hLv : qTableValid n L) :
    checkUnitLowerRow n i.val j (L.getD i.val #[]) = true ↔
      ∀ c : Fin n, j ≤ c.val →
        (i = c → qTableView n L i c = 1) ∧ (i < c → qTableView n L i c = 0) := by
  unfold checkUnitLowerRow
  split
  · rename_i hjn
    let fc : Fin n := ⟨j, hjn⟩
    dsimp only
    by_cases hok : (if (i.val == j) = true then Q.eqb ((L.getD i.val #[]).getD j Q.zero) Q.one
        else if i.val < j then ((L.getD i.val #[]).getD j Q.zero).num == 0
        else true) = true
    · rw [ite_eq_left hok, checkUnitLowerRow_iff i (j + 1) L hLv]
      constructor
      · intro hrest c hjc
        by_cases hcj : c.val = j
        · have hc : c = fc := Fin.ext hcj
          subst hc
          constructor
          · intro heq
            have heqv : i.val = j := congrArg Fin.val heq
            have hbeq : (i.val == j) = true := beq_iff_eq.mpr heqv
            rw [ite_eq_left hbeq] at hok
            simpa [qTableView, fc, Q.one_toRat] using (Q.eqb_iff (hLv i fc) Q.one_valid).mp hok
          · intro hlt
            have hltv : i.val < j := hlt
            have hne : (i.val == j) = false := beq_false_of_ne (Nat.ne_of_lt hltv)
            simp only [hne, Bool.false_eq_true, ite_false, hltv, ite_true] at hok
            exact (Q.num_eq_zero_iff (hLv i fc)).mp hok
        · exact hrest c (by omega)
      · intro hall c hjc
        exact hall c (by omega)
    · rw [ite_eq_right hok]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      have hcur := hall fc le_rfl
      apply hok
      by_cases heq : i.val = j
      · have hi : i = fc := Fin.ext heq
        have hbeq : (i.val == j) = true := beq_iff_eq.mpr heq
        rw [ite_eq_left hbeq]
        exact (Q.eqb_iff (hLv i fc) Q.one_valid).mpr (by simpa [qTableView, fc] using hcur.1 hi)
      · have hne : (i.val == j) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ite_false]
        by_cases hlt : i.val < j
        · simp only [hlt, ite_true]
          exact (Q.num_eq_zero_iff (hLv i fc)).mpr (hcur.2 hlt)
        · simp [hlt]
  · rename_i hge
    simp only [true_iff]
    intro c hc; omega
termination_by n - j

private theorem checkUnitLower_iff {n : Nat} (i : Nat) (L : QTable) (hLv : qTableValid n L) :
    checkUnitLower n i L = true ↔
      ∀ r c : Fin n, i ≤ r.val →
        (r = c → qTableView n L r c = 1) ∧ (r < c → qTableView n L r c = 0) := by
  unfold checkUnitLower
  split
  · rename_i hin
    let fr : Fin n := ⟨i, hin⟩
    by_cases hrow : checkUnitLowerRow n i 0 (L.getD i #[]) = true
    · rw [ite_eq_left hrow, checkUnitLower_iff (i + 1) L hLv]
      have hrow' := (checkUnitLowerRow_iff fr 0 L hLv).mp hrow
      constructor
      · intro hrest r c hir
        by_cases hri : r.val = i
        · have hr : r = fr := Fin.ext hri
          subst hr; exact hrow' c (Nat.zero_le _)
        · exact hrest r c (by omega)
      · intro hall r c hir
        exact hall r c (by omega)
    · rw [ite_eq_right hrow]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hrow ((checkUnitLowerRow_iff fr 0 L hLv).mpr fun c _ => hall fr c le_rfl)
  · rename_i hge
    simp only [true_iff]
    intro r _ hr; omega
termination_by n - i

theorem gramCheck_eq {n : Nat} (A : QTable) (hAv : qTableValid n A) :
    gramCheck n A =
      Energy.Graph.GramDomination.check (qTableView n A)
        ⟨fun k i => (Exact.Matrix.RationalLDL.finalCached (qTableView n A)).lower i k,
          (Exact.Matrix.RationalLDL.finalCached (qTableView n A)).pivots⟩ := by
  rw [Exact.Matrix.RationalLDL.finalCached_eq]
  obtain ⟨hLv, hPv, hLrat, hPrat⟩ := ldlFinal_inv A hAv
  rw [Bool.eq_iff_iff]
  unfold gramCheck Energy.Graph.GramDomination.check
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [gramCheckEntries_iff 0 A (ldlFinal n A).1 (ldlFinal n A).2 hAv hLv hPv,
    checkPivotsNonneg_iff 0 (ldlFinal n A).2 hPv]
  simp only [hLrat, hPrat, Nat.zero_le, true_implies]

theorem ldlCheck_eq {n : Nat} (A : QTable) (hAv : qTableValid n A) :
    ldlCheck n A = Exact.Matrix.RationalLDL.check (qTableView n A) := by
  obtain ⟨hLv, hPv, hLrat, hPrat⟩ := ldlFinal_inv A hAv
  rw [Bool.eq_iff_iff]
  unfold ldlCheck Exact.Matrix.RationalLDL.check
  simp only [Bool.and_eq_true]
  rw [checkUnitLower_iff 0 (ldlFinal n A).1 hLv,
    gramCheckEntries_iff 0 A (ldlFinal n A).1 (ldlFinal n A).2 hAv hLv hPv,
    checkPivotsPos_iff 0 (ldlFinal n A).2 hPv,
    Exact.Matrix.FiniteMatrixCertificate.unitLowerCheck_eq_true_iff,
    Exact.Matrix.FiniteMatrixCertificate.matrixEqb_eq_true_iff,
    Exact.Matrix.FiniteMatrixCertificate.allFin_eq_true_iff]
  simp only [hLrat, hPrat, Nat.zero_le, true_implies]
  have hunit : (∀ r c : Fin n,
      (r = c → (Exact.Matrix.RationalLDL.final (qTableView n A)).lower r c = 1) ∧
      (r < c → (Exact.Matrix.RationalLDL.final (qTableView n A)).lower r c = 0)) ↔
      Exact.Matrix.FiniteMatrixCertificate.UnitLower (Exact.Matrix.RationalLDL.final (qTableView n A)).lower := by
    unfold Exact.Matrix.FiniteMatrixCertificate.UnitLower
    constructor
    · intro h
      exact ⟨fun i => (h i i).1 rfl, fun i j hij => (h i j).2 hij⟩
    · rintro ⟨h1, h2⟩ r c
      exact ⟨fun hrc => hrc ▸ h1 r, fun hlt => h2 r c hlt⟩
  have hmat : (∀ r c : Fin n, qTableView n A r c =
      ∑ k : Fin n, (Exact.Matrix.RationalLDL.final (qTableView n A)).pivots k *
        (Exact.Matrix.RationalLDL.final (qTableView n A)).lower r k *
        (Exact.Matrix.RationalLDL.final (qTableView n A)).lower c k) ↔
      qTableView n A = (Exact.Matrix.RationalLDL.final (qTableView n A)).lower *
        Matrix.diagonal (Exact.Matrix.RationalLDL.final (qTableView n A)).pivots *
        (Exact.Matrix.RationalLDL.final (qTableView n A)).lower.transpose := by
    constructor
    · intro h
      ext r c
      rw [h r c, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      apply Finset.sum_congr rfl
      intro k _
      ring
    · intro h r c
      have hrc := congrFun (congrFun h r) c
      rw [hrc, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      apply Finset.sum_congr rfl
      intro k _
      ring
  rw [hunit, hmat]

/-! ### Engine 3 bridge: Response matrix builder -/

def nextFin {b : Nat} (i : Fin b) : Fin b :=
  ⟨(i.val + 1) % b, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem cycleConductanceQ_valid {b : Nat} {debit : Q} (hd : debit.valid) (i j : Nat) :
    (cycleConductanceQ b debit i j).valid := by
  unfold cycleConductanceQ
  apply Q.add_valid <;> split_ifs <;> first | exact hd | exact Q.zero_valid

private theorem cycleConductanceQ_toRat {b : Nat} {debit : Q} (hd : debit.valid) (i j : Fin b) :
    (cycleConductanceQ b debit i.val j.val).toRat =
      DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.cycleConductance nextFin debit.toRat i j := by
  unfold cycleConductanceQ DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.cycleConductance nextFin
  have h1 : (if ((i.val + 1) % b == j.val) = true then debit else Q.zero).valid := by
    split_ifs <;> first | exact hd | exact Q.zero_valid
  have h2 : (if ((j.val + 1) % b == i.val) = true then debit else Q.zero).valid := by
    split_ifs <;> first | exact hd | exact Q.zero_valid
  rw [Q.add_toRat h1 h2]
  have heq1 : ((i.val + 1) % b == j.val) = decide ((⟨(i.val + 1) % b,
      Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin b) = j) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have heq2 : ((j.val + 1) % b == i.val) = decide ((⟨(j.val + 1) % b,
      Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ : Fin b) = i) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  rw [heq1, heq2]
  simp only [decide_eq_true_eq, apply_ite Q.toRat, Q.zero_toRat]

private theorem debitedEntryQ_valid {b : Nat} (debit : Q) (table : NatTable) (i j : Nat) :
    (debitedEntryQ b debit table i j).valid :=
  Q.sub_valid (Q.ofNat_valid _)

private theorem debitedEntryQ_toRat {b : Nat} {debit : Q} (hd : debit.valid)
    (table : NatTable) (i j : Fin b) :
    (debitedEntryQ b debit table i.val j.val).toRat =
      DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.debitedResponse nextFin debit.toRat
        (fun r c => ((table.getD r.val #[]).getD c.val 0 : ℚ)) i j := by
  unfold debitedEntryQ DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.debitedResponse
  rw [Q.sub_toRat (Q.ofNat_valid _) (cycleConductanceQ_valid hd i.val j.val),
    Q.ofNat_toRat, cycleConductanceQ_toRat hd i j]

private theorem debitedRowSumQ_valid (b : Nat) (debit : Q) (table : NatTable) (i k : Nat)
    (acc : Q) (hacc : acc.valid) :
    (debitedRowSumQ b debit table i k acc).valid := by
  unfold debitedRowSumQ
  split
  · exact debitedRowSumQ_valid b debit table i (k + 1) _ (Q.add_valid hacc (debitedEntryQ_valid _ _ _ _))
  · exact hacc
termination_by b - k

private theorem debitedRowSumQ_toRat {b : Nat} {debit : Q} (hd : debit.valid) (table : NatTable)
    (i : Fin b) (k : Nat) (acc : Q) (hacc : acc.valid) :
    (debitedRowSumQ b debit table i.val k acc).toRat =
      acc.toRat + ∑ m : Fin b, if k ≤ m.val then
        DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.debitedResponse nextFin debit.toRat
          (fun r c => ((table.getD r.val #[]).getD c.val 0 : ℚ)) i m else 0 := by
  unfold debitedRowSumQ
  split
  · rename_i hkb
    let fk : Fin b := ⟨k, hkb⟩
    rw [debitedRowSumQ_toRat hd table i (k + 1) _ (Q.add_valid hacc (debitedEntryQ_valid _ _ _ _)),
      Q.add_toRat hacc (debitedEntryQ_valid _ _ _ _),
      debitedEntryQ_toRat hd table i fk,
      sum_fin_split_ge _ k hkb]
    ring
  · rename_i hge
    have h0 : (∑ m : Fin b, if k ≤ m.val then
        DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.debitedResponse nextFin debit.toRat
          (fun r c => ((table.getD r.val #[]).getD c.val 0 : ℚ)) i m else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      have : ¬(k ≤ m.val) := by omega
      simp [this]
    rw [h0, add_zero]
termination_by b - k

private theorem offEntryQ_valid (b : Nat) (q : Q) (hq : q.valid) (i j : Nat) :
    (offEntryQ b q i j).valid := by
  unfold offEntryQ
  apply Q.sub_valid
  split_ifs <;> first | exact hq | exact Q.zero_valid

private theorem offEntryQ_toRat {b : Nat} (scale : Nat) (i j : Fin b) :
    (offEntryQ b (Q.norm (scale : Int) 4) i.val j.val).toRat =
      (if nextFin j = i then (scale : ℚ) / 4 else 0) -
        (if nextFin i = j then (scale : ℚ) / 4 else 0) := by
  unfold offEntryQ nextFin
  have hqs_v : (Q.norm (scale : Int) 4).valid := Q.norm_valid _ _
  have hqs_r : (Q.norm (scale : Int) 4).toRat = (scale : ℚ) / 4 := by
    rw [Q.norm_toRat _ 4 (by decide)]
    simp
  have h1 : (if ((j.val + 1) % b == i.val) = true then Q.norm (scale : Int) 4 else Q.zero).valid := by
    split_ifs <;> first | exact hqs_v | exact Q.zero_valid
  have h2 : (if ((i.val + 1) % b == j.val) = true then Q.norm (scale : Int) 4 else Q.zero).valid := by
    split_ifs <;> first | exact hqs_v | exact Q.zero_valid
  rw [Q.sub_toRat h1 h2]
  have heq1 : ((j.val + 1) % b == i.val) = decide ((⟨(j.val + 1) % b,
      Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ : Fin b) = i) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have heq2 : ((i.val + 1) % b == j.val) = decide ((⟨(i.val + 1) % b,
      Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin b) = j) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  rw [heq1, heq2]
  simp only [decide_eq_true_eq, apply_ite Q.toRat, hqs_r, Q.zero_toRat]

theorem buildResponseMatrixQ_valid (b scale : Nat) (debit : Q) (table : NatTable)
    (prices : Array Q) (hp : qVecValid b prices) :
    qTableValid (b + b) (buildResponseMatrixQ b scale debit table prices) := by
  intro r c
  unfold buildResponseMatrixQ
  simp only [getD_ofFn]
  have hqs_v : (Q.norm (scale : Int) 4).valid := Q.norm_valid _ _
  by_cases hr : r.val < b
  · by_cases hc : c.val < b
    · simp only [hr, hc, ↓reduceIte]
      by_cases hrc : r.val == c.val
      · simp only [hrc, ↓reduceIte]
        apply Q.sub_valid
        apply Q.add_valid
        · rw [getD_ofFn (i := ⟨r.val, hr⟩)]
          exact debitedRowSumQ_valid b debit table r.val 0 Q.zero Q.zero_valid
        · exact hp ⟨r.val, hr⟩
      · simp only [hrc, Bool.false_eq_true, ↓reduceIte]
        exact Q.neg_valid (debitedEntryQ_valid _ _ _ _)
    · simp only [hr, hc, ↓reduceIte]
      exact offEntryQ_valid b _ hqs_v _ _
  · by_cases hc : c.val < b
    · simp only [hr, hc, ↓reduceIte]
      exact offEntryQ_valid b _ hqs_v _ _
    · simp only [hr, hc, ↓reduceIte]
      have hri : r.val - b < b := by omega
      by_cases hrc : (r.val - b) == (c.val - b)
      · simp only [hrc, ↓reduceIte]
        apply Q.sub_valid
        apply Q.add_valid
        · rw [getD_ofFn (i := ⟨r.val - b, hri⟩)]
          exact debitedRowSumQ_valid b debit table (r.val - b) 0 Q.zero Q.zero_valid
        · exact hp ⟨r.val - b, hri⟩
      · simp only [hrc, Bool.false_eq_true, ↓reduceIte]
        exact Q.neg_valid (debitedEntryQ_valid _ _ _ _)

theorem buildResponseMatrixQ_view {b : Nat} (scale : Nat) {debit : Q} (hd : debit.valid)
    (table : NatTable) (prices : Array Q) (hp : qVecValid b prices) :
    qTableView (b + b) (buildResponseMatrixQ b scale debit table prices) =
      DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.responseMatrix nextFin (scale : ℚ) debit.toRat
        (fun i j => ((table.getD i.val #[]).getD j.val 0 : ℚ)) (qVecView b prices) := by
  ext r c
  unfold qTableView buildResponseMatrixQ DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.responseMatrix Energy.Analytic.CircleAnchorArea.responseMatrix
  simp only [getD_ofFn]
  by_cases hr : r.val < b
  · let ri : Fin b := ⟨r.val, hr⟩
    have hreq : r = Fin.castAdd b ri := Fin.ext rfl
    by_cases hc : c.val < b
    · let ci : Fin b := ⟨c.val, hc⟩
      have hceq : c = Fin.castAdd b ci := Fin.ext rfl
      simp only [hr, hc, ↓reduceIte]
      rw [hreq, hceq, Fin.addCases_left, Fin.addCases_left]
      simp only [Fin.val_castAdd]
      by_cases hrc : ri = ci
      · rw [hrc]
        simp only [beq_self_eq_true, ↓reduceIte]
        have hrs_v : (debitedRowSumQ b debit table ci.val 0 Q.zero).valid :=
          debitedRowSumQ_valid b debit table ci.val 0 Q.zero Q.zero_valid
        rw [getD_ofFn (i := ci),
          Q.sub_toRat (Q.add_valid hrs_v (hp ci)) (debitedEntryQ_valid _ _ _ _),
          Q.add_toRat hrs_v (hp ci),
          debitedRowSumQ_toRat hd table ci 0 Q.zero Q.zero_valid,
          debitedEntryQ_toRat hd table ci ci]
        simp [qVecView]
      · have hrcv : (ri.val == ci.val) = false := beq_false_of_ne (fun h => hrc (Fin.ext h))
        simp only [hrcv, Bool.false_eq_true, ↓reduceIte, hrc, zero_sub]
        rw [Q.neg_toRat, debitedEntryQ_toRat hd table ri ci]
    · let ci : Fin b := ⟨c.val - b, by omega⟩
      have hceq : c = Fin.natAdd b ci := Fin.ext (by simp [ci]; omega)
      simp only [hr, hc, ↓reduceIte]
      rw [hreq, hceq, Fin.addCases_left, Fin.addCases_right]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.add_sub_cancel_left]
      exact offEntryQ_toRat scale ri ci
  · let ri : Fin b := ⟨r.val - b, by omega⟩
    have hreq : r = Fin.natAdd b ri := Fin.ext (by simp [ri]; omega)
    by_cases hc : c.val < b
    · let ci : Fin b := ⟨c.val, hc⟩
      have hceq : c = Fin.castAdd b ci := Fin.ext rfl
      simp only [hr, hc, ↓reduceIte]
      rw [hreq, hceq, Fin.addCases_right, Fin.addCases_left]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.add_sub_cancel_left]
      exact offEntryQ_toRat scale ci ri
    · let ci : Fin b := ⟨c.val - b, by omega⟩
      have hceq : c = Fin.natAdd b ci := Fin.ext (by simp [ci]; omega)
      simp only [hr, hc, ↓reduceIte]
      rw [hreq, hceq, Fin.addCases_right, Fin.addCases_right]
      simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]
      by_cases hrc : ri = ci
      · rw [hrc]
        simp only [beq_self_eq_true, ↓reduceIte]
        have hrs_v : (debitedRowSumQ b debit table ci.val 0 Q.zero).valid :=
          debitedRowSumQ_valid b debit table ci.val 0 Q.zero Q.zero_valid
        rw [getD_ofFn (i := ci),
          Q.sub_toRat (Q.add_valid hrs_v (hp ci)) (debitedEntryQ_valid _ _ _ _),
          Q.add_toRat hrs_v (hp ci),
          debitedRowSumQ_toRat hd table ci 0 Q.zero Q.zero_valid,
          debitedEntryQ_toRat hd table ci ci]
        simp [qVecView]
      · have hrcv : (ri.val == ci.val) = false := beq_false_of_ne (fun h => hrc (Fin.ext h))
        simp only [hrcv, Bool.false_eq_true, ↓reduceIte, hrc, zero_sub]
        rw [Q.neg_toRat, debitedEntryQ_toRat hd table ri ci]

end DiskCovering.N23.Lower.Exact.NativeBridge
