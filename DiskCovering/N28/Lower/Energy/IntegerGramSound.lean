module

public import DiskCovering.N28.Lower.Energy.IntegerGram

@[expose] public section

namespace DiskCovering.N28.Lower.Energy.Area.IntegerGram

open scoped BigOperators
open DiskCovering.Energy.Graph.RationalGramRemainder

private theorem address_lt {d : Nat} (p : Fin d × Fin d) : address p < d*d := by
  calc
    p.1.val*d + p.2.val < p.1.val*d + d := Nat.add_lt_add_left p.2.isLt _
    _ = (p.1.val+1)*d := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ d*d := Nat.mul_le_mul_right d p.1.isLt

private theorem address_inj {d : Nat} (a b : Fin d × Fin d) :
    address a = address b ↔ a = b := by
  constructor
  · intro eq
    have hm := congrArg (fun k => k % d) eq
    have hlast : a.2.val = b.2.val := by
      simpa [address, Nat.add_mod, Nat.mod_eq_of_lt a.2.isLt,
        Nat.mod_eq_of_lt b.2.isLt] using hm
    have hfirst : a.1.val*d = b.1.val*d := by
      unfold address at eq
      omega
    have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) a.1.isLt
    have hhead : a.1.val = b.1.val := by
      rcases lt_trichotomy a.1.val b.1.val with h | h | h
      · exact False.elim ((Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right h hd)) hfirst)
      · exact h
      · exact False.elim ((Nat.ne_of_gt (Nat.mul_lt_mul_of_pos_right h hd)) hfirst)
    exact Prod.ext (Fin.ext hhead) (Fin.ext hlast)
  · rintro rfl
    rfl

def coefficient {d : Nat} (s : Form d) (i j : Fin d) : Int :=
  (s.map fun t => if t.1 = (i,j) then t.2 else 0).sum

theorem table_read {d : Nat} (s : Form d) (i j : Fin d) :
    (table s).getD (address (i,j)) 0 = coefficient s i j := by
  rw [table, Exact.Matrix.SparseAccum.sparseFold_read _ _ _ (by simpa using address_lt (i,j))]
  have hz : (Array.replicate (d*d) (0 : Int)).getD (address (i,j)) 0 = 0 := by
    simp [Array.getD_eq_getD_getElem?, address_lt (i,j)]
  rw [hz, zero_add]
  simp only [coefficient, Exact.Matrix.SparseAccum.sparseProjection, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [address_inj]

private theorem mark_sum_pos {d : Nat} (indices : List (Fin d)) (i : Fin d)
    (hi : i ∈ indices) :
    0 < Exact.Matrix.SparseAccum.sparseProjection (indices.map (fun j => (j.val, 1))) i.val := by
  simp only [Exact.Matrix.SparseAccum.sparseProjection, List.map_map, Function.comp_def]
  have nonneg (js : List (Fin d)) :
      0 ≤ (js.map fun j => if j.val = i.val then (1 : Int) else 0).sum :=
    List.sum_nonneg (by
      intro k hk
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
      split <;> omega)
  induction indices with
  | nil => simp at hi
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · simpa using (show (0 : Int) < 1 + _ by have := nonneg js; omega)
    · have hp := ih h
      split <;> omega

private theorem mem_active {d : Nat} {s : Form d} {cols : List (Vector d)} {i : Fin d}
    (h : i ∈ sourceIndices s cols) : i ∈ activeIndices s cols := by
  rw [activeIndices, List.mem_filter]
  refine ⟨List.mem_finRange i, ?_⟩
  apply decide_eq_true
  rw [Exact.Matrix.SparseAccum.sparseFold_read _ _ _ (by simp)]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, i.isLt, ↓reduceIte,
    Option.getD_some, zero_add]
  exact mark_sum_pos _ i h

private theorem slack_endpoints {d : Nat} (scaleSq : Int) (s : Form d) (cols : List (Vector d))
    {t : Monomial d} (ht : t ∈ slack scaleSq s cols) :
    t.1.1 ∈ sourceIndices s cols ∧ t.1.2 ∈ sourceIndices s cols := by
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, hu, by simp⟩),
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, hu, by simp⟩)⟩
  · obtain ⟨v, hv, ht⟩ := List.mem_flatMap.mp h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
    have included {k : Entry d} (hk : k ∈ v) : k.1 ∈ sourceIndices s cols :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨k, hk, rfl⟩⟩)
    exact ⟨included ha, included hb⟩

private theorem inactive_entry {d : Nat} (scaleSq : Int) (s : Form d) (cols : List (Vector d))
    (i j : Fin d) (h : i ∉ activeIndices s cols ∨ j ∉ activeIndices s cols) :
    entry (table (slack scaleSq s cols)) i j = 0 := by
  rw [entry, table_read, coefficient]
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  have uneq : t.1 ≠ (i,j) := by
    intro he
    have ends := slack_endpoints _ _ _ ht
    rw [he] at ends
    exact h.elim (fun hn => hn (mem_active ends.1)) (fun hn => hn (mem_active ends.2))
  simp [uneq]

private theorem checkConditions_iff {d : Nat} (active : List (Fin d)) (a : Array Int)
    (hn : active.Nodup) (hz : ∀ i j : Fin d, i ∉ active ∨ j ∉ active → entry a i j = 0) :
    checkConditions active a = true ↔ Conditions d a := by
  rw [checkConditions, List.all_eq_true]
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, Conditions]
  have row_sum (i : Fin d) :
      (active.map fun j => if i = j then 0 else |entry a i j|).sum =
        ∑ j : Fin d, if i = j then 0 else |entry a i j| := by
    rw [← List.sum_toFinset _ hn]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    rw [hz i j (Or.inr (fun h => hj (List.mem_toFinset.mpr h)))]
    simp
  constructor
  · intro h
    constructor
    · intro i j
      by_cases hi : i ∈ active
      · by_cases hj : j ∈ active
        · exact (h i hi).1 j hj
        · rw [hz i j (Or.inr hj), hz j i (Or.inl hj)]
      · rw [hz i j (Or.inl hi), hz j i (Or.inr hi)]
    · intro i
      by_cases hi : i ∈ active
      · rw [← row_sum]
        exact (h i hi).2
      · simp [fun j => hz i j (Or.inl hi)]
  · rintro ⟨hsym, hdd⟩ i _
    rw [row_sum]
    exact ⟨fun j _ => hsym i j, hdd i⟩

/-- The sparse scan accepts exactly the original symmetry and diagonal-dominance conditions. -/
theorem check_iff {d : Nat} (scaleSq : Int) (s : Form d) (cols : List (Vector d)) :
    check scaleSq s cols = true ↔ 0 < scaleSq ∧ Conditions d (table (slack scaleSq s cols)) := by
  have hn : (activeIndices s cols).Nodup := (List.nodup_finRange d).filter _
  rw [check, Bool.and_eq_true, decide_eq_true_eq,
    checkConditions_iff _ _ hn (inactive_entry scaleSq s cols)]

noncomputable section

def value {d : Nat} (s : Form d) (x : Fin d → ℝ) : ℝ :=
  (s.map fun t => (t.2 : ℝ)*x t.1.1*x t.1.2).sum

def linear {d : Nat} (v : Vector d) (x : Fin d → ℝ) : ℝ :=
  (v.map fun t => (t.2 : ℝ)*x t.1).sum

theorem value_append {d : Nat} (s t : Form d) (x : Fin d → ℝ) :
    value (s++t) x = value s x + value t x := by simp [value]

theorem value_scale {d : Nat} (a : Int) (s : Form d) (x : Fin d → ℝ) :
    value (scale a s) x = (a : ℝ)*value s x := by
  induction s with
  | nil => simp [scale,value]
  | cons t ts ih =>
    change ((a*t.2 : Int) : ℝ)*x t.1.1*x t.1.2 + value (scale a ts) x =
      (a : ℝ)*((t.2 : ℝ)*x t.1.1*x t.1.2 + value ts x)
    rw [ih, Int.cast_mul]
    ring

private theorem value_outer_row {d : Nat} (u : Entry d) (b : Vector d) (x : Fin d → ℝ) :
    value (b.map fun v => ((u.1,v.1),u.2*v.2)) x = (u.2 : ℝ)*x u.1*linear b x := by
  induction b with
  | nil => simp [value,linear]
  | cons v vs ih =>
    change ((u.2*v.2 : Int) : ℝ)*x u.1*x v.1 + value (vs.map fun v => ((u.1,v.1),u.2*v.2)) x =
      (u.2 : ℝ)*x u.1*((v.2 : ℝ)*x v.1 + linear vs x)
    rw [ih, Int.cast_mul]
    ring

theorem value_outer {d : Nat} (a b : Vector d) (x : Fin d → ℝ) :
    value (outer a b) x = linear a x * linear b x := by
  induction a with
  | nil => simp [outer,value,linear]
  | cons u us ih =>
    change value ((_ ++ outer us b) : Form d) x = ((u.2 : ℝ)*x u.1+linear us x)*linear b x
    rw [value_append, value_outer_row, ih]
    ring

private theorem value_squares {d : Nat} (cols : List (Vector d)) (x : Fin d → ℝ) :
    value (cols.flatMap fun v => scale (-1) (outer v v)) x ≤ 0 := by
  induction cols with
  | nil => simp [value]
  | cons v vs ih =>
    rw [List.flatMap_cons, value_append, value_scale, value_outer]
    norm_num only [Int.cast_neg, Int.cast_one] 
    nlinarith [sq_nonneg (linear v x)]

theorem value_eq_quad {d : Nat} (s : Form d) (x : Fin d → ℝ) :
    realQuad (fun i j => (coefficient s i j : ℝ)) x = value s x := by
  induction s with
  | nil => simp [realQuad, coefficient, value]
  | cons a s ih =>
    rcases a with ⟨⟨u,v⟩,w⟩
    have hc (i j : Fin d) : coefficient (((u,v),w)::s) i j =
        (if u=i then if v=j then w else 0 else 0) + coefficient s i j := by
      by_cases hu : u=i <;> by_cases hv : v=j <;> simp [coefficient, hu, hv]
    simp only [realQuad, hc, Int.cast_add, add_mul, Finset.sum_add_distrib]
    change _ + realQuad (fun i j => (coefficient s i j : ℝ)) x = _
    rw [ih]
    simp [value, ite_mul, apply_ite]

theorem check_sound {d : Nat} (scaleSq : Int) (s : Form d) (cols : List (Vector d))
    (h : check scaleSq s cols = true) (x : Fin d → ℝ) : 0 ≤ value s x := by
  obtain ⟨hp,hc⟩ := (check_iff scaleSq s cols).mp h
  have hp' : (0 : ℝ) < scaleSq := by exact_mod_cast hp
  let r := slack scaleSq s cols
  have hh : (∀ i j : Fin d, coefficient r i j = coefficient r j i) ∧
      ∀ i, (∑ j, if i=j then 0 else |coefficient r i j|) ≤ coefficient r i i := by
    simpa only [Conditions, entry, table_read] using hc
  have hq := real_dd_nonneg (fun i j => (coefficient r i j : ℝ))
    (fun i j => by exact_mod_cast hh.1 i j) (fun i => by exact_mod_cast hh.2 i) x
  rw [value_eq_quad] at hq
  change 0 ≤ value (scale scaleSq s ++ _) x at hq
  rw [value_append, value_scale] at hq
  have hs := value_squares cols x
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (scaleSq : ℝ)*value s x) hp'

end
end DiskCovering.N28.Lower.Energy.Area.IntegerGram
