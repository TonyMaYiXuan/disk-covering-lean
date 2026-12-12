module

public import DiskCovering.Energy.Graph.IntegerGram

@[expose] public section

namespace DiskCovering.Energy.Graph.IntegerGram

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
  obtain ⟨hp,hc⟩ := Bool.and_eq_true_iff.mp h
  have hp' : (0 : ℝ) < scaleSq := by exact_mod_cast (of_decide_eq_true hp : 0 < scaleSq)
  let r := slack scaleSq s cols
  have hh : (∀ i j : Fin d, coefficient r i j = coefficient r j i) ∧
      ∀ i, (∑ j, if i=j then 0 else |coefficient r i j|) ≤ coefficient r i i := by
    simpa only [table_read] using (of_decide_eq_true hc)
  have hq := real_dd_nonneg (fun i j => (coefficient r i j : ℝ))
    (fun i j => by exact_mod_cast hh.1 i j) (fun i => by exact_mod_cast hh.2 i) x
  rw [value_eq_quad] at hq
  change 0 ≤ value (scale scaleSq s ++ _) x at hq
  rw [value_append, value_scale] at hq
  have hs := value_squares cols x
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (scaleSq : ℝ)*value s x) hp'

end
end DiskCovering.Energy.Graph.IntegerGram
