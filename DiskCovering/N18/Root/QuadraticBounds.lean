module

public import DiskCovering.N18.Root.System

@[expose] public section

namespace DiskCovering.N18.Root
open scoped BigOperators
noncomputable section

private theorem abs_list_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, |f a| ≤ g a) :
    |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h a (by simp))
      (ih (fun b hb => h b (by simp [hb]))))

namespace Polynomial

def linearAt (p : Polynomial) (c h : Vector) : ℝ :=
  (p.linear.map (fun a => (a.2 : ℝ)*h a.1)).sum +
  (p.quadratic.map (fun a => (a.2.2 : ℝ)*
    (c a.1*h a.2.1+h a.1*c a.2.1))).sum

def remainder (p : Polynomial) (c x y : Vector) : ℝ :=
  (p.quadratic.map (fun a => (a.2.2 : ℝ)*
    ((x a.1-y a.1)*(x a.2.1-c a.2.1) +
      (y a.1-c a.1)*(x a.2.1-y a.2.1)))).sum

/-- The difference formula is exact, so it does not invoke numerical
differentiation or assume differentiability of a black-box evaluator. -/
theorem difference_identity (p : Polynomial) (c x y : Vector) :
    p.eval x-p.eval y = p.linearAt c (x-y)+p.remainder c x y := by
  have hl : (p.linear.map (fun a => (a.2 : ℝ)*x a.1)).sum -
      (p.linear.map (fun a => (a.2 : ℝ)*y a.1)).sum =
      (p.linear.map (fun a => (a.2 : ℝ)*(x a.1-y a.1))).sum := by
    induction p.linear with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons] at *; linarith
  have hq :
      (p.quadratic.map (fun a => (a.2.2 : ℝ)*x a.1*x a.2.1)).sum -
      (p.quadratic.map (fun a => (a.2.2 : ℝ)*y a.1*y a.2.1)).sum =
      (p.quadratic.map (fun a => (a.2.2 : ℝ)*
        (c a.1*(x a.2.1-y a.2.1)+(x a.1-y a.1)*c a.2.1))).sum +
      p.remainder c x y := by
    unfold remainder
    induction p.quadratic with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons] at *
      nlinarith [show (a.2.2 : ℝ)*x a.1*x a.2.1-
          (a.2.2 : ℝ)*y a.1*y a.2.1 =
          (a.2.2 : ℝ)*(c a.1*(x a.2.1-y a.2.1)+
          (x a.1-y a.1)*c a.2.1) + (a.2.2 : ℝ)*
          ((x a.1-y a.1)*(x a.2.1-c a.2.1)+
          (y a.1-c a.1)*(x a.2.1-y a.2.1)) by ring]
  simp only [eval,linearAt,Pi.sub_apply]
  linarith

theorem linearAt_eq_sum_derivative (p : Polynomial) (c h : Vector) :
    p.linearAt c h = ∑ j : Dim, p.derivative c j * h j := by
  have hl :
      (p.linear.map (fun a => (a.2 : ℝ)*h a.1)).sum =
      ∑ j : Dim, (p.linear.map (fun a =>
        if a.1=j then (a.2 : ℝ) else 0)).sum * h j := by
    induction p.linear with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
      rw [← ih]
      simp [ite_mul]
  have hq :
      (p.quadratic.map (fun a => (a.2.2 : ℝ)*
        (c a.1*h a.2.1+h a.1*c a.2.1))).sum =
      ∑ j : Dim, (p.quadratic.map (fun a =>
        (if a.1=j then (a.2.2 : ℝ)*c a.2.1 else 0)+
        (if a.2.1=j then (a.2.2 : ℝ)*c a.1 else 0))).sum * h j := by
    induction p.quadratic with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
      rw [← ih]
      simp only [ite_mul,zero_mul]
      simp
      ring
  simp only [linearAt,derivative,add_mul,Finset.sum_add_distrib]
  rw [hl,hq]

theorem curvature_nonneg (p : Polynomial) : 0 ≤ p.curvature := by
  unfold curvature
  apply mul_nonneg (by norm_num)
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact abs_nonneg _

theorem remainder_bound (p : Polynomial) (c x y : Vector) (r d : ℝ)
    (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hx : ∀ i, |x i-c i| ≤ r) (hy : ∀ i, |y i-c i| ≤ r)
    (hxy : ∀ i, |x i-y i| ≤ d) :
    |p.remainder c x y| ≤ (p.curvature : ℝ)*r*d := by
  have ht (a : Dim × Dim × ℚ) :
      |(a.2.2 : ℝ)*((x a.1-y a.1)*(x a.2.1-c a.2.1)+
        (y a.1-c a.1)*(x a.2.1-y a.2.1))| ≤
      2 * |(a.2.2 : ℝ)| * r*d := by
    rw [abs_mul]
    calc
      _ ≤ |(a.2.2 : ℝ)| *
          (|x a.1-y a.1| * |x a.2.1-c a.2.1| + 
          |y a.1-c a.1| * |x a.2.1-y a.2.1|) := by
        gcongr
        simpa only [abs_mul] using abs_add_le
          ((x a.1-y a.1)*(x a.2.1-c a.2.1))
          ((y a.1-c a.1)*(x a.2.1-y a.2.1))
      _ ≤ |(a.2.2 : ℝ)| * (d*r+r*d) := by
        gcongr
        · exact hxy _
        · exact hx _
        · exact hy _
        · exact hxy _
      _ = _ := by ring
  have hb := abs_list_sum_le p.quadratic _
    (fun a => 2 * |(a.2.2 : ℝ)| * r*d) (fun a _ => ht a)
  change |p.remainder c x y| ≤ _ at hb
  calc
    _ ≤ _ := hb
    _ = (p.curvature : ℝ)*r*d := by
      unfold curvature
      simp only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_list_sum,
        List.map_map,Function.comp_def,Rat.cast_abs]
      rw [List.sum_map_mul_right p.quadratic (fun a => 2 * |(a.2.2 : ℝ)| * r),
        List.sum_map_mul_right p.quadratic (fun a => 2 * |(a.2.2 : ℝ)|),
        List.sum_map_mul_left p.quadratic (fun a => |(a.2.2 : ℝ)|)]

end Polynomial

theorem abs_apply_le_norm (x : Vector) (i : Dim) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

theorem abs_sub_apply_le_norm (x y : Vector) (i : Dim) :
    |x i-y i| ≤ ‖x-y‖ := by
  exact abs_apply_le_norm (x-y) i

def Box (c : Vector) (r : ℝ) : Set Vector :=
  {x | ∀ i, |x i-c i| ≤ r}

theorem box_iff_norm {x c : Vector} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Box c r ↔ ‖x-c‖ ≤ r := by
  simp only [Box,Set.mem_ofPred_eq,pi_norm_le_iff_of_nonneg hr,
    Pi.sub_apply,Real.norm_eq_abs]

theorem box_complete (c : Vector) (r : ℝ) : IsComplete (Box c r) := by
  have hc : IsClosed (Box c r) := by
    have h : IsClosed (⋂ i : Dim, {x : Vector | |x i-c i| ≤ r}) :=
      isClosed_iInter (fun i : Dim =>
        isClosed_le ((continuous_apply i).sub continuous_const).abs continuous_const)
    simpa only [Box,Set.ofPred_forall] using h
  exact hc.isComplete

end
end DiskCovering.N18.Root
