module

public import DiskCovering.N18.Root.Geometry
meta import DiskCovering.N18.Root.Geometry

@[expose] public section

/-! Evaluation bridges for the actual KKT equations. The algebraic source
and its geometric consumers use the same `Root.vector` throughout. -/

namespace DiskCovering.N18.Root
open scoped BigOperators

namespace Polynomial

theorem multiplierDerivative_eval (p : Polynomial) (j m : Dim) (z : Vector) :
    (p.multiplierDerivative j m).eval z = z m*p.derivative z j := by
  have hl :
      (((p.linear.filter (fun a => a.1 == j)).map (fun a => (m,a.2))).map
        (fun a => (a.2 : ℝ)*z a.1)).sum =
      z m*(p.linear.map (fun a => if a.1=j then (a.2 : ℝ) else 0)).sum := by
    induction p.linear with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_map] at ih
      by_cases ha : a.1=j
      · simp [ha,ih]
        ring
      · simp [ha,ih]
  have hq :
      ((p.quadratic.flatMap (fun a =>
        (if a.1=j then [(m,a.2.1,a.2.2)] else []) ++
        (if a.2.1=j then [(m,a.1,a.2.2)] else []))).map
          (fun a => (a.2.2 : ℝ)*z a.1*z a.2.1)).sum =
      z m*(p.quadratic.map (fun a =>
        (if a.1=j then (a.2.2 : ℝ)*z a.2.1 else 0)+
        (if a.2.1=j then (a.2.2 : ℝ)*z a.1 else 0))).sum := by
    induction p.quadratic with
    | nil => simp
    | cons a l ih =>
      by_cases h1 : a.1=j <;> by_cases h2 : a.2.1=j
      all_goals
        simp [h1, h2, List.flatMap_cons, ih]
      all_goals ring
  simp only [multiplierDerivative,eval,derivative,Rat.cast_zero,zero_add]
  rw [hl,hq]
  ring

theorem foldl_add_eval {α : Type*} (l : List α) (f : α → Polynomial)
    (a : Polynomial) (z : Vector) :
    (l.foldl (fun p i => p.add (f i)) a).eval z =
      a.eval z+(l.map (fun i => (f i).eval z)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    rw [ih,eval_add]
    ring

end Polynomial

theorem stationarity_eval (j : Fin 91) (z : Vector) :
    (stationarity j).eval z =
      (if j.val=90 then 1 else 0)+
      ∑ i : Fin 83, z ⟨91+i.val,by omega⟩ *
        (constraint i).derivative z ⟨j.val,by omega⟩ := by
  unfold stationarity
  rw [Polynomial.foldl_add_eval]
  simp only [Polynomial.multiplierDerivative_eval]
  simp only [Polynomial.eval,List.map_nil,List.sum_nil,add_zero]
  have hn : (List.finRange 83).Nodup := by decide +kernel
  have hu : (List.finRange 83).toFinset = Finset.univ := by decide +kernel
  rw [← List.sum_toFinset _ hn,hu]
  simp only [apply_ite,Rat.cast_one,Rat.cast_zero]

theorem stationarity_zero (j : Fin 91) : (stationarity j).eval vector = 0 := by
  have h := congrFun F_zero ⟨83+j.val,by omega⟩
  have hn : ¬83+j.val<83 := by omega
  simpa [F,system,hn] using h

/-- Coordinate `j=90` is the weight-normalization equation; the first 90
coordinates are the coordinatewise balance equations. -/
theorem weighted_stationarity (j : Fin 91) :
    (if j.val=90 then 1 else 0)+
      ∑ i : Fin 83, vector ⟨91+i.val,by omega⟩ *
        (constraint i).derivative vector ⟨j.val,by omega⟩ = 0 := by
  rw [← stationarity_eval]
  exact stationarity_zero j

theorem geometric_coordinate_stationarity (j : Fin 90) :
    (∑ i : Fin 83, vector ⟨91+i.val,by omega⟩ *
      (constraint i).derivative vector ⟨j.val,by omega⟩) = 0 := by
  have h := weighted_stationarity ⟨j.val,by omega⟩
  have hj : j.val ≠ 90 := by omega
  simpa [hj] using h

/-- A finite symbolic check: the radius variable does not occur in any
quadratic constraint term, and its linear coefficient is exactly -1 for
the 72 rods and 0 for the 11 unit-anchor constraints. -/
def radiusDerivativeCheck : Bool :=
  (List.finRange 83).all (fun i =>
    (constraint i).quadratic.all (fun a => decide
      (a.1 ≠ radiusIndex ∧ a.2.1 ≠ radiusIndex)) &&
    decide (((constraint i).linear.map (fun a =>
      if a.1=radiusIndex then a.2 else 0)).sum =
        if i.val<72 then (-1 : ℚ) else 0))

theorem radiusDerivative_check : radiusDerivativeCheck = true := by native_decide

theorem constraint_radius_derivative (i : Fin 83) (z : Vector) :
    (constraint i).derivative z radiusIndex = if i.val<72 then (-1 : ℝ) else 0 := by
  have h := radiusDerivative_check
  simp only [radiusDerivativeCheck,List.all_eq_true,List.mem_finRange,
    true_implies,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hq,hl⟩ := h i
  have hz : ((constraint i).quadratic.map (fun a =>
      (if a.1=radiusIndex then (a.2.2 : ℝ)*z a.2.1 else 0)+
      (if a.2.1=radiusIndex then (a.2.2 : ℝ)*z a.1 else 0))).sum = 0 := by
    apply List.sum_eq_zero
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    simp [(hq a ha).1,(hq a ha).2]
  unfold Polynomial.derivative
  rw [hz,add_zero]
  have hcast := congrArg (fun q : ℚ => (q : ℝ)) hl
  simpa only [Rat.cast_list_sum,List.map_map,Function.comp_def,
    apply_ite,Rat.cast_neg,Rat.cast_one,Rat.cast_zero] using hcast

theorem weight_sum : (∑ i : Fin 72, weight i) = 1 := by
  have h := weighted_stationarity 90
  simp only [show (90 : Fin 91).val=90 by rfl,ite_true] at h
  have hd (i : Fin 83) :
      (constraint i).derivative vector (⟨90,by omega⟩ : Dim) =
        if i.val<72 then (-1 : ℝ) else 0 := constraint_radius_derivative i vector
  simp_rw [hd] at h
  have hs : (∑ i : Fin 83, vector ⟨91+i.val,by omega⟩ *
      (if i.val<72 then (-1 : ℝ) else 0)) = -(∑ i : Fin 72, weight i) := by
    rw [Fin.sum_univ_add (a := 72) (b := 11)]
    have hleft (i : Fin 72) : i.val<72 := i.isLt
    have hright (i : Fin 11) : ¬72+i.val<72 := by omega
    simp [Fin.castAdd,Fin.natAdd,hleft,hright,weight,Finset.sum_neg_distrib]
  rw [hs] at h
  linarith

end DiskCovering.N18.Root
