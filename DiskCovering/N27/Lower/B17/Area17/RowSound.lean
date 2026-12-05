module

public import DiskCovering.N27.Lower.B17.Area17.Rows

@[expose] public section

namespace DiskCovering.N27.Classification.Area17

open Area IntegerGram Area.Hermitian

noncomputable section

theorem flatten_value {α : Type} (xs : List α) (f : α → Form 160) (z : Fin 80 → Point) :
    value (xs.flatMap f) (Physical.coords z) = (xs.map fun x => value (f x) (Physical.coords z)).sum := by
  induction xs with
  | nil => simp [value]
  | cons a t ih => simp only [List.flatMap_cons,value_append,List.map_cons,List.sum_cons,ih]

private theorem coords_castAdd (z : Fin 80 → Point) (i : Fin 80) :
    Physical.coords z (Fin.castAdd 80 i) = (z i).1 := Fin.addCases_left i

private theorem coords_natAdd (z : Fin 80 → Point) (i : Fin 80) :
    Physical.coords z (Fin.natAdd 80 i) = (z i).2 := Fin.addCases_right i

theorem single (i : Fin 80) (z : Fin 80 → Point) :
    value (unitForm i) (Physical.coords z) = sqNorm (z i) := by
  simp only [unitForm,value_append,value_outer,linear,Physical.vx,Physical.vy,
    coords_castAdd,coords_natAdd,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sqNorm]
  push_cast
  ring

theorem distance (e : Edge) (z : Fin 80 → Point) :
    value (distForm e) (Physical.coords z) = sqDist (z e.1) (z e.2) := by
  simp only [distForm,value_append,value_outer,linear,Physical.dx,Physical.dy,
    coords_castAdd,coords_natAdd,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sqDist]
  push_cast
  ring

private theorem turn (e : Edge) (z : Fin 80 → Point) :
    value (Physical.turn e) (Physical.coords z) = 2*cross (z e.1) (z e.2) := by
  simp only [Physical.turn,value_append,value_outer,value_scale,linear,
    Physical.vx,Physical.vy,coords_castAdd,coords_natAdd,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cross]
  push_cast
  ring

theorem turns (edges : List Edge) (z : Fin 80 → Point) :
    value (edges.flatMap Physical.turn) (Physical.coords z) = 2*Physical.twiceArea edges z := by
  induction edges with
  | nil => simp [value,Physical.twiceArea]
  | cons e t ih => simp only [List.flatMap_cons,value_append,turn,ih,Physical.twiceArea,
      List.map_cons,List.sum_cons,mul_add]

private theorem cost_bound {s : Shape} {r : ℝ} {z : Fin 80 → Point} (m : Model s z r)
    (a : Charge) (h : a.ok s = true) :
    value (a.form s) (Physical.coords z) ≤ (a.constant : ℝ)+(a.budget s : ℝ)*r^2 := by
  cases a with
  | anchor i w =>
    have hi : i<17 := of_decide_eq_true h
    simp [Charge.form,Charge.constant,Charge.budget,value_scale,single,m.unit i (List.mem_range.mpr hi)]
  | tie x y w =>
    have hx : (x,y) ∈ s.equalities := of_decide_eq_true h
    simp [Charge.form,Charge.constant,Charge.budget,value_scale,value_append,distance,m.tied _ hx]
  | radial i a w =>
    obtain ⟨hlo,hhi,coef⟩ := (of_decide_eq_true h :
      17 ≤ i ∧ i<34+s.word.length ∧ (a : ℚ) ≤ w*(1-(if i<34 then 1 else 3)*upperRadiusQ)^2)
    have lower := m.radial i hlo hhi
    have scale := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg w : (0:ℝ)≤w)
    have cash : (a : ℝ) ≤ w*(1-(if i<34 then 1 else 3)*upperRadius)^2 := by
      by_cases h : i<34 <;> simp only [h,ite_true,ite_false,upperRadius] at coef ⊢ <;>
        exact_mod_cast coef
    simp only [Charge.form,Charge.constant,Charge.budget,value_append,value_scale,single,
      m.unit 0 (by decide),Rat.cast_zero,Int.cast_neg,Int.cast_natCast,zero_mul,
      zero_add,mul_one]
    linarith only [cash,scale]
  | sector j w =>
    have mem : j∈s.sectors := of_decide_eq_true h
    have h := mul_le_mul_of_nonneg_left (m.sector j mem) (Nat.cast_nonneg w : (0:ℝ)≤w)
    simp only [Charge.form,Charge.constant,Charge.budget,value_scale,turns]
    push_cast
    linarith only [h]
  | shell w =>
    have h := mul_le_mul_of_nonneg_left m.shell (Nat.cast_nonneg w : (0:ℝ)≤w)
    simp only [Charge.form,Charge.constant,Charge.budget,value_scale,turns]
    push_cast
    linarith only [h]
  | lower w =>
    have h := mul_le_mul_of_nonneg_left m.lower (Nat.cast_nonneg w : (0:ℝ)≤w)
    simp only [Charge.form,Charge.constant,Charge.budget,value_scale,turns]
    push_cast
    linarith only [h]

private theorem all_costs {p : Shape} {z : Fin 80 → Point} {r : ℝ} (m : Model p z r)
    (xs : List Charge) (h : xs.all (Charge.ok p) = true) :
    value (xs.flatMap (Charge.form p)) (Physical.coords z) ≤
      ((xs.map Charge.constant).sum : ℚ) + (((xs.map (Charge.budget p)).sum : ℚ) : ℝ)*r^2 := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    have ha := List.all_eq_true.mp h x (by simp)
    have ht := List.all_eq_true.mpr (fun a ha => List.all_eq_true.mp h a (List.mem_cons_of_mem _ ha))
    have next := cost_bound m x ha
    have rest := ih ht
    simp only [List.flatMap_cons,value_append,List.map_cons,List.sum_cons,Rat.cast_add,add_mul]
    linarith only [next,rest]

private theorem weighted_pay (xs : List (Incidence 80)) (p : Priced) (r : ℝ) :
    (xs.map (fun e => (e.weight : ℝ)*(p.pay e.id*r^2))).sum =
    (((xs.map (fun e => (e.weight*p.pay e.id : ℚ))).sum : ℚ) : ℝ)*r^2 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Rat.cast_add,Rat.cast_mul,
      Rat.cast_natCast,add_mul,mul_assoc]

theorem row_with_extra (p : Priced) (s : System 80) (h : HermitianRows.Valid s) (a : Form 160) (b : ℚ)
    (hc : p.CheapExtra s a b) (z : Fin 80 → Point) (r : ℝ) (hr : 0≤r) (hu : r≤upperRadius)
    (m : Model p.shape z r) (hextra : value a (Physical.coords z)≤(b : ℝ)*r^2) : False := by
  obtain ⟨charges,ports,algebra,budget,strict⟩ := hc
  have pay (e : Incidence 80) (he : e∈s.lengths) : e.cost z ≤ (p.pay e.id : ℝ)*r^2 := by
    have matchRow := List.all_eq_true.mp ports e he
    cases found : p.shape.main[e.id]? with
    | none => simp [found] at matchRow
    | some a =>
      have fits' : e.nodes = values a.1 ∨ e.nodes=(values a.1).reverse :=
        of_decide_eq_true (show fits e.nodes a.1 = true by simpa [found] using matchRow)
      obtain ⟨hi,hval⟩ := List.getElem?_eq_some_iff.mp found
      have hm : a∈p.shape.main := hval ▸ List.getElem_mem hi
      have eqv : e.cost z = sqDist (z a.1.1) (z a.1.2) := by
        obtain hh|hh := fits' <;> simp [Incidence.cost,hh,values,linear,sqDist] <;> ring
      simpa only [eqv,Priced.pay,found,Option.map_some,Option.getD_some] using
        (m.lengths a hm : sqDist (z a.1.1) (z a.1.2) ≤ _)
  have H := h z (fun i => (p.pay i : ℝ)*r^2) pay
  rw [weighted_pay] at H
  have compare := IntegerGram.check_sound _ _ _ algebra (Physical.coords z)
  rw [value_append,value_append,value_scale,flatten_value s.atoms] at compare
  simp only [atom_value,Int.cast_neg,Int.cast_one,neg_one_mul] at compare
  have bounds := all_costs m p.charges charges
  let total : ℚ := (p.charges.map (Charge.budget p.shape)).sum + b +
    (s.lengths.map fun e => (e.weight*p.pay e.id : ℚ)).sum
  have b0 : (0:ℝ) ≤ total := by dsimp [total]; exact_mod_cast budget
  have top : ((p.charges.map Charge.constant).sum : ℚ)+(total : ℝ)*upperRadius^2 < 0 := by
    unfold upperRadius
    dsimp [total]
    exact_mod_cast strict
  have monotone := mul_le_mul_of_nonneg_left
    (show r^2≤upperRadius^2 from pow_le_pow_left₀ hr hu 2) b0
  dsimp only [total] at top monotone
  simp only [Rat.cast_add] at top monotone
  linarith only [H,compare,bounds,hextra,top,monotone]

theorem row_excludes (p : Priced) (s : System 80) (h : HermitianRows.Valid s) (hc : p.Cheap s) :
    Refuted p.shape := by
  intro z r hr hu m
  exact row_with_extra p s h [] 0 hc z r hr hu m (by simp [value])

end
end DiskCovering.N27.Classification.Area17
