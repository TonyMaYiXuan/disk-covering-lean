module

public import DiskCovering.N30.Upper.Polynomial

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.ForcePolynomial

open Upper Upper.Polynomial

def insertHead (t : Term) (ts : Terms) : Terms :=
  if t.1 = 0 then ts else
    match ts with
    | [] => [t]
    | u :: us =>
      if t.2 = u.2 then
        if t.1+u.1 = 0 then us else (t.1+u.1,u.2) :: us
      else t :: u :: us

theorem insertHead_val (z : Root.VectorR) (t : Term) (ts : Terms) :
    evaluate z (insertHead t ts) = evalTerm z t + evaluate z ts := by
  by_cases h : t.1=0
  · simp [insertHead,h,evalTerm]
  · cases ts with
    | nil => simp [insertHead,h,evaluate]
    | cons u us =>
      by_cases hu : t.2=u.2
      · by_cases hc : t.1+u.1=0
        · have hc' : (t.1 : ℝ)+(u.1 : ℝ)=0 := by exact_mod_cast hc
          simp [insertHead, h, hu, hc, evaluate, evalTerm]
          linear_combination -(Root.product z u.2)*hc'
        · simp [insertHead, h, hu, hc, evaluate, evalTerm]
          ring
      · simp [insertHead,h,hu,evaluate]

def coalesce (xs : Terms) : Terms :=
  (xs.mergeSort fun a b => decide (hash a.2 ≤ hash b.2)).foldr insertHead []

theorem list_val (z : Root.VectorR) (ts : Terms) :
    evaluate z ts = (ts.map (evalTerm z)).sum := by
  induction ts with
  | nil => rfl
  | cons x xs ih => simp [evaluate,ih]

theorem coalesce_val (z : Root.VectorR) (xs : Terms) :
    evaluate z (coalesce xs) = evaluate z xs := by
  have fold (ys : Terms) : evaluate z (ys.foldr insertHead []) = evaluate z ys := by
    induction ys with
    | nil => rfl
    | cons u us ih => simp only [List.foldr_cons,insertHead_val,ih,evaluate]
  rw [coalesce,fold,list_val,list_val]
  exact ((List.mergeSort_perm xs _).map _).sum_eq

theorem append_val (z : Root.VectorR) (xs ys : Terms) :
    evaluate z (xs++ys) = evaluate z xs + evaluate z ys := by
  simp only [list_val,List.map_append,List.sum_append]

def times (xs ys : Terms) : Terms := coalesce (xs.flatMap (fun x => timesRow x ys))

theorem times_val (z : Root.VectorR) (xs ys : Terms) :
    evaluate z (times xs ys) = evaluate z xs * evaluate z ys := by
  rw [times,coalesce_val]
  induction xs with
  | nil => simp [evaluate]
  | cons x xs ih => simp only [List.flatMap_cons,append_val,timesRow_sound,ih,evaluate,add_mul]

def expand : Formula → Terms
  | .rat q => if q=0 then [] else [(q,[])]
  | .param i => [(1,[i])]
  | .minus e => negate (expand e)
  | .plus a b => coalesce (expand a ++ expand b)
  | .times a b => times (expand a) (expand b)
  | .recip _ => []

theorem expand_val (z : Root.VectorR) (e : Formula) (hc : isPolynomial e = true) :
    evaluate z (expand e) = e.val z := by
  induction e with
  | rat q => by_cases h : q=0 <;> simp [expand,h,evaluate,evalTerm,Root.product,Formula.val]
  | param i => simp [expand,evaluate,evalTerm,Root.product,Formula.val]
  | minus a ha => exact (negate_sound z _).trans (congrArg Neg.neg (ha hc))
  | plus a b ha hb =>
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hc
    rw [expand,coalesce_val,append_val,ha hu,hb hv,Formula.val]
  | times a b ha hb =>
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hc
    rw [expand,times_val,ha hu,hb hv,Formula.val]
  | recip _ _ => cases hc

def relation (a b : Formula) (p : Root.Coord) : Bool :=
  isPolynomial a && isPolynomial b &&
  (coalesce (expand a ++ negate (times (expand b) (fromSource (Root.Inputs.polys p))))).isEmpty

theorem relation_sound {z : Root.VectorR} (hz : Root.IsRoot z) {a b : Formula}
    {p : Root.Coord} (hc : relation a b p = true) : a.val z = 0 := by
  obtain ⟨h,hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨ha,_⟩ := Bool.and_eq_true_iff.mp h
  have hem := List.isEmpty_iff.mp hc
  have hh := congrArg (evaluate z) hem
  have hroot : Root.evalPoly z (Root.Inputs.polys p) = 0 := congrFun hz.2 p
  simpa only [coalesce_val,append_val,negate_sound,times_val,fromSource_sound,
    hroot,mul_zero,neg_zero,add_zero,expand_val z a ha,evaluate] using hh

end DiskCovering.N30.Lower.Candidate.ForcePolynomial
