module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansProduct

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans
open Fan.B17Unit22.FanProduct
open scoped Classical

theorem quote_order (L:List Bool) (a b:Bin):value (Baseline.quote L) a b≤value (quote L) a b:=by
  change value (quoteFor false L) a b ≤ value (quoteFor true L) a b
  rw [quote_eq,quote_eq,quote_value,quote_value]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  exact le_max_left _ _

private def Rel (A B:Matrix 63):Prop:=∀ i j:Bin,value A i j≤value B i j
private theorem meet_mono (f g:Bin→ℤ) (h:∀ i,f i≤g i):meet f≤meet g:=
  le_meet g (meet f) (fun k=>(meet_le f k).trans (h k))
private theorem compose_mono {a b c d:Matrix 63} (l:Rel a b) (r:Rel c d):Rel (compose a c) (compose b d):=by
  intro i j
  change ((Vector.ofFn fun x => Vector.ofFn fun y => meet (fun k => value a x k+value c k y))[i.val])[j.val] ≤
    ((Vector.ofFn fun x => Vector.ofFn fun y => meet (fun k => value b x k+value d k y))[i.val])[j.val]
  simp only [Vector.getElem_ofFn]
  exact meet_mono _ _ (fun k=>add_le_add (l i k) (r k j))
theorem lap_order (w:List ℤ):Baseline.lap w≤lap w:=by
  let f:=fun j:Shell=>Baseline.quote (flags w j)
  let g:=fun j:Shell=>quote (flags w j)
  have order (j:Shell):Rel (f j) (g j):=quote_order _
  have chain (L:List Shell) (j:Shell):Rel (accumulate (f j) (L.map f)) (accumulate (g j) (L.map g)):=by
    induction L generalizing j with
    | nil=>exact order j
    | cons k ks ih=>exact compose_mono (order j) (ih k)
  unfold Baseline.lap lap lapFor
  cases h:groups w with
  | nil=>rfl
  | cons j js=>
    change meet (fun k => value (accumulate (f j) (js.map f)) k k) ≤
      meet (fun k => value (accumulate (g j) (js.map g)) k k)
    exact meet_mono _ _ (fun k=>chain js j k k)

theorem Baseline.to_blocked (k:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.Cell) (w:List ℤ) (h:Baseline.blocked k w=true):blockedFor true k w=true:=by
  change blockedFor false k w = true at h
  unfold blockedFor at h ⊢
  cases hit:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.find k with
  | none=>simp [hit] at h
  | some t=>
    simp only [hit] at h ⊢
    obtain ⟨booked,bound⟩:=Bool.and_eq_true_iff.mp h
    refine Bool.and_eq_true_iff.mpr ⟨booked,decide_eq_true ?_⟩
    have rhs:(lapFor false w:ℚ)≤(lapFor true w:ℚ):=by exact_mod_cast lap_order w
    exact (of_decide_eq_true bound).trans_le
      (add_le_add (le_refl _) (div_le_div_of_nonneg_right rhs (by norm_num [unit])))
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans
