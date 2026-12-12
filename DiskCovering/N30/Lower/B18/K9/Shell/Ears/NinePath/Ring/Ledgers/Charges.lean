module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Metric

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers
open scoped BigOperators

structure Term where
  key : ℕ×ℕ
  cents : ℤ

def foldSum {α β : Type} [AddMonoid β] (s : List α) (f : α→β):β:=(s.map f).sum
noncomputable def cost (side : ℕ×ℕ→ℝ) (t : Term):=rate t.cents*side t.key

def scan (key : ℕ×ℕ) (v : ℤ) : List Term→Bool
  | []=>decide (v=0)
  | t::ts=>if key=t.key then scan key (v+t.cents) ts else decide (v=0) && scan t.key t.cents ts

def order (a b : Term):Bool:=decide (a.key.1<b.key.1 ∨ (a.key.1=b.key.1 ∧ a.key.2≤b.key.2))
def balanced (s : List Term):Bool:=scan (0,0) 0 (s.mergeSort order)

private theorem scan_sound (v : ℕ×ℕ→ℝ) (s : List Term) (key : ℕ×ℕ) (c : ℤ) (ok : scan key c s=true) :
    rate c*v key+foldSum s (cost v)=0:=by
  induction s generalizing key c with
  | nil=>
    have eq : c=0:=of_decide_eq_true ok
    simp [eq,rate,foldSum]
  | cons t s ih=>
    dsimp only [scan] at ok
    by_cases e : key=t.key
    · rw [ite_eq_left e] at ok
      have tail:=ih key (c+t.cents) ok
      simp only [foldSum,List.map_cons,List.sum_cons,cost]
      dsimp only [rate,foldSum] at tail ⊢
      rw [Int.cast_add, e] at tail
      rw [e]
      linarith only [tail]
    · rw [ite_eq_right e] at ok
      obtain ⟨z,rest⟩:=Bool.and_eq_true_iff.mp ok
      have eq : c=0:=of_decide_eq_true z
      simpa only [eq,rate,Int.cast_zero,zero_div,zero_mul,zero_add,foldSum,List.map_cons,List.sum_cons,cost] using ih t.key t.cents rest

theorem balance_sound (s : List Term) (v : ℕ×ℕ→ℝ) (ok : balanced s=true) : foldSum s (cost v)=0:=by
  have eq:=((List.mergeSort_perm s order).map (cost v)).sum_eq
  have zero:=scan_sound v (s.mergeSort order) (0,0) 0 ok
  simpa only [foldSum,eq,rate,Int.cast_zero,zero_div,zero_mul,zero_add] using zero

theorem add_sum {α β : Type} [AddCommMonoid β] (s : List α) (a b : α→β) :
    foldSum s (fun i=>a i+b i)=foldSum s a+foldSum s b:=by
  induction s with
  | nil=>simp [foldSum]
  | cons x s h=>simp only [foldSum,List.map_cons,List.sum_cons] at h ⊢;rw [h];ac_rfl

theorem bounded_sum {α : Type} (s : List α) (a b : α→ℝ) (h : ∀x∈s,a x≤b x) : foldSum s a≤foldSum s b:=by
  induction s with
  | nil=>simp [foldSum]
  | cons x s ih=>
    exact add_le_add (h x List.mem_cons_self) (ih (fun i hi=>h i (List.mem_cons_of_mem _ hi)))

theorem mapped_sum {α β : Type} [DecidableEq β] {F : Finset β} (s : List α) (key : α→β)
    (scope : (s.map key).Nodup ∧ (s.map key).toFinset=F) (a : β→ℝ) :
    foldSum s (fun i=>a (key i))=∑v∈F,a v:=by
  rw [←scope.2,List.sum_toFinset _ scope.1]
  simp only [foldSum,List.map_map,Function.comp_def]

theorem fare_sum {α : Type} (s : List α) (f : α→ℤ) :
    foldSum s (fun x=>(f x:ℝ)/1000000)=((foldSum s f : ℤ):ℝ)/1000000:=by
  induction s with
  | nil=>simp [foldSum]
  | cons x s h=>
    simp only [foldSum,List.map_cons,List.sum_cons,Int.cast_add,add_div] at h ⊢
    rw [h]

theorem flat_sum {α : Type} (s : List α) (fee : α→List Term) (v : ℕ×ℕ→ℝ) :
    foldSum (s.flatMap fee) (cost v)=foldSum s (fun x=>foldSum (fee x) (cost v)):=by
  induction s with
  | nil=>rfl
  | cons t s h=>simp only [foldSum,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at h ⊢;rw [h]

end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers
