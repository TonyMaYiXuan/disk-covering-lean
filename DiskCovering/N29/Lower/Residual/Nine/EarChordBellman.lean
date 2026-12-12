module

public import DiskCovering.N29.Lower.Residual.Nine.EarChordMin

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle

open scoped BigOperators Classical

abbrev Costs := Vector (Vector ℤ 128) 128
structure Tables where
  regular : Costs
  jump : Costs

def make (two : Bool) : Tables :=
  let bank:=fun b=>Vector.ofFn (fun x=>Vector.ofFn (fun y=>weightUsing phases.get two b x y))
  ⟨bank false,bank true⟩
def fee (W : Tables) (b : Bool) (i j : Radial) : ℤ :=
  ((if b then W.jump else W.regular).get i).get j
@[simp] theorem source (two b : Bool) (i j : Radial) : fee (make two) b i j=weight two b i j := by
  cases b <;> simp only [fee,make,Bool.false_eq_true,ite_false,ite_true,Exact.Certificate.FiniteTable.vector_get_ofFn,cached]

abbrev CostRow := Vector (Vector ℤ 128) 3
def huge : ℤ := 10^12
def atCost (r : CostRow) (e : Fin 3) (i : Radial) : ℤ := (r.get e).get i
def base (s : Radial) : CostRow := Vector.ofFn (fun e => Vector.ofFn (fun i => if e=0 ∧ i=s then 0 else huge))
def pick (g : Radial→ℤ) := (List.finRange 128).foldl (fun k i=>min k (g i)) huge
def next (W : Tables) (r : CostRow) : CostRow := Vector.ofFn (fun e => Vector.ofFn (fun i =>
  let regular:=pick (fun j=>fee W false i j+atCost r e j)
  if h : 0<e.val then min regular (pick (fun j=>fee W true i j+atCost r ⟨e.val-1,by omega⟩ j)) else regular))
def rows (W : Tables) (s : Radial) : ℕ→CostRow
  | 0 => base s
  | n+1 => next W (rows W s n)

theorem pick_le (g : Radial→ℤ) (j : Radial) : pick g≤g j := by
  have bound (l : List Radial) (v : ℤ) : l.foldl (fun k i=>min k (g i)) v≤v ∧
      ∀ j∈l,l.foldl (fun k i=>min k (g i)) v≤g j := by
    induction l generalizing v with
    | nil => simp
    | cons a l ih =>
      have t:=ih (min v (g a));refine ⟨t.1.trans (min_le_left _ _),?_⟩
      rintro j hj;rcases List.mem_cons.mp hj with rfl|m;exact t.1.trans (min_le_right _ _);exact t.2 j m
  exact (bound _ _).2 j (List.mem_finRange j)

theorem transition (W : Tables) (r : CostRow) (e f : Fin 3) (b : Bool) (i j : Radial)
    (consumed : e.val=f.val+b.toNat) : atCost (next W r) e i≤fee W b i j+atCost r f j := by
  cases b
  · have eq : e=f := Fin.ext (by simpa using consumed);subst f
    simp only [atCost,next,Exact.Certificate.FiniteTable.vector_get_ofFn];split
    · exact (min_le_left _ _).trans (pick_le _ j)
    · exact pick_le _ j
  · have pos : 0<e.val := by simp at consumed;omega
    have eq : (⟨e.val-1,by omega⟩:Fin 3)=f := by
      apply Fin.ext
      change e.val-1=f.val
      simp at consumed
      omega
    simp only [atCost,next,Exact.Certificate.FiniteTable.vector_get_ofFn,dite_eq_left pos,eq]
    exact (min_le_right _ _).trans (pick_le _ j)

def horizon (two : Bool) := if two then 15 else 16
def ears (two : Bool) : Fin 3 := if two then 2 else 1
def goal (two : Bool) : ℚ := if two then 33/40 else 1013/500
def good (two : Bool) (_i : Radial) (cost : ℤ) : Bool := decide
  (22*Classification.OriginalArea.faceCap-goal two≤(price two)*(2*(3141592/1000000))+trunc cost)
def passed (two : Bool) :=
  let W:=make two
  (List.finRange 128).all (fun i=>good two i (atCost (rows W i (horizon two)) (ears two) i))

def steps (b : ℕ→Bool) (s k : ℕ) := ∑ j∈Finset.range k,(b (s+j)).toNat
def pathCost (W : Tables) (b : ℕ→Bool) (u : ℕ→Radial) (s k : ℕ) :=
  ∑ j∈Finset.range k,fee W (b (s+j)) (u (s+j)) (u (s+j+1))

private theorem steps_succ (b : ℕ→Bool) (s k : ℕ) : steps b s (k+1)=steps b (s+1) k+(b s).toNat := by
  unfold steps
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by
    have e : s+(j+1)=s+1+j := by omega
    rw [e])
private theorem cost_succ (W : Tables) (b : ℕ→Bool) (u : ℕ→Radial) (s k : ℕ) :
    pathCost W b u s (k+1)=pathCost W b u (s+1) k+fee W (b s) (u s) (u (s+1)) := by
  unfold pathCost
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by
    have e : s+(j+1)=s+1+j := by omega
    rw [e])

/-- The computed finite bound is read at the two actual copies of the same initial radial cell. -/
theorem path (W : Tables) (b : ℕ→Bool) (u : ℕ→Radial) (a : Radial) (s k : ℕ) (e : Fin 3)
    (num : steps b s k=e.val) (closed : u (s+k)=a) : atCost (rows W a k) e (u s)≤pathCost W b u s k := by
  induction k generalizing s e with
  | zero =>
    have z : e=0 := Fin.ext (by simpa [steps] using num.symm)
    have back : u s=a := by simpa using closed
    simp [z,back,rows,base,atCost,pathCost,Exact.Certificate.FiniteTable.vector_get_ofFn]
  | succ k ih =>
    have cnt:=steps_succ b s k
    let f : Fin 3:=⟨steps b (s+1) k,by have lim:=e.isLt;omega⟩
    have move:=transition W (rows W a k) e f (b s) (u s) (u (s+1)) (by change e.val=steps _ _ _+_;omega)
    have reduced:=ih (s+1) f rfl (by simpa only [show s+1+k=s+(k+1) by omega] using closed)
    rw [cost_succ];change atCost (next _ _) _ _≤_
    linarith only [move,reduced]

end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle
