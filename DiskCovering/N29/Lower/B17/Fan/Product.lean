module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-! A lower transition price is evaluated on the same endpoint in the
preceding and following fan. In particular the minimum diagonal admits a
comparison with a single lap at its actual starting radius. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct

abbrev Matrix (n : Nat) := Vector (Vector Int (n+1)) (n+1)
def value {n : Nat} (M : Matrix n) (i j : Fin (n+1)) := (M.get i).get j

def minList (base : Int) : List Int → Int
  | [] => base
  | x::xs => min x (minList base xs)

private theorem minList_le (base : Int) {v : Int} {xs : List Int} (m : v∈xs) : minList base xs≤v := by
  induction xs with
  | nil => simp at m
  | cons a xs ih =>
    rcases List.mem_cons.mp m with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hi)

def meet {n : Nat} (f : Fin (n+1)→Int) := minList (f 0) ((List.finRange (n+1)).map f)

theorem meet_le {n : Nat} (f : Fin (n+1)→Int) (j : Fin (n+1)) : meet f≤f j :=
  minList_le _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)

/-- A constant lower bound for every original radial endpoint also bounds
the minimum over the complete finite radial grid. -/
theorem le_meet {n:Nat} (f:Fin (n+1)→Int) (x:Int) (h:∀k,x≤f k):x≤meet f:=by
  have floor (vs:List Int) (all:∀a∈vs,x≤a):x≤minList (f 0) vs:=by
    induction vs with
    | nil=>exact h 0
    | cons a as ih=>exact le_min (all a (by simp)) (ih (fun y hy=>all y (List.mem_cons_of_mem _ hy)))
  apply floor
  intro y hy;obtain ⟨k,_,rfl⟩:=List.mem_map.mp hy;exact h k

def compose {n : Nat} (A B : Matrix n) : Matrix n := Vector.ofFn fun i => Vector.ofFn fun k =>
  meet (fun j => value A i j+value B j k)

theorem compose_le {n : Nat} (A B : Matrix n) (i j k : Fin (n+1)) :
    value (compose A B) i k≤value A i j+value B j k := by
  change ((Vector.ofFn fun i => Vector.ofFn fun k => meet (fun z => value A i z + value B z k))[i.val])[k.val] ≤ _
  simpa only [Vector.getElem_ofFn] using meet_le (fun z => value A i z+value B z k) j

/-- A nonempty ordered list, without imposing an artificial finite
stand-in for positive infinity on the off-diagonal of an identity. -/
def accumulate {n : Nat} (head : Matrix n) : List (Matrix n) → Matrix n
  | [] => head
  | f::fs => compose head (accumulate f fs)

structure Edge (n : Nat) where
  left : Fin (n+1)
  right : Fin (n+1)
  price : Matrix n
  charge : ℝ

def linked {n : Nat} (a : Fin (n+1)) : List (Edge n) → Fin (n+1) → Prop
  | [],b => a=b
  | e::l,b => e.left=a ∧ linked e.right l b

theorem path_lower {n : Nat} (head : Edge n) (tail : List (Edge n)) (finish : Fin (n+1))
    (valid : ∀ x∈head::tail, (value x.price x.left x.right:ℝ)≤x.charge)
    (join : linked head.right tail finish) :
    (value (accumulate head.price (tail.map Edge.price)) head.left finish:ℝ)≤((head::tail).map Edge.charge).sum := by
  induction tail generalizing head finish with
  | nil =>
    have eq : head.right=finish := join
    simpa [accumulate,←eq] using valid head (by simp)
  | cons b bs ih =>
    obtain ⟨eq,rest⟩ := join
    have he := valid head (by simp)
    have ht := ih b finish (fun x hx => valid x (by simp [hx])) rest
    have h := compose_le head.price (accumulate b.price (bs.map Edge.price)) head.left head.right finish
    have r : (value (compose head.price (accumulate b.price (bs.map Edge.price))) head.left finish:ℝ)≤
        (value head.price head.left head.right:ℝ)+(value (accumulate b.price (bs.map Edge.price)) head.right finish:ℝ) := by exact_mod_cast h
    simp only [List.map_cons,accumulate,List.sum_cons] at ht ⊢
    rw [eq] at ht
    linarith only [he,ht,r]

def lower {n : Nat} (head : Matrix n) (ts : List (Matrix n)) : Int :=
  let A := accumulate head ts
  meet (fun j => value A j j)

theorem closed_lower {n : Nat} (head : Edge n) (tail : List (Edge n))
    (valid : ∀ x∈head::tail, (value x.price x.left x.right:ℝ)≤x.charge)
    (closed : linked head.right tail head.left) :
    (lower head.price (tail.map Edge.price):ℝ)≤((head::tail).map Edge.charge).sum := by
  have p := path_lower head tail head.left valid closed
  have h : lower head.price (tail.map Edge.price)≤
      value (accumulate head.price (tail.map Edge.price)) head.left head.left :=
    meet_le (fun j => value (accumulate head.price (tail.map Edge.price)) j j) head.left
  exact (show (lower head.price (tail.map Edge.price):ℝ) ≤ _ by exact_mod_cast h).trans p

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct
