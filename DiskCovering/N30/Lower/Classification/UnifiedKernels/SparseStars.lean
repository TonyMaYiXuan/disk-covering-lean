module

public import DiskCovering.Energy.Graph.RoundedSchur

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.UnifiedKernels.SparseStars
open Geometry.Basic (sqNorm)

abbrev Leaf := Nat × Nat
abbrev Edge := Nat × Nat × Nat

def join (j w : Nat) : List Leaf → List Leaf
  | [] => if w=0 then [] else [(j,w)]
  | (k,v)::rest => if j=k then (k,v+w)::rest else (k,v)::join j w rest

/-- Only incident nodes are aggregated. Parallel edges elsewhere can remain separate. -/
def split (p : Nat) : List Edge → List Leaf × List Edge
  | [] => ([],[])
  | (u,v,w)::rs =>
    let (leaves,keep) := split p rs
    if u=p then (join v w leaves,keep)
    else if v=p then (join u w leaves,keep)
    else (leaves,(u,v,w)::keep)

def total : List Leaf → Nat
  | [] => 0
  | (_,w)::ls => w + total ls

def link (a : Leaf) (d : Nat) (b : Leaf) : Edge := (a.1,b.1,a.2*b.2/d)
def pairs (d : Nat) : List Leaf → List Edge
  | [] => []
  | a::ls => ls.map (link a d) ++ pairs d ls

def eliminate (p : Nat) (es : List Edge) :=
  let (ls,rest) := split p es
  pairs (total ls) ls ++ rest

def run : List Nat → List Edge → List Edge
  | [],es => es
  | p::ps,es => run ps (eliminate p es)

noncomputable section

def cost (z : Nat → Point) : List Edge → ℝ
  | [] => 0
  | (u,v,w)::es => (w:ℝ)*sqDist (z u) (z v)+cost z es

def weighted (f : Nat → ℝ) : List Leaf → ℝ
  | [] => 0
  | (i,w)::ls => (w:ℝ)*f i+weighted f ls

private theorem cost_append (z : Nat → Point) (a b : List Edge) :
    cost z (a++b)=cost z a+cost z b := by
  induction a with
  | nil=>simp [cost]
  | cons a t ih=>obtain ⟨u,v,w⟩:=a; simp [cost,ih,add_assoc]

private theorem weighted_join (f : Nat → ℝ) (j w : Nat) (ls : List Leaf) :
    weighted f (join j w ls)=(w:ℝ)*f j+weighted f ls := by
  induction ls with
  | nil=>by_cases h : w=0 <;> simp [join,weighted,h]
  | cons a ls ih=>
    obtain ⟨k,v⟩:=a
    by_cases h : j=k
    · subst j;simp [join,weighted];ring
    · simp only [join,ite_eq_right h,weighted,ih];ring

theorem split_cost (z : Nat → Point) (p : Nat) (es : List Edge) :
    weighted (fun j=>sqDist (z p) (z j)) (split p es).1+cost z (split p es).2=cost z es := by
  induction es with
  | nil=>simp [split,weighted,cost]
  | cons a es ih=>
    obtain ⟨u,v,w⟩:=a
    obtain ⟨ls,rest,eq⟩:=show ∃a b,split p es=(a,b) from ⟨_,_,rfl⟩
    rw [eq] at ih
    dsimp only [Prod.fst,Prod.snd] at ih
    by_cases hu : u=p
    · subst u
      simp only [split, eq, ite_true, weighted_join, cost]
      linarith only [ih]
    by_cases hv : v=p
    · subst v
      have swap : sqDist (z p) (z u)=sqDist (z u) (z p):=by dsimp [sqDist];ring
      simp only [split, eq, ite_eq_right hu, ite_true, weighted_join, cost, swap]
      linarith only [ih]
    · simp only [split, eq, ite_eq_right hu, ite_eq_right hv, cost]
      linarith only [ih]

private def mx (z : Nat→Point) := weighted (fun i=>(z i).1)
private def my (z : Nat→Point) := weighted (fun i=>(z i).2)
private def norm (z : Nat→Point) := weighted (fun i=>sqNorm (z i))

private theorem moment (z : Nat→Point) (p : Point) (ls : List Leaf) :
    weighted (fun i=>sqDist p (z i)) ls =
      (total ls:ℝ)*sqNorm p + norm z ls - 2*(p.1*mx z ls+p.2*my z ls) := by
  induction ls with
  | nil=>simp [weighted,total,norm,mx,my]
  | cons a ls ih=>
    obtain ⟨j,v⟩:=a
    simp only [weighted,total,Nat.cast_add,mx,my,norm] at ih ⊢
    rw [ih]
    dsimp [sqNorm,sqDist]
    ring

private def numerator (z : Nat→Point) : List Leaf → ℝ
  | []=>0
  | (j,w)::ls=>(w:ℝ)*weighted (fun i=>sqDist (z j) (z i)) ls + numerator z ls

private theorem variance (z : Nat→Point) (ls : List Leaf) :
    numerator z ls = (total ls:ℝ)*norm z ls - (mx z ls)^2 - (my z ls)^2 := by
  induction ls with
  | nil=>simp [total,numerator,norm,mx,my,weighted]
  | cons a ls ih=>
    obtain ⟨j,w⟩:=a
    rw [numerator,ih,moment]
    simp only [total,Nat.cast_add,norm,mx,my,weighted,sqNorm]
    ring

private theorem dist_nonneg (p q : Point) : 0≤sqDist p q := by unfold sqDist;positivity

private theorem row_down (z : Nat→Point) (a : Leaf) (ls : List Leaf) (d : Nat) :
    (d:ℝ)*cost z (ls.map (link a d)) ≤ (a.2:ℝ)*weighted (fun i=>sqDist (z a.1) (z i)) ls := by
  induction ls with
  | nil=>simp [cost,weighted]
  | cons b ls ih=>
    obtain ⟨j,v⟩:=b
    have quot : (d:ℝ)*((a.2*v/d:Nat):ℝ) ≤ (a.2:ℝ)*(v:ℝ) := by
      exact_mod_cast (show d*(a.2*v/d)≤a.2*v by rw [Nat.mul_comm];exact Nat.div_mul_le_self _ _)
    have deb:=mul_le_mul_of_nonneg_right quot (dist_nonneg (z a.1) (z j))
    simp only [List.map_cons,link,cost,weighted]
    nlinarith only [ih,deb]

private theorem pairs_down (z : Nat→Point) (ls : List Leaf) (d : Nat) :
    (d:ℝ)*cost z (pairs d ls)≤numerator z ls := by
  induction ls with
  | nil=>simp [pairs,cost,numerator]
  | cons a ls ih=>
    obtain ⟨j,w⟩:=a
    rw [pairs,cost_append,mul_add,numerator]
    exact add_le_add (row_down z (j,w) ls d) ih

private theorem zero_pairs (d : Nat) (z : Nat→Point) (ls : List Leaf) (h : d=0) :
    cost z (pairs d ls)=0 := by
  subst d
  have line (a : Leaf) (s : List Leaf) : cost z (s.map (link a 0))=0 := by
    induction s with
    | nil=>rfl
    | cons b s ih=>simp [link,cost,ih]
  induction ls with
  | nil=>rfl
  | cons a ls ih=>simp only [pairs,cost_append,line,ih,add_zero]

private theorem paid (z : Nat→Point) (p : Nat) (ls : List Leaf) :
    cost z (pairs (total ls) ls)≤weighted (fun j=>sqDist (z p) (z j)) ls := by
  by_cases h : total ls=0
  · rw [zero_pairs _ z ls h]
    clear h
    induction ls with
    | nil=>rfl
    | cons a ls ih=>
      obtain ⟨j,w⟩:=a
      exact add_nonneg (mul_nonneg (by positivity) (dist_nonneg _ _)) ih
  · have hi : (0:ℝ)<total ls:=by exact_mod_cast Nat.pos_of_ne_zero h
    have pairsLe:=pairs_down z ls (total ls)
    rw [variance] at pairsLe
    rw [moment]
    apply le_of_mul_le_mul_left _ hi
    dsimp [sqNorm]
    nlinarith only [pairsLe,sq_nonneg ((total ls:ℝ)*(z p).1-mx z ls),
      sq_nonneg ((total ls:ℝ)*(z p).2-my z ls)]

theorem eliminate_cost (z : Nat→Point) (p : Nat) (es : List Edge) :
    cost z (eliminate p es)≤cost z es := by
  obtain ⟨ls,rest,h⟩:=show ∃a b,split p es=(a,b) from ⟨_,_,rfl⟩
  have original:=split_cost z p es
  rw [h] at original
  simp only [eliminate,h,cost_append]
  dsimp only [Prod.fst, Prod.snd] at original
  exact (add_le_add (paid z p ls) le_rfl).trans_eq original

/-- Zero pivots, parallel edges, and repeated pivots are sound. No layout or topology is trusted. -/
theorem run_cost (z : Nat→Point) (ps : List Nat) (es : List Edge) :
    cost z (run ps es)≤cost z es := by
  induction ps generalizing es with
  | nil=>exact le_rfl
  | cons p ps ih=>exact (ih (eliminate p es)).trans (eliminate_cost z p es)

end
end DiskCovering.N30.Lower.Classification.UnifiedKernels.SparseStars
