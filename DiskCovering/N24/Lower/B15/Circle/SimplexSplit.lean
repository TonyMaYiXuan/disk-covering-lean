module

public import DiskCovering.N24.Lower.B15.Circle.CountEnvelope
public import Mathlib.Data.List.Sort

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.SimplexSplit
open scoped BigOperators

abbrev P := Fin 6
abbrev Term := List P × ℚ
abbrev Poly := List Term
def mon (x : P→ℝ) (w : List P) := (w.map x).prod
def ev (x : P→ℝ) (t : Term) := (t.2:ℝ)*mon x t.1
def value (x : P→ℝ) (p : Poly) := (p.map (ev x)).sum

def cons (a : Term) : Poly→Poly
  | [] => [a]
  | b::z => if a.1=b.1 then (a.1,a.2+b.2)::z else a::b::z
def sortTerm (t : Term) : Term := (t.1.mergeSort (fun a b=>decide (a≤b)),t.2)
def pack (p : Poly) : Poly :=
  ((p.map sortTerm).mergeSort (fun a b=>decide (a.1≤b.1))).foldr cons []

private theorem cons_ev (x) (a) (p) : value x (cons a p)=ev x a+value x p := by
  cases p with
  | nil => simp [value,cons]
  | cons b z =>
    by_cases e:a.1=b.1
    · simp [cons,e,value,ev,add_mul,add_assoc]
    · simp [cons,e,value]

theorem pack_ev (x) (p) : value x (pack p)=value x p := by
  have fold (z : Poly) : value x (z.foldr cons [])=value x z := by
    induction z with
    | nil => rfl
    | cons t z h =>
      change value x (cons t (z.foldr cons [])) = ev x t + value x z
      rw [cons_ev,h]
  unfold pack
  rw [fold]
  refine ((List.mergeSort_perm _ _).map (ev x)).sum_eq.trans ?_
  have sort (t : Term) : ev x (sortTerm t)=ev x t := by
    unfold ev sortTerm mon
    rw [((List.mergeSort_perm _ _).map x).prod_eq]
  simp only [value,List.map_map,Function.comp_def,sort]

def tag (k : P) (c : ℚ) (t : Term) : Term := (k::t.1,c*t.2)
def terms (i j : P) : List P→Poly
  | [] => [([],1)]
  | k::w =>
    let z:=terms i j w
    if k=i then z.map (tag i (1/2))
    else if k=j then z.map (tag j 1) ++ z.map (tag i (1/2))
    else z.map (tag k 1)
def scale (a : ℚ) (t : Term) : Term := (t.1,a*t.2)
def branch (i j : P) (p : Poly) : Poly := pack (p.flatMap (fun t=>(terms i j t.1).map (scale t.2)))
noncomputable def move (i j : P) (x : P→ℝ) (k : P) : ℝ := if k=i then x i/2 else if k=j then x j+x i/2 else x k

private theorem mapped (x) (a : ℝ) (f : Term→Term) (h : ∀ t,ev x (f t)=a*ev x t)
    (p : Poly) : value x (p.map f)=a*value x p := by
  induction p with
  | nil => simp [value]
  | cons t p ih =>
    change ev x (f t)+value x (p.map f)=a*(ev x t+value x p)
    rw [h,ih,mul_add]

private theorem tagged (x) (c : ℚ) (k : P) (p : Poly) :
    value x (p.map (tag k c))=((c:ℝ)*x k)*value x p := by
  apply mapped;intro t;simp [ev,mon,tag];ring

private theorem terms_ev (x) (i j : P) (w : List P) : value x (terms i j w)=mon (move i j x) w := by
  induction w with
  | nil => simp [terms,value,ev,mon]
  | cons k w ih =>
    change value x (terms i j (k::w)) = move i j x k * mon (move i j x) w
    by_cases a : k = i
    · subst k
      simp only [terms, move, ite_true, tagged, ih]
      norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      ring
    · by_cases b : k = j
      · subst k
        simp only [terms, move, ite_eq_right a, ite_true]
        rw [show ∀ p q : Poly,value x (p++q)=value x p+value x q by simp [value]]
        rw [tagged, tagged, ih]
        norm_num
        ring
      · simp only [terms, move, ite_eq_right a, ite_eq_right b, tagged, ih, Rat.cast_one, one_mul]

theorem branch_ev (x) (i j : P) (p : Poly) : value x (branch i j p)=value (move i j x) p := by
  unfold branch;rw [pack_ev]
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [List.flatMap_cons]
    rw [show ∀ a b : Poly,value x (a++b)=value x a+value x b by simp [value]]
    rw [mapped x (t.2:ℝ) (scale t.2) (fun u=>by simp [ev,scale,mul_assoc]),terms_ev,ih]
    rfl

def root (lower : (Fin 5→P)→ℤ) : Poly := pack <|
  (List.finRange 6).flatMap fun a => (List.finRange 6).flatMap fun b =>
  (List.finRange 6).flatMap fun c => (List.finRange 6).flatMap fun d =>
  (List.finRange 6).map (fun e=>([a,b,c,d,e],(lower ![a,b,c,d,e]:ℚ)-1))

private theorem flat {α : Type} (x) (l : List α) (f : α→Poly) :
    value x (l.flatMap f)=(l.map (fun k=>value x (f k))).sum := by
  induction l with
  | nil => rfl
  | cons k l ih => simpa only [List.flatMap_cons,List.map_cons,List.sum_cons] using
      (show value x (f k++l.flatMap f)=value x (f k)+(l.map (fun k=>value x (f k))).sum by
        rw [←ih];simp [value])

theorem root_ev (lower : (Fin 5→P)→ℤ) (x : P→ℝ) (hs : ∑ i,x i=1) :
    value x (root lower)=Radial.DirectPrice.expect x (fun v=>(lower v:ℝ))-1 := by
  have uv : (1:ℝ)=Energy.Simplex.QuinticSimplex.average5 x (fun _ _ _ _ _=>1) := (Energy.Simplex.QuinticSimplex.average5_const x hs 1).symm
  rw [root,pack_ev,Radial.DirectPrice.expect_five,uv]
  simp only [flat]
  simp only [value, List.finRange, List.map_ofFn, List.sum_ofFn, Energy.Simplex.QuinticSimplex.average5,
    ← Finset.sum_sub_distrib]
  repeat' first | apply Finset.sum_congr rfl; intro _ _
  dsimp only [Function.comp_apply, ev, mon]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  push_cast
  ring

/-- A node contains zero for a terminal polynomial, or an ordered pair of simplex
vertices and the two child addresses. A fuel bound also rejects cyclic traces. -/
def check (node : ℕ→ℕ×P×P×ℕ×ℕ) : ℕ→ℕ→Poly→Bool
  | 0, _, _ => false
  | n+1,k,p =>
    let t:=node k
    if t.1=0 then p.all (fun a=>decide (0≤a.2))
    else decide (t.2.1≠t.2.2.1) && check node n t.2.2.2.1 (branch t.2.1 t.2.2.1 p) &&
      check node n t.2.2.2.2 (branch t.2.2.1 t.2.1 p)

private theorem lift (i j : P) (_ne : i≠j) (x : P→ℝ) (hx : ∀ k,0≤x k) (h : x i≤x j) :
    ∃ y : P→ℝ,(∀ k,0≤y k) ∧ move i j y=x := by
  let y:=fun k=>if k=i then 2*x i else if k=j then x j-x i else x k
  refine ⟨y,fun k=>by dsimp [y];split_ifs <;> first | exact mul_nonneg (by norm_num) (hx i) | exact sub_nonneg.mpr h | apply hx,?_⟩
  funext k
  by_cases a:k=i <;> by_cases b:k=j <;> simp_all [move,y]

theorem sound (node) (fuel k) (p : Poly) (h : check node fuel k p=true)
    (x : P→ℝ) (hx : ∀ j,0≤x j) : 0≤value x p := by
  induction fuel generalizing k p x with
  | zero => simp [check] at h
  | succ n ih =>
    let t:=node k
    by_cases leaf:t.1=0
    · have ok : p.all (fun a=>decide (0≤a.2))=true := by simpa only [check,leaf,ite_true,t] using h
      apply List.sum_nonneg
      intro z hz
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
      have coeff : 0≤a.2:=of_decide_eq_true ((List.all_eq_true.mp ok) _ ha)
      exact mul_nonneg (by exact_mod_cast coeff) (List.prod_nonneg (fun y hy=>by
        obtain ⟨i,_,rfl⟩:=List.mem_map.mp hy;exact hx i))
    · have ok : (t.2.1≠t.2.2.1 ∧ check node n t.2.2.2.1 (branch t.2.1 t.2.2.1 p)=true) ∧
          check node n t.2.2.2.2 (branch t.2.2.1 t.2.1 p)=true := by
        simpa only [check,ite_eq_right leaf,Bool.and_eq_true_iff,decide_eq_true_eq,t] using h
      rcases le_total (x t.2.1) (x t.2.2.1) with le|le
      · obtain ⟨y,hy,eq⟩:=lift _ _ ok.1.1 x hx le
        simpa only [branch_ev,eq] using ih _ _ ok.1.2 y hy
      · obtain ⟨y,hy,eq⟩:=lift _ _ ok.1.1.symm x hx le
        simpa only [branch_ev,eq] using ih _ _ ok.2 y hy

end DiskCovering.N24.Lower.B15.Circle.SimplexSplit
