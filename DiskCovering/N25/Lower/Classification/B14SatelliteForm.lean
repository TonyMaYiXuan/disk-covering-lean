module

public import DiskCovering.N25.Lower.Classification.B14Budget
public import DiskCovering.N25.Lower.Classification.B14OrientedForm
public import DiskCovering.N25.Lower.Classification.B14FaceBudget

@[expose] public section

namespace DiskCovering.N25.Lower.Classification.B14SatelliteForm
open DiskCovering.Geometry.Basic (cross sqNorm)

open DiskCovering.N25.Lower.Classification.B14OrientedForm
open scoped BigOperators
abbrev I := Fin 14
abbrev V := Fin 29
abbrev T := Terms 29
abbrev R2 := DiskCovering.N25.Lower.Classification.B14Budget.radiusSq
abbrev A := DiskCovering.N25.Lower.Classification.B14Budget.faceCap
def Z (i : I) : V := ⟨i.val,by omega⟩
def O (i : I) : V := ⟨14+i.val,by omega⟩
def X : V := 28

def edges (xs : List (V×V)) : T := xs.map (fun e => (1/2,.cross e.1 e.2))
def cycle (z : I → V) : T := edges ((List.finRange 14).map fun i => (z i,z (i+1)))
def obj : T := cycle Z ++ ((List.finRange 14).map fun i => (1/5,.rod (Z i) (Z (i+1))))
def chargedIndices (m : I) : Finset I := if m=2 then {0,1} else {0,1,2}

def gap (m : I) : T :=
  if m=2 then edges [(O 0,O 1),(O 1,O 2),(O 2,X),(X,O 0)]
  else edges [(O 0,O 1),(O 1,O 2),(O 2,O 3),(O 3,X),(X,O 0)]

def left (m : I) : T := cycle O++scale (-1) (gap m)
def priced (m : I) : T := left m++((List.finRange 14).map fun i =>
  ((if i∈chargedIndices m then 0 else -533/10000),.rod (O i) (O (i+1))))

inductive Rule where
  | first (i : I)
  | last (i : I)
  | norm (i : I)
  | xfirst | xlast | all | unpaid | edgePrice

def ordered : List Rule :=
  (List.finRange 14).flatMap (fun i => [.first i,.last i]) ++
  (List.finRange 14).map Rule.norm ++ [.xfirst,.xlast,.all,.unpaid,.edgePrice]

def label : Rule → Nat
  | .first i => 2*i.val
  | .last i => 2*i.val+1
  | .norm i => 28+i.val
  | .xfirst => 42
  | .xlast => 43
  | .all => 44
  | .unpaid => 45
  | .edgePrice => 46

def source (m : I) (q : Array Int) (r : Rule) : Item 29 :=
  let price := DiskCovering.N25.Lower.Classification.B14Budget.price q (label r)
  match r with
  | .first i => ⟨[(1,.rod (Z i) (O i))],R2,false,price⟩
  | .last i => ⟨[(1,.rod (Z i) (O (i+1)))],R2,false,price⟩
  | .norm i => ⟨[(1,.norm (Z i))],1,true,price⟩
  | .xfirst => ⟨[(1,.rod X (O 0))],4*R2,false,price⟩
  | .xlast => ⟨[(1,.rod X (O m))],4*R2,false,price⟩
  | .all => ⟨cycle O,34*A,false,price⟩
  | .unpaid => ⟨left m,(32-(m.val:ℚ))*A,false,price⟩
  | .edgePrice => ⟨priced m,18*A+(14-(m.val:ℚ))*(5731/5000)*R2,false,price⟩

def check (m : I) (q : Array Int) : Bool :=
  decide (q.size=47) && budgetCheck obj (ordered.map (source m q)) (359/100)

structure Pair where
  two : Array Int
  three : Array Int

def both (p : Pair) : Bool := check 2 p.two && check 3 p.three

noncomputable section
private theorem eval_map {α : Type*} (xs : List α) (f : α → ℚ×Atom 29) (z : V → Point) :
    eval z (xs.map f)=(xs.map (fun i => ((f i).1:ℝ)*(f i).2.eval z)).sum := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    cases he : f i with
    | mk w k => simp [he,eval,ih]

private theorem sum_fin (f : I → ℝ) : ((List.finRange 14).map f).sum=∑ i,f i := by
  rw [←List.toFinset_finRange,←List.sum_toFinset _ (List.nodup_finRange 14)]

theorem cycle_eval (v : I → V) (z : V → Point) :
    eval z (cycle v)=DiskCovering.Energy.Analytic.CircleAnchorArea.area (fun i : I => i+1) (fun i => z (v i)) := by
  rw [cycle,edges,List.map_map,eval_map,sum_fin]
  simp only [Function.comp_apply,B14OrientedForm.Atom.eval,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
    DiskCovering.Energy.Analytic.CircleAnchorArea.area,Finset.mul_sum]

theorem obj_eval (z : V → Point) : eval z obj=
    ∑ i : I,(DiskCovering.Geometry.Basic.cross (z (Z i)) (z (Z (i+1)))/2+sqDist (z (Z i)) (z (Z (i+1)))/5) := by
  rw [obj,eval_append,cycle_eval,eval_map,sum_fin]
  simp only [B14OrientedForm.Atom.eval,Rat.cast_inv,Rat.cast_ofNat,DiskCovering.Energy.Analytic.CircleAnchorArea.area,
    Finset.mul_sum,Finset.sum_add_distrib,div_eq_mul_inv,one_mul,mul_comm]
 
theorem prefix_card (m : I) (hm : m=2 ∨ m=3) : (chargedIndices m).card=m.val := by
  rcases hm with rfl | rfl <;> decide

theorem prefix_lt (m : I) (hm : m=2 ∨ m=3) {i : I} (hi : i∈chargedIndices m) : i.val<m.val := by
  rcases hm with rfl | rfl
  all_goals
    revert i
    decide +kernel

theorem area_gap (m : I) (hm : m=2 ∨ m=3) (z : V → Point) (y : Point) :
    eval z (gap m)=(∑ i∈chargedIndices m,DiskCovering.N25.Lower.Classification.B14FaceBudget.triple (z (O i)) (z (O (i+1))) y)+
      DiskCovering.N25.Lower.Classification.B14FaceBudget.triple (z X) (z (O 0)) y+DiskCovering.N25.Lower.Classification.B14FaceBudget.triple (z (O m)) (z X) y := by
  have h32 : (3 : I) ≠ 2 := by decide
  have h12 : (1 : I) + 1 = 2 := by decide
  have h23 : (2 : I) + 1 = 3 := by decide
  have h0 : (0 : I) ∉ ({1,2} : Finset I) := by decide
  have h1 : (1 : I) ∉ ({2} : Finset I) := by decide
  rcases hm with rfl | rfl <;>
    norm_num [h32,h12,h23,gap,edges,eval,B14OrientedForm.Atom.eval,chargedIndices,DiskCovering.N25.Lower.Classification.B14FaceBudget.triple,cross,
      Finset.sum_insert h0,Finset.sum_insert h1] <;> ring

theorem priced_eval (m : I) (z : V → Point) : eval z (priced m)=eval z (left m)-
    (533/10000)*∑ i∈(Finset.univ\chargedIndices m),sqDist (z (O i)) (z (O (i+1))) := by
  rw [priced,eval_append,eval_map,sum_fin]
  have hfilter : Finset.univ\chargedIndices m=Finset.univ.filter (fun i:I => i∉chargedIndices m) := by
    ext i; simp
  rw [hfilter,Finset.sum_filter,Finset.mul_sum]
  have h (i : I) :
      ((↑(if i∈chargedIndices m then (0:ℚ) else -533/10000)):ℝ)*sqDist (z (O i)) (z (O (i+1))) =
        -((533/10000)*(if i∉chargedIndices m then sqDist (z (O i)) (z (O (i+1))) else 0)) := by
    by_cases hi : i∈chargedIndices m
    · simp [hi]
    · simp [hi]
      ring
  change eval z (left m)+(∑ i : I,_) = _
  simp only [B14OrientedForm.Atom.eval,h,Finset.sum_neg_distrib,sub_eq_add_neg]

structure Data (m : I) (x : V → Point) : Prop where
  startRod : ∀ i : I, sqDist (x (Z i)) (x (O i))≤(R2:ℝ)
  endRod : ∀ i : I, sqDist (x (Z i)) (x (O (i+1)))≤(R2:ℝ)
  units : ∀ i : I, sqNorm (x (Z i))=1
  bridgeFirst : sqDist (x X) (x (O 0))≤4*(R2:ℝ)
  bridgeLast : sqDist (x X) (x (O m))≤4*(R2:ℝ)
  allFaces : eval x (cycle O)≤34*(A:ℝ)
  remainingFaces : eval x (left m)≤(32-(m.val:ℝ))*(A:ℝ)
  pricedRemaining : eval x (priced m)≤18*(A:ℝ)+(14-(m.val:ℝ))*(5731/5000)*(R2:ℝ)

private theorem data_realized {m : I} {x : V → Point} (D : Data m x)
    (q : Array Int) (r : Rule) : B14OrientedForm.Item.Realized x (source m q r) := by
  cases r with
  | first i => simpa [B14OrientedForm.Item.Realized,source,eval,B14OrientedForm.Atom.eval] using D.startRod i
  | last i => simpa [B14OrientedForm.Item.Realized,source,eval,B14OrientedForm.Atom.eval] using D.endRod i
  | norm i => simpa [B14OrientedForm.Item.Realized,source,eval,B14OrientedForm.Atom.eval] using D.units i
  | xfirst => simpa [B14OrientedForm.Item.Realized,source,eval,B14OrientedForm.Atom.eval] using D.bridgeFirst
  | xlast => simpa [B14OrientedForm.Item.Realized,source,eval,B14OrientedForm.Atom.eval] using D.bridgeLast
  | all => simpa [B14OrientedForm.Item.Realized,source] using D.allFaces
  | unpaid => simpa [B14OrientedForm.Item.Realized,source] using D.remainingFaces
  | edgePrice => simpa [B14OrientedForm.Item.Realized,source] using D.pricedRemaining

theorem exclude {m : I} {q : Array Int} (h : check m q=true)
    (x : V → Point) (D : Data m x) (anchor : (359/100:ℝ)<eval x obj) : False := by
  have bound := budget_sound obj (ordered.map (source m q)) (359/100)
    (Bool.and_eq_true_iff.mp h).2 x (by
      intro i hi
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hi
      exact data_realized D q r)
  norm_num at bound
  linarith only [bound,anchor]

end
end DiskCovering.N25.Lower.Classification.B14SatelliteForm
