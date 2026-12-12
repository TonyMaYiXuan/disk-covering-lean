module

public import DiskCovering.N25.Lower.Classification.B14OrientedForm
public import DiskCovering.N25.Lower.Classification.B14Budget
public import DiskCovering.Geometry.Circle.RationalArcSupport

@[expose] public section

/-! One whole-circle area comparison for a chord three owners apart. The
four-step phase constraints all use the same arc support functional. -/

namespace DiskCovering.N25.Lower.B15.OwnerChord
open Geometry.Basic (cross dot sqNorm)

open Classification.B14OrientedForm
open scoped BigOperators

abbrev I := Fin 15
abbrev V := Fin 30
abbrev T := Terms 30
abbrev R2 := Classification.B14Budget.radiusSq
abbrev faceCap := Classification.B14Budget.faceCap

def Z (i : I) : V := ⟨i.val,by omega⟩
def O (i : I) : V := ⟨15+i.val,by have := i.isLt; omega⟩

def cycle (v : I → V) : T := (List.finRange 15).map fun i => (1/2,.cross (v i) (v (i+1)))
def objective : T := cycle Z ++ (List.finRange 15).map fun i => (1/5,.rod (Z i) (Z (i+1)))

def arc : Geometry.Circle.RationalArcSupport.Certificate :=
  ⟨1154817/5000000,76507/1000000,1193255/10000000,9928552/10000000,
    8866676/10000000,1/10000000⟩

def phase (i : I) : T :=
  let a := Z i
  let b := Z (i+4)
  [(arc.normalX/2,.rod a b), (-arc.normalX/2,.norm a),
   (-arc.normalX/2,.norm b), (-arc.normalY,.cross a b)]

inductive Rule where
  | start (i : I)
  | finish (i : I)
  | unit (i : I)
  | area
  | chord
  | four (i : I)

def ordered : List Rule := (List.finRange 15).flatMap (fun i => [.start i,.finish i]) ++
  (List.finRange 15).map Rule.unit ++ [.area,.chord] ++ (List.finRange 15).map Rule.four

def key : Rule → Nat
  | .start i => 2*i.val
  | .finish i => 2*i.val+1
  | .unit i => 30+i.val
  | .area => 45
  | .chord => 46
  | .four i => 47+i.val

def item (q : Array Int) (r : Rule) : Item 30 :=
  let p : ℚ := (q.getD (key r) 0 : ℚ)/100
  match r with
  | .start i => ⟨[(1,.rod (Z i) (O i))],R2,false,p⟩
  | .finish i => ⟨[(1,.rod (Z i) (O (i+1)))],R2,false,p⟩
  | .unit i => ⟨[(1,.norm (Z i))],1,true,p⟩
  | .area => ⟨cycle O,33*faceCap,false,p⟩
  | .chord => ⟨[(1,.rod (O 0) (O 3))],4*R2,false,p⟩
  | .four i => ⟨phase i,-arc.offset,false,p⟩

def check (q : Array Int) : Bool := (decide (q.size=62) && Geometry.Circle.RationalArcSupport.check arc) &&
  budgetCheck objective (ordered.map (item q)) (355/100)

noncomputable section

private theorem eval_map {α : Type*} (xs : List α) (f : α → ℚ×Atom 30) (z : V → Point) :
    eval z (xs.map f)=(xs.map (fun i => ((f i).1:ℝ)*(f i).2.eval z)).sum := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    cases he : f i with
    | mk w k => simp [he,eval,ih]

private theorem sum_fin (f : I → ℝ) : ((List.finRange 15).map f).sum=∑ i,f i := by
  rw [←List.toFinset_finRange,←List.sum_toFinset _ (List.nodup_finRange 15)]

theorem cycle_eval (z : V → Point) (v : I → V) : eval z (cycle v) =
    Energy.Analytic.CircleAnchorArea.area (fun i : I => i+1) (fun i => z (v i)) := by
  rw [cycle,eval_map,sum_fin]
  simp only [Classification.B14OrientedForm.Atom.eval,Energy.Analytic.CircleAnchorArea.area,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  rw [Finset.mul_sum]

theorem objective_eval (z : V → Point) : eval z objective =
    ∑ i : I, (cross (z (Z i)) (z (Z (i+1)))/2 + sqDist (z (Z i)) (z (Z (i+1)))/5) := by
  rw [objective,eval_append,cycle_eval,eval_map,sum_fin,Finset.sum_add_distrib]
  dsimp only [Energy.Analytic.CircleAnchorArea.area,Classification.B14OrientedForm.Atom.eval]
  rw [Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> norm_num <;> ring

theorem phase_eval (z : V → Point) (i : I) : eval z (phase i) =
    -(arc.normalX:ℝ)*dot (z (Z i)) (z (Z (i+4))) -
      (arc.normalY:ℝ)*cross (z (Z i)) (z (Z (i+4))) := by
  simp only [phase,eval,Classification.B14OrientedForm.Atom.eval,sqNorm,sqDist,dot,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat]
  ring

structure Actual (z : V → Point) : Prop where
  start : ∀ i, sqDist (z (Z i)) (z (O i)) ≤ (R2:ℝ)
  finish : ∀ i, sqDist (z (Z i)) (z (O (i+1))) ≤ (R2:ℝ)
  unit : ∀ i, sqNorm (z (Z i))=1
  area : Energy.Analytic.CircleAnchorArea.area (fun i : I => i+1) (fun i => z (O i)) ≤ 33*(faceCap:ℝ)
  chord : sqDist (z (O 0)) (z (O 3))≤4*(R2:ℝ)
  four : ∀ i : I, (arc.offset:ℝ) ≤ (arc.normalX:ℝ)*dot (z (Z i)) (z (Z (i+4))) +
    (arc.normalY:ℝ)*cross (z (Z i)) (z (Z (i+4)))

theorem excludes {q : Array Int} (ok : check q=true) (z : V → Point) (physical : Actual z)
    (floor : 355/100 < ∑ i : I, (cross (z (Z i)) (z (Z (i+1)))/2 +
      sqDist (z (Z i)) (z (Z (i+1)))/5)) : False := by
  have bound := budget_sound objective (ordered.map (item q)) (355/100)
    (Bool.and_eq_true_iff.mp ok).2 z (by
      intro a ha
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
      cases r with
      | start i => simpa [Classification.B14OrientedForm.Item.Realized,item,eval,Classification.B14OrientedForm.Atom.eval] using physical.start i
      | finish i => simpa [Classification.B14OrientedForm.Item.Realized,item,eval,Classification.B14OrientedForm.Atom.eval] using physical.finish i
      | unit i => simpa [Classification.B14OrientedForm.Item.Realized,item,eval,Classification.B14OrientedForm.Atom.eval] using physical.unit i
      | area => simpa [Classification.B14OrientedForm.Item.Realized,item,cycle_eval] using physical.area
      | chord => simpa [Classification.B14OrientedForm.Item.Realized,item,eval,Classification.B14OrientedForm.Atom.eval] using physical.chord
      | four i =>
        change eval z (phase i) ≤ ((-arc.offset:ℚ):ℝ)
        rw [phase_eval,Rat.cast_neg]
        linarith only [physical.four i])
  rw [objective_eval] at bound
  norm_num at bound
  linarith only [floor,bound]

end
end DiskCovering.N25.Lower.B15.OwnerChord
