module

public import DiskCovering.N30.Lower.B18.Planar.Phases.Lines
public import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.Price
meta import DiskCovering.N30.Lower.B18.Planar.Phases.Lines
meta import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.Price

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods
open Root (upperRadius)

open DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseBounds Classification.UnifiedKernels.SparseStars Four.B18Actual.FourCircle Four.B18Actual.FourPrice DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def unit : Nat := 10^12
def original (fs : List (List Nat)) (ws : List Nat) : List Edge :=
  let sum:=ws.sum
  ((K9.Shell.B18Actual.NineSource.wireRows fs).zip ws).filterMap (fun t=>
    if t.2=0 then none else some (t.1.1,t.1.2,t.2*unit/sum))

def arcOf (i j : Fin 18) : Chord :=
  let n:=(j-i).val
  if n<9 ∨ (n=9 ∧ i.val<9) then Fin.ofNat 153 ((n-1)*18+i.val)
  else Fin.ofNat 153 ((18-n-1)*18+j.val)

private theorem arcOf_bounds : ∀i j : Fin 18,i≠j →
    ((src (arcOf i j).val=i ∧ dst (arcOf i j).val=j) ∨
     (src (arcOf i j).val=j ∧ dst (arcOf i j).val=i)) := by native_decide

def chordCosts : List Edge → List (Chord × Nat)
  | []=>[]
  | (i,j,w)::es=>if h : i<18 ∧ j<18 ∧ i≠j then (arcOf ⟨i,h.1⟩ ⟨j,h.2.1⟩,w)::chordCosts es else chordCosts es

def count : List (Chord×Nat) → Chord→Nat
  | [],_=>0
  | (a,w)::es,j=>(if j=a then w else 0)+count es j

def conductTable (es : List Edge) : Array Nat :=
  Array.ofFn (count (chordCosts (run K9.Shell.Unequal.B18Actual.NineUnequal.pivots es)))

def conduct (es : List Edge) (a : Chord) : Nat :=
  (conductTable es).getD a.val 0

noncomputable section

private theorem row (a : Chord) (z : Nat→Point) (x : Fin 18→ℝ)
    (pins : ∀i : Fin 18,z i.val=boundaryPoint (x i)) :
    Energy.Graph.RoundedSchurAngles.energy 1 (time x a)=sqDist (z (src a.val).val) (z (dst a.val).val) := by
  rw [pins,pins]
  have h := Four.B18Actual.FourCircle.unit_chord (x (src a.val)) (x (dst a.val)+(wrap (src a.val) (dst a.val):ℝ))
  rw [Four.B18Actual.FourCircle.seam_point] at h
  rw [time,arc_gap,show x (dst a.val)-x (src a.val)+(wrap (src a.val) (dst a.val):ℝ)=
    x (dst a.val)+(wrap (src a.val) (dst a.val):ℝ)-x (src a.val) by ring]
  exact h.symm

private theorem collect (es : List (Chord×Nat)) (f : Chord→ℝ) :
    (∑a,(count es a:ℝ)*f a)=(es.map (fun p=>(p.2:ℝ)*f p.1)).sum := by
  induction es with
  | nil=>simp [count]
  | cons e es ih=>
    obtain ⟨j,w⟩:=e
    simp only [count,Nat.cast_add,add_mul,Finset.sum_add_distrib,List.map_cons,List.sum_cons,ih]
    simp [apply_ite,ite_mul]

private theorem project (es : List Edge) (z : Nat→Point) (x : Fin 18→ℝ)
    (pins : ∀i : Fin 18,z i.val=boundaryPoint (x i)) :
    ((chordCosts es).map (fun p=>(p.2:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time x p.1))).sum ≤ cost z es := by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    obtain ⟨i,j,w⟩:=e
    by_cases h : i<18 ∧ j<18 ∧ i≠j
    · let a : Fin 18:=⟨i,h.1⟩
      let b : Fin 18:=⟨j,h.2.1⟩
      have whereAt:=arcOf_bounds a b (by intro same;exact h.2.2 (congrArg Fin.val same))
      have real:=row (arcOf a b) z x pins
      have value : Energy.Graph.RoundedSchurAngles.energy 1 (time x (arcOf a b))=sqDist (z i) (z j):=by
        rcases whereAt with ⟨l,r⟩|⟨l,r⟩
        · rw [real,l,r]
        · rw [real,l,r];dsimp [a,b,sqDist];ring
      simp only [chordCosts,dite_eq_left h,List.map_cons,List.sum_cons,cost]
      exact add_le_add (le_of_eq (congrArg (fun u : ℝ=>(w:ℝ)*u) value)) ih
    · simp only [chordCosts,dite_eq_right h,cost]
      have pos : 0≤(w:ℝ)*sqDist (z i) (z j):=by unfold sqDist;positivity
      linarith only [ih,pos]

theorem anchor_floor (es : List Edge) (z : Nat→Point) (x : Fin 18→ℝ)
    (pins : ∀i : Fin 18,z i.val=boundaryPoint (x i)) :
    (∑a,(conduct es a:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time x a))≤cost z es := by
  have get (a : Chord) : conduct es a=count (chordCosts (run K9.Shell.Unequal.B18Actual.NineUnequal.pivots es)) a:=by
    simp [conduct,conductTable,Array.getD_eq_getD_getElem?]
  simp_rw [get]
  rw [collect]
  exact (project (run K9.Shell.Unequal.B18Actual.NineUnequal.pivots es) z x pins).trans (Classification.UnifiedKernels.SparseStars.run_cost z K9.Shell.Unequal.B18Actual.NineUnequal.pivots es)

theorem energy {r : ℝ} {fs : List (List Nat)} (F : Lenses.B18Actual.LensWindows.Frame r fs) (ws : List Nat)
    (legal : K9.Shell.Unequal.B18Actual.NineUnequal.coeff (original fs ws)≤unit) (nonneg : 0≤r) (cap : r≤upperRadius) :
    (∑a,(conduct (original fs ws) a:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time F.phase a))≤
      (unit:ℝ)*upperRadius^2 := by
  let z:=F.measure.point
  let es:=original fs ws
  have pins (j : Fin 18): z j.val=boundaryPoint (F.phase j):=F.pins j
  have bound (e : Edge) (h : e∈es) : sqDist (z e.1) (z e.2.1)≤upperRadius^2:=by
    obtain ⟨⟨⟨u,v⟩,w⟩,on,take⟩:=List.mem_filterMap.mp h
    dsimp only at take
    by_cases hw : w=0
    · simp [hw] at take
    · simp only [hw,↓reduceIte,Option.some.injEq] at take
      subst e
      exact (F.measure.wires _ (List.of_mem_zip on).1).trans (pow_le_pow_left₀ nonneg cap 2)
  exact (anchor_floor es z F.phase pins).trans ((K9.Shell.Unequal.B18Actual.NineUnequal.cost_le z es _ bound).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast legal) (sq_nonneg upperRadius)))

end
end DiskCovering.N30.Lower.B18.Planar.Phases.B18Actual.PhaseRods
