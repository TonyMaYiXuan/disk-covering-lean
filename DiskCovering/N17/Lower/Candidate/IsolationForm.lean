module

public import DiskCovering.N17.Root.OriginalData
public import DiskCovering.Energy.Graph.AnchorIsolation
public import DiskCovering.Energy.Graph.IntervalMatrixPositive

@[expose] public section

/-! The actual 82-variable quadratic form of the original N17 KKT system.

All rows below are derived from the same 63 rods and eleven movable unit
anchors as `OriginalData`.  The construction is a sum of rank-one matrices;
this gives both its exact geometric interpretation and its interval bounds
without a handwritten 82-by-82 symbolic expansion.
-/

namespace DiskCovering.N17.Lower.Candidate.IsolationForm
open Geometry.Basic (dot sqNorm vsub)

open scoped BigOperators
open Exact.Interval Energy.Graph.IntervalMatrixPositive Energy.Graph.GramDomination

def gamma : ℚ := 600
def nu : ℚ := 11/1000
def lam : ℚ := 17/10000
def ballSquared : ℚ := (27/250)^2

def anchor (a : Fin 11) : Fin 42 := ⟨a.val+1, by omega⟩
def weightIndex (e : Fin 63) : Fin 157 := ⟨83+e.val, by omega⟩
def muIndex (a : Fin 11) : Fin 157 := ⟨146+a.val, by omega⟩

noncomputable def weight (x : Fin 157 → ℝ) (e : Fin 63) : ℝ := x (weightIndex e)
noncomputable def mu (x : Fin 157 → ℝ) (a : Fin 11) : ℝ := x (muIndex a)

def freeIndex (v : Fin 42) (d : Fin 2) (_h : v.val ≠ 0) : Fin 82 :=
  ⟨2*(v.val-1)+d.val, by have := v.isLt; have := d.isLt; omega⟩

def coordRow (v : Fin 42) (d : Fin 2) (i : Fin 82) : ℚ :=
  if h : v.val = 0 then 0 else if i = freeIndex v d h then 1 else 0

def incidence (e : Fin 63) (d : Fin 2) (i : Fin 82) : ℚ :=
  coordRow (Root.OriginalData.edges e).1 d i - coordRow (Root.OriginalData.edges e).2 d i

noncomputable def component (p : Point) (d : Fin 2) : ℝ :=
  if d = 0 then p.1 else p.2

noncomputable def lin (f : Fin 82 → ℝ) (d : Fin 82 → ℝ) : ℝ := ∑ i, f i * d i

noncomputable def vectorNode (d : Fin 82 → ℝ) (v : Fin 42) : Point :=
  (lin (fun i => (coordRow v 0 i : ℝ)) d,
   lin (fun i => (coordRow v 1 i : ℝ)) d)

@[simp] theorem component_zero (p : Point) : component p 0 = p.1 := by
  simp [component]
@[simp] theorem component_one (p : Point) : component p 1 = p.2 := by
  simp [component]

theorem component_vectorNode (d : Fin 82 → ℝ) (v : Fin 42) (k : Fin 2) :
    component (vectorNode d v) k = lin (fun i => (coordRow v k i : ℝ)) d := by
  fin_cases k <;> simp [vectorNode, component]

theorem lin_coord (d : Fin 82 → ℝ) (v : Fin 42) (k : Fin 2) :
    lin (fun i => (coordRow v k i : ℝ)) d =
      if h : v.val = 0 then 0 else d (freeIndex v k h) := by
  by_cases h : v.val = 0 <;> simp [lin, coordRow, h, apply_ite]

theorem lin_incidence (d : Fin 82 → ℝ) (e : Fin 63) (k : Fin 2) :
    lin (fun i => (incidence e k i : ℝ)) d =
      component (vsub (vectorNode d (Root.OriginalData.edges e).1)
        (vectorNode d (Root.OriginalData.edges e).2)) k := by
  simp only [lin, incidence, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  fin_cases k <;> simp [component, vectorNode, vsub, lin]

abbrev Row := (Fin 63 × Fin 2) ⊕ ((Fin 11 × Fin 2) ⊕ (Fin 63 ⊕ Fin 11))

noncomputable def rodJac (x : Fin 157 → ℝ) (e : Fin 63) (i : Fin 82) : ℝ :=
  let a := Root.OriginalData.node x (Root.OriginalData.edges e).1
  let b := Root.OriginalData.node x (Root.OriginalData.edges e).2
  2*((a.1-b.1)*(incidence e 0 i : ℝ)+(a.2-b.2)*(incidence e 1 i : ℝ))

noncomputable def unitJac (x : Fin 157 → ℝ) (a : Fin 11) (i : Fin 82) : ℝ :=
  let p := Root.OriginalData.node x (anchor a)
  2*(p.1*(coordRow (anchor a) 0 i : ℝ)+p.2*(coordRow (anchor a) 1 i : ℝ))

noncomputable def factor (x : Fin 157 → ℝ) : Row → Fin 82 → ℝ
  | .inl (e,d), i => incidence e d i
  | .inr (.inl (a,d)), i => coordRow (anchor a) d i
  | .inr (.inr (.inl e)), i => rodJac x e i
  | .inr (.inr (.inr a)), i => unitJac x a i

noncomputable def pivot (x : Fin 157 → ℝ) : Row → ℝ
  | .inl (e,_) => weight x e
  | .inr (.inl (a,_)) => mu x a - (lam : ℝ)
  | .inr (.inr (.inl e)) => (gamma : ℝ) * (weight x e)^2
  | .inr (.inr (.inr _)) => (gamma : ℝ) * (nu : ℝ)^2

noncomputable def matrix (x : Fin 157 → ℝ) (i j : Fin 82) : ℝ :=
  ∑ k : Row, pivot x k * factor x k i * factor x k j

theorem lin_rodJac (x : Fin 157 → ℝ) (d : Fin 82 → ℝ) (e : Fin 63) :
    lin (rodJac x e) d =
      2*dot (vsub (Root.OriginalData.node x (Root.OriginalData.edges e).1)
        (Root.OriginalData.node x (Root.OriginalData.edges e).2))
        (vsub (vectorNode d (Root.OriginalData.edges e).1)
          (vectorNode d (Root.OriginalData.edges e).2)) := by
  have h0 := lin_incidence d e 0
  have h1 := lin_incidence d e 1
  simp only [lin, rodJac, mul_add, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  dsimp [lin] at h0 h1
  rw [h0,h1]
  simp [component,dot,vsub]
  ring

theorem lin_unitJac (x : Fin 157 → ℝ) (d : Fin 82 → ℝ) (a : Fin 11) :
    lin (unitJac x a) d =
      2*dot (Root.OriginalData.node x (anchor a)) (vectorNode d (anchor a)) := by
  simp only [lin, unitJac, mul_add, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  simp [dot,vectorNode,lin]
  ring

theorem matrix_energy (x : Fin 157 → ℝ) (d : Fin 82 → ℝ) :
    quad (matrix x) d =
      (∑ e, weight x e * sqDist (vectorNode d (Root.OriginalData.edges e).1)
        (vectorNode d (Root.OriginalData.edges e).2)) +
      (∑ a, mu x a * sqNorm (vectorNode d (anchor a))) +
      (gamma : ℝ) *
        ((∑ e, (weight x e * (2*dot
          (vsub (Root.OriginalData.node x (Root.OriginalData.edges e).1)
            (Root.OriginalData.node x (Root.OriginalData.edges e).2))
          (vsub (vectorNode d (Root.OriginalData.edges e).1)
            (vectorNode d (Root.OriginalData.edges e).2))))^2) +
        (nu : ℝ)^2 * (∑ a, (2*dot (Root.OriginalData.node x (anchor a))
          (vectorNode d (anchor a)))^2)) -
      (lam : ℝ) * (∑ a, sqNorm (vectorNode d (anchor a))) := by
  rw [quad_gram_identity (matrix x) (factor x) (pivot x) (fun _ _ => rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, factor, pivot]
  change ((∑ e, ∑ k : Fin 2, weight x e *
      (lin (fun i => (incidence e k i : ℝ)) d)^2) +
    ((∑ a, ∑ k : Fin 2, (mu x a-(lam : ℝ)) *
      (lin (fun i => (coordRow (anchor a) k i : ℝ)) d)^2) +
    ((∑ e, (gamma : ℝ)*(weight x e)^2*(lin (rodJac x e) d)^2) +
     (∑ a, (gamma : ℝ)*(nu : ℝ)^2*(lin (unitJac x a) d)^2)))) = _
  simp_rw [lin_incidence, lin_rodJac, lin_unitJac]
  have hfactor (f : Fin 63 → ℝ) :
      (∑ e, (gamma : ℝ) * (weight x e)^2 * (f e)^2) =
        (gamma : ℝ) * ∑ e, (weight x e * f e)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hfactor]
  simp only [Fin.sum_univ_two, component_zero, component_one, vsub,
    sqDist, sqNorm, vectorNode]
  simp only [sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_pow, ← Finset.mul_sum]
  ring

def bounds (i : Fin 157) : Bounds :=
  ⟨Root.OriginalData.center i-Root.OriginalData.boxRadius,
    Root.OriginalData.center i+Root.OriginalData.boxRadius⟩

theorem bounds_contains (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x) (i : Fin 157) :
    Contains (bounds i) (x i) := by
  have h := _root_.abs_le.mp (hx i)
  constructor <;> dsimp [bounds] <;> push_cast <;> linarith [h.1,h.2]

def nodeBounds (v : Fin 42) : Bounds × Bounds :=
  if h : v.val = 0 then (pointBounds 1,pointBounds 0) else
    (bounds ⟨2*(v.val-1),by omega⟩,bounds ⟨2*(v.val-1)+1,by omega⟩)

theorem nodeBounds_contains (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x) (v : Fin 42) :
    Contains (nodeBounds v).1 (Root.OriginalData.node x v).1 ∧
    Contains (nodeBounds v).2 (Root.OriginalData.node x v).2 := by
  by_cases h : v.val = 0
  · simp [nodeBounds, Root.OriginalData.node, h, pointBounds, Contains]
  · simp only [nodeBounds, Root.OriginalData.node, dite_eq_right h]
    exact ⟨bounds_contains x hx _,bounds_contains x hx _⟩

def rodJacBounds (e : Fin 63) (i : Fin 82) : Bounds :=
  let a := nodeBounds (Root.OriginalData.edges e).1
  let b := nodeBounds (Root.OriginalData.edges e).2
  scaleBounds (addBounds
    (scaleBounds (subBounds a.1 b.1) (incidence e 0 i))
    (scaleBounds (subBounds a.2 b.2) (incidence e 1 i))) 2

def unitJacBounds (a : Fin 11) (i : Fin 82) : Bounds :=
  let p := nodeBounds (anchor a)
  scaleBounds (addBounds (scaleBounds p.1 (coordRow (anchor a) 0 i))
    (scaleBounds p.2 (coordRow (anchor a) 1 i))) 2

def factorBounds : Row → Fin 82 → Bounds
  | .inl (e,d), i => pointBounds (incidence e d i)
  | .inr (.inl (a,d)), i => pointBounds (coordRow (anchor a) d i)
  | .inr (.inr (.inl e)), i => rodJacBounds e i
  | .inr (.inr (.inr a)), i => unitJacBounds a i

def pivotBounds : Row → Bounds
  | .inl (e,_) => bounds (weightIndex e)
  | .inr (.inl (a,_)) => subBounds (bounds (muIndex a)) (pointBounds lam)
  | .inr (.inr (.inl e)) =>
      scaleBounds (mulBounds (bounds (weightIndex e)) (bounds (weightIndex e))) gamma
  | .inr (.inr (.inr _)) => pointBounds (gamma*nu^2)

def matrixBounds (i j : Fin 82) : Bounds :=
  sumBounds (fun k : Row => mulBounds
    (mulBounds (pivotBounds k) (factorBounds k i)) (factorBounds k j))

theorem factorBounds_contains (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x)
    (k : Row) (i : Fin 82) : Contains (factorBounds k i) (factor x k i) := by
  rcases k with ⟨e,d⟩ | (⟨a,d⟩ | (e | a))
  · exact pointBounds_contains _
  · exact pointBounds_contains _
  · have ha := nodeBounds_contains x hx (Root.OriginalData.edges e).1
    have hb := nodeBounds_contains x hx (Root.OriginalData.edges e).2
    have h := scaleBounds_contains (addBounds_contains
      (scaleBounds_contains (subBounds_contains ha.1 hb.1) (incidence e 0 i))
      (scaleBounds_contains (subBounds_contains ha.2 hb.2) (incidence e 1 i))) 2
    simpa only [factorBounds, rodJacBounds, factor, rodJac, Rat.cast_ofNat,
      mul_comm _ (2 : ℝ)] using h
  · have hp := nodeBounds_contains x hx (anchor a)
    have h := scaleBounds_contains (addBounds_contains
      (scaleBounds_contains hp.1 (coordRow (anchor a) 0 i))
      (scaleBounds_contains hp.2 (coordRow (anchor a) 1 i))) 2
    simpa only [factorBounds, unitJacBounds, factor, unitJac, Rat.cast_ofNat,
      mul_comm _ (2 : ℝ)] using h

theorem pivotBounds_contains (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x)
    (k : Row) : Contains (pivotBounds k) (pivot x k) := by
  rcases k with ⟨e,d⟩ | (⟨a,d⟩ | (e | a))
  · exact bounds_contains x hx _
  · exact subBounds_contains (bounds_contains x hx _) (pointBounds_contains lam)
  · have h := scaleBounds_contains
      (mulBounds_contains (bounds_contains x hx (weightIndex e))
        (bounds_contains x hx (weightIndex e))) gamma
    simpa only [pivotBounds,pivot,weight,pow_two,mul_comm _ (gamma : ℝ)] using h
  · have h := pointBounds_contains (gamma * nu^2)
    push_cast at h
    exact h

theorem matrixBounds_contains (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x)
    (i j : Fin 82) : Contains (matrixBounds i j) (matrix x i j) :=
  sumBounds_contains (fun k => mulBounds_contains
    (mulBounds_contains (pivotBounds_contains x hx k) (factorBounds_contains x hx k i))
    (factorBounds_contains x hx k j))

def freeNode (i : Fin 82) : Fin 42 := ⟨i.val/2+1, by have := i.isLt; omega⟩
def freeDimension (i : Fin 82) : Fin 2 := ⟨i.val%2, Nat.mod_lt _ (by decide)⟩

noncomputable def flatten (D : Fin 42 → Point) (i : Fin 82) : ℝ :=
  component (D (freeNode i)) (freeDimension i)

theorem freeNode_index (v : Fin 42) (k : Fin 2) (hv : v.val ≠ 0) :
    freeNode (freeIndex v k hv) = v := by
  apply Fin.ext
  dsimp [freeNode,freeIndex]
  have := v.isLt
  have := k.isLt
  omega

theorem freeDimension_index (v : Fin 42) (k : Fin 2) (hv : v.val ≠ 0) :
    freeDimension (freeIndex v k hv) = k := by
  apply Fin.ext
  dsimp [freeDimension,freeIndex]
  have := k.isLt
  omega

theorem vectorNode_flatten (D : Fin 42 → Point) (hD : D 0 = (0,0)) (v : Fin 42) :
    vectorNode (flatten D) v = D v := by
  have hh (k : Fin 2) : lin (fun i => (coordRow v k i : ℝ)) (flatten D) =
      component (D v) k := by
    rw [lin_coord]
    by_cases hv : v.val = 0
    · have hv' : v = 0 := Fin.ext hv
      simp [hv',hD,component]
    · simp [hv,flatten,freeNode_index,freeDimension_index]
  apply Prod.ext
  · exact (hh 0).trans (component_zero _)
  · exact (hh 1).trans (component_one _)

theorem vectorNode_zero (v : Fin 42) : vectorNode 0 v = (0,0) := by
  simp [vectorNode,lin]

theorem flatten_ne_zero (ref q : Fin 42 → Point) (hzero : q 0 = ref 0)
    (hne : q ≠ ref) : flatten (fun v => vsub (q v) (ref v)) ≠ 0 := by
  intro hz
  apply hne
  funext v
  have h0 : vsub (q 0) (ref 0) = (0,0) := by simp [hzero,vsub]
  have hv := vectorNode_flatten (fun v => vsub (q v) (ref v)) h0 v
  rw [hz,vectorNode_zero] at hv
  apply Prod.ext <;> have hp := congrArg Prod.fst hv <;>
    have hq := congrArg Prod.snd hv <;> dsimp [vsub] at hp hq ⊢ <;> linarith

theorem matrix_augmented (x : Fin 157 → ℝ) (q : Fin 42 → Point)
    (hq : q 0 = Root.OriginalData.node x 0) :
    quad (matrix x) (flatten (fun v => vsub (q v) (Root.OriginalData.node x v))) =
      Energy.Graph.AnchorIsolation.augmented Root.OriginalData.edges anchor (Root.OriginalData.node x) q
        (weight x) (mu x) (gamma : ℝ) (nu : ℝ) (lam : ℝ) := by
  have h0 : vsub (q 0) (Root.OriginalData.node x 0) = (0,0) := by simp [hq,vsub]
  rw [matrix_energy]
  simp only [vectorNode_flatten (fun v => vsub (q v) (Root.OriginalData.node x v)) h0,
    Energy.Graph.AnchorIsolation.augmented,
    Energy.Graph.AnchorIsolation.rodVariation, Energy.Graph.AnchorIsolation.anchorVariation,
    Energy.Graph.AnchorIsolation.rodLinear]

end DiskCovering.N17.Lower.Candidate.IsolationForm
