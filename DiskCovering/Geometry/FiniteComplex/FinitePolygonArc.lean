module

public import DiskCovering.Geometry.FiniteComplex.FinitePolygonLinks

@[expose] public section

/-! Explicit F₂ chains of consecutive boundary edges.  A chord together
with the forward boundary interval has a closed chain.  The coefficients
on boundary edges are computed from the original occurrence indices. -/

namespace DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.Data

open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F] (C : Data n F)

def boundaryEdge (i : Fin n) : C.Edge := C.edgeOfAdj (C.boundary_step i)

theorem boundaryEdge_val (i : Fin n) : (C.boundaryEdge i).val={i,finRotate n i} := rfl

theorem boundaryEdge_injective : Function.Injective C.boundaryEdge := by
  intro i j he
  exact C.rim_injective (congrArg Subtype.val he)

theorem boundaryEdge_mem_rim (i : Fin n) : (C.boundaryEdge i).val∈C.rim :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

def arcChain (a : Fin n) : ℕ→C.Edge→ZMod 2
  | 0 => 0
  | k+1 => arcChain a k + C.atom (C.boundaryEdge ((finRotate n)^[k] a))

theorem arcChain_sum (a : Fin n) (k : ℕ) :
    C.arcChain a k=∑ i∈Finset.range k,C.atom (C.boundaryEdge ((finRotate n)^[i] a)) := by
  induction k with
  | zero => simp [arcChain]
  | succ k ih => rw [arcChain,ih,Finset.sum_range_succ]

theorem arcChain_boundary (a : Fin n) (k : ℕ) :
    (incidence (Edge.src C) (Edge.dst C)).mulVecLin (C.arcChain a k)=
      C.endpoint a+C.endpoint ((finRotate n)^[k] a) := by
  induction k with
  | zero => funext v; simp [arcChain]
  | succ k ih =>
    rw [arcChain,map_add,ih,boundaryEdge,C.incidence_atom (C.boundary_step _),Function.iterate_succ_apply']
    funext v
    change (C.endpoint a v+C.endpoint ((finRotate n)^[k] a) v)+
      (C.endpoint ((finRotate n)^[k] a) v+
        C.endpoint (finRotate n ((finRotate n)^[k] a)) v)=_
    calc
      _=(C.endpoint a v+C.endpoint (finRotate n ((finRotate n)^[k] a)) v)+
        (C.endpoint ((finRotate n)^[k] a) v+C.endpoint ((finRotate n)^[k] a) v) := by ring
      _=_ := by simp

theorem arcChain_nonrim (a : Fin n) (k : ℕ) (e : C.Edge) (he : e.val∉C.rim) :
    C.arcChain a k e=0 := by
  rw [C.arcChain_sum]
  simp only [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hne : e≠C.boundaryEdge ((finRotate n)^[i] a) := by
    intro hh
    apply he
    rw [hh]
    exact C.boundaryEdge_mem_rim _
  simp [atom,hne]

theorem iterate_val_of_add_lt (_C : Data n F) (a : Fin n) {k : ℕ} (hk : a.val+k<n) :
    ((finRotate n)^[k] a).val=a.val+k := by
  rw [finRotate_iterate_val,Nat.mod_eq_of_lt hk]

theorem arcChain_boundary_value (a : Fin n) (k : ℕ) (hk : a.val+k<n) (v : Fin n) :
    C.arcChain a k (C.boundaryEdge v)=
      if a.val≤v.val ∧ v.val<a.val+k then (1 : ZMod 2) else 0 := by
  rw [C.arcChain_sum]
  simp only [Finset.sum_apply]
  have hterm (i : ℕ) (hi : i∈Finset.range k) :
      C.atom (C.boundaryEdge ((finRotate n)^[i] a)) (C.boundaryEdge v)=
        if v.val=a.val+i then (1 : ZMod 2) else 0 := by
    have hi' := Finset.mem_range.mp hi
    have hiff : C.boundaryEdge v=C.boundaryEdge ((finRotate n)^[i] a) ↔ v.val=a.val+i := by
      rw [C.boundaryEdge_injective.eq_iff,← Fin.val_inj,
        C.iterate_val_of_add_lt a (by omega)]
    simp only [atom,hiff]
  rw [Finset.sum_congr rfl hterm]
  by_cases hv : a.val≤v.val ∧ v.val<a.val+k
  · rw [ite_eq_left hv]
    have hm : v.val-a.val∈Finset.range k := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem (v.val-a.val) hm]
    · rw [ite_eq_left (by omega)]
    · intro j hj hne
      have hneq : v.val≠a.val+j := by intro he; apply hne; omega
      exact ite_eq_right hneq
  · rw [ite_eq_right hv]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hne : v.val≠a.val+i := by intro he; apply hv; omega
    exact ite_eq_right hne

def intervalCycle (a b : Fin n) (hab : C.graph.Adj a b) : C.Edge→ZMod 2 :=
  C.atom (C.edgeOfAdj hab)+C.arcChain a (b.val-a.val)

theorem intervalCycle_closed {a b : Fin n} (hab : C.graph.Adj a b) (hlt : a.val<b.val) :
    (incidence (Edge.src C) (Edge.dst C)).mulVecLin (C.intervalCycle a b hab)=0 := by
  have he : (finRotate n)^[b.val-a.val] a=b := by
    apply Fin.ext
    rw [C.iterate_val_of_add_lt a (by omega)]
    omega
  rw [intervalCycle,map_add,C.incidence_atom,C.arcChain_boundary,he]
  funext v
  simp

theorem intervalCycle_nonrim_at_vertex {a b v : Fin n}
    (hab : C.graph.Adj a b) (hva : v≠a) (hvb : v≠b)
    (e : C.Edge) (he : e.val∉C.rim) (hv : v∈e.val) :
    C.intervalCycle a b hab e=0 := by
  have hne : e≠C.edgeOfAdj hab := by
    intro hh
    rw [hh] at hv
    simp [edgeOfAdj,hva,hvb] at hv
  simp only [intervalCycle,Pi.add_apply,atom,ite_eq_right hne,zero_add]
  exact C.arcChain_nonrim a _ e he

theorem intervalCycle_boundary_value {a b : Fin n} (hab : C.graph.Adj a b)
    (hlt : a.val<b.val) (hchord : ({a,b} : Finset (Fin n))∉C.rim) (v : Fin n) :
    C.intervalCycle a b hab (C.boundaryEdge v)=
      if a.val≤v.val ∧ v.val<b.val then (1 : ZMod 2) else 0 := by
  have hne : C.boundaryEdge v≠C.edgeOfAdj hab := by
    intro he
    have hh := C.boundaryEdge_mem_rim v
    rw [he] at hh
    exact hchord hh
  simp only [intervalCycle,Pi.add_apply,atom,ite_eq_right hne,zero_add]
  rw [C.arcChain_boundary_value a _ (by omega)]
  rw [show a.val+(b.val-a.val)=b.val by omega]

end
end DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.Data
