module

public import DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex

@[expose] public section

/-! The actual edge and face types of a finite polygon complex form an
exact F₂ cycle-filling system.  Connectivity is provided by the computed
boundary cycle; independence is provided by free-edge elimination. -/

namespace DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.Data

open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F] (C : Data n F)

def faceEdge (f : F) : Fin 3 → C.Edge := ![
  C.edgeOfAdj (C.valid f).1,
  C.edgeOfAdj (C.valid f).2.1,
  C.edgeOfAdj (C.valid f).2.2]

theorem faceEdge_injective (f : F) : Function.Injective (C.faceEdge f) := by
  have h := C.distinct f
  intro i j he
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    have h₀ := congrArg (fun e : C.Edge => (C.tri f).a ∈ e.val) he
    have h₁ := congrArg (fun e : C.Edge => (C.tri f).b ∈ e.val) he
    have h₂ := congrArg (fun e : C.Edge => (C.tri f).c ∈ e.val) he
    simp [faceEdge,edgeOfAdj,h.1,h.2.1,h.1.symm,h.2.2.symm] at h₀ h₁ h₂

theorem faceEdge_touch (f : F) (i : Fin 3) : C.touch f (C.faceEdge f i) := by
  fin_cases i <;> simp [touch,faceEdge,edgeOfAdj,FiniteLinkEuler.Triangle.vertices,
    Finset.insert_subset_iff,Finset.singleton_subset_iff]

theorem touch_iff_faceEdge (f : F) (e : C.Edge) :
    C.touch f e ↔ ∃ i : Fin 3, C.faceEdge f i=e := by
  constructor
  · intro he
    have hp := (C.touch_iff f e).mp he
    have hne := Edge.ne C e
    simp only [FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp.1 with hs | hs | hs <;> rcases hp.2 with ht | ht | ht
    · exact False.elim (hne (hs.trans ht.symm))
    · refine ⟨0,?_⟩
      apply Subtype.ext
      rw [Edge.val_eq C e,hs,ht]
      rfl
    · refine ⟨2,?_⟩
      apply Subtype.ext
      rw [Edge.val_eq C e,hs,ht]
      simp [faceEdge,edgeOfAdj,Finset.pair_comm]
    · refine ⟨0,?_⟩
      apply Subtype.ext
      rw [Edge.val_eq C e,hs,ht]
      simp [faceEdge,edgeOfAdj,Finset.pair_comm]
    · exact False.elim (hne (hs.trans ht.symm))
    · refine ⟨1,?_⟩
      apply Subtype.ext
      rw [Edge.val_eq C e,hs,ht]
      rfl
    · refine ⟨2,?_⟩
      apply Subtype.ext
      rw [Edge.val_eq C e,hs,ht]
      rfl
    · refine ⟨1,?_⟩
      apply Subtype.ext
      rw [Edge.val_eq C e,hs,ht]
      simp [faceEdge,edgeOfAdj,Finset.pair_comm]
    · exact False.elim (hne (hs.trans ht.symm))
  · rintro ⟨i,rfl⟩
    exact C.faceEdge_touch f i

theorem faceBoundary_sum (f : F) (e : C.Edge) :
    C.faceBoundary f e = ∑ i : Fin 3, if C.faceEdge f i=e then (1 : ZMod 2) else 0 := by
  by_cases ht : C.touch f e
  · obtain ⟨i,hi⟩ := (C.touch_iff_faceEdge f e).mp ht
    have hiff (j : Fin 3) : C.faceEdge f j=e ↔ j=i := by
      rw [← hi]
      exact (C.faceEdge_injective f).eq_iff
    simp_rw [hiff]
    simp [faceBoundary,ht]
  · have hnone (i : Fin 3) : C.faceEdge f i≠e := by
      intro he
      exact ht ((C.touch_iff_faceEdge f e).mpr ⟨i,he⟩)
    simp [faceBoundary,ht,hnone]

theorem incidence_entry (v : Fin n) (e : C.Edge) :
    incidence (Edge.src C) (Edge.dst C) v e = if v∈e.val then (1 : ZMod 2) else 0 := by
  simp only [incidence,Edge.mem_iff C e]

theorem faceBoundary_closed (f : F) :
    (incidence (Edge.src C) (Edge.dst C)).mulVecLin (C.faceBoundary f)=0 := by
  funext v
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Pi.zero_apply]
  simp_rw [C.faceBoundary_sum f,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsingle (i : Fin 3) :
      (∑ e : C.Edge, incidence (Edge.src C) (Edge.dst C) v e *
        (if C.faceEdge f i=e then (1 : ZMod 2) else 0)) =
      incidence (Edge.src C) (Edge.dst C) v (C.faceEdge f i) := by simp
  simp_rw [hsingle,C.incidence_entry]
  have hd := C.distinct f
  rw [Fin.sum_univ_three]
  by_cases h₀ : v=(C.tri f).a
  · simp [faceEdge,edgeOfAdj,h₀,hd.1,hd.2.2.symm]; decide
  by_cases h₁ : v=(C.tri f).b
  · simp [faceEdge,edgeOfAdj,h₁,hd.1.symm,hd.2.1]; decide
  by_cases h₂ : v=(C.tri f).c
  · simp [faceEdge,edgeOfAdj,h₂,hd.2.1.symm,hd.2.2]; decide
  · simp [faceEdge,edgeOfAdj,h₀,h₁,h₂]

theorem label_connected : LabelConnected (Edge.src C) (Edge.dst C) := by
  intro x hx u v
  have hstep (i : Fin n) : x i=x (finRotate n i) := by
    let e := C.edgeOfAdj (C.boundary_step i)
    have hi : i∈e.val := by simp [e,edgeOfAdj]
    have hj : finRotate n i∈e.val := by simp [e,edgeOfAdj]
    rcases (Edge.mem_iff C e i).mp hi with hi | hi <;>
      rcases (Edge.mem_iff C e (finRotate n i)).mp hj with hj | hj
    · rw [hj,hi]
    · rw [hj,hi]; exact hx e
    · rw [hj,hi]; exact (hx e).symm
    · rw [hj,hi]
  have hiter (i : Fin n) (k : ℕ) : x i=x ((finRotate n)^[k] i) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hstep _)
  let z : Fin n := ⟨0,by have := C.size_ge_three; omega⟩
  have hzero (i : Fin n) : (finRotate n)^[i.val] z=i := by
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
    simp [z,Nat.mod_eq_of_lt i.isLt]
  have hu := hiter z u.val
  have hv := hiter z v.val
  rw [hzero] at hu hv
  exact hu.symm.trans hv

theorem exists_filling (cycle : C.Edge→ZMod 2)
    (hcycle : (incidence (Edge.src C) (Edge.dst C)).mulVecLin cycle=0) :
    ∃ coeff : F→ZMod 2, (∑ f,coeff f • C.faceBoundary f)=cycle := by
  let : NeZero n := ⟨by have := C.size_ge_three; omega⟩
  exact exists_cycle_filling (Edge.src C) (Edge.dst C) (Edge.ne C) C.label_connected
    C.faceBoundary C.independent C.faceBoundary_closed C.euler_types cycle hcycle

theorem existsUnique_filling (cycle : C.Edge→ZMod 2)
    (hcycle : (incidence (Edge.src C) (Edge.dst C)).mulVecLin cycle=0) :
    ∃! coeff : F→ZMod 2, (∑ f,coeff f • C.faceBoundary f)=cycle := by
  let : NeZero n := ⟨by have := C.size_ge_three; omega⟩
  exact existsUnique_cycle_filling (Edge.src C) (Edge.dst C) (Edge.ne C) C.label_connected
    C.faceBoundary C.independent C.faceBoundary_closed C.euler_types cycle hcycle

def atom (e : C.Edge) : C.Edge→ZMod 2 := fun d => if d=e then 1 else 0

def endpoint (_ : Data n F) (x : Fin n) : Fin n→ZMod 2 := fun v => if v=x then 1 else 0

@[simp] theorem add_self (x : ZMod 2) : x+x=0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc
    x+x=(2 : ZMod 2)*x := (two_mul x).symm
    _=0 := by rw [h2,zero_mul]

theorem incidence_atom {a b : Fin n} (hab : C.graph.Adj a b) :
    (incidence (Edge.src C) (Edge.dst C)).mulVecLin (C.atom (C.edgeOfAdj hab)) =
      C.endpoint a+C.endpoint b := by
  funext v
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  have he : (∑ e : C.Edge,incidence (Edge.src C) (Edge.dst C) v e *
      C.atom (C.edgeOfAdj hab) e)=incidence (Edge.src C) (Edge.dst C) v (C.edgeOfAdj hab) := by
    simp [atom]
  rw [he,C.incidence_entry]
  by_cases hva : v=a
  · subst v; simp [endpoint,edgeOfAdj,hab.1]
  by_cases hvb : v=b
  · subst v; simp [endpoint,edgeOfAdj,hab.1.symm]
  · simp [endpoint,edgeOfAdj,hva,hvb]

def walkChain : {a b : Fin n} → C.graph.Walk a b → C.Edge→ZMod 2
  | _,_,.nil => 0
  | _,_,.cons h p => C.atom (C.edgeOfAdj h)+walkChain p

@[simp] theorem walkChain_nil (a : Fin n) :
    C.walkChain (.nil : C.graph.Walk a a)=0 := rfl

@[simp] theorem walkChain_cons {a b d : Fin n} (hab : C.graph.Adj a b)
    (p : C.graph.Walk b d) :
    C.walkChain (.cons hab p)=C.atom (C.edgeOfAdj hab)+C.walkChain p := rfl

theorem walkChain_boundary {a b : Fin n} (p : C.graph.Walk a b) :
    (incidence (Edge.src C) (Edge.dst C)).mulVecLin (C.walkChain p)=
      C.endpoint a+C.endpoint b := by
  induction p with
  | nil => funext v; simp
  | @cons a b d hab p ih =>
    rw [walkChain_cons,map_add,C.incidence_atom hab,ih]
    funext v
    change (C.endpoint a v+C.endpoint b v)+(C.endpoint b v+C.endpoint d v)=_
    calc
      _=(C.endpoint a v+C.endpoint d v)+(C.endpoint b v+C.endpoint b v) := by ring
      _=_ := by simp

theorem closedWalk_cycle {a : Fin n} (p : C.graph.Walk a a) :
    (incidence (Edge.src C) (Edge.dst C)).mulVecLin (C.walkChain p)=0 := by
  rw [C.walkChain_boundary]
  funext v
  simp

def integral (w : C.Edge→ZMod 2) {a b : Fin n} (p : C.graph.Walk a b) : ZMod 2 :=
  ∑ e,w e*C.walkChain p e

@[simp] theorem integral_nil (w : C.Edge→ZMod 2) (a : Fin n) :
    C.integral w (.nil : C.graph.Walk a a)=0 := by simp [integral]

@[simp] theorem integral_cons (w : C.Edge→ZMod 2) {a b d : Fin n}
    (hab : C.graph.Adj a b) (p : C.graph.Walk b d) :
    C.integral w (.cons hab p)=w (C.edgeOfAdj hab)+C.integral w p := by
  simp [integral,walkChain_cons,mul_add,Finset.sum_add_distrib,atom]

theorem integral_append (w : C.Edge→ZMod 2) {a b d : Fin n}
    (p : C.graph.Walk a b) (q : C.graph.Walk b d) :
    C.integral w (p.append q)=C.integral w p+C.integral w q := by
  induction p with
  | nil => simp
  | cons h p ih => simp only [SimpleGraph.Walk.cons_append,integral_cons,ih,add_assoc]

theorem integral_zero_of_avoid (w : C.Edge→ZMod 2) (v : Fin n)
    (hw : ∀ e : C.Edge,v∉e.val→w e=0) {a b : Fin n}
    (p : C.graph.Walk a b) (hv : v∉p.support) : C.integral w p=0 := by
  revert hv
  induction p with
  | nil => intro _; simp
  | @cons a b d hab p ih =>
    intro hv
    have ha : v≠a := fun he => hv (by simp [he])
    have hb : v≠b := fun he => hv (by simp [he])
    have hp : v∉p.support := fun hh => hv (by simp [hh])
    rw [integral_cons,hw _ (by simp [edgeOfAdj,ha,hb]),ih hp,add_zero]

theorem closed_integral_zero (w : C.Edge→ZMod 2)
    (hface : ∀ f : F,∑ e,w e*C.faceBoundary f e=0)
    {a : Fin n} (p : C.graph.Walk a a) : C.integral w p=0 := by
  obtain ⟨coeff,hfill⟩ := C.exists_filling (C.walkChain p) (C.closedWalk_cycle p)
  unfold integral
  have hp (e : C.Edge) : C.walkChain p e=∑ f,coeff f*C.faceBoundary f e := by
    have hh := congrFun hfill e
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hh.symm
  simp_rw [hp,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f hf
  calc
    (∑ e,w e*(coeff f*C.faceBoundary f e)) = coeff f*∑ e,w e*C.faceBoundary f e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      ring
    _=0 := by rw [hface f,mul_zero]

end
end DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.Data
