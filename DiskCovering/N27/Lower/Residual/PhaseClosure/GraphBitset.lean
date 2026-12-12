module

public import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch

@[expose] public section

/-! One unordered edge convention, shared by all 27-site tables.
The bit number is exactly 27*min(a,b)+max(a,b); self edges are false.
Graph bindings check every original label pair before a mask is interpreted.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval
open DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport

def index (a b : Fin 27) : Nat := 27*min a.val b.val+max a.val b.val

def edge (mask : Nat) (a b : Fin 27) : Bool :=
  decide (a≠b) && mask.testBit (index a b)

theorem edge_comm (mask : Nat) (a b : Fin 27) : edge mask a b=edge mask b a := by
  simp only [edge,index,ne_comm,min_comm,max_comm]

def target {B : Nat} (owners : Fin B → Fin 27) (mask : Nat) : Target B 27 :=
  ⟨owners,edge mask⟩

def edges (mask : Nat) : Finset (Fin 27 × Fin 27) :=
  Finset.univ.filter fun p => edge mask p.1 p.2=true

@[simp] theorem mem_edges (mask : Nat) (a b : Fin 27) :
    (a,b) ∈ edges mask ↔ edge mask a b=true := by
  simp only [edges,Finset.mem_filter,Finset.mem_univ,true_and]

theorem edge_or (a b : Nat) (u v : Fin 27) :
    edge (a ||| b) u v = (edge a u v || edge b u v) := by
  simp only [edge,Nat.testBit_or]
  cases decide (u≠v) <;> simp

theorem edge_and (a b : Nat) (u v : Fin 27) :
    edge (a &&& b) u v = (edge a u v && edge b u v) := by
  simp only [edge,Nat.testBit_and]
  cases decide (u≠v) <;> simp

theorem edge_union (masks : List Nat) (u v : Fin 27) :
    edge (DiskCovering.Exact.Certificate.FiniteBitset.union masks) u v=true ↔
      ∃ mask ∈ masks, edge mask u v=true := by
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq]
  change (u≠v ∧ DiskCovering.Exact.Certificate.FiniteBitset.mem (DiskCovering.Exact.Certificate.FiniteBitset.union masks) (index u v)=true) ↔ _
  rw [DiskCovering.Exact.Certificate.FiniteBitset.mem_union]
  constructor
  · rintro ⟨hn,m,hm,hb⟩
    exact ⟨m,hm,hn,hb⟩
  · rintro ⟨m,hm,hn,hb⟩
    exact ⟨hn,m,hm,hb⟩

def checkBinding (mask : Nat) (actual : Fin 27 → Fin 27 → Bool) : Bool :=
  (List.finRange 27).all fun a =>
    (List.finRange 27).all fun b => decide (edge mask a b=actual a b)

theorem checkBinding_sound {mask : Nat} {actual : Fin 27 → Fin 27 → Bool}
    (hc : checkBinding mask actual=true) (a b : Fin 27) : edge mask a b=actual a b :=
  of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hc a (List.mem_finRange a)) b (List.mem_finRange b))

theorem checkBinding_complete {mask : Nat} {actual : Fin 27 → Fin 27 → Bool}
    (h : ∀ a b, edge mask a b=actual a b) : checkBinding mask actual=true := by
  apply List.all_eq_true.mpr
  intro a _
  apply List.all_eq_true.mpr
  intro b _
  exact decide_eq_true (h a b)

theorem included_of_bits {B : Nat} (owners : Fin B → Fin 27) {a b : Nat}
    (h : DiskCovering.Exact.Certificate.FiniteBitset.checkSubset 729 a b=true) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Included (target owners a) (target owners b) := by
  refine ⟨rfl,?_⟩
  intro u v hab
  have hh := Bool.and_eq_true_iff.mp hab
  have hi : index u v < 729 := by
    unfold index
    have hu := u.isLt
    have hv := v.isLt
    have hmin : min u.val v.val < 27 := lt_of_le_of_lt (Nat.min_le_left _ _) hu
    have hmax : max u.val v.val < 27 := max_lt hu hv
    omega
  have hm : (⟨index u v,hi⟩ : Fin 729) ∈ DiskCovering.Exact.Certificate.FiniteBitset.members 729 a :=
    DiskCovering.Exact.Certificate.FiniteBitset.mem_members.mpr hh.2
  have ht := DiskCovering.Exact.Certificate.FiniteBitset.checkSubset_sound h hm
  exact Bool.and_eq_true_iff.mpr ⟨hh.1,DiskCovering.Exact.Certificate.FiniteBitset.mem_members.mp ht⟩






end DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset
