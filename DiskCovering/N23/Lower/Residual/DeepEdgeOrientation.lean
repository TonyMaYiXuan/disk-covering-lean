module

public import DiskCovering.N23.Lower.Residual.B14ContractionChains
public import DiskCovering.N23.Lower.Geometry.FiniteBoundaryMap
meta import DiskCovering.N23.Lower.Residual.B14ContractionChains
meta import DiskCovering.N23.Lower.Geometry.FiniteBoundaryMap

@[expose] public section

/-! Orientation is recovered from the complete signed boundary and the
proved at-most-two face incidence. Consequently a surviving directed
edge cannot occur twice, and the computed boundary remains the same
seven original shallow edges. -/
namespace DiskCovering.N23.Lower.Residual.DeepEdgeOrientation

open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N23.Lower.Geometry.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped BigOperators Classical
noncomputable section

def weight {V : Type*} [DecidableEq V] (e d : V×V) : ℤ:=
  (if d=e then 1 else 0)-(if d=e.swap then 1 else 0)

def mapped (t : Triangle (Fin 9)) : Triangle (Fin 8):=
  ⟨DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse t.a,DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse t.b,
    DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse t.c⟩

private theorem basis_transport : ∀ (a b c : Fin 9) (e : Fin 8×Fin 8),
    a≠b → b≠c → c≠a →
    (∑ d∈directedEdges (⟨a,b,c⟩ : Triangle (Fin 9)),
      weight e (pairMap DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse d))=
      ∑ d∈directedEdges (mapped ⟨a,b,c⟩),weight e d := by native_decide

theorem transport (t : Triangle (Fin 9))
    (ht : t.a≠t.b ∧ t.b≠t.c ∧ t.c≠t.a) (e : Fin 8×Fin 8) :
    (∑ d∈directedEdges t,weight e (pairMap DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse d))=
      ∑ d∈directedEdges (mapped t),weight e d :=
  basis_transport t.a t.b t.c e ht.1 ht.2.1 ht.2.2

private theorem collapsed_root_zero : ∀ (a b c : Fin 9) (e : Fin 8×Fin 8),
    a≠b → b≠c → c≠a → (7 : Fin 9)∈({a,b,c} : Finset (Fin 9)) →
    (8 : Fin 9)∈({a,b,c} : Finset (Fin 9)) →
      (∑ d∈directedEdges (mapped (⟨a,b,c⟩ : Triangle (Fin 9))),weight e d)=0 := by native_decide

theorem removed_sum_zero (t : Triangle (Fin 9))
    (ht : t.a≠t.b ∧ t.b≠t.c ∧ t.c≠t.a)
    (hx : (7 : Fin 9)∈t.vertices) (hy : (8 : Fin 9)∈t.vertices) (e : Fin 8×Fin 8) :
    (∑ d∈directedEdges (mapped t),weight e d)=0 :=
  collapsed_root_zero t.a t.b t.c e ht.1 ht.2.1 ht.2.2 hx hy

section Counts
variable {V F : Type*} [DecidableEq V] [Fintype F] [DecidableEq F]
variable (tri : F→Triangle V)
variable (distinct : ∀ f,(tri f).a≠(tri f).b ∧ (tri f).b≠(tri f).c ∧ (tri f).c≠(tri f).a)

def positiveCount (e : V×V) : ℕ:=
  ((Finset.univ : Finset F).filter (fun f=>e∈directedEdges (tri f))).card

include distinct in
omit [Fintype F] [DecidableEq F] in
theorem no_reverse (f : F) (e : V×V) (he : e∈directedEdges (tri f)) :
    e.swap∉directedEdges (tri f) := by
  have hd:=distinct f
  rcases e with ⟨a,b⟩
  simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Prod.swap_prod_mk]
    at he ⊢
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all [eq_comm]

include distinct in
theorem touching_count (e : V×V) :
    ((Finset.univ : Finset F).filter (fun f=>e∈directedEdges (tri f) ∨
      e.swap∈directedEdges (tri f))).card=positiveCount tri e+positiveCount tri e.swap := by
  have hd : Disjoint
      ((Finset.univ : Finset F).filter (fun f=>e∈directedEdges (tri f)))
      ((Finset.univ : Finset F).filter (fun f=>e.swap∈directedEdges (tri f))) := by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    exact no_reverse tri distinct f e (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
  have heq : ((Finset.univ : Finset F).filter (fun f=>e∈directedEdges (tri f) ∨
      e.swap∈directedEdges (tri f)))=
      ((Finset.univ : Finset F).filter (fun f=>e∈directedEdges (tri f)))∪
      ((Finset.univ : Finset F).filter (fun f=>e.swap∈directedEdges (tri f))) := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and]
  rw [heq,Finset.card_union_of_disjoint hd]
  rfl

omit [DecidableEq F] in
theorem sum_eq_counts (e : V×V) :
    (∑ f,∑ d∈directedEdges (tri f),weight e d)=
      (positiveCount tri e : ℤ)-(positiveCount tri e.swap : ℤ) := by
  unfold weight
  simp_rw [Finset.sum_sub_distrib]
  simp only [positiveCount,Finset.sum_ite_eq',Finset.card_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero]

include distinct in
theorem count_le_one (e : V×V)
    (hcount : ((Finset.univ : Finset F).filter (fun f=>e∈directedEdges (tri f) ∨
      e.swap∈directedEdges (tri f))).card≤2)
    (hsigned : (∑ f,∑ d∈directedEdges (tri f),weight e d)≤1) : positiveCount tri e≤1 := by
  rw [touching_count tri distinct e] at hcount
  rw [sum_eq_counts tri e] at hsigned
  omega

include distinct in
theorem directed_unique_of_balance (R : Finset (V×V))
    (hcount : ∀ e,((Finset.univ : Finset F).filter (fun f=>e∈directedEdges (tri f) ∨
      e.swap∈directedEdges (tri f))).card≤2)
    (hbalance : ∀ e,(∑ f,∑ d∈directedEdges (tri f),weight e d)=
      (if e∈R then (1 : ℤ) else 0)-(if e.swap∈R then 1 else 0)) :
    ∀ f g e,e∈directedEdges (tri f) → e∈directedEdges (tri g) → f=g := by
  intro f g e hf hg
  have hb : (∑ f,∑ d∈directedEdges (tri f),weight e d)≤1 := by
    rw [hbalance]
    split_ifs <;> norm_num
  exact Finset.card_le_one.mp (count_le_one tri distinct e (hcount e) hb)
    f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)
    g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩)

include distinct in
theorem boundary_of_balance (R : Finset (V×V))
    (hR : ∀ e∈R,e.swap∉R)
    (hcount : ∀ e,((Finset.univ : Finset F).filter (fun f=>e∈directedEdges (tri f) ∨
      e.swap∈directedEdges (tri f))).card≤2)
    (hbalance : ∀ e,(∑ f,∑ d∈directedEdges (tri f),weight e d)=
      (if e∈R then (1 : ℤ) else 0)-(if e.swap∈R then 1 else 0)) :
    boundaryEdges (Finset.univ : Finset F) (fun f=>directedEdges (tri f))=R := by
  have hm (e : V×V) : e∈allEdges (Finset.univ : Finset F) (fun f=>directedEdges (tri f)) ↔
      0<positiveCount tri e := by
    simp only [allEdges,Finset.mem_biUnion,Finset.mem_univ,true_and,
      positiveCount,Finset.card_pos,Finset.Nonempty,Finset.mem_filter]
  ext e
  have hsum:=hbalance e
  rw [sum_eq_counts tri e] at hsum
  have hc:=hcount e
  rw [touching_count tri distinct e] at hc
  rw [boundaryEdges,Finset.mem_filter,hm,hm]
  by_cases he : e∈R
  · have hs:=hR e he
    rw [ite_eq_left he,ite_eq_right hs] at hsum
    constructor
    · intro _;exact he
    · intro _;constructor <;> omega
  · by_cases hs : e.swap∈R
    · rw [ite_eq_right he,ite_eq_left hs] at hsum
      constructor
      · rintro ⟨hp,hn⟩;omega
      · exact fun h=>(he h).elim
    · rw [ite_eq_right he,ite_eq_right hs] at hsum
      constructor
      · rintro ⟨hp,hn⟩;omega
      · exact fun h=>(he h).elim
end Counts

end
end DiskCovering.N23.Lower.Residual.DeepEdgeOrientation
