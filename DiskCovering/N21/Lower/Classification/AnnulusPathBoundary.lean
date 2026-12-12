module

public import DiskCovering.Geometry.FiniteComplex.FinitePathInner
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! Exact finite boundary accounting for nonrepeating physical fan paths.
Each path keeps its original first and last vertex.  Its oriented edge
sum telescopes, including the one-vertex path with no edge. -/

namespace DiskCovering.N21.Lower.Classification.AnnulusPathBoundary

open scoped BigOperators
noncomputable section

variable {α : Type*} [DecidableEq α]

def edges (xs : List α) : Finset (α×α) := (xs.zip xs.tail).toFinset

@[simp] theorem mem_edges (xs : List α) (a b : α) :
    (a,b)∈edges xs ↔ (a,b)∈xs.zip xs.tail := by simp [edges]

@[simp] theorem edges_nil : edges ([] : List α)=∅ := by simp [edges]

@[simp] theorem edges_singleton (a : α) : edges [a]=∅ := by simp [edges]

@[simp] theorem edges_cons_cons (a b : α) (xs : List α) :
    edges (a::b::xs)=insert (a,b) (edges (b::xs)) := by simp [edges]

theorem endpoints_mem {xs : List α} {a b : α} (hab : (a,b)∈edges xs) :
    a∈xs ∧ b∈xs := by
  obtain ⟨k,hk,hka,hkb⟩ := Geometry.FiniteComplex.FinitePathInner.index_of_consecutive_pair xs a b
    ((mem_edges xs a b).mp hab)
  exact ⟨hka ▸ List.getElem_mem (by omega),hkb ▸ List.getElem_mem hk⟩

theorem edge_ne {xs : List α} (hnd : xs.Nodup) {a b : α}
    (hab : (a,b)∈edges xs) : a≠b := by
  obtain ⟨k,hk,hka,hkb⟩ := Geometry.FiniteComplex.FinitePathInner.index_of_consecutive_pair xs a b
    ((mem_edges xs a b).mp hab)
  intro he
  have hh : k=k+1 := hnd.getElem_inj_iff.mp (hka.trans (he.trans hkb.symm))
  omega

theorem no_reverse {xs : List α} (hnd : xs.Nodup) {a b : α}
    (hab : (a,b)∈edges xs) : (b,a)∉edges xs := by
  intro hba
  obtain ⟨p,hp,hpa,hpb⟩ := Geometry.FiniteComplex.FinitePathInner.index_of_consecutive_pair xs a b
    ((mem_edges xs a b).mp hab)
  obtain ⟨q,hq,hqb,hqa⟩ := Geometry.FiniteComplex.FinitePathInner.index_of_consecutive_pair xs b a
    ((mem_edges xs b a).mp hba)
  have h0 : p=q+1 := hnd.getElem_inj_iff.mp (hpa.trans hqa.symm)
  have h1 : p+1=q := hnd.getElem_inj_iff.mp (hpb.trans hqb.symm)
  omega

theorem singleton_of_edges_empty {xs : List α} (hne : xs≠[]) (he : edges xs=∅) :
    ∃ a,xs=[a] := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons a xs =>
    cases xs with
    | nil => exact ⟨a,rfl⟩
    | cons b xs =>
      have hm : (a,b)∈edges (a::b::xs) := by simp
      rw [he] at hm
      simp at hm

omit [DecidableEq α] in
theorem last_mem {xs : List α} {a : α} (ha : xs.getLast?=some a) : a∈xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    cases xs with
    | nil => simpa using ha.symm
    | cons y ys => exact List.mem_cons_of_mem x (ih ha)

omit [DecidableEq α] in
theorem singleton_of_equal_endpoints {xs : List α} (hnd : xs.Nodup)
    {a : α} (hfirst : xs.head?=some a) (hlast : xs.getLast?=some a) : xs=[a] := by
  cases xs with
  | nil => simp at hfirst
  | cons x xs =>
    have hxa : x=a := by simpa using hfirst
    subst x
    cases xs with
    | nil => rfl
    | cons y ys =>
      have ha : a∈y::ys := last_mem hlast
      exact False.elim ((List.nodup_cons.mp hnd).1 ha)

/-- The finite set of edges has the same boundary as the physical path.
No multiplicities are lost: nodup makes the newly inserted edge disjoint
from the remaining path at every induction step. -/
theorem flux {W : Type*} [AddCommGroup W] (f : α→W)
    (xs : List α) (hnd : xs.Nodup) :
    (∑ e∈edges xs, (f e.1-f e.2))=
      (xs.head?.map f).getD 0-(xs.getLast?.map f).getD 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b xs =>
      have ha : a∉b::xs := (List.nodup_cons.mp hnd).1
      have htail : (b::xs).Nodup := (List.nodup_cons.mp hnd).2
      have hnot : (a,b)∉edges (b::xs) := by
        intro h
        exact ha (endpoints_mem h).1
      rw [edges_cons_cons,Finset.sum_insert hnot,ih htail]
      simp

/-- Vanishing of every integer vertex potential is exact equality of
the finite incoming and outgoing edge counts. -/
theorem balanced_of_flux [Fintype α] (E : Finset (α×α))
    (hflux : ∀ f : α→ℤ,(∑ e∈E, (f e.1-f e.2))=0) :
    Geometry.FiniteComplex.FiniteDirectedCycles.Balanced E := by
  intro v
  have hh := hflux (fun x=>if x=v then 1 else 0)
  have hout : (∑ e∈E,if e.1=v then (1 : ℤ) else 0)=
      ((Geometry.FiniteComplex.FiniteDirectedCycles.outgoing E v).card : ℤ) := by
    simp [Geometry.FiniteComplex.FiniteDirectedCycles.outgoing]
  have hin : (∑ e∈E,if e.2=v then (1 : ℤ) else 0)=
      ((Geometry.FiniteComplex.FiniteDirectedCycles.incoming E v).card : ℤ) := by
    simp [Geometry.FiniteComplex.FiniteDirectedCycles.incoming]
  rw [Finset.sum_sub_distrib,hout,hin] at hh
  exact_mod_cast sub_eq_zero.mp hh

end
end DiskCovering.N21.Lower.Classification.AnnulusPathBoundary
