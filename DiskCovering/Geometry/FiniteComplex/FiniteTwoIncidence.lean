module

public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists
public import DiskCovering.Geometry.FiniteComplex.FinitePathInner
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! A finite incidence lemma for a triangulated annulus.

For mixed triangles, the objects `F` are the original BBI/BII faces and
the objects `E` are the original BI edges.  Each face has exactly two such
edges, and every such edge has exactly two faces.  Two different
triangles cannot share both edges.  Thus the incidence dual has degree
two, with no contraction of faces or identification of witnesses.

Connectedness is deliberately separate: two-regularity alone does not
say that an annular collar has only one component.
-/

namespace DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence

open SimpleGraph
open DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical

noncomputable section

variable {F E : Type*} [Fintype F] [DecidableEq F]
  [Fintype E] [DecidableEq E]

structure System (F E : Type*) [Fintype F] [DecidableEq F]
    [Fintype E] [DecidableEq E] where
  incident : F → Finset E
  face_two : ∀ f, (incident f).card = 2
  edge_two : ∀ e, (Finset.univ.filter (fun f => e ∈ incident f)).card = 2
  one_shared : ∀ f g, f ≠ g → ∀ e ∈ incident f, e ∈ incident g →
    ∀ e' ∈ incident f, e' ∈ incident g → e = e'

namespace System

variable (S : System F E)

def graph : SimpleGraph F where
  Adj f g := f ≠ g ∧ ∃ e, e ∈ S.incident f ∧ e ∈ S.incident g
  symm := ⟨by
    rintro f g ⟨hne,e,hf,hg⟩
    exact ⟨hne.symm,e,hg,hf⟩⟩
  loopless := ⟨by
    intro f h
    exact h.1 rfl⟩

theorem exists_unique_other (f : F) (e : E) (he : e ∈ S.incident f) :
    ∃! g, g ≠ f ∧ e ∈ S.incident g := by
  classical
  let Q := Finset.univ.filter (fun g => e ∈ S.incident g)
  have hf : f ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  have hcard : (Q.erase f).card = 1 := by
    rw [Finset.card_erase_of_mem hf]
    simp only [Q, S.edge_two]
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hcard
  have hmem : g ∈ Q.erase f := by rw [hg]; simp
  have hprop : g ≠ f ∧ e ∈ S.incident g := by
    have h := Finset.mem_erase.mp hmem
    exact ⟨h.1,(Finset.mem_filter.mp h.2).2⟩
  refine ⟨g,hprop,?_⟩
  intro h hh
  have hm : h ∈ Q.erase f := Finset.mem_erase.mpr
    ⟨hh.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.2⟩⟩
  simpa only [hg,Finset.mem_singleton] using hm

def other (f : F) (e : {e // e ∈ S.incident f}) : F :=
  Classical.choose (S.exists_unique_other f e.val e.property)

theorem other_spec (f : F) (e : {e // e ∈ S.incident f}) :
    S.other f e ≠ f ∧ e.val ∈ S.incident (S.other f e) :=
  (Classical.choose_spec (S.exists_unique_other f e.val e.property)).1

theorem other_unique (f : F) (e : {e // e ∈ S.incident f}) (g : F)
    (hg : g ≠ f) (he : e.val ∈ S.incident g) : g = S.other f e :=
  (Classical.choose_spec (S.exists_unique_other f e.val e.property)).2 g ⟨hg,he⟩

theorem other_injective (f : F) : Function.Injective (S.other f) := by
  intro e e' h
  apply Subtype.ext
  have he := S.other_spec f e
  have he' := S.other_spec f e'
  rw [← h] at he'
  exact S.one_shared f (S.other f e) he.1.symm e.val e.property he.2
    e'.val e'.property he'.2

theorem degree_two (f : F) : S.graph.degree f = 2 := by
  classical
  let toNeighbor : {e // e ∈ S.incident f} → {g // S.graph.Adj f g} :=
    fun e => ⟨S.other f e,(S.other_spec f e).1.symm,e.val,e.property,
      (S.other_spec f e).2⟩
  have hinj : Function.Injective toNeighbor := by
    intro e e' h
    exact S.other_injective f (congrArg Subtype.val h)
  have hsurj : Function.Surjective toNeighbor := by
    rintro ⟨g,hne,e,hef,heg⟩
    refine ⟨⟨e,hef⟩,?_⟩
    apply Subtype.ext
    exact (S.other_unique f ⟨e,hef⟩ g hne.symm heg).symm
  have hc := Fintype.card_congr (Equiv.ofBijective toNeighbor ⟨hinj,hsurj⟩)
  have hleft : Fintype.card {e // e ∈ S.incident f} = 2 := by
    simpa using S.face_two f
  have hright : Fintype.card {g // S.graph.Adj f g} = S.graph.degree f :=
    S.graph.card_neighborSet_eq_degree f
  rw [hleft,hright] at hc
  exact hc.symm

/-- A cyclic ordering of all original faces, retaining each original
face exactly once and retaining all and only the original BI adjacencies. -/
theorem ordered_faces (hconn : S.graph.Connected) :
    ∃ xs : List F, xs.Nodup ∧ 3 ≤ xs.length ∧ (∀ f, f ∈ xs) ∧
      ∀ f g, S.graph.Adj f g ↔
        s(f,g) ∈ (cyclePairs xs).map (fun fg => s(fg.1,fg.2)) :=
  exists_ordered_cycle_of_degree_two S.graph hconn S.degree_two

theorem ordered_faces_length {xs : List F} (hnd : xs.Nodup)
    (hfull : ∀ f, f ∈ xs) : xs.length = Fintype.card F := by
  have hall : xs.toFinset = Finset.univ := by
    ext f
    simp [hfull f]
  rw [← List.toFinset_card_of_nodup hnd,hall,Finset.card_univ]

/-- In particular the mixed-face cycle has exactly the original number
of faces.  No extra connected component is dropped by taking a walk. -/
theorem complete_cycle (hconn : S.graph.Connected) :
    ∃ xs : List F, xs.Nodup ∧ xs.length = Fintype.card F ∧
      3 ≤ xs.length ∧ (∀ f, f ∈ xs) ∧
      ∀ f g, S.graph.Adj f g ↔
        s(f,g) ∈ (cyclePairs xs).map (fun fg => s(fg.1,fg.2)) := by
  obtain ⟨xs,hnd,hlen,hfull,hadj⟩ := S.ordered_faces hconn
  exact ⟨xs,hnd,ordered_faces_length hnd hfull,hlen,hfull,hadj⟩

end System
end
end DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence
