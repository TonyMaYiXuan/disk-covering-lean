module

public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! A finite union of balanced face-edge families is balanced when no
directed edge is repeated. Cancelling opposite pairs preserves balance.
The boundary here is the boundary computed from the complete face family,
not a separately supplied cycle. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral

open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

variable {V F : Type*} [DecidableEq V] [DecidableEq F]

theorem balanced_union {E D : Finset (V × V)}
    (hE : Balanced E) (hD : Balanced D) (hd : Disjoint E D) :
    Balanced (E ∪ D) := by
  classical
  intro v
  have ho : Disjoint (outgoing E v) (outgoing D v) :=
    hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hi : Disjoint (incoming E v) (incoming D v) :=
    hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  simp only [outgoing, incoming, Finset.filter_union]
  dsimp only [outgoing, incoming] at ho hi
  rw [Finset.card_union_of_disjoint ho, Finset.card_union_of_disjoint hi]
  exact congrArg₂ (· + ·) (hE v) (hD v)

theorem allEdges_balanced (S : Finset F) (E : F → Finset (V × V))
    (hfaces : ∀ f ∈ S, Balanced (E f))
    (hunique : ∀ f ∈ S, ∀ g ∈ S, ∀ e, e ∈ E f → e ∈ E g → f = g) :
    Balanced (allEdges S E) := by
  classical
  revert hfaces hunique
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ v
    simp [allEdges, outgoing, incoming]
  | @insert f S hf ih =>
    intro hfaces hunique
    have hS := ih (fun g hg => hfaces g (Finset.mem_insert_of_mem hg))
      (fun g hg k hk e heg hek => hunique g (Finset.mem_insert_of_mem hg)
        k (Finset.mem_insert_of_mem hk) e heg hek)
    have hd : Disjoint (E f) (allEdges S E) := by
      apply Finset.disjoint_left.mpr
      intro e hef heS
      obtain ⟨g, hg, heg⟩ := Finset.mem_biUnion.mp heS
      have hfg := hunique f (Finset.mem_insert_self f S)
        g (Finset.mem_insert_of_mem hg) e hef heg
      exact hf (hfg.symm ▸ hg)
    simpa only [allEdges, Finset.biUnion_insert] using
      balanced_union (hfaces f (Finset.mem_insert_self f S)) hS hd

def pairedEdges (E : Finset (V × V)) : Finset (V × V) :=
  E.filter (fun e => e.swap ∈ E)

theorem pairedEdges_balanced (E : Finset (V × V)) :
    Balanced (pairedEdges E) := by
  classical
  intro v
  have himage : (outgoing (pairedEdges E) v).image Prod.swap =
      incoming (pairedEdges E) v := by
    ext e
    constructor
    · intro he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      rcases Finset.mem_filter.mp hd with ⟨hd, hv⟩
      rcases Finset.mem_filter.mp hd with ⟨hd, hrev⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hrev, by simpa only [Prod.swap_swap] using hd⟩, hv⟩
    · intro he
      rcases Finset.mem_filter.mp he with ⟨he, hv⟩
      rcases Finset.mem_filter.mp he with ⟨he, hrev⟩
      refine Finset.mem_image.mpr ⟨e.swap, ?_, Prod.swap_swap e⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hrev, by simpa only [Prod.swap_swap] using he⟩, hv⟩
  rw [← himage, Finset.card_image_of_injective _ Prod.swap_injective]

theorem boundaryEdges_eq_sdiff (S : Finset F) (E : F → Finset (V × V)) :
    boundaryEdges S E = allEdges S E \ pairedEdges (allEdges S E) := by
  ext e
  simp only [boundaryEdges, pairedEdges, Finset.mem_filter, Finset.mem_sdiff]
  tauto

theorem boundaryEdges_balanced (S : Finset F) (E : F → Finset (V × V))
    (hfaces : ∀ f ∈ S, Balanced (E f))
    (hunique : ∀ f ∈ S, ∀ g ∈ S, ∀ e, e ∈ E f → e ∈ E g → f = g) :
    Balanced (boundaryEdges S E) := by
  rw [boundaryEdges_eq_sdiff]
  exact balanced_sdiff (allEdges_balanced S E hfaces hunique)
    (pairedEdges_balanced _) (Finset.filter_subset _ _)

end DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
