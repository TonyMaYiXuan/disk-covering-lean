module

public import DiskCovering.N21.Lower.Residual.B13SeparatorData
meta import DiskCovering.N21.Lower.Residual.B13SeparatorData
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
A complete finite separator check for the actual eight-cycle filling.
The search enumerates all triangular families and prunes only conditions
proved necessary for an extension. Thus neither the Catalan number 132
nor a proposed triangulation list is a mathematical assumption.
-/

namespace DiskCovering.N21.Lower.Classification.OctagonSeparator

abbrev Vertex := Fin 8
abbrev Face := Finset Vertex
abbrev Family := Finset Face

def pairDegree (faces : Family) (i j : Vertex) : ℕ :=
  (faces.filter (fun f => i ∈ f ∧ j ∈ f)).card

theorem pairDegree_mono {F G : Family} (h : F ⊆ G) (i j : Vertex) :
    pairDegree F i j ≤ pairDegree G i j := by
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

def InteriorPair (i j : Vertex) : Prop :=
  i ≠ j ∧ j ≠ i+1 ∧ i ≠ j+1

instance (i j : Vertex) : Decidable (InteriorPair i j) := by
  unfold InteriorPair
  infer_instance

def Compatible (faces : Family) : Prop :=
  (∀ i : Vertex, pairDegree faces i (i+1) = 1) ∧
  (∀ i j : Vertex, InteriorPair i j →
    pairDegree faces i j = 0 ∨ pairDegree faces i j = 2)

instance (faces : Family) : Decidable (Compatible faces) := by
  unfold Compatible
  infer_instance

def seed : Fin 3 → Face := ![{0,1,4},{0,2,4},{0,2,5}]

def originalSeed (g : Fin 3) : Face :=
  Finset.univ.image fun h : Fin 3 =>
    (⟨Residual.B13SeparatorData.selectedFace g h.val,
      by fin_cases g <;> fin_cases h <;>
         norm_num [Residual.B13SeparatorData.selectedFace]⟩ : Vertex)

theorem seed_original : ∀ g, seed g = originalSeed g := by native_decide

def relabel (offset : Vertex) (reversed : Bool) (i : Vertex) : Vertex :=
  if reversed then offset-i else offset+i

def HasSeparator (faces : Family) : Prop :=
  ∃ g : Fin 3, ∃ offset : Vertex, ∃ reversed : Bool,
    (seed g).image (relabel offset reversed) ∈ faces

instance (faces : Family) : Decidable (HasSeparator faces) := by
  unfold HasSeparator
  infer_instance

def triangles : List Face :=
  [{0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}, {0,1,6}, {0,1,7}, {0,2,3}, {0,2,4}, {0,2,5}, {0,2,6}, {0,2,7}, {0,3,4}, {0,3,5}, {0,3,6}, {0,3,7}, {0,4,5}, {0,4,6}, {0,4,7}, {0,5,6}, {0,5,7}, {0,6,7}, {1,2,3}, {1,2,4}, {1,2,5}, {1,2,6}, {1,2,7}, {1,3,4}, {1,3,5}, {1,3,6}, {1,3,7}, {1,4,5}, {1,4,6}, {1,4,7}, {1,5,6}, {1,5,7}, {1,6,7}, {2,3,4}, {2,3,5}, {2,3,6}, {2,3,7}, {2,4,5}, {2,4,6}, {2,4,7}, {2,5,6}, {2,5,7}, {2,6,7}, {3,4,5}, {3,4,6}, {3,4,7}, {3,5,6}, {3,5,7}, {3,6,7}, {4,5,6}, {4,5,7}, {4,6,7}, {5,6,7}]

theorem triangles_complete :
    triangles.toFinset = (Finset.univ : Finset Vertex).powersetCard 3 := by
  decide +kernel

/-- Any family without a separator consists entirely of these triangles. -/
def trianglesWithoutSeparator : List Face :=
  triangles.filter fun t => !decide (HasSeparator {t})

theorem separator_of_mem {f : Face} {faces : Family} (hf : f ∈ faces)
    (h : HasSeparator {f}) : HasSeparator faces := by
  obtain ⟨g, o, r, hr⟩ := h
  exact ⟨g, o, r, (Finset.mem_singleton.mp hr).symm ▸ hf⟩

/-- Necessary, readily computable conditions for a partial family to
extend to six true faces. The available family includes every untested
triangle, so every rejection is safe for all subsequent choices. -/
def Feasible (used : Family) (rest : List Face) : Prop :=
  let available := used ∪ rest.toFinset
  (∀ i : Vertex, pairDegree used i (i+1) ≤ 1) ∧
  (∀ i j : Vertex, InteriorPair i j → pairDegree used i j ≤ 2) ∧
  6 ≤ available.card ∧
  (∀ i : Vertex, 1 ≤ pairDegree available i (i+1)) ∧
  (∀ i j : Vertex, InteriorPair i j →
    pairDegree used i j = 1 → 2 ≤ pairDegree available i j)

instance (used : Family) (rest : List Face) : Decidable (Feasible used rest) := by
  unfold Feasible
  infer_instance

theorem feasible_of_extension {used faces : Family} {rest : List Face}
    (hlo : used ⊆ faces) (hhi : faces ⊆ used ∪ rest.toFinset)
    (hcard : faces.card = 6) (hfaces : Compatible faces) :
    Feasible used rest := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    exact (pairDegree_mono hlo i (i+1)).trans_eq (hfaces.1 i)
  · intro i j hij
    have hm := pairDegree_mono hlo i j
    rcases hfaces.2 i j hij with h | h <;> omega
  · have hm := Finset.card_le_card hhi
    omega
  · intro i
    exact (hfaces.1 i).symm.trans_le (pairDegree_mono hhi i (i+1))
  · intro i j hij hone
    have hm := pairDegree_mono hlo i j
    have hn := pairDegree_mono hhi i j
    rcases hfaces.2 i j hij with h | h <;> omega

/-- Exhaustive take/skip enumeration with proved necessary-condition
pruning. No untrusted external list determines the accepted leaves. -/
def checkTree (used : Family) : List Face → Bool
  | [] => decide (used.card = 6 ∧ Compatible used → HasSeparator used)
  | t::ts =>
      if used.card = 6 then decide (Compatible used → HasSeparator used)
      else if Feasible used (t::ts) then
        checkTree used ts && checkTree (insert t used) ts
      else true

theorem checkTree_sound (rest : List Face) :
    ∀ (used faces : Family), used ⊆ faces →
      faces ⊆ used ∪ rest.toFinset →
      faces.card = 6 → Compatible faces →
      checkTree used rest = true → HasSeparator faces := by
  induction rest with
  | nil =>
      intro used faces hlo hhi hcard hfaces hcheck
      have heq : used = faces := Finset.Subset.antisymm hlo (by simpa using hhi)
      subst faces
      exact (of_decide_eq_true hcheck) ⟨hcard,hfaces⟩
  | cons t ts ih =>
      intro used faces hlo hhi hcard hfaces hcheck
      by_cases hu : used.card = 6
      · have heq : used = faces :=
          Finset.eq_of_subset_of_card_le hlo (by omega)
        subst faces
        have hc : decide (Compatible used → HasSeparator used) = true := by
          simpa only [checkTree,ite_eq_left hu] using hcheck
        exact (of_decide_eq_true hc) hfaces
      · have hf := feasible_of_extension hlo hhi hcard hfaces
        have hb : checkTree used ts = true ∧
            checkTree (insert t used) ts = true := by
          simpa only [checkTree,ite_eq_right hu,ite_eq_left hf,Bool.and_eq_true] using hcheck
        by_cases ht : t ∈ faces
        · apply ih (insert t used) faces
          · exact Finset.insert_subset ht hlo
          · intro f hmem
            have hx := hhi hmem
            simp only [Finset.mem_union,List.toFinset_cons,Finset.mem_insert] at hx ⊢
            rcases hx with h | h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
          · exact hcard
          · exact hfaces
          · exact hb.2
        · apply ih used faces hlo
          · intro f hmem
            have hx := hhi hmem
            simp only [Finset.mem_union,List.toFinset_cons,Finset.mem_insert] at hx ⊢
            rcases hx with h | h | h
            · exact Or.inl h
            · exact False.elim (ht (h ▸ hmem))
            · exact Or.inr h
          · exact hcard
          · exact hfaces
          · exact hb.1

theorem actual_check : checkTree ∅ trianglesWithoutSeparator = true := by
  native_decide

theorem classify (faces : Family) (hcard : faces.card = 6)
    (htriangles : ∀ f ∈ faces, f.card = 3) (hfaces : Compatible faces) :
    HasSeparator faces := by
  by_contra h
  apply h
  refine checkTree_sound trianglesWithoutSeparator ∅ faces (Finset.empty_subset _) ?_
    hcard hfaces actual_check
  intro f hf
  rw [Finset.empty_union, List.mem_toFinset, trianglesWithoutSeparator, List.mem_filter]
  constructor
  · rw [← List.mem_toFinset, triangles_complete]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htriangles f hf⟩
  · have hn : ¬ HasSeparator {f} := fun hs => h (separator_of_mem hf hs)
    simp [hn]

theorem classify_original (faces : Family) (hcard : faces.card = 6)
    (htriangles : ∀ f ∈ faces, f.card = 3) (hfaces : Compatible faces) :
    ∃ g : Fin 3, ∃ offset : Vertex, ∃ reversed : Bool,
      (originalSeed g).image (relabel offset reversed) ∈ faces := by
  obtain ⟨g,o,r,h⟩ := classify faces hcard htriangles hfaces
  exact ⟨g,o,r,by simpa only [seed_original g] using h⟩

end DiskCovering.N21.Lower.Classification.OctagonSeparator

