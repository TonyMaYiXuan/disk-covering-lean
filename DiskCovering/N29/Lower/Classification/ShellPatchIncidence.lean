module

public import DiskCovering.N29.Lower.Classification.PhysicalDiagram
public import DiskCovering.N29.Lower.Classification.ShellPatch

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.ShellPatch

open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim} {Q : Finset (Fin n)}

/-- At a perimeter edge there is a unique face having both endpoints in
the block and a third label outside. Internal edges already use both
available original faces. Thus every such exterior face is one of the
listed shell supports. -/
theorem only_exterior (D : PhysicalDiagram d mark r)
    (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (disjoint : Disjoint Q (positiveOwners d))
    {a b : Fin n} (ne : a≠b) (aq : a∈Q) (bq : b∈Q) {f : Finset (Fin n)}
    (hf : f∈D.labels.1) (af : a∈f) (bf : b∈f) (outside : ¬ f⊆Q) :
    ∃ j : Fin P.size,f={P.vertices j,P.vertices (finRotate P.size j),P.supporter j} := by
  let e := ({a,b}:Finset (Fin n))
  let allF := D.labels.1.filter (fun g => e⊆g)
  let central := (onBlock D.labels.1 Q).filter (fun g => e⊆g)
  have subset : e⊆f := by simp [e,Finset.insert_subset_iff,af,bf]
  have fm : f∈allF := Finset.mem_filter.mpr ⟨hf,subset⟩
  have two : allF.card≤2 := by
    have inc := D.incidences.recurs.edge_incidence hf subset (Finset.card_pair ne)
    change allF.card = (if e ∈ rimEdges D.labels.2 then 1 else 2) at inc
    rw [inc]
    split <;> decide
  have eQ : e∈onBlock (diskEdges D.labels.1) Q := Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_powersetCard.mpr ⟨subset,by simp [e,ne]⟩⟩,
      by simp [e,Finset.insert_subset_iff,aq,bq]⟩
  have exclude : central⊆allF.erase f := by
    intro g hg
    obtain ⟨gh,sub⟩ := Finset.mem_filter.mp hg
    obtain ⟨gg,gq⟩ := Finset.mem_filter.mp gh
    exact Finset.mem_erase.mpr ⟨fun eq => outside (eq ▸ gq),Finset.mem_filter.mpr ⟨gg,sub⟩⟩
  have sz := Finset.card_le_card exclude
  rw [Finset.card_erase_of_mem fm] at sz
  have inc := P.incidence e eQ
  change central.card=_ at inc
  have per : e∈cyclicEdges P.vertices := by by_contra miss; rw [ite_eq_right miss] at inc; omega
  obtain ⟨j,_,ej⟩ := Finset.mem_image.mp per
  let g := ({P.vertices j,P.vertices (finRotate P.size j),P.supporter j}:Finset (Fin n))
  have edgein : e⊆P.inside j := by
    rw [←ej]; simpa [Finset.insert_subset_iff] using P.inside_edge j
  have im : P.inside j∈allF := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (P.inside_mem j)).1,edgein⟩
  have small : (allF.erase (P.inside j)).card≤1 := by rw [Finset.card_erase_of_mem im]; omega
  have fm' : f∈allF.erase (P.inside j) := Finset.mem_erase.mpr
    ⟨fun eq => outside (eq.symm ▸ (Finset.mem_filter.mp (P.inside_mem j)).2),fm⟩
  have gm : g∈allF.erase (P.inside j) := by
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨P.outside j,by rw [←ej]; simp [g,Finset.insert_subset_iff]⟩⟩
    intro eq
    have mem : P.supporter j∈P.inside j := eq ▸ (by simp [g] : P.supporter j∈g)
    exact Finset.disjoint_left.mp disjoint ((Finset.mem_filter.mp (P.inside_mem j)).2 mem) (P.genuine_owner j)
  exact ⟨j,Finset.card_le_one.mp small _ fm' _ gm⟩

/-- When the block contains every nonowner, any original face with one
owner is one of the actual exterior faces on this shell. -/
theorem one_owner_exterior (D : PhysicalDiagram d mark r)
    (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (disjoint : Disjoint Q (positiveOwners d)) (complete : Q ∪ positiveOwners d = Finset.univ)
    {f : Finset (Fin n)} (hf : f ∈ D.labels.1) (owner : (f ∩ positiveOwners d).card = 1) :
    ∃ j : Fin P.size, f = {P.vertices j, P.vertices (finRotate P.size j), P.supporter j} := by
  have three := (D.incidences.faces _ hf).1
  have two : (f \ positiveOwners d).card = 2 := by
    have all := Finset.card_sdiff_add_card_inter f (positiveOwners d)
    omega
  obtain ⟨a, b, ne, pair⟩ := Finset.card_eq_two.mp two
  have inFace (x : Fin n) (mem : x ∈ ({a,b} : Finset (Fin n))) : x ∈ f ∧ x ∈ Q := by
    obtain ⟨xf, xO⟩ := Finset.mem_sdiff.mp (pair.symm ▸ mem)
    exact ⟨xf, (Finset.mem_union.mp (complete ▸ Finset.mem_univ x)).resolve_right xO⟩
  obtain ⟨af, aq⟩ := inFace a (by simp)
  obtain ⟨bf, bq⟩ := inFace b (by simp)
  have outside : ¬ f ⊆ Q := by
    intro included
    obtain ⟨o, ho⟩ := Finset.card_pos.mp (show 0 < (f ∩ positiveOwners d).card by omega)
    obtain ⟨oface, owns⟩ := Finset.mem_inter.mp ho
    exact Finset.disjoint_left.mp disjoint (included oface) owns
  exact only_exterior D P disjoint ne aq bq hf af bf outside

end
end DiskCovering.N29.Lower.Classification.ShellPatch
