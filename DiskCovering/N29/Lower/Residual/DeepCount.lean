module

public import DiskCovering.N29.Lower.Residual.SpokeDegree
public import DiskCovering.N29.Lower.B18.K9.Cycle
public import DiskCovering.N29.Lower.Classification.LabelIncidence

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
open Geometry.Basic (vsub)
open DiskCovering.N29.Lower.Classification B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord Classification.LabelIncidence
open scoped Classical BigOperators
noncomputable section

private theorem rimPair : ∀ i j : Fin 9,
    ({i,finRotate 9 i}:Finset (Fin 9))={j,finRotate 9 j} → i=j := by decide
private theorem nonloop : ∀ i : Fin 9,i≠finRotate 9 i := by decide

/-- Apply the edge count to the complete twelve original nonowners.
Deep degrees refer to the full original graph, and the nine shell edges
are taken from nine actual, independently identified outer SSO faces. -/
theorem original_deep_edges_inside {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) (qsize : Q.card=12)
    (v o : Fin 9→Fin n)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (inside : ∀ i∈Q \ Finset.univ.image v,∀ j,({i,j}:Finset (Fin n))∈diskEdges D.labels.1 → j∈Q)
    (six : ∀ i∈Q \ Finset.univ.image v,6≤shellDegree D.labels i) :
    let T := Q \ Finset.univ.image v
    let E := onBlock (diskEdges D.labels.1) Q
    T.powersetCard 2⊆E ∧ E.filter (fun e => Disjoint e T)=cyclicEdges v ∧
    ∀ i∈T,(E.filter (fun e => i∈e)).card=6 := by
  let S := Finset.univ.image v
  let T := Q \ S
  let E := onBlock (diskEdges D.labels.1) Q
  let R := cyclicEdges v
  have vsub : S⊆Q := by
    change Finset.univ.image v ⊆ Q
    rw [L.2.1]
    exact Finset.filter_subset _ _
  have smem (i : Fin 9) : v i∈S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have sc : S.card=9 := by simp [S,Finset.card_image_of_injective _ L.1]
  have three : T.card=3 := by have := Finset.card_sdiff_add_card_eq_card vsub; dsimp [T]; omega
  have sy : E.card=24 := by have h := P.edge_count; change E.card+P.size+3=3*Q.card at h; omega
  have ec (e) (he : e∈E) : e.card=2 := by
    obtain ⟨_,_,hp⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    exact (Finset.mem_powersetCard.mp hp).2
  have rs (e) (he : e∈R) : e⊆S := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro (smem i) (smem (finRotate 9 i))
  have rsub (e) (he : e∈R) : e∈E := by
    refine Finset.mem_filter.mpr ⟨?_,(rs e he).trans vsub⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_biUnion.mpr ⟨_,L.2.2.2 i,Finset.mem_powersetCard.mpr
      ⟨by simp [Finset.insert_subset_iff],Finset.card_pair_eq_two_iff.mpr (L.1.ne (nonloop i))⟩⟩
  have rc : R.card=9 := by
    have inj : Function.Injective (fun i : Fin 9 => ({v i,v (finRotate 9 i)} : Finset (Fin n))) := by
      intro i j h
      apply rimPair i j
      apply Finset.image_injective L.1
      simpa only [Finset.image_insert,Finset.image_singleton] using h
    change (Finset.univ.image (fun i : Fin 9 => ({v i,v (finRotate 9 i)} : Finset (Fin n)))).card = 9
    rw [Finset.card_image_of_injective _ inj]
    exact Fintype.card_fin _
  apply deep_edge_saturation E R T ec sy three rsub rc
  · intro e he
    exact Finset.disjoint_left.mpr (fun x xe xT => (Finset.mem_sdiff.mp xT).2 (rs _ he xe))
  · intro i hi
    let N := Finset.univ.filter (fun j : Fin n => j≠i ∧ ({i,j}:Finset (Fin n))∈diskEdges D.labels.1)
    have sub : N.image (fun j => ({i,j}:Finset (Fin n)))⊆E.filter (fun e => i∈e) := by
      intro e he
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
      have edge := (Finset.mem_filter.mp hj).2.2
      obtain ⟨iQ,notS⟩ := Finset.mem_sdiff.mp hi
      have jQ : j∈Q := inside i (Finset.mem_sdiff.mpr ⟨iQ,notS⟩) j edge
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨edge,by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro iQ jQ⟩,by simp⟩
    have hl := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ (pair_map i)] at hl
    exact (six i hi).trans hl

theorem original_deep_edges {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) (qsize : Q.card=12)
    (full : Q=Finset.univ \ positiveOwners d) (v o : Fin 9→Fin n)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (six : ∀ i∈Q \ Finset.univ.image v,6≤shellDegree D.labels i) :
    let T := Q \ Finset.univ.image v
    let E := onBlock (diskEdges D.labels.1) Q
    T.powersetCard 2⊆E ∧ E.filter (fun e => Disjoint e T)=cyclicEdges v ∧
    ∀ i∈T,(E.filter (fun e => i∈e)).card=6 := by
  apply original_deep_edges_inside D P hs qsize v o L _ six
  intro i hi j edge
  obtain ⟨iQ,notS⟩ := Finset.mem_sdiff.mp hi
  rw [full];simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
  intro jO
  exact notS (L.2.1.symm ▸ Finset.mem_filter.mpr ⟨iQ,j,jO,edge⟩)

end
end DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
