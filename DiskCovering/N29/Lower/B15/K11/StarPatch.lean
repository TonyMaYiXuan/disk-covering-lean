module

public import DiskCovering.N29.Lower.B15.K11.HighStar
public import DiskCovering.N29.Lower.B15.K11.Patch
public import DiskCovering.N29.Lower.Classification.OriginalStarAngles

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
open DiskCovering.N29.Lower.Classification (CappedMinimum FaceSet PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock ownerShell positiveOwners)

open scoped Classical BigOperators
noncomputable section

/-- A site off the owner shell retains its entire original star inside the
block when the block contains all nonowners. -/
private theorem complete_star {n : ℕ} {O Q : Finset (Fin n)} {F : FaceSet n}
    (complete : Q ∪ O = Finset.univ) (disjoint : Disjoint Q O) {x : Fin n}
    (deep : x ∈ Q \ ownerShell Q O (diskEdges F)) :
    ((onBlock F Q).filter (x ∈ ·)) = F.filter (x ∈ ·) := by
  ext f
  simp only [Finset.mem_filter, onBlock]
  refine ⟨fun ⟨⟨hf, _⟩, hit⟩ => ⟨hf, hit⟩, ?_⟩
  rintro ⟨hf, hit⟩
  refine ⟨⟨hf, ?_⟩, hit⟩
  intro j hj
  rcases Finset.mem_union.mp (show j ∈ Q ∪ O by rw [complete]; exact Finset.mem_univ j) with inBlock | owner
  · exact inBlock
  · have xQ := (Finset.mem_sdiff.mp deep).1
    have ne : x ≠ j := fun e => Finset.disjoint_left.mp disjoint xQ (e.symm ▸ owner)
    have pair : ({x, j} : Finset (Fin n)) ⊆ f :=
      Finset.insert_subset_iff.mpr ⟨hit, Finset.singleton_subset_iff.mpr hj⟩
    have e : ({x, j} : Finset (Fin n)) ∈ diskEdges F :=
      Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_powersetCard.mpr ⟨pair, Finset.card_pair ne⟩⟩
    exact ((Finset.mem_sdiff.mp deep).2 (Finset.mem_filter.mpr ⟨xQ, j, owner, e⟩)).elim

/-- All input charges concern the exact same patch. The complete physical
angle sum and the exclusion of a nine-face star need no extra assumptions. -/
theorem four_consecutive_priced_faces {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) {Q : Finset (Fin n)}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : P.size = 11) (sites : Q.card = 14)
    (complete : Q ∪ positiveOwners d = Finset.univ) (disjoint : Disjoint Q (positiveOwners d))
    (noChord : ∀ e ∈ onBlock (diskEdges D.labels.1) Q,
      e ⊆ ownerShell Q (positiveOwners d) (diskEdges D.labels.1) → e ∈ cyclicEdges P.vertices)
    (inner : Finset (Fin n) → ℝ) (outer : Fin P.size → ℝ)
    (demand : 49143/2000 ≤ (∑ f ∈ onBlock D.labels.1 Q, inner f) + ∑ i, outer i)
    (star : ∀ x ∈ Q \ ownerShell Q (positiveOwners d) (diskEdges D.labels.1),
      ∀ f ∈ onBlock D.labels.1 Q, x ∈ f →
        let a := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x
        a ∈ Set.Icc (0:ℝ) Real.pi ∧ inner f ≤ Real.sin a*(1+Real.cos a))
    (ordinary : ∀ i, outer i ≤ 6032/10000)
    (cluster : ∀ f ∈ onBlock D.labels.1 Q,
      inner f + (∑ i ∈ Finset.univ.filter (fun i => P.inside i = f), outer i) ≤
        13/10 + ((Finset.univ.filter (fun i => P.inside i = f)).card:ℝ)*(2743/5000)) :
    ∃ (j : Fin 11) (x : Fin n), x ∈ Q \ ownerShell Q (positiveOwners d) (diskEdges D.labels.1) ∧ ∀ t : Fin 4,
      let i := finCongr size.symm (j + Fin.castLE (by decide) t)
      P.inside i = {P.vertices i, P.vertices (finRotate P.size i), x} := by
  classical
  have triangles (f : Finset (Fin n)) (hf : f ∈ D.labels.1) : f.card = 3 := (D.incidences.faces f hf).1
  refine four_consecutive_inside_faces P size sites triangles noChord ?_
  intro x deep
  have notOwner : x ∉ positiveOwners d := Finset.disjoint_left.mp disjoint (Finset.mem_sdiff.mp deep).1
  have angles := DiskCovering.N29.Lower.Classification.OriginalAngles.star D M x notOwner
  rw [← complete_star complete disjoint deep] at angles
  have faces : (onBlock D.labels.1 Q).card = 15 := by have h := P.face_count; omega
  have shell_card : Fintype.card (Fin P.size) = 11 := by simp [size]
  have sides : ∀ i : Fin P.size, i ≠ finRotate P.size i := size.symm ▸
    (by decide +kernel : ∀ i : Fin 11, i ≠ finRotate 11 i)
  have pair_injective : Function.Injective (fun i : Fin P.size => ({i, finRotate P.size i} : Finset (Fin P.size))) :=
    size.symm ▸ (by unfold Function.Injective; decide +kernel :
      Function.Injective (fun i : Fin 11 => ({i, finRotate 11 i} : Finset (Fin 11))))
  have notShell (i : Fin P.size) : P.vertices i ≠ x := fun e => (Finset.mem_sdiff.mp deep).2
    (e ▸ (P.vertex_set ▸ Finset.mem_image_of_mem P.vertices (Finset.mem_univ i)))
  have one_slot (f : Finset (Fin n)) (hf : f ∈ onBlock D.labels.1 Q) (hit : x ∈ f) :
      (Finset.univ.filter fun i => P.inside i = f).card ≤ 1 := by
    have paired (i : Fin P.size) (atFace : P.inside i = f) :
        ({i, finRotate P.size i} : Finset (Fin P.size)).image P.vertices = f.erase x := by
      apply Finset.eq_of_subset_of_card_le
      · have edge := P.inside_edge i
        simp only [Finset.image_insert, Finset.image_singleton, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨Finset.mem_erase.mpr ⟨notShell _, atFace ▸ edge.1⟩,
          Finset.mem_erase.mpr ⟨notShell _, atFace ▸ edge.2⟩⟩
      · rw [Finset.card_erase_of_mem hit, triangles f (Finset.mem_filter.mp hf).1,
          Finset.card_image_of_injective _ P.vertices.injective, Finset.card_pair (sides i)]
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact pair_injective (Finset.image_injective P.vertices.injective
      ((paired i (Finset.mem_filter.mp hi).2).trans (paired j (Finset.mem_filter.mp hj).2).symm))
  exact deep_faces_le_eight (onBlock D.labels.1 Q) P.inside x inner outer (fun f => DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)
    faces shell_card P.inside_mem demand angles (star x deep) one_slot (fun i _ => ordinary i)
    (fun f hf _ => cluster f hf)

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
