module

public import DiskCovering.N29.Lower.B16.ThreeRuns
public import DiskCovering.N29.Lower.Classification.LabelIncidence

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenCore
open DiskCovering.N29.Lower.Classification (Autonomous FaceSet PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)}

/-- Four original central labels cannot realize all six edges: each
three-cycle would span a face in the selected triangulation. -/
theorem at_most_five (T : Finset (Fin n)) (four : T.card=4)
    (E : FaceSet n) (included : E⊆diskEdges D.labels.1) (two : ∀ e∈E,e.card=2) :
    (E.filter (fun e => e⊆T)).card≤5 := by
  let G := E.filter (fun e => e⊆T)
  have sub : G⊆T.powersetCard 2 := by
    intro e he
    obtain ⟨mem,inc⟩ := Finset.mem_filter.mp he
    exact Finset.mem_powersetCard.mpr ⟨inc,two e mem⟩
  by_contra! excess
  have size : (T.powersetCard 2).card=6 := by rw [Finset.card_powersetCard,four];decide
  have eq : G=T.powersetCard 2 := Finset.eq_of_subset_of_card_le sub (by change 5<G.card at excess;omega)
  have hit {x y : Fin n} (xm : x∈T) (ym : y∈T) (xy : x≠y) : y∈neighbors D.labels.1 x := by
    have mem : ({x,y}:Finset (Fin n))∈T.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨xm,Finset.singleton_subset_iff.mpr ym⟩,Finset.card_pair xy⟩
    exact mem_neighbors.mpr (included (Finset.mem_filter.mp (eq.symm ▸ mem : ({x,y}:Finset (Fin n))∈G)).1)
  obtain ⟨a,b,c,z,ab,ac,az,bc,bz,cz,ids⟩ := Finset.card_eq_four.mp four
  have owners : a∈T ∧ b∈T ∧ c∈T ∧ z∈T := by rw [ids];simp
  obtain ⟨am,bm,cm,zm⟩ := owners
  have h₁ := hit am bm ab
  have h₂ := hit am cm ac
  have h₃ := hit am zm az
  have h₄ := hit bm cm bc
  have h₅ := hit bm zm bz
  have h₆ := hit cm zm cz
  exact DiskCovering.N29.Lower.Classification.OriginalFour.no_four D ab ac bc az bz cz
    (original_three D h₁ h₄ (neighbor_symm h₂)) (original_three D h₁ h₅ (neighbor_symm h₃))
    (original_three D h₄ h₆ (neighbor_symm h₅)) (original_three D (neighbor_symm h₂) h₃ (neighbor_symm h₆))

theorem low (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (q : Q.card=13) (nine : P.size=9)
    {v o : Fin 9→Fin n} (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1))
      (positiveOwners d) D.labels.1 v o) :
    ∃ z∈deep D Q,(neighbors D.labels.1 z).card=4 ∨ (neighbors D.labels.1 z).card=5 := by
  let E := onBlock (diskEdges D.labels.1) Q
  let T := deep D Q
  let S := Finset.univ.image v
  let R := cyclicEdges v
  have vQ : S⊆Q := by
    change Finset.univ.image v ⊆ Q
    rw [L.2.1]
    exact Finset.filter_subset _ _
  have sc : S.card=9 := by simp [S,Finset.card_image_of_injective _ L.1]
  have same : T=Q \ S := by dsimp [T,deep,S]; rw [L.2.1]
  have tc : T.card=4 := by rw [same,Finset.card_sdiff_of_subset vQ,q,sc]
  have ec : E.card=27 := by have h := P.edge_count;change E.card+P.size+3=3*Q.card at h;omega
  have two (e) (he : e∈E) : e.card=2 := by
    obtain ⟨_,_,hp⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    exact (Finset.mem_powersetCard.mp hp).2
  have dd := at_most_five (D:=D) T tc E (Finset.filter_subset _ _) two
  have vs (i : Fin 9) : v i∈S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have rim : R⊆E.filter (fun e => Disjoint e T) := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    have ne := L.1.ne ((by decide : ∀ t : Fin 9,t≠finRotate 9 t) i)
    have rs : ({v i,v (finRotate 9 i)}:Finset (Fin n))⊆S := Finset.insert_subset_iff.mpr ⟨vs i,Finset.singleton_subset_iff.mpr (vs (finRotate 9 i))⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,rs.trans vQ⟩,?_⟩
    · exact Finset.mem_biUnion.mpr ⟨_,L.2.2.2 i,Finset.mem_powersetCard.mpr ⟨by simp [Finset.insert_subset_iff],Finset.card_pair ne⟩⟩
    · exact Finset.disjoint_left.mpr (fun x hx hT => (Finset.mem_sdiff.mp (same ▸ hT)).2 (rs hx))
  have inj : Function.Injective (fun i : Fin 9 => ({v i,v (finRotate 9 i)}:Finset (Fin n))) := by
    intro i j h
    apply (by decide : ∀ i j : Fin 9,({i,finRotate 9 i}:Finset (Fin 9))={j,finRotate 9 j} → i=j) i j
    apply Finset.image_injective L.1
    simpa only [Finset.image_insert,Finset.image_singleton] using h
  have rs : R.card=9 := by
    change (Finset.univ.image (fun i : Fin 9 => ({v i,v (finRotate 9 i)} : Finset (Fin n)))).card = 9
    rw [Finset.card_image_of_injective _ inj]
    exact Fintype.card_fin _
  have big := Finset.card_le_card rim
  have budget := DiskCovering.N29.Lower.Classification.LabelIncidence.endpoint_budget E T two
  by_contra! high
  have high' (i) (hi : i∈T) : 6≤(E.filter (fun e => i∈e)).card := by
    have bound := (B.star i hi).1
    obtain ⟨h₄,h₅⟩ := high i hi
    have deg : 6≤(neighbors D.labels.1 i).card := by omega
    let h := fun j : Fin n => ({i,j}:Finset (Fin n))
    have sub : (neighbors D.labels.1 i).image h⊆E.filter (fun e => i∈e) := by
      intro e he
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
      have ed := mem_neighbors.mp hj
      obtain ⟨f,hf,inc⟩ := Finset.mem_biUnion.mp ed
      have ef := (Finset.mem_powersetCard.mp inc).1
      have all := B.incident_in A hi hf (ef (Finset.mem_insert_self _ _))
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ed,ef.trans all⟩,Finset.mem_insert_self _ _⟩
    have b := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ (DiskCovering.N29.Lower.Classification.LabelIncidence.pair_map i)] at b
    omega
  have lb := Finset.sum_le_sum high'
  change (∑ _i∈T,6)≤_ at lb
  simp [tc] at lb
  omega

end
end DiskCovering.N29.Lower.B16.Classification.SixteenCore
