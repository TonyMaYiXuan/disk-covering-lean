module

public import DiskCovering.N29.Lower.B15.Outer

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenOuter
open DiskCovering.N29.Lower.Classification (Autonomous PairLabels PhysicalDiagram Rim ShellPatch cycleNext diskEdges onBlock positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.FifteenOwner Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def row (D : PhysicalDiagram d mark r) (k : ℕ) :=
  D.labels.1.filter (fun f => (f∩positiveOwners d).card=k)

theorem rim_labels (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) :
    rimEdges D.labels.2=Finset.univ.image (fun i : OwnerSlot => {owner D hb i,owner D hb (i+1)}) := by
  have aux {b : ℕ} (o : Fin b→Fin n) (B : b=15) :
      rimEdges (PairLabels o)=Finset.univ.image (fun i : OwnerSlot =>
        {o (finCongr B.symm i),o (finCongr B.symm (i+1))}) := by
    subst b
    have h : ∀ i : OwnerSlot,cycleNext i=i+1 := by decide
    simp [rimEdges,PairLabels,Finset.image_image,h,Function.comp_def]
  exact D.listed.2.2 ▸ aux D.owner hb

private theorem size_rim (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) :
    (rimEdges D.labels.2).card=15 := by
  let o := owner D hb
  have inj : Function.Injective o := D.listed.1.comp (finCongr hb.symm).injective
  have uniq : ∀ i j : OwnerSlot, ({i,i+1}:Finset OwnerSlot)={j,j+1} → i=j := by decide
  have edges : Function.Injective (fun i : OwnerSlot => ({o i,o (i+1)}:Finset (Fin n))) := by
    intro i j eq
    apply uniq i j
    apply Finset.image_injective inj
    simpa using eq
  rw [rim_labels D hb,Finset.card_image_of_injective _ edges,Finset.card_univ,Fintype.card_fin]

/-- A two-owner triangle maps to its two-owner edge. Every boundary
edge is used once and has exactly one nonowner third vertex. -/
theorem double_rows (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (noChord : ∀ e∈diskEdges D.labels.1,e⊆positiveOwners d → e∈rimEdges D.labels.2) :
    (row D 2).card=15 := by
  let O := positiveOwners d
  let R := rimEdges D.labels.2
  have upper (f) (hf : f∈D.labels.1) : (f∩O).card<3 := by
    obtain ⟨x,xf,xo⟩ := Finset.not_subset.mp (noOOO f hf)
    have p := Finset.card_pos.mpr (show (f\O).Nonempty from ⟨x,Finset.mem_sdiff.mpr ⟨xf,xo⟩⟩)
    have parts := Finset.card_sdiff_add_card_inter f O
    have sz := (D.incidences.faces _ hf).1
    omega
  have toR (f) (hf : f∈row D 2) : f∩O∈R := by
    obtain ⟨real',size⟩ := Finset.mem_filter.mp hf
    exact noChord _ (Finset.mem_biUnion.mpr ⟨f,real',
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left,size⟩⟩) Finset.inter_subset_right
  rw [←size_rim D hb]
  apply Finset.card_bij (fun f _ => f∩O) toR
  · intro f hf g hg eq
    let e := f∩O
    have pair := (Finset.mem_filter.mp hf).2
    have fe := (Finset.mem_filter.mp hf).1
    have ge := (Finset.mem_filter.mp hg).1
    have cnt := D.incidences.recurs.edge_incidence fe (show e⊆f from Finset.inter_subset_left) pair
    change (D.labels.1.filter (fun t => e⊆t)).card=(if e∈R then 1 else 2) at cnt
    rw [ite_eq_left (toR f hf)] at cnt
    have eg : e ⊆ g := by
      change f ∩ O ⊆ g
      rw [eq]
      exact Finset.inter_subset_left
    exact Finset.card_le_one.mp cnt.le f (Finset.mem_filter.mpr ⟨fe,Finset.inter_subset_left⟩)
      g (Finset.mem_filter.mpr ⟨ge,eg⟩)
  · intro e he
    have edge := (D.incidences.recurs.filled_labels (by omega)).rim_subset he
    obtain ⟨f,hf,pair⟩ := Finset.mem_biUnion.mp edge
    obtain ⟨ef,sz⟩ := Finset.mem_powersetCard.mp pair
    have owns (i : Fin (positiveOwners d).card) : D.owner i∈O := by
      change D.owner i ∈ positiveOwners d
      rw [←D.listed.2.1]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have eo : e⊆O := by
      change e ∈ rimEdges D.labels.2 at he
      rw [rim_labels D hb] at he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      simpa only [owner, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        using And.intro (owns (finCongr hb.symm i))
        (owns (finCongr hb.symm (i+1)))
    have sub : e⊆f∩O := Finset.subset_inter ef eo
    have lim := upper f hf
    have low := Finset.card_le_card sub
    have c : (f∩O).card=2 := by omega
    exact ⟨f,Finset.mem_filter.mpr ⟨hf,c⟩,(Finset.eq_of_subset_of_card_le sub (by omega)).symm⟩

/-- Exact number of original SSO triangles, including the two sides of
the exterior bridge in the 13-site case. -/
theorem single_rows (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hn : n=29) (hb : (positiveOwners d).card=15) (outer : Outside D Q)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (noChord : ∀ e∈diskEdges D.labels.1,e⊆positiveOwners d → e∈rimEdges D.labels.2) :
    (row D 1).card=if Q.card=14 then P.size else P.size+2 := by
  let O := positiveOwners d
  let F := D.labels.1
  have zero : row D 0=onBlock D.labels.1 Q := by
    rw [←zero_faces A outer]
    simp [row,Finset.disjoint_iff_inter_eq_empty]
  have two := double_rows D hb noOOO noChord
  have partition : ∀ f∈F,(f∩O).card≤2 := by
    intro f hf
    obtain ⟨x,hx,h⟩ := Finset.not_subset.mp (noOOO f hf)
    have p := Finset.card_pos.mpr (show (f\O).Nonempty from ⟨x,Finset.mem_sdiff.mpr ⟨hx,h⟩⟩)
    have z := Finset.card_sdiff_add_card_inter f O
    have sz := (D.incidences.faces _ hf).1
    omega
  have part := F.card_filter_add_card_filter_not (fun f => (f∩O).card=0)
  let G := F.filter (fun f => ¬(f∩O).card=0)
  change (row D 0).card+G.card=F.card at part
  have part' := G.card_filter_add_card_filter_not (fun f => (f∩O).card=1)
  have left : G.filter (fun f => (f∩O).card=1)=row D 1 := by
    ext f
    simp only [G, row, Finset.mem_filter]
    change (f∈F ∧ (f∩O).card ≠ 0) ∧ (f∩O).card = 1 ↔ f∈F ∧ (f∩O).card = 1
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  have right : G.filter (fun f => ¬(f∩O).card=1)=row D 2 := by
    ext f
    simp only [G, row, Finset.mem_filter]
    change (f∈F ∧ (f∩O).card ≠ 0) ∧ (f∩O).card ≠ 1 ↔ f∈F ∧ (f∩O).card = 2
    by_cases h : f∈F
    · have l := partition f h
      simp only [h,true_and]
      omega
    · simp [h]
  rw [left,right,two] at part'
  rw [zero] at part
  have faces := D.incidences.face_count
  change F.card+(positiveOwners d).card+2=2*n at faces
  have core := P.face_count
  rcases outer with ⟨q,_⟩|⟨q,_⟩ <;> rw [q] at core ⊢ <;> norm_num <;> omega

end
end DiskCovering.N29.Lower.B15.Classification.FifteenOuter
