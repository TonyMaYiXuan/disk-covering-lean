module

public import DiskCovering.N29.Lower.Residual.SpokeWalk
meta import DiskCovering.N29.Lower.Residual.SpokeWalk

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00
open scoped BigOperators Classical
noncomputable section

def pull {n : ℕ} (l : Site ≃ Fin n) (K : DiagramLabels n) :=
  K.1.image (fun f => f.image l.symm)

theorem pull_mem {n : ℕ} (l : Site ≃ Fin n) (K : DiagramLabels n) (f : Finset Site) :
    f ∈ pull l K ↔ f.image l ∈ K.1 := by
  constructor
  · intro H
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp H
    simpa [Finset.image_image] using hg
  · intro H
    exact Finset.mem_image.mpr ⟨f.image l,H,by simp [Finset.image_image]⟩

private theorem sub_iff {n : ℕ} (l : Site ≃ Fin n) (s : Finset Site) (f : Finset (Fin n)) :
    s⊆f.image l.symm ↔ s.image l⊆f := by
  constructor
  · intro h i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp (h hx)
    simpa [←eq] using hy
  · intro h x hx
    exact Finset.mem_image.mpr ⟨l x,h (Finset.mem_image.mpr ⟨x,hx,rfl⟩),l.symm_apply_apply x⟩

private theorem pull_count {n : ℕ} (l : Site ≃ Fin n) (K : DiagramLabels n) (s : Finset Site) :
    ((pull l K).filter (fun f => s⊆f)).card=(K.1.filter (fun f => s.image l⊆f)).card := by
  have eq : (pull l K).filter (fun f => s⊆f)=
      (K.1.filter (fun f => s.image l⊆f)).image (fun f => f.image l.symm) := by
    ext f
    constructor
    · intro hf
      obtain ⟨hf,hs⟩ := Finset.mem_filter.mp hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,(sub_iff l s g).mp hs⟩,rfl⟩
    · intro hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨hg,hs⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g,hg,rfl⟩,(sub_iff l s g).mpr hs⟩
  rw [eq,Finset.card_image_of_injective _ (Finset.image_injective l.symm.injective)]

def mappedRim {n : ℕ} (l : Site ≃ Fin n) :=
  Finset.univ.image (fun t : I => (l (ownerSlot t),l (ownerSlot (next t))))

theorem rim_id {n : ℕ} (l : Site ≃ Fin n) :
    rimEdges (mappedRim l)=Finset.univ.image (fun t : I => (rimEdge t).image l) := by
  simp [rimEdges,mappedRim,rimEdge,Finset.image_image,Function.comp_def]

theorem spoke_count_two : ∀ x t,x.val<12 → (spoke x t).card=2 := by native_decide
theorem rim_count_two : ∀ t,(rimEdge t).card=2 := by native_decide
theorem spoke_not_rim : ∀ x t u,x.val<12 → spoke x t≠rimEdge u := by native_decide
theorem inner_not_rim : ∀ x t,x.val<12 → x∉rimEdge t := by native_decide
theorem outer_label : ∀ x : Site,12≤x.val → ∃ i,x=ownerSlot i := by native_decide

/-- Original Euler count, existence of one nonowner third label per rim
edge, and parity at every mixed spoke. No marked receiver is selected. -/
theorem physical_incidence_data {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (l : Site ≃ Fin n) (rim : D.labels.2=mappedRim l)
    (owners : Finset.univ.image (fun t : I => l (ownerSlot t))=positiveOwners d)
    (noOOO : ∀ f ∈ D.labels.1,¬ f⊆positiveOwners d) :
    (pull l D.labels).card=39 ∧ (∀ t,∃ a : Site,a.val<12 ∧ side a t∈pull l D.labels) ∧
    ∀ x : Site,x.val<12 → ∀ t,(((pull l D.labels).filter (fun f => spoke x t⊆f)).card)%2=0 := by
  let F := pull l D.labels
  have oi : Function.Injective (fun t : I => l (ownerSlot t)) := by
    intro i j eq
    have H := congrArg Fin.val (l.injective eq)
    apply Fin.ext
    change 12+i.val=12+j.val at H
    omega
  have b : (positiveOwners d).card=17 := by
    rw [←owners,Finset.card_image_of_injective _ oi]
    simp
  have N : n=29 := by simpa using (Fintype.card_congr l).symm
  have size : F.card=39 := by
    change (D.labels.1.image _).card=39
    rw [Finset.card_image_of_injective _ (Finset.image_injective l.symm.injective)]
    have H := D.incidences.face_count
    omega
  have fill := D.incidences.recurs.filled_labels (by omega : 2≤(positiveOwners d).card)
  have scope : ∀ f∈F,∃ x∈f,x.val<12 := by
    intro f hf
    have phys := (pull_mem l D.labels f).mp hf
    by_contra! hn
    apply noOOO _ phys
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i,eq⟩ := outer_label x (hn x hx)
    rw [←owners]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg l eq.symm⟩
  have boundary (t : I) : ∃ x : Site,x.val<12 ∧ side x t∈F := by
    have rimE : (rimEdge t).image l∈rimEdges D.labels.2 := by
      rw [rim,rim_id]; exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
    obtain ⟨g,hg,he⟩ := Finset.mem_biUnion.mp (fill.rim_subset rimE)
    have Fg : g.image l.symm∈F := Finset.mem_image.mpr ⟨g,hg,rfl⟩
    obtain ⟨x,hx,xi⟩ := scope _ Fg
    have sub := (sub_iff l (rimEdge t) g).mpr (Finset.mem_powersetCard.mp he).1
    have eq : side x t=g.image l.symm := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨hx,sub⟩
      · rw [Finset.card_image_of_injective _ l.symm.injective,(D.incidences.faces g hg).1]
        simp [side,Finset.card_insert_of_notMem (inner_not_rim x t xi),rim_count_two]
    exact ⟨x,xi,eq.symm ▸ Fg⟩
  have even (x : Site) (hx : x.val<12) (t : I) : ((F.filter (fun f => spoke x t⊆f)).card)%2=0 := by
    rw [pull_count l D.labels]
    by_cases ex : ∃ f ∈ D.labels.1,(spoke x t).image l⊆f
    · obtain ⟨f,hf,hs⟩ := ex
      have inc := D.incidences.recurs.edge_incidence hf hs
        (by rw [Finset.card_image_of_injective _ l.injective,spoke_count_two _ _ hx])
      have no : (spoke x t).image l ∉ rimEdges D.labels.2 := by
        rw [rim,rim_id]
        intro hh
        obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hh
        exact spoke_not_rim x t u hx ((Finset.image_injective l.injective) hu.symm)
      change _ = (if (spoke x t).image l∈rimEdges D.labels.2 then 1 else 2) at inc
      rw [inc,ite_eq_right no]
    · have empty : D.labels.1.filter (fun f => (spoke x t).image l⊆f)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro f hf
        obtain ⟨hf,hs⟩ := Finset.mem_filter.mp hf
        exact ex ⟨f,hf,hs⟩
      simp only [empty, Finset.card_empty, Nat.zero_mod]
  exact ⟨size,boundary,even⟩

/-- Input consists of the 22 canonical core/support triples, the original
directed outer labels, and absence of all-owner faces. The remaining 17
triangles and their shell rows are conclusions on the physical diagram. -/
theorem faces_of_sparse {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (m : Mark) (l : Site ≃ Fin n)
    (rim : D.labels.2=mappedRim l)
    (owners : Finset.univ.image (fun t : I => l (ownerSlot t))=positiveOwners d)
    (noOOO : ∀ f ∈ D.labels.1,¬ f⊆positiveOwners d)
    (known : ∀ f ∈ core m,f.image l∈D.labels.1) : pull l D.labels=allFaces m := by
  obtain ⟨size,boundary,even⟩ := physical_incidence_data D l rim owners noOOO
  exact reconstruct m (pull l D.labels) size (fun f hf => (pull_mem l D.labels f).mpr (known f hf))
    boundary even

theorem mark_of_sparse {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (m : Mark) (l : Site ≃ Fin n)
    (rim : D.labels.2=mappedRim l)
    (owners : Finset.univ.image (fun t : I => l (ownerSlot t))=positiveOwners d)
    (noOOO : ∀ f ∈ D.labels.1,¬ f⊆positiveOwners d)
    (known : ∀ f ∈ core m,f.image l∈D.labels.1) : MarkMatch m D.labels l.toEmbedding := by
  have recover := faces_of_sparse D m l rim owners noOOO known
  constructor
  · intro t; rw [rim]; exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
  · intro t
    rw [mapped_slots]
    apply (pull_mem l D.labels _).mp
    rw [recover]
    exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩

end
end DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
