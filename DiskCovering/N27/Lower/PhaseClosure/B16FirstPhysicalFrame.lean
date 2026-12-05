module

public import DiskCovering.N27.Lower.PhaseClosure.OriginalOuterOptions
public import DiskCovering.N27.Lower.Classification.ActualChordFilters

@[expose] public section

/-! The first parent's ORIGINAL central and outer option indices on ONE
physical map. The central catalogue may exchange the two deep labels;
that exchange is performed once on all 27 labels and fixes every owner
and shell label. It cannot alter an OII or outer face, anchor or owner
frame. The final theorem chooses the original central index and all
original local outer-option numbers together, from arbitrary actual C.

This is the raw common-state entrance. It does not assert an unevaluated
frontier coverage gate or infer a source hit from a Python report. -/
namespace DiskCovering.N27.PhaseClosure.B16FirstPhysicalFrame

open Classification UnitDiskVoronoi
open Classification.SupportWordEncoding Classification.OuterFanProduct
open Residual Residual.SourceGraphTransport
set_option maxHeartbeats 0

def ownerLabel (i : Fin 16) : Fin 27 := i.castAdd 11
def innerLabel (i : Fin 11) : Fin 27 := Fin.natAdd 16 i

def deepPermutation (flip : Bool) : Fin 27 ≃ Fin 27 :=
  if flip then Equiv.swap 25 26 else Equiv.refl _

def labelCheck : Bool := decide
  ((∀ (flip : Bool) (a : Fin 11), deepPermutation flip (innerLabel a) =
      OriginalCoreCanonicalBinding.label 16 9 flip a) ∧
    (∀ (flip : Bool) (v : Fin 27), v.val<25 → deepPermutation flip v=v))

theorem label_checked : labelCheck=true := by decide +kernel

theorem deepPermutation_inner (flip : Bool) (a : Fin 11) :
    deepPermutation flip (innerLabel a)=OriginalCoreCanonicalBinding.label 16 9 flip a :=
  (of_decide_eq_true label_checked).1 flip a

theorem deepPermutation_fixed (flip : Bool) (v : Fin 27) (hv : v.val<25) :
    deepPermutation flip v=v := (of_decide_eq_true label_checked).2 flip v hv

theorem ownerLabel_eq (i : Fin 16) : ownerLabel i=CanonicalOII.label i.val := by
  apply Fin.ext
  exact (CanonicalOII.label_val (by have := i.isLt; omega)).symm

noncomputable section
open scoped Classical
variable {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C)
  (h : Goals.InParent C Goals.first)
local instance : NeZero P.D.size := ⟨by have := P.D.size_ge_three; omega⟩
local instance : NeZero C.ownerCycle.count := ⟨Nat.ne_of_gt C.ownerCycle.count_pos⟩

theorem owner_count (_P : ActualCanonicalParent.Data C)
    (h : Goals.InParent C Goals.first) : C.ownerCycle.count=16 :=
  C.ownerCycle_count.trans h.1
include h in
theorem shell_count : P.D.size=9 := P.D.size_eq_shell_card.trans h.2.1
theorem deep_count (_P : ActualCanonicalParent.Data C)
    (h : Goals.InParent C Goals.first) : C.blockDeep.card=2 := h.2.2.1

/-- The only additional map is one global deep exchange. -/
def physical (flip : Bool) : Fin 27 → Fin C.siteCount := P.physical ∘ deepPermutation flip

theorem physical_injective (flip : Bool) : Function.Injective (physical P flip) :=
  P.physical_injective.comp (deepPermutation flip).injective

theorem physical_surjective (flip : Bool) : Function.Surjective (physical P flip) := by
  have hp : Function.Surjective P.physical := by
    have hperm := Finite.surjective_of_injective
      (ActualCanonicalTarget.permutation_injective C P.D P.hcount P.A.f P.A.base P.A.reverse)
    intro v
    obtain ⟨i,hi⟩ := ActualPhaseNetwork.site_surjective C P.D P.ha v
    obtain ⟨j,hj⟩ := hperm i
    refine ⟨Fin.cast P.hsize j,?_⟩
    have hcast : Fin.cast P.hsize.symm (Fin.cast P.hsize j)=j := Fin.ext rfl
    change ActualPhaseNetwork.site C P.D
      (ActualCanonicalTarget.permutation C P.D P.A.f P.A.base P.A.reverse
        (Fin.cast P.hsize.symm (Fin.cast P.hsize j))) = v
    rw [hcast,hj,hi]
  exact hp.comp (deepPermutation flip).surjective

def ownerIndex (i : Fin 16) : Fin C.ownerCycle.count :=
  OwnerFrames.owner P.A.base P.A.reverse (Fin.cast (owner_count P h).symm i)

theorem physical_owner (flip : Bool) (i : Fin 16) :
    physical P flip (ownerLabel i)=C.ownerCycle.owner (ownerIndex P h i) := by
  change P.physical (deepPermutation flip (ownerLabel i)) = _
  rw [deepPermutation_fixed flip _ (by change i.val<25; have := i.isLt; omega),ownerLabel_eq]
  exact ActualCanonicalTarget.physical_owner C P.D P.hsize P.A.f P.A.base P.A.reverse
    (Fin.cast (owner_count P h).symm i)

include h in
theorem physical_owner_mem (flip : Bool) (i : Fin 16) :
    physical P flip (ownerLabel i) ∈ C.owners := by
  rw [physical_owner P h]
  exact ActualPhaseNetwork.owner_mem C _

include h in
theorem physical_inner_label (flip : Bool) (i : Fin 11) :
    physical P flip (innerLabel i)=
      P.physical (OriginalCoreCanonicalBinding.label C.ownerCycle.count 9 flip i) := by
  change P.physical (deepPermutation flip (innerLabel i)) = _
  rw [deepPermutation_inner,owner_count P h]

theorem physical_inner (flip : Bool) (i : Fin 11) :
    physical P flip (innerLabel i)=
      OriginalCoreFrames.physical C P.D (shell_count P h) (deep_count P h)
        P.A.f.shift P.A.f.reverse flip i := by
  rw [physical_inner_label P h]
  exact (OriginalCoreCanonicalBinding.same_physical C P.D (shell_count P h) (deep_count P h)
    P.hsize P.A.f P.A.base P.A.reverse flip i).symm

include h in
theorem physical_inner_mem (flip : Bool) (i : Fin 11) :
    physical P flip (innerLabel i) ∈ C.block := by
  rw [physical_inner P h]
  refine Fin.addCases (m := 9) (n := 2) ?_ ?_ i
  · intro j
    rw [OriginalCoreFrames.physical_shell]
    exact (Finset.mem_inter.mp (P.D.vertex_mem _)).1
  · intro j
    rw [OriginalCoreFrames.physical_deep]
    exact (Finset.mem_sdiff.mp (CentralBlockLabels.deep_mem C _)).1

include h in
theorem physical_inner_not_owner (flip : Bool) (i : Fin 11) :
    physical P flip (innerLabel i) ∉ C.owners :=
  TwoLayerBoundaryCount.mem_interiorSites.mp (C.block_subset_nonowners (physical_inner_mem P h flip i))

include h in
/-- The globally exchanged map still has the exact original central
adjacency, not just a necessary central subgraph. -/
theorem actual_core : ∃ t : CoreTransport.Target 6435, ∀ a b : Fin 11,
    (OriginalCentralData.entries t.original).graph.adj a b=true ↔
      VoronoiAdjacent C.centers (physical P t.flip (innerLabel a))
        (physical P t.flip (innerLabel b)) := by
  obtain ⟨t,ht⟩ := P.first_central h
  refine ⟨t,?_⟩
  intro a b
  simpa only [physical_inner_label P h] using ht a b

include h in
theorem canonicalLabel_fixed (flip : Bool) (i : Fin P.D.size)
    (v : Fin (OriginalOuterOptions.localSize P i)) :
    deepPermutation flip (ActualCanonicalSector.canonicalLabel C P.D P.L P.A i v) =
      ActualCanonicalSector.canonicalLabel C P.D P.L P.A i v := by
  apply deepPermutation_fixed
  refine Fin.addCases ?_ ?_ v
  · intro j
    simp only [ActualCanonicalSector.canonicalLabel,Fin.addCases_left]
    have hi := (finRotate P.D.size i).isLt
    have hc := owner_count P h
    have hk := shell_count P h
    rw [CanonicalOII.label_val (by omega)]
    omega
  · intro j
    simp only [ActualCanonicalSector.canonicalLabel,Fin.addCases_right]
    have hi := (ShellArcData.point
      (SupportWordCensus.sourceSupport C.ownerCycle.count P.D.size
        C.ownerCycle.count_pos P.A.f.index i) j.val).isLt
    have hc := owner_count P h
    rw [CanonicalOII.label_val (by omega)]
    omega

include h in
/-- The original local option numbers do not change under the single
deep exchange; every physical face is still the original selected face. -/
theorem actual_options (flip : Bool) :
    ∃ q : (i : Fin P.D.size) →
        Fin (OriginalOuterOptionsData.rows (OriginalOuterOptions.localSize P i)).length,
      ∀ i, table
        (physical P flip ∘ ActualCanonicalSector.canonicalLabel C P.D P.L P.A i)
        ((OriginalOuterOptionsData.rows (OriginalOuterOptions.localSize P i)).get (q i)).toFinset =
          ActualOuterProduct.part C P.D P.L (P.A.sectorIndex i) := by
  obtain ⟨q,hq⟩ := OriginalOuterOptions.actual_option_state P
  refine ⟨q,?_⟩
  intro i
  have he : physical P flip ∘ ActualCanonicalSector.canonicalLabel C P.D P.L P.A i =
      P.physical ∘ ActualCanonicalSector.canonicalLabel C P.D P.L P.A i := by
    funext v
    change P.physical (deepPermutation flip
      (ActualCanonicalSector.canonicalLabel C P.D P.L P.A i v)) = _
    exact congrArg P.physical (canonicalLabel_fixed P h flip i v)
  rw [he]
  exact hq i

include h in
theorem base_vertex_fixed (flip : Bool) {f : Finset (Fin 27)}
    (hf : f ∈ ActualCanonicalOuter.base C P.D P.L P.A) {v : Fin 27} (hv : v ∈ f) :
    deepPermutation flip v=v := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
  rcases (CanonicalOII.face_members _ _ _ _).mp hv with rfl | rfl | rfl
  · apply deepPermutation_fixed
    have hj := j.isLt
    have hw := ActualCanonicalTarget.word_length C P.D P.A.f
    have hc := owner_count P h
    have hk := shell_count P h
    rw [CanonicalOII.label_val (by omega)]
    omega
  · apply deepPermutation_fixed
    have hw := ActualCanonicalTarget.word_length C P.D P.A.f
    have hc := owner_count P h
    have hk := shell_count P h
    have hm := Nat.mod_lt (j.val+1) (by omega : 0<(ActualCanonicalTarget.word C P.D P.A.f).length)
    rw [CanonicalOII.label_val (by omega)]
    omega
  · apply deepPermutation_fixed
    have hm := Nat.mod_lt ((ActualCanonicalTarget.word C P.D P.A.f).take j.val).sum
      C.ownerCycle.count_pos
    have hc := owner_count P h
    change (CanonicalOII.label
      (((ActualCanonicalTarget.word C P.D P.A.f).take j.val).sum%C.ownerCycle.count)).val<25
    rw [CanonicalOII.label_val (by omega)]
    omega

include h in
theorem base_image (flip : Bool) :
    ActualCanonicalOuter.mapFaces (physical P flip) (ActualCanonicalOuter.base C P.D P.L P.A) =
      ActualOuterProduct.base C P.D := by
  have he : ActualCanonicalOuter.mapFaces (physical P flip)
      (ActualCanonicalOuter.base C P.D P.L P.A) =
      ActualCanonicalOuter.mapFaces P.physical (ActualCanonicalOuter.base C P.D P.L P.A) := by
    apply Finset.image_congr
    intro f hf
    apply Finset.image_congr
    intro v hv
    change P.physical (deepPermutation flip v)=P.physical v
    rw [base_vertex_fixed P h flip hf hv]
  exact he.trans (ActualCanonicalOuter.base_image (n:=15)
    C P.D P.L P.A (owner_count P h) P.hsize)

abbrev OptionState := (i : Fin P.D.size) →
  Fin (OriginalOuterOptionsData.rows (OriginalOuterOptions.localSize P i)).length

def outerOf (q : OptionState P) : Finset (Finset (Fin 27)) :=
  ActualCanonicalOuter.base C P.D P.L P.A ∪ unionChoices
    (fun i => table (ActualCanonicalSector.canonicalLabel C P.D P.L P.A i)
      ((OriginalOuterOptionsData.rows (OriginalOuterOptions.localSize P i)).get (q i)).toFinset)
    (List.finRange P.D.size)

include h in
theorem outerOf_image (flip : Bool) (q : OptionState P)
    (hq : ∀ i, table
      (physical P flip ∘ ActualCanonicalSector.canonicalLabel C P.D P.L P.A i)
      ((OriginalOuterOptionsData.rows (OriginalOuterOptions.localSize P i)).get (q i)).toFinset =
        ActualOuterProduct.part C P.D P.L (P.A.sectorIndex i)) :
    ActualCanonicalOuter.mapFaces (physical P flip) (outerOf P q) =
      (ActualOuterData.outerFaces C P.D P.L).image Subtype.val := by
  rw [outerOf,ActualCanonicalOuter.mapFaces_union,base_image P h,
    ActualCanonicalOuter.mapFaces_unionChoices]
  have he : (fun i => ActualCanonicalOuter.mapFaces (physical P flip)
      (table (ActualCanonicalSector.canonicalLabel C P.D P.L P.A i)
        ((OriginalOuterOptionsData.rows (OriginalOuterOptions.localSize P i)).get (q i)).toFinset)) =
      ActualOuterProduct.part C P.D P.L ∘ P.A.sectorIndex := by
    funext i
    exact (ActualCanonicalOuter.mapFaces_table (n := OriginalOuterOptions.localSize P i)
      (physical P flip) (ActualCanonicalSector.canonicalLabel C P.D P.L P.A i)
      ((OriginalOuterOptionsData.rows (OriginalOuterOptions.localSize P i)).get (q i)).toFinset).trans
      (hq i)
  rw [he,ActualCanonicalOuter.unionChoices_reindex P.A.sectorIndex
    (Finite.surjective_of_injective P.A.sectorIndex_injective)]
  exact (ActualOuterProduct.outer_vertices_eq C P.D P.L).symm

include h in
/-- The raw first-parent triple is obtained from one P, with original
central key and original ordered outer choices and the same entire map. -/
theorem actual_common_state :
    ∃ (t : CoreTransport.Target 6435) (q : OptionState P),
      (∀ a b : Fin 11, (OriginalCentralData.entries t.original).graph.adj a b=true ↔
        VoronoiAdjacent C.centers (physical P t.flip (innerLabel a))
          (physical P t.flip (innerLabel b))) ∧
      ActualCanonicalOuter.mapFaces (physical P t.flip) (outerOf P q) =
        (ActualOuterData.outerFaces C P.D P.L).image Subtype.val := by
  obtain ⟨t,ht⟩ := actual_core P h
  obtain ⟨q,hq⟩ := actual_options P h t.flip
  exact ⟨t,q,ht,outerOf_image P h t.flip q hq⟩











end
end DiskCovering.N27.PhaseClosure.B16FirstPhysicalFrame
