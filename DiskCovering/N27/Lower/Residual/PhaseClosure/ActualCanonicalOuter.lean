module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector

@[expose] public section

/-! Assemble ALL canonical sectors and the original CanonicalOII base
under the same physical word binding. Zero-width sectors contribute the
singleton empty choice, and the shell dihedral permutation reindexes the
entire product. This is actual complete outer-graph coverage by a literal
canonical Catalan product. Identification of its choices with saved
Python list option numbers and the original frontier rows is separate. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open Classification.SupportRunOrder Classification.SupportWordEncoding
open Classification.ActualSectorFilling Classification.OuterFanProduct

section Maps
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β]

def mapFaces (φ : α → β) (F : Finset (Finset α)) : Finset (Finset β) :=
  F.image (fun f => f.image φ)

theorem mapFaces_union (φ : α → β) (F G : Finset (Finset α)) :
    mapFaces φ (F ∪ G) = mapFaces φ F ∪ mapFaces φ G := by
  simp only [mapFaces,Finset.image_union]

theorem mapFaces_table {n : ℕ} (φ : α → β) (label : Fin n → α)
    (G : Classification.OuterFanGrammar.Faces n) :
    mapFaces φ (table label G) = table (φ ∘ label) G := by
  unfold mapFaces table
  rw [Finset.image_image]
  apply Finset.image_congr
  intro t _
  simp only [vertices,Finset.image_insert,Finset.image_singleton,Function.comp_apply]

theorem mapFaces_unionChoices (φ : α → β) (pick : γ → Finset (Finset α)) (bs : List γ) :
    mapFaces φ (unionChoices pick bs) = unionChoices (fun i => mapFaces φ (pick i)) bs := by
  induction bs with
  | nil => simp only [unionChoices,mapFaces,Finset.image_empty]
  | cons b bs ih =>
      rw [unionChoices,mapFaces_union,ih,unionChoices]

theorem unionChoices_reindex {k : ℕ} (f : Fin k → Fin k)
    (hf : Function.Surjective f) (pick : Fin k → Finset α) :
    unionChoices (pick ∘ f) (List.finRange k) = unionChoices pick (List.finRange k) := by
  ext a
  rw [mem_unionChoices,mem_unionChoices]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨f i,by simp,hi⟩
  · rintro ⟨j,_,hj⟩
    obtain ⟨i,rfl⟩ := hf j
    exact ⟨i,by simp,hj⟩
end Maps

noncomputable section
open scoped Classical
variable {R : ℝ} (C : ActualCompetitor R)
  (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩
local instance : NeZero C.ownerCycle.count := ⟨Nat.ne_of_gt C.ownerCycle.count_pos⟩

variable (L : ActualSupportLift C D)
  (A : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalPhysicalWord.Binding C D L)

/-- Width is definitionally the actual sector width; width_binding
identifies it with the original canonical sourceWord entry, including 0. -/
def options (i : Fin D.size) : Finset (Finset (Finset (Fin 27))) :=
  if 0 < width C D L (A.sectorIndex i) then
    (Classification.OuterFanGrammar.catalog (Classification.ActualSectorLabels.count C D L (A.sectorIndex i))).image
      (table (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C D L A i))
  else {∅}

/-- This is literally the original canonical OII definition, rather
than a second base graph selected after the Catalan choices. -/
def base : Finset (Finset (Fin 27)) :=
  Finset.univ.image (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.face C.ownerCycle.count (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word C D A.f))

def rawOuter : Finset (Finset (Finset (Fin 27))) :=
  (product ((List.finRange D.size).map (options C D L A))).image
    (fun F => base C D L A ∪ F)

theorem sectorIndex_surjective : Function.Surjective A.sectorIndex :=
  Finite.surjective_of_injective A.sectorIndex_injective

theorem local_choice
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (hp : Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card=0) (hdeep : deepSites C.centers ⊆ C.block)
    (i : Fin D.size) :
    ∃ F ∈ options C D L A i,
      mapFaces (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C D hsize A.f A.base A.reverse) F =
        Classification.ActualOuterProduct.part C D L (A.sectorIndex i) := by
  by_cases hw : 0 < width C D L (A.sectorIndex i)
  · obtain ⟨G,hG,hphys⟩ := DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.actual_canonical_catalan
      C D L A i hsize hp ha hdeep hw
    refine ⟨table (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C D L A i) G,?_,?_⟩
    · rw [options,ite_eq_left hw]
      exact Finset.mem_image.mpr ⟨G,hG,rfl⟩
    · exact (mapFaces_table _ _ G).trans hphys
  · refine ⟨∅,?_,?_⟩
    · simp only [options,ite_eq_right hw,Finset.mem_singleton]
    · simp only [mapFaces,Finset.image_empty,Classification.ActualOuterProduct.part,
        Classification.ActualOuterData.sectorFaces,ite_eq_right hw]

theorem base_image {n : ℕ} (hcount : C.ownerCycle.count=n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27) :
    mapFaces (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C D hsize A.f A.base A.reverse)
      (base C D L A) = Classification.ActualOuterProduct.base C D := by
  simp only [base,mapFaces,Classification.ActualOuterProduct.base,Classification.ActualOuterData.oiiFaces,
    Finset.image_image]
  ext f
  constructor
  · intro hf
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hf
    have hface := A.original_oii_face hcount hsize j
    rw [←hcount] at hface
    exact Finset.mem_image.mpr
      ⟨shellEdge A.f.shift A.f.reverse (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C D A.f) j),
        Finset.mem_univ _,hface.symm.trans hj⟩
  · intro hf
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hf
    obtain ⟨i,hi⟩ := (ownerEquiv
      (by have := Classification.ShellChordFilling.shell_size_le_twelve C D; omega : D.size ≤ 18)
      A.f.shift A.f.reverse).surjective j
    change shellEdge A.f.shift A.f.reverse i = j at hi
    let q : Fin (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word C D A.f).length :=
      Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C D A.f).symm i
    have hq : Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C D A.f) q = i := by
      apply Fin.ext
      rfl
    have hface := A.original_oii_face hcount hsize q
    rw [←hcount,hq,hi] at hface
    exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,hface.trans hj⟩

/-- Actual complete canonical outer membership. The target is the exact
original face family, so no original OI edge or OOO face is lost here.
All original centers, anchors and face witnesses continue to use A. -/
theorem actual_mem_canonical_rawOuter {n : ℕ}
    (hcount : C.ownerCycle.count=n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (hp : Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card=0) (hdeep : deepSites C.centers ⊆ C.block) :
    ∃ F ∈ rawOuter C D L A,
      mapFaces (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C D hsize A.f A.base A.reverse) F =
        (Classification.ActualOuterData.outerFaces C D L).image Subtype.val := by
  choose pick hmem hphys using local_choice C D L A hsize hp ha hdeep
  let U := unionChoices pick (List.finRange D.size)
  have hU : U ∈ product ((List.finRange D.size).map (options C D L A)) :=
    member_product (options C D L A) pick (List.finRange D.size) (fun i _ => hmem i)
  have hmapU :
      mapFaces (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C D hsize A.f A.base A.reverse) U =
        unionChoices (Classification.ActualOuterProduct.part C D L) (List.finRange D.size) := by
    change mapFaces _ (unionChoices pick _) = _
    rw [mapFaces_unionChoices]
    have he :
        (fun i => mapFaces (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C D hsize A.f A.base A.reverse)
          (pick i)) = Classification.ActualOuterProduct.part C D L ∘ A.sectorIndex := by
      funext i
      exact hphys i
    rw [he]
    exact unionChoices_reindex A.sectorIndex (sectorIndex_surjective C D L A)
      (Classification.ActualOuterProduct.part C D L)
  refine ⟨base C D L A ∪ U,Finset.mem_image.mpr ⟨U,hU,rfl⟩,?_⟩
  rw [mapFaces_union,base_image C D L A hcount hsize,hmapU]
  exact (Classification.ActualOuterProduct.outer_vertices_eq C D L).symm






end
end DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter
