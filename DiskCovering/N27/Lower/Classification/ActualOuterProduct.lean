module

public import DiskCovering.N27.Lower.Classification.Bundle05
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget

@[expose] public section

/-! The complete outer Cartesian product on one ORIGINAL D/L frame.

The product is finite data: its entries are literal Catalan face choices
on the complete closed owner arcs, with the original OII family adjoined.
The actual member is constructed from the already proved original F₂
fillings, not postulated as a raw-outer membership premise. A separate
common-frame transport is still needed to identify this uncanonical
product with an original support-word row and its central record.

The same necessary network is also exposed through the common 27-label
Target interface. Its nonowner neighborhoods remain the full actual ones. -/
namespace DiskCovering.N27.Lower.Classification.OuterFanProduct

variable {α β : Type*} [DecidableEq α]

def vertices {n : ℕ} (φ : Fin n → α) (t : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Triangle n) : Finset α :=
  {φ t.1,φ t.2.1,φ t.2.2}

def table {n : ℕ} (φ : Fin n → α) (F : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Faces n) : Finset (Finset α) :=
  F.image (vertices φ)

/-- Literal Cartesian product followed by union; ordering a sector list
only changes the search order, not the family it represents. -/
def product : List (Finset (Finset α)) → Finset (Finset α)
  | [] => {∅}
  | F :: Fs => F.biUnion (fun A => (product Fs).image (fun B => A ∪ B))

def unionChoices (pick : β → Finset α) : List β → Finset α
  | [] => ∅
  | b :: bs => pick b ∪ unionChoices pick bs

theorem member_product (family : β → Finset (Finset α)) (pick : β → Finset α)
    (bs : List β) (h : ∀ b ∈ bs, pick b ∈ family b) :
    unionChoices pick bs ∈ product (bs.map family) := by
  revert h
  induction bs with
  | nil => intro _; simp only [unionChoices,List.map_nil,product,Finset.mem_singleton]
  | cons b bs ih =>
    intro h
    apply Finset.mem_biUnion.mpr
    refine ⟨pick b,h b List.mem_cons_self,?_⟩
    apply Finset.mem_image.mpr
    exact ⟨unionChoices pick bs,ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),rfl⟩

theorem mem_unionChoices (pick : β → Finset α) (bs : List β) (a : α) :
    a ∈ unionChoices pick bs ↔ ∃ b ∈ bs, a ∈ pick b := by
  induction bs with
  | nil => simp [unionChoices]
  | cons b bs ih =>
    rw [unionChoices,Finset.mem_union,ih]
    constructor
    · rintro (hb | ⟨c,hc,ha⟩)
      · exact ⟨b,List.mem_cons_self,hb⟩
      · exact ⟨c,List.mem_cons_of_mem _ hc,ha⟩
    · rintro ⟨c,hc,ha⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl ha
      · exact Or.inr ⟨c,hc,ha⟩

end DiskCovering.N27.Lower.Classification.OuterFanProduct

namespace DiskCovering.N27.Lower.Classification.ActualOuterProduct

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N27.Lower.Classification.SupportRunOrder DiskCovering.N27.Lower.Classification.ActualSectorFilling DiskCovering.N27.Lower.Classification.ActualSectorFaceData DiskCovering.N27.Lower.Classification.ActualSectorIncidence
open DiskCovering.N27.Lower.Classification.OuterFanProduct
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
variable (L : ActualSupportLift C D)

def options (j : Fin D.size) : Finset (Finset (Finset (Fin C.siteCount))) :=
  if 0 < width C D L j then
    (DiskCovering.N27.Lower.Classification.OuterFanGrammar.catalog (N C D L j)).image (table (label C D L j)) else {∅}

def part (j : Fin D.size) : Finset (Finset (Fin C.siteCount)) :=
  (DiskCovering.N27.Lower.Classification.ActualOuterData.sectorFaces C D L j).image Subtype.val

def base : Finset (Finset (Fin C.siteCount)) :=
  (DiskCovering.N27.Lower.Classification.ActualOuterData.oiiFaces C D).image Subtype.val

def rawOuter : Finset (Finset (Finset (Fin C.siteCount))) :=
  (product ((List.finRange D.size).map (options C D L))).image (fun F => base C D ∪ F)

theorem part_eq_selected_table
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (j : Fin D.size) (hw : 0 < width C D L j) :
    part C D L j = table (label C D L j) (selected C D L j) := by
  ext A
  constructor
  · intro hA
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hA
    rw [DiskCovering.N27.Lower.Classification.ActualOuterData.sector_faces_eq_selected_image C D L hp ha hdeep j hw] at hf
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_image.mpr ⟨t.val,(Finset.mem_filter.mp ht).2,
      (face_labels C D L j t).symm⟩
  · intro hA
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hA
    let t' : ↥(triangles C D L j) := ⟨t,selected_subset C D L j ht⟩
    exact Finset.mem_image.mpr ⟨face C D L j t',
      DiskCovering.N27.Lower.Classification.ActualOuterData.selected_face_mem_sector C D L j hw t' ht,face_labels C D L j t'⟩

theorem part_mem_options
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (j : Fin D.size) : part C D L j ∈ options C D L j := by
  by_cases hw : 0 < width C D L j
  · rw [options,ite_eq_left hw,part_eq_selected_table C D L hp ha hdeep j hw]
    exact Finset.mem_image.mpr ⟨selected C D L j,
      (actual_catalan_and_all_oi C D L j hp ha hdeep hw).1,rfl⟩
  · simp only [part,DiskCovering.N27.Lower.Classification.ActualOuterData.sectorFaces,options,ite_eq_right hw,Finset.image_empty,
      Finset.mem_singleton]

theorem union_parts_eq : unionChoices (part C D L) (List.finRange D.size) =
    (Finset.univ.biUnion (DiskCovering.N27.Lower.Classification.ActualOuterData.sectorFaces C D L)).image Subtype.val := by
  ext A
  rw [mem_unionChoices]
  constructor
  · rintro ⟨j,_,hA⟩
    obtain ⟨f,hf,he⟩ := Finset.mem_image.mp hA
    exact Finset.mem_image.mpr ⟨f,
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hf⟩,he⟩
  · intro hA
    obtain ⟨f,hf,he⟩ := Finset.mem_image.mp hA
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hf
    exact ⟨j,by simp,Finset.mem_image.mpr ⟨f,hj,he⟩⟩

theorem outer_vertices_eq : (DiskCovering.N27.Lower.Classification.ActualOuterData.outerFaces C D L).image Subtype.val =
    base C D ∪ unionChoices (part C D L) (List.finRange D.size) := by
  rw [union_parts_eq,DiskCovering.N27.Lower.Classification.ActualOuterData.outerFaces,Finset.image_union]
  rfl

/-- Every actual parent enters the complete Cartesian product, with no
unproved outer membership or triangulation hypothesis. All labels remain
the original physical site labels of C. -/
theorem actual_mem_rawOuter
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block) :
    (DiskCovering.N27.Lower.Classification.ActualOuterData.outerFaces C D L).image Subtype.val ∈ rawOuter C D L := by
  apply Finset.mem_image.mpr
  refine ⟨unionChoices (part C D L) (List.finRange D.size),?_,?_⟩
  · exact member_product (options C D L) (part C D L) (List.finRange D.size)
      (fun j _ => part_mem_options C D L hp ha hdeep j)
  · exact (outer_vertices_eq C D L).symm

/-- Any selected face is an ORIGINAL face with its original common cell
point. This quantifies over the actual product member only. -/
theorem actual_raw_face_witness
    (A : Finset (Fin C.siteCount))
    (hA : A ∈ (DiskCovering.N27.Lower.Classification.ActualOuterData.outerFaces C D L).image Subtype.val) :
    ∃ f : C.Face, f.val = A ∧
      ∀ v ∈ A, sqDist (C.faceWitness f) (C.centers v) ≤ C.coveringRadius^2 := by
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hA
  exact ⟨f,rfl,fun v hv => C.faceWitness_rods f hv⟩




end
end DiskCovering.N27.Lower.Classification.ActualOuterProduct

namespace DiskCovering.N27.Lower.Classification.PhaseClosure.ActualOuterTarget

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N27.Lower.Classification.SupportRunOrder Residual.PhaseClosure.SourceGraphTransport
open scoped Classical
noncomputable section

variable {R : ℝ} {n : ℕ} (C : ActualCompetitor R) (D : Data C.centers C.block)
variable (L : ActualSupportLift C D)

def target (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27) : Target (n+1) 27 where
  owner := (Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize).owner
  edge := fun a b => decide (DiskCovering.N27.Lower.Classification.ActualOuterData.Adj C D L
    (DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site27 C D hsize a) (DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site27 C D hsize b))

theorem edge_iff (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27) (a b : Fin 27) :
    (target C D L hcount hsize).edge a b = true ↔ DiskCovering.N27.Lower.Classification.ActualOuterData.Adj C D L
      (DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site27 C D hsize a) (DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site27 C D hsize b) := by
  simp only [target,decide_eq_true_eq]

theorem edge_mono (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27) (a b : Fin 27)
    (he : (target C D L hcount hsize).edge a b = true) :
    (Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize).edge a b = true :=
  (Residual.PhaseClosure.ActualPhaseTarget.edge_iff C D hcount hsize a b).mpr
    (DiskCovering.N27.Lower.Classification.ActualOuterData.adj_real C D L ((edge_iff C D L hcount hsize a b).mp he))

def realization (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27) :
    Realization C hcount (target C D L hcount hsize) where
  site := DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site27 C D hsize
  injective := DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site27_injective C D hsize
  owner_eq := (Residual.PhaseClosure.ActualPhaseTarget.realization C D hcount hsize).owner_eq
  adjacent := fun a b he _ => DiskCovering.N27.Lower.Classification.ActualOuterData.adj_real C D L
    ((edge_iff C D L hcount hsize a b).mp he)

theorem edge_iff_at_nonowner (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (a b : Fin 27) (haI : DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site27 C D hsize a ∉ C.owners) :
    (target C D L hcount hsize).edge a b = true ↔
      (Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize).edge a b = true := by
  rw [edge_iff,Residual.PhaseClosure.ActualPhaseTarget.edge_iff]
  exact DiskCovering.N27.Lower.Classification.ActualOuterData.adj_iff_at_nonowner C D L hp ha hdeep haI _

def neighborLabels (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27) (a : Fin 27) : Finset (Fin 27) :=
  Finset.univ.filter (fun b => (target C D L hcount hsize).edge a b = true)

theorem neighbors_image (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (a : Fin 27) (haI : DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site27 C D hsize a ∉ C.owners) :
    (neighborLabels C D L hcount hsize a).image (DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site27 C D hsize) =
      DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers (DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site27 C D hsize a) := by
  ext v
  constructor
  · intro hv
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr
      ((Residual.PhaseClosure.ActualPhaseTarget.edge_iff C D hcount hsize a b).mp
        (edge_mono C D L hcount hsize a b (Finset.mem_filter.mp hb).2))
  · intro hv
    obtain ⟨b,rfl⟩ := DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site27_surjective C D hsize ha v
    apply Finset.mem_image.mpr
    refine ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    apply (edge_iff_at_nonowner C D L hcount hsize hp ha hdeep a b haI).mpr
    exact (Residual.PhaseClosure.ActualPhaseTarget.edge_iff C D hcount hsize a b).mpr
      (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hv)

theorem degree_exact (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (a : Fin 27) (haI : DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site27 C D hsize a ∉ C.owners) :
    (neighborLabels C D L hcount hsize a).card =
      (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers (DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site27 C D hsize a)).card := by
  rw [←neighbors_image C D L hcount hsize hp ha hdeep a haI,
    Finset.card_image_of_injective _ (DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site27_injective C D hsize)]






end
end DiskCovering.N27.Lower.Classification.PhaseClosure.ActualOuterTarget
