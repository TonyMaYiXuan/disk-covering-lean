module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState
public import DiskCovering.N20.Lower.Classification.SupportedCycle.FillingOrigin
public import DiskCovering.N20.Lower.Classification.SupportedCycle.FillingFlag
public import DiskCovering.N20.Lower.Classification.CoreTransport
public import DiskCovering.N20.Lower.Classification.TriangleRegion
public import DiskCovering.N20.Lower.Classification.NormalForms.InnerEdgeClosure

@[expose] public section

/-!
The actual selected filling is given the literal cycle labels 0,...,k-1.
The possible one remaining original inner site receives k.  All other
sites receive distinct labels above k.  Thus encoding does not merge any
physical site, face, edge, or common face witness.
-/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle.GuardedCycle
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N20.Lower.Classification.FiniteCoreBridge
noncomputable section

variable {R : ℝ} {D : Data R} (E : GuardedCycle D)

def cycleSites : Finset (Fin D.prepared.m) := Finset.univ.image E.vertex
def offCycleSites : Finset (Fin D.prepared.m) :=
  interiorSites D.prepared.center \ E.cycleSites

theorem mem_cycleSites (v : Fin D.prepared.m) :
    v ∈ E.cycleSites ↔ ∃ i : Fin E.k,E.vertex i=v := by
  simp [cycleSites]

theorem cycleSites_card : E.cycleSites.card=E.k := by
  simp [cycleSites,Finset.card_image_of_injective _ E.cycle.vertex_injective]

theorem cycleSites_inner : E.cycleSites ⊆ interiorSites D.prepared.center := by
  intro v hv
  obtain ⟨i,rfl⟩ := (E.mem_cycleSites v).1 hv
  exact E.vertex_inner i

theorem inner_card_split :
    (interiorSites D.prepared.center).card=E.k+E.offCycleSites.card := by
  classical
  have hu : E.cycleSites ∪ E.offCycleSites=interiorSites D.prepared.center := by
    ext v
    simp only [offCycleSites,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (hv | ⟨hv,_⟩)
      · exact E.cycleSites_inner hv
      · exact hv
    · intro hv
      by_cases hc : v ∈ E.cycleSites
      · exact Or.inl hc
      · exact Or.inr ⟨hv,hc⟩
  have hd : Disjoint E.cycleSites E.offCycleSites := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (Finset.mem_sdiff.mp hw).2 hv
  have hc := Finset.card_union_of_disjoint hd
  rwa [hu,E.cycleSites_card] at hc

theorem inner_card_le_succ (hRU : R ≤ radiusUpper) :
    (interiorSites D.prepared.center).card ≤ E.k+1 := by
  obtain ⟨_,hcases⟩ := E.count_twenty hRU
  rcases hcases with h | h | h | h | h <;> omega

theorem offCycleSites_card_le_one (hRU : R ≤ radiusUpper) : E.offCycleSites.card ≤ 1 := by
  have hs := E.inner_card_split
  have hb := E.inner_card_le_succ hRU
  omega

theorem offCycleSites_unique (hRU : R ≤ radiusUpper)
    {v w : Fin D.prepared.m} (hv : v ∈ E.offCycleSites) (hw : w ∈ E.offCycleSites) : v=w := by
  apply Finset.card_le_one.mp (E.offCycleSites_card_le_one hRU)
  · exact hv
  · exact hw

/-- This label function is defined on every original site.  Its last
branch is outside the finite inner-label universe and remains injective. -/
def coreLabel (v : Fin D.prepared.m) : ℕ := by
  classical
  exact if h : ∃ i : Fin E.k,E.vertex i=v then (Classical.choose h).val
    else if v ∈ interiorSites D.prepared.center then E.k else E.k+1+v.val

theorem coreLabel_cycle (i : Fin E.k) : E.coreLabel (E.vertex i)=i.val := by
  classical
  have h : ∃ j : Fin E.k,E.vertex j=E.vertex i := ⟨i,rfl⟩
  have he : Classical.choose h=i := E.cycle.vertex_injective (Classical.choose_spec h)
  simp only [coreLabel,dite_eq_left h]
  exact congrArg Fin.val he

theorem coreLabel_off_inner (v : Fin D.prepared.m)
    (hv : v ∈ interiorSites D.prepared.center)
    (hoff : ∀ i : Fin E.k,E.vertex i≠v) : E.coreLabel v=E.k := by
  classical
  have hn : ¬∃ i : Fin E.k,E.vertex i=v := by simpa only [not_exists] using hoff
  simp [coreLabel,hn,hv]

theorem coreLabel_injective (hRU : R ≤ radiusUpper) : Function.Injective E.coreLabel := by
  classical
  intro v w h
  by_cases hv : ∃ i : Fin E.k,E.vertex i=v
  · obtain ⟨i,rfl⟩ := hv
    rw [E.coreLabel_cycle] at h
    by_cases hw : ∃ j : Fin E.k,E.vertex j=w
    · obtain ⟨j,rfl⟩ := hw
      rw [E.coreLabel_cycle] at h
      exact congrArg E.vertex (Fin.ext h)
    · by_cases hwI : w ∈ interiorSites D.prepared.center
      · simp [coreLabel,hw,hwI] at h
        have hi := i.isLt
        omega
      · simp [coreLabel,hw,hwI] at h
        have hi := i.isLt
        omega
  · by_cases hw : ∃ j : Fin E.k,E.vertex j=w
    · obtain ⟨j,rfl⟩ := hw
      rw [E.coreLabel_cycle] at h
      by_cases hvI : v ∈ interiorSites D.prepared.center
      · simp [coreLabel,hv,hvI] at h
        have hj := j.isLt
        omega
      · simp [coreLabel,hv,hvI] at h
        have hj := j.isLt
        omega
    · by_cases hvI : v ∈ interiorSites D.prepared.center
      · by_cases hwI : w ∈ interiorSites D.prepared.center
        · apply E.offCycleSites_unique hRU
          · exact Finset.mem_sdiff.mpr ⟨hvI,fun hmem => hv ((E.mem_cycleSites v).1 hmem)⟩
          · exact Finset.mem_sdiff.mpr ⟨hwI,fun hmem => hw ((E.mem_cycleSites w).1 hmem)⟩
        · simp [coreLabel,hv,hw,hvI,hwI] at h
          omega
      · by_cases hwI : w ∈ interiorSites D.prepared.center
        · simp [coreLabel,hv,hw,hvI,hwI] at h
          omega
        · apply Fin.ext
          simpa [coreLabel,hv,hw,hvI,hwI] using h

theorem coreLabel_inner_lt (v : Fin D.prepared.m)
    (hv : v ∈ interiorSites D.prepared.center) :
    E.coreLabel v < (interiorSites D.prepared.center).card := by
  classical
  by_cases hc : ∃ i : Fin E.k,E.vertex i=v
  · obtain ⟨i,rfl⟩ := hc
    rw [E.coreLabel_cycle]
    exact i.isLt.trans_le E.k_upper
  · have hm : v ∈ E.offCycleSites := Finset.mem_sdiff.mpr
      ⟨hv,fun h => hc ((E.mem_cycleSites v).1 h)⟩
    have hp := Finset.card_pos.mpr ⟨v,hm⟩
    have hs := E.inner_card_split
    have hl : E.coreLabel v=E.k := by simp [coreLabel,hc,hv]
    rw [hl]
    omega

theorem coreLabel_inner_range (hRU : R ≤ radiusUpper) :
    (interiorSites D.prepared.center).image E.coreLabel=
      Finset.range (interiorSites D.prepared.center).card := by
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (E.coreLabel_inner_lt v hv)
  · simpa only [Finset.card_image_of_injective _ (E.coreLabel_injective hRU),Finset.card_range]
      using (le_refl (interiorSites D.prepared.center).card)

theorem coreLabel_exists (hRU : R ≤ radiusUpper)
    (j : Fin (interiorSites D.prepared.center).card) :
    ∃ v ∈ interiorSites D.prepared.center,E.coreLabel v=j.val := by
  have hm : j.val ∈ (interiorSites D.prepared.center).image E.coreLabel := by
    rw [E.coreLabel_inner_range hRU]
    exact Finset.mem_range.mpr j.isLt
  exact Finset.mem_image.mp hm

def coreSite (hRU : R ≤ radiusUpper) (j : Fin (interiorSites D.prepared.center).card) :
    Fin D.prepared.m := Classical.choose (E.coreLabel_exists hRU j)

theorem coreSite_inner (hRU : R ≤ radiusUpper)
    (j : Fin (interiorSites D.prepared.center).card) :
    E.coreSite hRU j ∈ interiorSites D.prepared.center :=
  (Classical.choose_spec (E.coreLabel_exists hRU j)).1

@[simp] theorem coreLabel_coreSite (hRU : R ≤ radiusUpper)
    (j : Fin (interiorSites D.prepared.center).card) : E.coreLabel (E.coreSite hRU j)=j.val :=
  (Classical.choose_spec (E.coreLabel_exists hRU j)).2

theorem coreSite_coreLabel (hRU : R ≤ radiusUpper)
    (v : Fin D.prepared.m) (hv : v ∈ interiorSites D.prepared.center) :
    E.coreSite hRU ⟨E.coreLabel v,E.coreLabel_inner_lt v hv⟩=v := by
  apply E.coreLabel_injective hRU
  exact E.coreLabel_coreSite hRU _

def coreState : State := DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state E.coreLabel E.filling
def innerState : State := DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state E.coreLabel (innerFaces D.prepared.center)

theorem coreState_valid (hRU : R ≤ radiusUpper) :
    E.coreState ⊆ «universe» (interiorSites D.prepared.center).card := by
  apply DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_valid E.coreLabel (E.coreLabel_injective hRU)
  intro f hf v hv
  exact E.coreLabel_inner_lt v (mem_interiorSites.mpr (E.filling_all_inner hRU hf v hv))

theorem coreState_unique (hRU : R ≤ radiusUpper) :
    Unique (interiorSites D.prepared.center).card E.coreState :=
  DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_unique D.prepared.toPreparedCover E.coreLabel
    (E.coreLabel_injective hRU) _ E.filling

theorem coreState_free (hRU : R ≤ radiusUpper) :
    Free (interiorSites D.prepared.center).card E.coreState :=
  DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_free D.prepared.toPreparedCover E.coreLabel
    (E.coreLabel_injective hRU) E.filling (E.coreState_valid hRU)

theorem relabeled_filling_boundary (hRU : R ≤ radiusUpper) :
    (actualDirectedBoundary E.filling).image (DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.edgeMap E.coreLabel)=ring E.k := by
  rw [E.filling_boundary_forward hRU,Finset.image_image]
  ext e
  constructor
  · intro he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    apply Finset.mem_image.mpr
    refine ⟨i.val,Finset.mem_range.mpr i.isLt,?_⟩
    simp only [Function.comp_def,DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.edgeMap,E.coreLabel_cycle]
    exact Prod.ext rfl (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
  · intro he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    let j : Fin E.k := ⟨i,Finset.mem_range.mp hi⟩
    apply Finset.mem_image.mpr
    refine ⟨j,Finset.mem_univ _,?_⟩
    simp only [Function.comp_def,DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.edgeMap,E.coreLabel_cycle]
    exact Prod.ext rfl (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val j)

theorem coreState_boundary (hRU : R ≤ radiusUpper) :
    Boundary (interiorSites D.prepared.center).card E.k E.coreState :=
  DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_boundary D.prepared.toPreparedCover E.coreLabel
    (E.coreLabel_injective hRU) _ E.k E.filling (E.relabeled_filling_boundary hRU)

theorem coreState_noReverse (hRU : R ≤ radiusUpper) : NoReverse E.k E.coreState :=
  noReverse_of_boundary E.k_lower E.k_upper (E.coreState_unique hRU) (E.coreState_boundary hRU)

theorem coreState_flag (hRU : R ≤ radiusUpper) :
    Flag (interiorSites D.prepared.center).card E.coreState := by
  apply DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_flag D.prepared.toPreparedCover E.coreLabel
    (E.coreLabel_injective hRU)
  intro a b c hab hbc hac hAB hBC hCA
  obtain ⟨fAB,hfAB,haAB,hbAB⟩ := hAB
  obtain ⟨fBC,hfBC,hbBC,hcBC⟩ := hBC
  obtain ⟨fCA,hfCA,hcCA,haCA⟩ := hCA
  exact E.filling_clique_closed hRU
    (fun a b c _ _ _ hab hbc hca => DiskCovering.N20.Lower.Classification.IrredundantTriangles.actual_three_clique_face D hRU a b c hab hbc hca)
    a b c hab hbc hac fAB fBC fCA
    hfAB hfBC hfCA haAB hbAB hbBC hcBC hcCA haCA

theorem actual_catalogue_exists (hRU : R ≤ radiusUpper) :
    ∃ i : Fin 5,D.cycle.count=(DiskCovering.N20.Lower.Classification.CoreData.actual i).boundary ∧
      E.k=(DiskCovering.N20.Lower.Classification.CoreData.actual i).circle ∧
      (interiorSites D.prepared.center).card=
        vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep ∧
      (DiskCovering.N20.Lower.Classification.CoreData.actual i).minimumGuards ≤ E.usedOwners.card := by
  obtain ⟨_,hcases⟩ := E.count_twenty hRU
  rcases hcases with h | h | h | h | h
  · exact ⟨0,h.1,h.2.2.1,h.2.1,h.2.2.2⟩
  · refine ⟨1,h.1,h.2.2.1,h.2.1,?_⟩
    change 7 ≤ E.usedOwners.card
    omega
  · exact ⟨2,h.1,h.2.2.1,h.2.1,h.2.2.2⟩
  · refine ⟨3,h.1,h.2.2.1,h.2.1,?_⟩
    change 6 ≤ E.usedOwners.card
    omega
  · exact ⟨4,h.1,h.2.2.1,h.2.1,h.2.2.2⟩

def catalogueIndex (hRU : R ≤ radiusUpper) : Fin 5 := Classical.choose (E.actual_catalogue_exists hRU)

theorem catalogue_boundary (hRU : R ≤ radiusUpper) :
    D.cycle.count=(DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).boundary :=
  (Classical.choose_spec (E.actual_catalogue_exists hRU)).1

theorem catalogue_circle (hRU : R ≤ radiusUpper) :
    E.k=(DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).circle :=
  (Classical.choose_spec (E.actual_catalogue_exists hRU)).2.1

theorem catalogue_vertices (hRU : R ≤ radiusUpper) :
    (interiorSites D.prepared.center).card=
      vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).circle
        (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).deep :=
  (Classical.choose_spec (E.actual_catalogue_exists hRU)).2.2.1

theorem catalogue_guards (hRU : R ≤ radiusUpper) :
    (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).minimumGuards ≤ E.usedOwners.card :=
  (Classical.choose_spec (E.actual_catalogue_exists hRU)).2.2.2

theorem relabeled_neighbors (hRU : R ≤ radiusUpper) (v : Fin D.prepared.m) :
    deepNeighbors (E.coreLabel v) (faceSet E.coreState)=
      (E.fillingNeighbors v).image E.coreLabel := by
  classical
  have hl := E.coreLabel_injective hRU
  rw [coreState,DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_faces]
  ext a
  constructor
  · intro ha
    obtain ⟨g,hg,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
    by_cases hv : E.coreLabel v ∈ f.val.image E.coreLabel
    · rw [ite_eq_left hv] at ha
      obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v',hv',hvv⟩ := Finset.mem_image.mp hv
      have he : v'=v := hl hvv
      subst v'
      refine Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,rfl⟩
      · intro hvw
        subst w
        exact hne rfl
      · exact ⟨f,hf,hv',hw⟩
    · simp only [ite_eq_right hv,Finset.notMem_empty] at ha
  · intro ha
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,hvw,f,hf,hvf,hwf⟩ := Finset.mem_filter.mp hw
    apply Finset.mem_biUnion.mpr
    refine ⟨f.val.image E.coreLabel,Finset.mem_image.mpr ⟨f,hf,rfl⟩,?_⟩
    have hv : E.coreLabel v ∈ f.val.image E.coreLabel := Finset.mem_image.mpr ⟨v,hvf,rfl⟩
    rw [ite_eq_left hv]
    exact Finset.mem_erase.mpr ⟨hl.ne hvw.symm,Finset.mem_image.mpr ⟨w,hwf,rfl⟩⟩

theorem coreState_deep_degree (hRU : R ≤ radiusUpper)
    (hdeep : (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).deep=true) :
    4 ≤ (deepNeighbors (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).circle
      (faceSet E.coreState)).card := by
  classical
  have hkI : E.k < (interiorSites D.prepared.center).card := by
    rw [E.catalogue_vertices hRU,vertexCount,hdeep,E.catalogue_circle hRU]
    simp
  let v := E.coreSite hRU ⟨E.k,hkI⟩
  have hv : v ∈ interiorSites D.prepared.center := E.coreSite_inner hRU _
  have hlv : E.coreLabel v=E.k := E.coreLabel_coreSite hRU _
  have hoff : ∀ i : Fin E.k,E.vertex i≠v := by
    intro i hi
    have he := congrArg E.coreLabel hi
    rw [E.coreLabel_cycle,hlv] at he
    have hil := i.isLt
    omega
  have hdegree := E.off_cycle_degree_ge_four hRU v hv hoff
  rw [← E.catalogue_circle hRU,← hlv,E.relabeled_neighbors hRU v,
    Finset.card_image_of_injective _ (E.coreLabel_injective hRU)]
  exact hdegree

/-- An actual geometric cover, with its genuine selected face family,
now supplies every premise of the finite oriented-face completeness proof. -/
theorem core_presentation (hRU : R ≤ radiusUpper) :
    DiskCovering.N20.Lower.Classification.CoreEnumeration.CorePresentation (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).circle
      (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).deep (faceSet E.coreState) := by
  apply DiskCovering.N20.Lower.Classification.FiniteCoreBridge.actual_presentation (E.catalogueIndex hRU)
  · simpa only [← E.catalogue_vertices hRU] using E.coreState_valid hRU
  · simpa only [← E.catalogue_vertices hRU] using E.coreState_unique hRU
  · simpa only [← E.catalogue_circle hRU] using E.coreState_noReverse hRU
  · simpa only [← E.catalogue_vertices hRU] using E.coreState_free hRU
  · simpa only [← E.catalogue_vertices hRU] using E.coreState_flag hRU
  · rw [← E.catalogue_vertices hRU,← E.catalogue_circle hRU]
    exact E.coreState_boundary hRU
  · exact E.coreState_deep_degree hRU

theorem core_member (hRU : R ≤ radiusUpper) :
    faceSet E.coreState ∈ DiskCovering.N20.Lower.Classification.CoreEnumeration.cores
      (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).circle
      (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).deep :=
  DiskCovering.N20.Lower.Classification.CoreEnumeration.cores_complete
    (by rw [← E.catalogue_circle hRU]; have := E.k_lower; omega) (E.core_presentation hRU)

/-- A total decoder is useful for finite connectivity.  Its values outside
the inner range are never used by a checked core face. -/
def coreNatSite (hRU : R ≤ radiusUpper) (a : ℕ) : Fin D.prepared.m :=
  if h : a < (interiorSites D.prepared.center).card then E.coreSite hRU ⟨a,h⟩
  else ⟨0,D.prepared.positive⟩

theorem coreNatSite_label (hRU : R ≤ radiusUpper) (v : Fin D.prepared.m)
    (hv : v ∈ interiorSites D.prepared.center) : E.coreNatSite hRU (E.coreLabel v)=v := by
  rw [coreNatSite,dite_eq_left (E.coreLabel_inner_lt v hv)]
  exact E.coreSite_coreLabel hRU v hv

/-- Connectivity is transferred vertex by vertex from the complete finite
core table.  The graph uses the same actual faces required by the F₂
missing-II-edge argument. -/
theorem filling_graph_connected (hRU : R ≤ radiusUpper)
    (v w : Fin D.prepared.m)
    (hv : v ∈ interiorSites D.prepared.center) (hw : w ∈ interiorSites D.prepared.center) :
    (NormalForms.InnerEdgeClosure.graph E.filling).Reachable v w := by
  let G := NormalForms.InnerEdgeClosure.graph E.filling
  have hrefl (v : Fin D.prepared.m) : G.Reachable v v := SimpleGraph.Reachable.rfl
  have hfaces : ∀ f ∈ faceSet E.coreState,∀ a ∈ f,∀ b ∈ f,
      G.Reachable (E.coreNatSite hRU a) (E.coreNatSite hRU b) := by
    intro f hf a ha b hb
    rw [coreState,DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_faces] at hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    rw [E.coreNatSite_label hRU x (mem_interiorSites.mpr (E.filling_all_inner hRU hg x hx)),
      E.coreNatSite_label hRU y (mem_interiorSites.mpr (E.filling_all_inner hRU hg y hy))]
    by_cases hxy : x=y
    · subst y
      exact hrefl _
    · have hxy' : G.Adj x y := ⟨hxy,g,hg,hx,hy⟩
      exact hxy'.reachable
  have hp := DiskCovering.N20.Lower.Classification.FiniteCoreBridge.connected_sound (E.catalogueIndex hRU) (E.core_member hRU)
    (E.coreNatSite hRU) G.Reachable hrefl
    (fun _ _ _ h₁ h₂ => h₁.trans h₂) hfaces (E.coreLabel v) (E.coreLabel w)
    (by simpa only [← E.catalogue_vertices hRU] using E.coreLabel_inner_lt v hv)
    (by simpa only [← E.catalogue_vertices hRU] using E.coreLabel_inner_lt w hw)
  simpa only [E.coreNatSite_label hRU v hv,E.coreNatSite_label hRU w hw] using hp

theorem innerState_flag (hRU : R ≤ radiusUpper) :
    Flag (interiorSites D.prepared.center).card E.innerState := by
  apply DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_flag D.prepared.toPreparedCover E.coreLabel
    (E.coreLabel_injective hRU)
  intro a b c hab hbc hac hAB hBC hCA
  obtain ⟨fAB,hfAB,haAB,hbAB⟩ := hAB
  obtain ⟨fBC,hfBC,hbBC,hcBC⟩ := hBC
  obtain ⟨fCA,hfCA,hcCA,haCA⟩ := hCA
  have hadj {a b : Fin D.prepared.m} (h : a≠b)
      (f : ActualFace D.prepared.center) (ha : a ∈ f.val) (hb : b ∈ f.val) :
      VoronoiAdjacent D.prepared.center a b :=
    ⟨h,f.witness,f.witness_mem D.prepared.general_position.no_three a ha,
      f.witness_mem D.prepared.general_position.no_three b hb⟩
  obtain ⟨f,hf⟩ := DiskCovering.N20.Lower.Classification.IrredundantTriangles.actual_three_clique_face D hRU a b c
    (hadj hab fAB haAB hbAB) (hadj hbc fBC hbBC hcBC) (hadj hac.symm fCA hcCA haCA)
  refine ⟨f,mem_innerFaces.mpr ?_,hf⟩
  intro v hv
  rw [hf] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with h | h | h
  · exact h.symm ▸ (mem_innerFaces.mp hfAB) a haAB
  · exact h.symm ▸ (mem_innerFaces.mp hfAB) b hbAB
  · exact h.symm ▸ (mem_innerFaces.mp hfBC) c hcBC

theorem innerState_faces_valid (hRU : R ≤ radiusUpper) :
    faceSet E.innerState ⊆ unorderedTriangles (interiorSites D.prepared.center).card := by
  intro f hf
  rw [innerState,DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_faces] at hf
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_,?_⟩
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (E.coreLabel_inner_lt v ((mem_innerFaces.mp hg) v hv))
  · rw [Finset.card_image_of_injective _ (E.coreLabel_injective hRU),g.card]

/-- The selected ring is part of the reduced boundary of ALL actual III
faces.  Consequently an actual ring pair has only one III face. -/
theorem ring_pair_inner_unique (q : Fin E.k)
    (f g : ActualFace D.prepared.center) (hf : f ∈ innerFaces D.prepared.center)
    (hg : g ∈ innerFaces D.prepared.center)
    (hif : E.vertex q ∈ f.val) (hjf : E.vertex (E.next q) ∈ f.val)
    (hig : E.vertex q ∈ g.val) (hjg : E.vertex (E.next q) ∈ g.val) : f=g := by
  let e := (E.vertex q,E.vertex (E.next q))
  have hboundary := E.cycle.edge_mem q
  have hn : e.swap ∉ actualDirectedEdges (innerFaces D.prepared.center) :=
    (Finset.mem_filter.mp hboundary).2
  have hpositive (f : ActualFace D.prepared.center) (hf : f ∈ innerFaces D.prepared.center)
      (hi : E.vertex q ∈ f.val) (hj : E.vertex (E.next q) ∈ f.val) : e ∈ f.positiveEdges := by
    rcases (f.positive_edge_iff_pair e (E.step_ne q)).2 ⟨hi,hj⟩ with h | h
    · exact h
    · exact False.elim (hn (Finset.mem_biUnion.mpr ⟨f,hf,h⟩))
  exact positive_actual_edge_unique D.prepared.general_position.injective
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three f g e
    (hpositive f hf hif hjf) (hpositive g hg hig hjg)

theorem extra_inner_face_shares_no_pair (hRU : R ≤ radiusUpper)
    (f g : ActualFace D.prepared.center) (hf : f ∈ E.filling)
    (hg : g ∈ innerFaces D.prepared.center) (hgout : g ∉ E.filling)
    (i j : Fin D.prepared.m) (hij : i≠j)
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hig : i ∈ g.val) (hjg : j ∈ g.val) : False := by
  have hfI : f ∈ innerFaces D.prepared.center := mem_innerFaces.mpr
    (fun v hv => mem_interiorSites.mpr (E.filling_all_inner hRU hf v hv))
  obtain ⟨q,hq⟩ := E.face_pair_on_ring_of_other_outside f g hf hgout i j hij hif hjf hig hjg
  have heq : f=g := by
    rcases Sym2.eq_iff.mp hq with h | h
    · apply E.ring_pair_inner_unique q f g hfI hg
      · simpa only [← h.1] using hif
      · simpa only [← h.2] using hjf
      · simpa only [← h.1] using hig
      · simpa only [← h.2] using hjg
    · apply E.ring_pair_inner_unique q f g hfI hg
      · simpa only [← h.2] using hjf
      · simpa only [← h.1] using hif
      · simpa only [← h.2] using hjg
      · simpa only [← h.1] using hig
  exact hgout (heq ▸ hf)

theorem innerState_new_disjoint (hRU : R ≤ radiusUpper)
    (g : DiskCovering.N20.Lower.Classification.CoreEnumeration.Face) (hg : g ∈ faceSet E.innerState)
    (hgout : g ∉ faceSet E.coreState) : Disjoint (g.powersetCard 2) (edges (faceSet E.coreState)) := by
  classical
  rw [innerState,DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_faces] at hg
  obtain ⟨G,hG,heqG⟩ := Finset.mem_image.mp hg
  subst g
  have hgn : G ∉ E.filling := by
    intro hmem
    exact hgout ((DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.faceImage_mem E.coreLabel (E.coreLabel_injective hRU) E.filling G).2 hmem)
  apply Finset.disjoint_left.mpr
  intro e heg heF
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp heF
  rw [coreState,DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_faces] at hf
  obtain ⟨F,hF,heq⟩ := Finset.mem_image.mp hf
  rw [← heq] at hef
  have hegf := Finset.mem_powersetCard.mp heg
  have heff := Finset.mem_powersetCard.mp hef
  obtain ⟨i,j,hij,hif,hjf,hig,hjg⟩ := DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.shared_pair E.coreLabel
    (E.coreLabel_injective hRU) F G e hegf.2 heff.1 hegf.1
  exact E.extra_inner_face_shares_no_pair hRU F G hF hG hgn i j hij hif hjf hig hjg

theorem innerState_eq_coreState_faces (hRU : R ≤ radiusUpper) :
    faceSet E.innerState=faceSet E.coreState := by
  apply DiskCovering.N20.Lower.Classification.FiniteCoreBridge.no_extension (E.catalogueIndex hRU) (E.core_member hRU)
  · intro f hf
    rw [coreState,DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_faces] at hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    apply (DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.faceImage_mem E.coreLabel (E.coreLabel_injective hRU)
      (innerFaces D.prepared.center) g).2
    exact mem_innerFaces.mpr (fun v hv => mem_interiorSites.mpr (E.filling_all_inner hRU hg v hv))
  · simpa only [← E.catalogue_vertices hRU] using E.innerState_faces_valid hRU
  · intro f hf he
    apply unordered_flag (E.innerState_flag hRU)
    · simpa only [← E.catalogue_vertices hRU] using hf
    · exact he
  · exact E.innerState_new_disjoint hRU

/-- The filling is the entire genuine III face family.  The finite
extension check rules out each additional complete triangle, while its
soundness uses the actual clique theorem and actual pair incidence. -/
theorem filling_eq_innerFaces (hRU : R ≤ radiusUpper) :
    E.filling=innerFaces D.prepared.center := by
  ext f
  constructor
  · intro hf
    exact mem_innerFaces.mpr (fun v hv => mem_interiorSites.mpr (E.filling_all_inner hRU hf v hv))
  · intro hf
    have hm := (DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.faceImage_mem E.coreLabel (E.coreLabel_injective hRU)
      (innerFaces D.prepared.center) f).2 hf
    change f.val.image E.coreLabel ∈ faceSet E.innerState at hm
    rw [E.innerState_eq_coreState_faces hRU] at hm
    exact (DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.faceImage_mem E.coreLabel (E.coreLabel_injective hRU) E.filling f).1 hm

/-- All genuine II adjacencies belong to the same complete core.  This
uses a real F₂ path-plus-edge filling, not a missing-edge clique heuristic. -/
theorem actual_inner_edge_in_core (hRU : R ≤ radiusUpper)
    (edge : ActualEdge D.prepared.center)
    (hsrc : actualEdgeSrc edge ∉ unitBoundaryCells D.prepared.center)
    (hdst : actualEdgeDst edge ∉ unitBoundaryCells D.prepared.center) :
    ∃ f ∈ E.filling,edge.val ∈ f.linkTriangle.edges := by
  apply NormalForms.InnerEdgeClosure.actual_inner_edge_in_complete_filling D hRU E.filling
    (fun f hf v hv => E.filling_all_inner hRU hf v hv)
  · intro f hf
    rw [E.filling_eq_innerFaces hRU]
    exact mem_innerFaces.mpr (fun v hv => mem_interiorSites.mpr (hf v hv))
  · exact hsrc
  · exact hdst
  · exact E.filling_graph_connected hRU _ _ (mem_interiorSites.mpr hsrc) (mem_interiorSites.mpr hdst)

def coreFaceMap (hRU : R ≤ radiusUpper) : E.filling → faceSet E.coreState := fun f =>
  ⟨f.val.val.image E.coreLabel,
    (DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.faceImage_mem E.coreLabel (E.coreLabel_injective hRU) E.filling f.val).2 f.property⟩

theorem coreFaceMap_injective (hRU : R ≤ radiusUpper) :
    Function.Injective (E.coreFaceMap hRU) := by
  intro f g h
  apply Subtype.ext
  exact DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.faceImage_injective E.coreLabel (E.coreLabel_injective hRU)
    (congrArg Subtype.val h)

theorem coreFaceMap_surjective (hRU : R ≤ radiusUpper) :
    Function.Surjective (E.coreFaceMap hRU) := by
  intro f
  have hstate : faceSet E.coreState = E.filling.image (fun g => g.val.image E.coreLabel) :=
    DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_faces E.coreLabel E.filling
  have hf := Eq.mp (congrArg (fun s : Finset DiskCovering.N20.Lower.Classification.CoreEnumeration.Face => f.val ∈ s) hstate) f.property
  obtain ⟨g,hg,hgf⟩ := Finset.mem_image.mp hf
  exact ⟨⟨g,hg⟩,Subtype.ext hgf⟩

def coreFaceEquiv (hRU : R ≤ radiusUpper) : E.filling ≃ faceSet E.coreState :=
  Equiv.ofBijective (E.coreFaceMap hRU)
    ⟨E.coreFaceMap_injective hRU,E.coreFaceMap_surjective hRU⟩

@[simp] theorem coreFaceEquiv_val (hRU : R ≤ radiusUpper) (f : E.filling) :
    (E.coreFaceEquiv hRU f).val=f.val.val.image E.coreLabel := rfl

def catalogueSite (hRU : R ≤ radiusUpper)
    (j : Fin (DiskCovering.N20.Lower.Classification.CoreTransport.vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)))) :
    Fin D.prepared.m :=
  E.coreSite hRU ⟨j.val,by
    have hn := E.catalogue_vertices hRU
    change (interiorSites D.prepared.center).card=
      DiskCovering.N20.Lower.Classification.CoreTransport.vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)) at hn
    simpa only [hn] using j.isLt⟩

theorem catalogueSite_inner (hRU : R ≤ radiusUpper)
    (j : Fin (DiskCovering.N20.Lower.Classification.CoreTransport.vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)))) :
    E.catalogueSite hRU j ∈ interiorSites D.prepared.center := E.coreSite_inner hRU _

@[simp] theorem coreLabel_catalogueSite (hRU : R ≤ radiusUpper)
    (j : Fin (DiskCovering.N20.Lower.Classification.CoreTransport.vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)))) :
    E.coreLabel (E.catalogueSite hRU j)=j.val := E.coreLabel_coreSite hRU _

/-- The centers and witnesses are the original physical points.  One
common original Voronoi witness is retained for every complete face. -/
def coreRealization (hRU : R ≤ radiusUpper) :
    DiskCovering.N20.Lower.Classification.CoreTransport.Realization (DiskCovering.N20.Lower.Classification.CoreTransport.vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)))
      (faceSet E.coreState) D.workingRadius where
  center := fun j => D.prepared.center (E.catalogueSite hRU j)
  witness := fun f => ((E.coreFaceEquiv hRU).symm f).val.witness
  rod := by
    intro f j hj
    let g : E.filling := (E.coreFaceEquiv hRU).symm f
    have hg : (E.coreFaceEquiv hRU g).val=f.val :=
      congrArg Subtype.val ((E.coreFaceEquiv hRU).apply_symm_apply f)
    rw [E.coreFaceEquiv_val] at hg
    rw [← hg] at hj
    obtain ⟨v,hv,hvj⟩ := Finset.mem_image.mp hj
    have hsite : E.catalogueSite hRU j=v :=
      E.coreLabel_injective hRU ((E.coreLabel_catalogueSite hRU j).trans hvj.symm)
    change sqDist g.val.witness (D.prepared.center (E.catalogueSite hRU j)) ≤ D.workingRadius^2
    rw [hsite]
    exact D.prepared.toPreparedCover.faceWitness_rods g.val hv

/-- A cover reaches one of the literal 36 full core tables, with a single
dihedral label map and every original common face witness transported. -/
theorem actual_core_complete (hRU : R ≤ radiusUpper) :
    ∃ G ∈ (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).representatives,
      ∃ shift : Fin (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).circle, ∃ reflected : Bool,
        ∃ y : DiskCovering.N20.Lower.Classification.CoreTransport.Realization
          (DiskCovering.N20.Lower.Classification.CoreTransport.vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU))) G D.workingRadius,
          DiskCovering.N20.Lower.Classification.CoreEnumeration.mapComplex (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).circle
            shift.val reflected (faceSet E.coreState)=G ∧
          ∀ v,y.center (DiskCovering.N20.Lower.Classification.CoreTransport.centerEquiv
            (DiskCovering.N20.Lower.Classification.CoreTransport.actual_permutation_check (E.catalogueIndex hRU)) shift reflected v)=
              D.prepared.center (E.catalogueSite hRU v) := by
  exact DiskCovering.N20.Lower.Classification.CoreTransport.actual_complete (E.catalogueIndex hRU) (E.core_presentation hRU)
    (E.coreRealization hRU)

end
end DiskCovering.N20.Lower.Classification.SupportedCycle.GuardedCycle
