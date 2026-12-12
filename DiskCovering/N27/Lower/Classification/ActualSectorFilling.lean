module

public import DiskCovering.N27.Lower.Classification.ActualOuterArc

@[expose] public section

/-! The unique ORIGINAL-face filling of a closed outer sector is carried
by its one shell vertex and the closed owner arc. This is the local input
to bounded Catalan enumeration. In particular no other shell/deep label
can occur in an OOO pocket, and no face witness is replaced. -/
namespace DiskCovering.N27.Lower.Classification.ActualSectorFilling

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open DiskCovering.N27.Lower.Classification.OwnerBoundaryCoefficients DiskCovering.N27.Lower.Classification.AnnularCutFilling DiskCovering.N27.Lower.Classification.SupportRunOrder DiskCovering.N27.Lower.Classification.ActualOuterArc
open DiskCovering.N27.Lower.Classification.ActualShellOuterLink DiskCovering.N27.Lower.Classification.SupportAccounting
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩

/-- Every actual block label occurs in an actual block face. -/
theorem block_vertex_has_face (hdeep : deepSites C.centers ⊆ C.block)
    {v : Fin C.siteCount} (hv : v ∈ C.block) :
    ∃ f : C.Face, v ∈ f.val ∧ f.val ⊆ C.block := by
  have hx : ∃ w ∈ C.block, w ≠ v := by
    by_contra h
    have hsub : C.block ⊆ {v} := by
      intro w hw
      have he : w = v := by
        by_contra hn
        exact h ⟨w,hw,hn⟩
      simpa only [Finset.mem_singleton] using he
    have hc := Finset.card_le_card hsub
    have hh := C.block_card_ge_three
    simp only [Finset.card_singleton] at hc
    omega
  obtain ⟨w,hw,hwv⟩ := hx
  obtain ⟨p⟩ := (DiskCovering.Geometry.CentralPatch.CentralBlockGraph.connected C.root).preconnected
    (⟨v,hv⟩ : ↥C.block) (⟨w,hw⟩ : ↥C.block)
  have hne : (⟨v,hv⟩ : ↥C.block) ≠ ⟨w,hw⟩ :=
    fun he => hwv (congrArg Subtype.val he).symm
  obtain ⟨a,hva,q,_⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne p
  obtain ⟨f,hvf,_,hfB⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_edge_has_face
    C.prepared.normalizedCover C.root (Finset.mem_sdiff.mp C.originLabel_deep).2
    hdeep C.block_card_ge_three hv a.property hva
  exact ⟨f,hvf,hfB⟩

variable (L : ActualSupportLift C D) (j : Fin D.size)

def start : Fin C.ownerCycle.count := sectorStart C D L j
def finish : Fin C.ownerCycle.count := sectorEnd C D L j
def width : ℕ := L.increment (previous D j)

theorem width_eq : width C D L j =
    DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) (finish C D L j) :=
  (sector_length C D L j).symm

theorem width_lt : width C D L j < C.ownerCycle.count := by
  rw [width_eq]
  exact position_lt _ _

def walk := ownerWalk C (start C D L j) (width C D L j)

theorem walk_owners : ∀ v ∈ (walk C D L j).support, v ∈ C.owners :=
  ownerWalk_owners C _ _

theorem left_adjacent : VoronoiAdjacent C.centers (D.vertex j)
    (ownerPoint C (start C D L j) 0) := by
  simp only [ownerPoint,DiskCovering.N27.Lower.Classification.ShellArcData.point_zero,start,sectorStart]
  cases hr : L.reverse
  · simp only [Bool.false_eq_true,ite_false,C.supportCycleIndex_label]
    have h : VoronoiAdjacent C.centers (D.vertex (finRotate D.size (previous D j)))
        (D.support (previous D j)) :=
      ((siteGraph C.centers).adj_comm _ _).mp (C.central_support_right_adj D (previous D j))
    simpa only [next_previous] using h
  · simp only [ite_true,C.supportCycleIndex_label]
    exact ((siteGraph C.centers).adj_comm _ _).mp (C.central_support_left_adj D j)

theorem right_adjacent : VoronoiAdjacent C.centers (D.vertex j)
    (ownerPoint C (start C D L j) (width C D L j)) := by
  rw [width_eq]
  simp only [ownerPoint,owner_point_position,finish,sectorEnd]
  cases hr : L.reverse
  · simp only [Bool.false_eq_true,ite_false,C.supportCycleIndex_label]
    exact ((siteGraph C.centers).adj_comm _ _).mp (C.central_support_left_adj D j)
  · simp only [ite_true,C.supportCycleIndex_label]
    have h : VoronoiAdjacent C.centers (D.vertex (finRotate D.size (previous D j)))
        (D.support (previous D j)) :=
      ((siteGraph C.centers).adj_comm _ _).mp (C.central_support_right_adj D (previous D j))
    simpa only [next_previous] using h

/-- Zero shell length keeps both spokes at the same actual shell label. -/
def chain : Edge C.centers → ZMod 2 :=
  cutChain C D j 0 (walk C D L j) (left_adjacent C D L j) (right_adjacent C D L j)

theorem chain_closed : (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin
    (chain C D L j) = 0 :=
  cutChain_closed C D j 0 (walk C D L j)
    (left_adjacent C D L j) (right_adjacent C D L j)

def filling : FaceFilling C (chain C D L j) :=
  OwnerBoundaryCoefficients.FaceFilling.of_cycle C _ (chain_closed C D L j)

def ownerArc : Finset (Fin C.siteCount) :=
  (Finset.univ.filter (fun o : Fin C.ownerCycle.count =>
    DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) o ≤ width C D L j)).image C.ownerCycle.owner

def carrier : Finset (Fin C.siteCount) := insert (D.vertex j) (ownerArc C D L j)

theorem mem_ownerArc (o : Fin C.ownerCycle.count) :
    C.ownerCycle.owner o ∈ ownerArc C D L j ↔
      DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) o ≤ width C D L j := by
  simp only [ownerArc,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,he⟩
    exact C.ownerCycle.owner_injective he ▸ ha
  · intro ho
    exact ⟨o,ho,rfl⟩

theorem ownerArc_owners : ownerArc C D L j ⊆ C.owners := by
  intro v hv
  obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp hv
  exact C.ownerCycle.owner_boundary o

theorem walk_in_ownerArc : ∀ v ∈ (walk C D L j).support, v ∈ ownerArc C D L j := by
  intro v hv
  obtain ⟨t,ht,rfl⟩ := ownerWalk_support C (start C D L j) (width C D L j) v hv
  apply (mem_ownerArc C D L j _).mpr
  have hp := owner_position_point C (start C D L j)
    ⟨t,lt_of_le_of_lt ht (width_lt C D L j)⟩
  exact hp.le.trans ht

theorem chain_zero_on_block (e : Edge C.centers) (he : e.val ⊆ C.block) :
    chain C D L j e = 0 := by
  have hh := cutChain_on_block C D j 0 (walk C D L j) (walk_owners C D L j)
    (left_adjacent C D L j) (right_adjacent C D L j) e he
  exact hh

theorem chain_zero_at_owner_outside {o : Fin C.siteCount}
    (ho : o ∈ C.owners) (hout : o ∉ ownerArc C D L j)
    (e : Edge C.centers) (hoe : o ∈ e.val) : chain C D L j e = 0 := by
  apply cutChain_zero_at_avoided_owner C D j 0 (walk C D L j)
    (left_adjacent C D L j) (right_adjacent C D L j) o ho _ e hoe
  exact fun hm => hout (walk_in_ownerArc C D L j o hm)

theorem filling_zero_at_owner_outside {o : Fin C.siteCount}
    (ho : o ∈ C.owners) (hout : o ∉ ownerArc C D L j)
    (f : C.Face) (hof : o ∈ f.val) : (filling C D L j).coeff f = 0 :=
  (filling C D L j).zero_at_untouched_owner (C := C) o ho
    (chain_zero_at_owner_outside C D L j ho hout) f hof

theorem exists_untouched_support
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size) :
    ∃ a : Fin D.size, D.support a ∉ ownerArc C D L j := by
  obtain ⟨a,haL,haR⟩ := third_value (C.supportCycleIndex D)
    (by have := used_ge_six C D hp; omega) (start C D L j) (finish C D L j)
  have hb := supports_in_complement C D L j a
  have hb' : DiskCovering.N27.Lower.Classification.ShellArcData.position (finish C D L j) (C.supportCycleIndex D a) ≤
      C.ownerCycle.count - DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) (finish C D L j) := by
    rw [←width_eq]
    exact hb
  have hgt := strict_complement (start C D L j) (finish C D L j)
    (C.supportCycleIndex D a) hb' haL haR
  refine ⟨a,?_⟩
  rw [←C.supportCycleIndex_label D a,mem_ownerArc]
  rw [←width_eq] at hgt
  omega

theorem filling_zero_on_block
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : deepSites C.centers ⊆ C.block) (f : C.Face) (hf : f.val ⊆ C.block) :
    (filling C D L j).coeff f = 0 := by
  obtain ⟨a,ha⟩ := exists_untouched_support C D L j hp
  have hseed := coefficient_at_untouched_support C D (filling C D L j) a
    (chain_zero_at_owner_outside C D L j (D.support_outer a) ha)
  rw [chain_zero_on_block C D L j _ (boundaryEdge_subset C D a)] at hseed
  exact (central_coefficients_constant C D (filling C D L j) hdeep
    (fun e he _ => chain_zero_on_block C D L j e he)
    f (D.insideFace a) hf (D.inside_subset a)).trans hseed.symm

theorem chain_zero_at_other_block {v : Fin C.siteCount} (hv : v ∈ C.block)
    (hvj : v ≠ D.vertex j) (e : Edge C.centers) (hve : v ∈ e.val) :
    chain C D L j e = 0 := by
  have hvO : v ∉ C.owners := mem_interiorSites.mp (C.block_subset_nonowners hv)
  have hp : v ∉ (walk C D L j).support :=
    fun hm => hvO (walk_owners C D L j v hm)
  have hx : v ≠ ownerPoint C (start C D L j) 0 := by
    intro he
    rw [he] at hvO
    exact hvO (C.ownerCycle.owner_boundary (DiskCovering.N27.Lower.Classification.ShellArcData.point (start C D L j) 0))
  have hy : v ≠ ownerPoint C (start C D L j) (width C D L j) := by
    intro he
    rw [he] at hvO
    exact hvO (C.ownerCycle.owner_boundary (DiskCovering.N27.Lower.Classification.ShellArcData.point (start C D L j) (width C D L j)))
  have hl : e ≠ edgeOfAdjacent (left_adjacent C D L j) := by
    intro he
    rw [he] at hve
    simp only [edgeOfAdjacent,Finset.mem_insert,Finset.mem_singleton,
      hvj,hx,false_or] at hve
  have hr : e ≠ edgeOfAdjacent (right_adjacent C D L j) := by
    intro he
    rw [he] at hve
    simp only [edgeOfAdjacent,Finset.mem_insert,Finset.mem_singleton,
      hvj,hy,false_or] at hve
  change ((0 + atom (edgeOfAdjacent (left_adjacent C D L j)) e) +
    walkChain (walk C D L j) e) + atom (edgeOfAdjacent (right_adjacent C D L j)) e = 0
  rw [walk_zero_at_avoided C (walk C D L j) v hp e hve]
  simp only [atom,hl,hr,ite_false,zero_add]

/-- Every original face through another block label has zero coefficient,
even when that face is outside the central block. -/
theorem filling_zero_at_other_block
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : deepSites C.centers ⊆ C.block) {v : Fin C.siteCount}
    (hv : v ∈ C.block) (hvj : v ≠ D.vertex j) (f : C.Face) (hvf : v ∈ f.val) :
    (filling C D L j).coeff f = 0 := by
  obtain ⟨g,hvg,hg⟩ := block_vertex_has_face C hdeep hv
  exact incident_faces_zero_of_one_zero C.prepared.normalizedCover
    (filling C D L j).coeff v
    (fun e hve => ((filling C D L j).edge_equation (C := C) e).trans
      (chain_zero_at_other_block C D L j hv hvj e hve))
    g hvg (filling_zero_on_block C D L j hp hdeep g hg) f hvf

/-- Complete carrier restriction for the SAME global original-face
filling. At a=0 its only possible nonowner is the one shell vertex. -/
theorem filled_face_subset_carrier
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (f : C.Face) (hf : (filling C D L j).coeff f ≠ 0) :
    f.val ⊆ carrier C D L j := by
  intro v hvf
  by_cases hvO : v ∈ C.owners
  · have hvA : v ∈ ownerArc C D L j := by
      by_contra hout
      exact hf (filling_zero_at_owner_outside C D L j hvO hout f hvf)
    exact Finset.mem_insert_of_mem hvA
  · have hvB := C.noOutside_nonowner_mem_block ha (mem_interiorSites.mpr hvO)
    have he : v = D.vertex j := by
      by_contra hvj
      exact hf (filling_zero_at_other_block C D L j hp hdeep hvB hvj f hvf)
    simpa only [he,carrier] using
      (Finset.mem_insert_self (D.vertex j) (ownerArc C D L j))

theorem actual_owner_neighbor_mem_arc
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : deepSites C.centers ⊆ C.block) (o : OwnerNeighbor C D j) :
    o.val.val ∈ ownerArc C D L j := by
  obtain ⟨a,ha⟩ := (C.ownerCycle_exact o.val.val).mp o.property
  rw [←ha,mem_ownerArc]
  exact owner_neighbor_in_closed_arc C D hp hdeep L j a
    (by simpa only [ha] using o.val.property)

theorem actual_ooi_subset_carrier
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : deepSites C.centers ⊆ C.block)
    (a b : OwnerNeighbor C D j) (f : C.Face)
    (hf : f.val = {D.vertex j,a.val.val,b.val.val}) :
    f.val ⊆ carrier C D L j := by
  rw [hf]
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (actual_owner_neighbor_mem_arc C D L j hp hdeep a),
    Finset.mem_insert_of_mem (actual_owner_neighbor_mem_arc C D L j hp hdeep b)⟩

private theorem outside_owner_unique (i : Fin D.size) {o : Fin C.siteCount}
    (ho : o ∈ C.owners) (hof : o ∈ (D.outsideFace i).val) : o = D.support i := by
  rw [D.outside_vertices] at hof
  rcases Finset.mem_insert.mp hof with he | he
  · exact False.elim ((mem_interiorSites.mp (C.block_subset_nonowners
      (Finset.mem_inter.mp (D.vertex_mem i)).1)) (he ▸ ho))
  · rcases Finset.mem_insert.mp he with he | he
    · exact False.elim ((mem_interiorSites.mp (C.block_subset_nonowners
        (Finset.mem_inter.mp (D.vertex_mem (finRotate D.size i))).1)) (he ▸ ho))
    · exact Finset.mem_singleton.mp he

/-- Every ORIGINAL face at a nonendpoint OI edge lies in this exact closed
sector. This is stronger than the support of the selected F₂ filling and
is the fact needed to keep full actual shell degrees in finite filters. -/
theorem internal_spoke_face_subset_carrier
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (o : Fin C.ownerCycle.count)
    (hleft : o ≠ C.supportCycleIndex D (previous D j))
    (hright : o ≠ C.supportCycleIndex D j)
    (f : C.Face) (hjf : D.vertex j ∈ f.val) (hof : C.ownerCycle.owner o ∈ f.val) :
    f.val ⊆ carrier C D L j := by
  have ho := C.ownerCycle.owner_boundary o
  have hout : ¬f.val ⊆ C.block := by
    intro hsub
    exact (mem_interiorSites.mp (C.block_subset_nonowners (hsub hof))) ho
  rcases outside_face_cases C D ha hdeep j f hjf hout with hf | hf | hf
  · have he := outside_owner_unique C D (previous D j) ho (hf ▸ hof)
    exact False.elim (hleft (C.ownerCycle.owner_injective
      (he.trans (C.supportCycleIndex_label D (previous D j)).symm)))
  · have he := outside_owner_unique C D j ho (hf ▸ hof)
    exact False.elim (hright (C.ownerCycle.owner_injective
      (he.trans (C.supportCycleIndex_label D j).symm)))
  · obtain ⟨a,b,_,hf⟩ := hf
    exact actual_ooi_subset_carrier C D L j hp hdeep a b f hf

/-- The exact two ORIGINAL faces remain at every nonendpoint OI edge.
No graph reduction is used to compute this incidence. -/
theorem internal_spoke_face_count
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (o : Fin C.ownerCycle.count)
    (ho : VoronoiAdjacent C.centers (D.vertex j) (C.ownerCycle.owner o))
    (hleft : o ≠ C.supportCycleIndex D (previous D j))
    (hright : o ≠ C.supportCycleIndex D j) :
    (Finset.univ.filter (fun f : C.Face => D.vertex j ∈ f.val ∧
      C.ownerCycle.owner o ∈ f.val ∧ f.val ⊆ carrier C D L j)).card = 2 := by
  have he : Finset.univ.filter (fun f : C.Face => D.vertex j ∈ f.val ∧
      C.ownerCycle.owner o ∈ f.val ∧ f.val ⊆ carrier C D L j) =
      Finset.univ.filter (fun f : C.Face => D.vertex j ∈ f.val ∧
        C.ownerCycle.owner o ∈ f.val) := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,
      internal_spoke_face_subset_carrier C D L j hp ha hdeep o hleft hright f h.1 h.2⟩⟩
  rw [he]
  exact interior_pair_faces_card C.prepared.normalizedCover
    (mem_interiorSites.mp (C.block_subset_nonowners
      (Finset.mem_inter.mp (D.vertex_mem j)).1)) ho

theorem block_mem_carrier_iff {v : Fin C.siteCount} (hv : v ∈ C.block) :
    v ∈ carrier C D L j ↔ v = D.vertex j := by
  constructor
  · intro hm
    rcases Finset.mem_insert.mp hm with he | hm
    · exact he
    · exact False.elim ((mem_interiorSites.mp (C.block_subset_nonowners hv))
        (ownerArc_owners C D L j hm))
  · rintro rfl
    exact Finset.mem_insert_self _ _

theorem outside_face_not_in_carrier (i : Fin D.size) :
    ¬(D.outsideFace i).val ⊆ carrier C D L j := by
  intro hs
  have h0 : D.vertex i = D.vertex j :=
    (block_mem_carrier_iff C D L j (Finset.mem_inter.mp (D.vertex_mem i)).1).mp
      (hs (by rw [D.outside_vertices]; simp))
  have h1 : D.vertex (finRotate D.size i) = D.vertex j :=
    (block_mem_carrier_iff C D L j
      (Finset.mem_inter.mp (D.vertex_mem (finRotate D.size i))).1).mp
      (hs (by rw [D.outside_vertices]; simp))
  exact D.consecutive_ne C.prepared.normalizedCover i (h0.trans h1.symm)

/-- An endpoint OI edge has exactly one original face INSIDE this sector.
Its other original face is the recorded OII face across that rim edge.
The hypothesis distinguishes the nonempty sector; repeated supports are
handled separately by the singleton outside-link theorem. -/
theorem endpoint_spoke_face_unique
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (hne : D.support (previous D j) ≠ D.support j)
    (i : Fin D.size) (hi : i = previous D j ∨ i = j) :
    ∃! g : C.Face, D.vertex j ∈ g.val ∧ D.support i ∈ g.val ∧
      g.val ⊆ carrier C D L j := by
  let f := D.outsideFace i
  have hjf : D.vertex j ∈ f.val := by
    rcases hi with rfl | rfl
    · simp only [f,D.outside_vertices,next_previous]
      simp
    · simp [f,D.outside_vertices]
  have hof : D.support i ∈ f.val := by simp [f,D.outside_vertices]
  have hjO : D.vertex j ∉ C.owners := mem_interiorSites.mp
    (C.block_subset_nonowners (Finset.mem_inter.mp (D.vertex_mem j)).1)
  have hjo : D.vertex j ≠ D.support i := by
    intro he
    exact hjO (he.symm ▸ D.support_outer i)
  have hadj : VoronoiAdjacent C.centers (D.vertex j) (D.support i) :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f hjo hjf hof
  obtain ⟨g,hgf,hjg,hog⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face
    C.prepared.normalizedCover hjO f hjf hof hjo
  have hOII (h : C.Face) (hjh : D.vertex j ∈ h.val) (hoh : D.support i ∈ h.val)
      (hbad : h = D.outsideFace (previous D j) ∨ h = D.outsideFace j) : h = f := by
    rcases hi with hi | hi
    · rcases hbad with hh | hh
      · simpa only [f,hi] using hh
      · have he := outside_owner_unique C D j (D.support_outer i) (hh ▸ hoh)
        exact False.elim (hne (by simpa only [hi] using he))
    · rcases hbad with hh | hh
      · have he := outside_owner_unique C D (previous D j) (D.support_outer i) (hh ▸ hoh)
        exact False.elim (hne (by simpa only [hi] using he.symm))
      · simpa only [f,hi] using hh
  have hgC : g.val ⊆ carrier C D L j := by
    have hgB : ¬g.val ⊆ C.block := by
      intro h
      exact (mem_interiorSites.mp (C.block_subset_nonowners (h hog))) (D.support_outer i)
    rcases outside_face_cases C D ha hdeep j g hjg hgB with hh | hh | hh
    · exact False.elim (hgf (hOII g hjg hog (Or.inl hh)))
    · exact False.elim (hgf (hOII g hjg hog (Or.inr hh)))
    · obtain ⟨a,b,_,he⟩ := hh
      exact actual_ooi_subset_carrier C D L j hp hdeep a b g he
  refine ⟨g,⟨hjg,hog,hgC⟩,?_⟩
  intro h hh
  let T := Finset.univ.filter (fun q : C.Face => D.vertex j ∈ q.val ∧ D.support i ∈ q.val)
  have hsub : ({f,g} : Finset C.Face) ⊆ T := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjf,hof⟩
    · have he := Finset.mem_singleton.mp hq
      subst q
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjg,hog⟩
  have hT : T = {f,g} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    have hc := interior_pair_faces_card C.prepared.normalizedCover hjO hadj
    simpa only [T,Finset.card_pair hgf.symm] using hc.le
  have hm : h ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.1,hh.2.1⟩
  rw [hT] at hm
  rcases Finset.mem_insert.mp hm with he | he
  · dsimp only [f] at he
    exact False.elim (outside_face_not_in_carrier C D L j i (he ▸ hh.2.2))
  · exact Finset.mem_singleton.mp he

theorem original_face_witness (f : C.Face)
    (_hf : (filling C D L j).coeff f ≠ 0) :
    ∀ v ∈ f.val, sqDist (C.faceWitness f) (C.centers v) ≤ C.coveringRadius^2 :=
  fun _ hv => C.faceWitness_rods f hv












end
end DiskCovering.N27.Lower.Classification.ActualSectorFilling
