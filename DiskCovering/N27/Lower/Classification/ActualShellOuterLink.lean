module

public import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.Geometry.CentralPatch.CentralPatchLinkDegree
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists
public import DiskCovering.Geometry.FiniteComplex.FiniteLink

@[expose] public section

/-!
Actual outside faces at a shell vertex. Every mixed block/owner link edge
is one of the TWO ORIGINAL OII faces on its incident rim edges. Consequently
all owner neighbors of this shell vertex form one exact original-face
path between the two support owners (a singleton when they coincide).

No outer polygon, owner-only path, Catalan order, or Jordan filling is an
input. The only parent restriction is a = 0, used to identify every site
outside the actual central block with an owner. The central 1/2-incidence
is the already constructed actual block incidence.
-/
namespace DiskCovering.N27.Lower.Classification.ActualShellOuterLink
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

/-- A finite-cycle separation lemma. Degree data refer to the induced
outside graph itself. A distinct pair of ends cannot live in different
components, by parity of odd degrees in the component of the first end.
Every other component would have to cross to the inside at one of those
same two ends, contradicting the component separation. -/
theorem outside_connected {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (P : V → Prop) [DecidablePred P]
    (hconn : H.Connected) (a b : {x // P x})
    (hdegree : ∀ x : {x // P x}, (H.comap (Subtype.val : {v // P v} → V)).degree x =
      if x = a then (if a = b then 0 else 1) else if x = b then 1 else 2)
    (hcross : ∀ x y, P x → ¬ P y → H.Adj x y → x = a.val ∨ x = b.val) :
    (H.comap (Subtype.val : {v // P v} → V)).Connected := by
  let G := H.comap (Subtype.val : {v // P v} → V)
  let : Nonempty {x // P x} := ⟨a⟩
  have hab : G.Reachable a b := by
    by_cases he : a = b
    · subst b
      exact SimpleGraph.Reachable.rfl
    apply DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.reachable_of_only_two_odd G a b
    · have hd : G.degree a = 1 := by
        rw [hdegree a, ite_eq_left rfl, ite_eq_right he]
      rw [hd]
      decide
    · intro x hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      by_cases hxb : x = b
      · exact Or.inr hxb
      have hd : G.degree x = 2 := by
        rw [hdegree x, ite_eq_right hxa, ite_eq_right hxb]
      rw [hd] at hx
      norm_num at hx
  have hall (x : {v // P v}) : G.Reachable a x := by
    by_contra hx
    let S : Finset V := Finset.univ.filter (fun v =>
      ∃ hv : P v, G.Reachable x ⟨v,hv⟩)
    have hxS : x.val ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, x.property, SimpleGraph.Reachable.rfl⟩
    have haS : a.val ∉ S := by
      intro hm
      obtain ⟨ha, hxa⟩ := (Finset.mem_filter.mp hm).2
      exact hx hxa.symm
    obtain ⟨u, hu, v, hv, huv⟩ :=
      DiskCovering.Geometry.FiniteComplex.FiniteLinkMaxDegree.exists_cross_edge H hconn S hxS haS
    obtain ⟨huP, hxu⟩ := (Finset.mem_filter.mp hu).2
    have hvP : ¬ P v := by
      intro hvP
      apply hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvP,
        hxu.trans (show G.Adj ⟨u,huP⟩ ⟨v,hvP⟩ from huv).reachable⟩
    rcases hcross u v huP hvP huv with he | he
    · have hua : (⟨u,huP⟩ : {v // P v}) = a := Subtype.ext he
      exact hx (hua ▸ hxu).symm
    · have hub : (⟨u,huP⟩ : {v // P v}) = b := Subtype.ext he
      exact hx (hab.trans (hub ▸ hxu).symm)
  exact ⟨fun x y => (hall x).symm.trans (hall y)⟩

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

def previous {R₀ : ℝ} {C₀ : ActualCompetitor R₀}
    (D₀ : Data C₀.centers C₀.block) (j : Fin D₀.size) : Fin D₀.size :=
  (finRotate D₀.size).symm j

@[simp] theorem next_previous (j : Fin D.size) :
    finRotate D.size (previous D j) = j := (finRotate D.size).apply_symm_apply j

private theorem owner_not_block {o : Fin C.siteCount} (ho : o ∈ C.owners) : o ∉ C.block :=
  fun hb => (mem_interiorSites.mp (C.block_subset_nonowners hb)) ho

private theorem shell_ne_owner (j : Fin D.size) {o : Fin C.siteCount}
    (ho : o ∈ C.owners) : D.vertex j ≠ o := by
  intro he
  exact owner_not_block C ho (he ▸ (Finset.mem_inter.mp (D.vertex_mem j)).1)

/-- Saturation by the same inside and outside original faces. -/
theorem outside_face_unique (j : Fin D.size) (f : C.Face)
    (ha : D.vertex j ∈ f.val) (hb : D.vertex (finRotate D.size j) ∈ f.val)
    (hout : ¬ f.val ⊆ C.block) : f = D.outsideFace j := by
  obtain ⟨_, _, hia, hib, _, _, _, _⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
    C.prepared.normalizedCover (D.insideFace j) (D.inside_edge j)
  have hne : D.insideFace j ≠ D.outsideFace j := by
    intro he
    exact D.outside_not_subset C.block_subset_nonowners j (he ▸ D.inside_subset j)
  let T := pairFaces C.centers Finset.univ (D.vertex j) (D.vertex (finRotate D.size j))
  have hsub : {D.insideFace j, D.outsideFace j} ⊆ T := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact mem_pairFaces.mpr ⟨Finset.subset_univ _, hia, hib⟩
    · have he := Finset.mem_singleton.mp hg
      subst g
      apply mem_pairFaces.mpr
      rw [D.outside_vertices]
      exact ⟨Finset.subset_univ _, by simp, by simp⟩
  have hT : T = {D.insideFace j, D.outsideFace j} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    have hc := C.pair_card_le_two Finset.univ
      (D.consecutive_ne C.prepared.normalizedCover j)
    simpa only [T, Finset.card_pair hne] using hc
  have hf : f ∈ T := mem_pairFaces.mpr ⟨Finset.subset_univ _, ha, hb⟩
  rw [hT] at hf
  rcases Finset.mem_insert.mp hf with he | he
  · exact (hout (by simpa only [he] using D.inside_subset j)).elim
  · exact Finset.mem_singleton.mp he

/-- Any original face using two central labels and one owner lies on the
actual rim and equals its original recorded outside face. -/
theorem mixed_face_on_rim (hdeep : deepSites C.centers ⊆ C.block)
    {v a o : Fin C.siteCount} (hv : v ∈ C.block) (ha : a ∈ C.block)
    (ho : o ∈ C.owners) (hva : VoronoiAdjacent C.centers v a)
    (f : C.Face) (hvf : v ∈ f.val) (haf : a ∈ f.val) (hof : o ∈ f.val) :
    ∃ i : Fin D.size,
      ((v = D.vertex i ∧ a = D.vertex (finRotate D.size i)) ∨
        (a = D.vertex i ∧ v = D.vertex (finRotate D.size i))) ∧
      f = D.outsideFace i ∧ o = D.support i := by
  have hon := owner_not_block C ho
  have hao : a ≠ o := fun he => hon (he ▸ ha)
  have hov : o ≠ v := fun he => hon (he.symm ▸ hv)
  have hadj := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f hao haf hof
  have hovi := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f hov hof hvf
  have hrim : (v,a) ∈ rim C.centers C.block ∨ (a,v) ∈ rim C.centers C.block := by
    by_contra hnot
    obtain ⟨iv, hiv⟩ := DiskCovering.N27.Lower.Classification.CentralBlockLabels.exists_site C D hv
    obtain ⟨ia, hia⟩ := DiskCovering.N27.Lower.Classification.CentralBlockLabels.exists_site C D ha
    have he : ia ∈ DiskCovering.N27.Lower.Classification.CentralBlockLabels.blockNeighbors C D iv :=
      (DiskCovering.N27.Lower.Classification.CentralBlockLabels.mem_blockNeighbors C D).mpr (by simpa only [hiv, hia] using hva)
    exact hon (C.nonrim_common_neighbor_mem_block D hdeep he
      (by simpa only [hiv, hia] using hnot)
      (by simpa only [hia] using hadj) (by simpa only [hiv] using hovi))
  obtain ⟨i, hi⟩ := (D.rim_pair_iff_cycle v a).mp hrim
  have hout : ¬ f.val ⊆ C.block := fun hh => hon (hh hof)
  have hf : f = D.outsideFace i := by
    rcases hi with hi | hi
    · exact outside_face_unique C D i f (hi.1 ▸ hvf) (hi.2 ▸ haf) hout
    · exact outside_face_unique C D i f (hi.1 ▸ haf) (hi.2 ▸ hvf) hout
  have hsupport : o = D.support i := by
    rw [hf, D.outside_vertices] at hof
    rcases Finset.mem_insert.mp hof with he | he
    · exact (shell_ne_owner C D i ho he.symm).elim
    · rcases Finset.mem_insert.mp he with he | he
      · exact (shell_ne_owner C D (finRotate D.size i) ho he.symm).elim
      · exact Finset.mem_singleton.mp he
  exact ⟨i, hi, hf, hsupport⟩

abbrev FullNeighbor (j : Fin D.size) := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor C.centers (D.vertex j)
abbrev OwnerNeighbor (j : Fin D.size) := {o : FullNeighbor C D j // o.val ∈ C.owners}

def ownerLink (j : Fin D.size) : SimpleGraph (OwnerNeighbor C D j) :=
  (activeLink C.centers (D.vertex j)).comap Subtype.val

theorem ownerLink_eq (j : Fin D.size) :
    ownerLink C D j = (activeLink C.centers (D.vertex j)).comap Subtype.val := rfl

theorem rim_adjacent (j : Fin D.size) :
    VoronoiAdjacent C.centers (D.vertex j) (D.vertex (finRotate D.size j)) := by
  have he := DiskCovering.N27.Lower.Classification.CentralBlockLabels.shell_next_mem_neighbors C D j
  simpa only [DiskCovering.N27.Lower.Classification.CentralBlockLabels.mem_blockNeighbors, DiskCovering.N27.Lower.Classification.CentralBlockLabels.site_shell] using he

def previousNeighbor (j : Fin D.size) : FullNeighbor C D j :=
  ⟨D.vertex (previous D j), by
    simpa only [next_previous] using (rim_adjacent C D (previous D j)).symm⟩

def nextNeighbor (j : Fin D.size) : FullNeighbor C D j :=
  ⟨D.vertex (finRotate D.size j), rim_adjacent C D j⟩

theorem support_adjacent (i : Fin D.size) :
    VoronoiAdjacent C.centers (D.vertex i) (D.support i) ∧
      VoronoiAdjacent C.centers (D.vertex (finRotate D.size i)) (D.support i) := by
  constructor
  · apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover (D.outsideFace i)
      (shell_ne_owner C D i (D.support_outer i)) <;> rw [D.outside_vertices] <;> simp
  · apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover (D.outsideFace i)
      (shell_ne_owner C D (finRotate D.size i) (D.support_outer i)) <;>
      rw [D.outside_vertices] <;> simp

def leftSupport (j : Fin D.size) : OwnerNeighbor C D j :=
  ⟨⟨D.support (previous D j), by
    simpa only [next_previous] using (support_adjacent C D (previous D j)).2⟩,
    D.support_outer (previous D j)⟩

def rightSupport (j : Fin D.size) : OwnerNeighbor C D j :=
  ⟨⟨D.support j, (support_adjacent C D j).1⟩, D.support_outer j⟩

/-- Exact mixed-link cut: all closed-cell incidences and both seam edges
are retained. Equality of left/right support owners is allowed. -/
theorem mixed_link_iff (hdeep : deepSites C.centers ⊆ C.block)
    (j : Fin D.size) (a : FullNeighbor C D j) (ha : a.val ∈ C.block)
    (o : OwnerNeighbor C D j) :
    (activeLink C.centers (D.vertex j)).Adj a o.val ↔
      (a = previousNeighbor C D j ∧ o = leftSupport C D j) ∨
      (a = nextNeighbor C D j ∧ o = rightSupport C D j) := by
  constructor
  · intro hedge
    obtain ⟨_, f, hvf, haf, hof⟩ := (activeLink_adj_iff a o.val).mp hedge
    obtain ⟨i, hi, _, ho⟩ := mixed_face_on_rim C D hdeep
      (Finset.mem_inter.mp (D.vertex_mem j)).1 ha o.property a.property f hvf haf hof
    rcases hi with hi | hi
    · have hij : j = i := D.vertex.injective hi.1
      subst i
      right
      exact ⟨Subtype.ext hi.2, Subtype.ext (Subtype.ext ho)⟩
    · have hij : j = finRotate D.size i := D.vertex.injective hi.2
      have hip : i = previous D j := by
        apply (finRotate D.size).injective
        rw [next_previous]
        exact hij.symm
      subst i
      left
      exact ⟨Subtype.ext hi.1, Subtype.ext (Subtype.ext ho)⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · apply (activeLink_adj_iff _ _).mpr
      refine ⟨?_, D.outsideFace (previous D j), ?_, ?_, ?_⟩
      · intro he
        exact shell_ne_owner C D (previous D j) (D.support_outer (previous D j))
          (congrArg Subtype.val he)
      · rw [D.outside_vertices, next_previous]; simp
      · rw [D.outside_vertices]; simp [previousNeighbor]
      · rw [D.outside_vertices]; simp [leftSupport]
    · apply (activeLink_adj_iff _ _).mpr
      refine ⟨?_, D.outsideFace j, ?_, ?_, ?_⟩
      · intro he
        exact shell_ne_owner C D (finRotate D.size j) (D.support_outer j)
          (congrArg Subtype.val he)
      · rw [D.outside_vertices]; simp
      · rw [D.outside_vertices]; simp [nextNeighbor]
      · rw [D.outside_vertices]; simp [rightSupport]

/-- At a = 0 there are no omitted exterior nonowner vertices. This uses
actual counts, not an artificial restriction of the link vertex type. -/
theorem neighbor_not_owner_iff_block (ha : C.outsideBlock.card = 0)
    (j : Fin D.size) (v : FullNeighbor C D j) :
    v.val ∉ C.owners ↔ v.val ∈ C.block := by
  constructor
  · intro hv
    exact C.noOutside_nonowner_mem_block ha (mem_interiorSites.mpr hv)
  · intro hv
    exact mem_interiorSites.mp (C.block_subset_nonowners hv)

private theorem previous_next_ne (j : Fin D.size) :
    previousNeighbor C D j ≠ nextNeighbor C D j := by
  intro he
  have hij : previous D j = finRotate D.size j :=
    D.vertex.injective (congrArg Subtype.val he)
  have htwo : j = finRotate D.size (finRotate D.size j) := by
    rw [← hij, next_previous]
  have hv := congrArg Fin.val htwo
  simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
  have hn := D.size_ge_three
  have hj := j.isLt
  by_cases hfirst : j.val+1 < D.size
  · rw [Nat.mod_eq_of_lt hfirst] at hv
    by_cases hsecond : j.val+2 < D.size
    · have hh : j.val+1+1 < D.size := by omega
      rw [Nat.mod_eq_of_lt hh] at hv
      omega
    · have hh : j.val+1+1 = D.size := by omega
      rw [hh, Nat.mod_self] at hv
      omega
  · have hh : j.val+1 = D.size := by omega
    rw [hh, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < D.size)] at hv
    omega

def blockedNeighbors (j : Fin D.size) (o : OwnerNeighbor C D j) :
    Finset (FullNeighbor C D j) :=
  ((activeLink C.centers (D.vertex j)).neighborFinset o.val).filter
    (fun x => x.val ∉ C.owners)

theorem owner_neighbors_image (j : Fin D.size) (o : OwnerNeighbor C D j) :
    ((ownerLink C D j).neighborFinset o).image Subtype.val =
      ((activeLink C.centers (D.vertex j)).neighborFinset o.val).filter
        (fun x => x.val ∈ C.owners) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr
      ⟨((activeLink C.centers (D.vertex j)).mem_neighborFinset _ _).mpr
        (((ownerLink C D j).mem_neighborFinset _ _).mp hy), y.property⟩
  · intro hx
    obtain ⟨hxy, hxO⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_image.mpr ⟨⟨x,hxO⟩,
      ((ownerLink C D j).mem_neighborFinset _ _).mpr
        (((activeLink C.centers (D.vertex j)).mem_neighborFinset _ _).mp hxy), rfl⟩

/-- The removed full-link neighbors are literally the two adjacent shell
vertices, each removed only at its own original support owner. -/
theorem blocked_neighbors_eq (ha : C.outsideBlock.card = 0)
    (hdeep : deepSites C.centers ⊆ C.block) (j : Fin D.size) (o : OwnerNeighbor C D j) :
    blockedNeighbors C D j o =
      (if o = leftSupport C D j then {previousNeighbor C D j} else ∅) ∪
      (if o = rightSupport C D j then {nextNeighbor C D j} else ∅) := by
  ext x
  have hm :
      ((activeLink C.centers (D.vertex j)).Adj o.val x ∧ x.val ∉ C.owners) ↔
        (x = previousNeighbor C D j ∧ o = leftSupport C D j) ∨
        (x = nextNeighbor C D j ∧ o = rightSupport C D j) := by
    constructor
    · rintro ⟨hx, hxO⟩
      exact (mixed_link_iff C D hdeep j x
        ((neighbor_not_owner_iff_block C D ha j x).mp hxO) o).mp hx.symm
    · rintro (⟨rfl,ho⟩ | ⟨rfl,ho⟩)
      · have hb : (previousNeighbor C D j).val ∈ C.block :=
          (Finset.mem_inter.mp (D.vertex_mem (previous D j))).1
        exact ⟨((mixed_link_iff C D hdeep j (previousNeighbor C D j) hb o).mpr
          (Or.inl ⟨rfl,ho⟩)).symm,
          (neighbor_not_owner_iff_block C D ha j _).mpr hb⟩
      · have hb : (nextNeighbor C D j).val ∈ C.block :=
          (Finset.mem_inter.mp (D.vertex_mem (finRotate D.size j))).1
        exact ⟨((mixed_link_iff C D hdeep j (nextNeighbor C D j) hb o).mpr
          (Or.inr ⟨rfl,ho⟩)).symm,
          (neighbor_not_owner_iff_block C D ha j _).mpr hb⟩
  simp only [blockedNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset, hm,
    Finset.mem_union]
  split_ifs <;> simp <;> tauto

/-- All degrees are computed in the actual induced owner link, retaining
all original owner neighbors. They are not degrees of a necessary subnet. -/
theorem owner_link_degree (ha : C.outsideBlock.card = 0)
    (hdeep : deepSites C.centers ⊆ C.block) (j : Fin D.size) (o : OwnerNeighbor C D j) :
    (ownerLink C D j).degree o =
      if o = leftSupport C D j then
        (if leftSupport C D j = rightSupport C D j then 0 else 1)
      else if o = rightSupport C D j then 1 else 2 := by
  let N := (activeLink C.centers (D.vertex j)).neighborFinset o.val
  let A := N.filter (fun x => x.val ∈ C.owners)
  let B := blockedNeighbors C D j o
  have hpart : N = A ∪ B := by
    ext x
    simp only [A, B, blockedNeighbors, N, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  have hN : N.card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact activeLink_degree_two C.prepared.normalizedCover
      (mem_interiorSites.mp (C.block_subset_nonowners
        (Finset.mem_inter.mp (D.vertex_mem j)).1)) o.val
  have hA : A.card = (ownerLink C D j).degree o := by
    dsimp only [A, N]
    rw [← owner_neighbors_image C D j o,
      Finset.card_image_of_injective _ Subtype.val_injective,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hcount : (ownerLink C D j).degree o + (blockedNeighbors C D j o).card = 2 := by
    rw [hpart, Finset.card_union_of_disjoint hdisj, hA] at hN
    exact hN
  rw [blocked_neighbors_eq C D ha hdeep j o] at hcount
  have hne := previous_next_ne C D j
  by_cases hl : o = leftSupport C D j
  · by_cases hlr : leftSupport C D j = rightSupport C D j
    · have hr : o = rightSupport C D j := hl.trans hlr
      have hc : ((if o = leftSupport C D j then
            ({previousNeighbor C D j} : Finset (FullNeighbor C D j)) else ∅) ∪
          (if o = rightSupport C D j then {nextNeighbor C D j} else ∅)).card = 2 := by
        simp only [ite_eq_left hl, ite_eq_left hr, Finset.singleton_union, Finset.card_pair hne]
      rw [hc] at hcount
      simp only [ite_eq_left hl, ite_eq_left hlr]
      omega
    · have hr : o ≠ rightSupport C D j := fun h => hlr (hl.symm.trans h)
      have hc : ((if o = leftSupport C D j then
            ({previousNeighbor C D j} : Finset (FullNeighbor C D j)) else ∅) ∪
          (if o = rightSupport C D j then {nextNeighbor C D j} else ∅)).card = 1 := by
        simp only [ite_eq_left hl, ite_eq_right hr, Finset.union_empty, Finset.card_singleton]
      rw [hc] at hcount
      simp only [ite_eq_left hl, ite_eq_right hlr]
      omega
  · by_cases hr : o = rightSupport C D j
    · have hc : ((if o = leftSupport C D j then
            ({previousNeighbor C D j} : Finset (FullNeighbor C D j)) else ∅) ∪
          (if o = rightSupport C D j then {nextNeighbor C D j} else ∅)).card = 1 := by
        simp only [ite_eq_right hl, ite_eq_left hr, Finset.empty_union, Finset.card_singleton]
      rw [hc] at hcount
      simp only [ite_eq_right hl, ite_eq_left hr]
      omega
    · have hc : ((if o = leftSupport C D j then
            ({previousNeighbor C D j} : Finset (FullNeighbor C D j)) else ∅) ∪
          (if o = rightSupport C D j then {nextNeighbor C D j} else ∅)).card = 0 := by
        simp only [ite_eq_right hl, ite_eq_right hr, Finset.union_empty, Finset.card_empty]
      rw [hc] at hcount
      simp only [ite_eq_right hl, ite_eq_right hr]
      omega

/-- The actual owner-only outside link is connected. The full actual link
and exact two-face cut establish this; no owner path is assumed. -/
theorem owner_link_connected (ha : C.outsideBlock.card = 0)
    (hdeep : deepSites C.centers ⊆ C.block) (j : Fin D.size) :
    (ownerLink C D j).Connected := by
  rw [ownerLink_eq]
  apply outside_connected (activeLink C.centers (D.vertex j))
    (fun x => x.val ∈ C.owners)
    (activeLink_connected C.prepared.normalizedCover
      (mem_interiorSites.mp (C.block_subset_nonowners
        (Finset.mem_inter.mp (D.vertex_mem j)).1)))
    (leftSupport C D j) (rightSupport C D j)
  · exact owner_link_degree C D ha hdeep j
  · intro x y hx hy hxy
    let o : OwnerNeighbor C D j := ⟨x,hx⟩
    have hm := (mixed_link_iff C D hdeep j y
      ((neighbor_not_owner_iff_block C D ha j y).mp hy) o).mp hxy.symm
    rcases hm with ⟨_,he⟩ | ⟨_,he⟩
    · exact Or.inl (congrArg Subtype.val he)
    · exact Or.inr (congrArg Subtype.val he)

/-- Equal adjacent support owners force the entire outside link to be
that one owner. There is no concealed extra owner cycle or outer sector. -/
theorem equal_support_singleton (ha : C.outsideBlock.card = 0)
    (hdeep : deepSites C.centers ⊆ C.block) (j : Fin D.size)
    (he : leftSupport C D j = rightSupport C D j) :
    ∀ o : OwnerNeighbor C D j, o = leftSupport C D j := by
  intro o
  by_contra ho
  have hpos := DiskCovering.Geometry.FiniteComplex.FiniteLinkMaxDegree.degree_pos_of_connected (ownerLink C D j)
    (owner_link_connected C D ha hdeep j) (leftSupport C D j) o (Ne.symm ho)
  have hz : (ownerLink C D j).degree (leftSupport C D j) = 0 := by
    rw [owner_link_degree C D ha hdeep j]
    simp [he]
  omega

/-- Complete ordered path of every actual owner neighbor, with all and
only original OOI link edges. The next Catalan step must identify this
path with the corresponding interval in the GLOBAL owner order. -/
theorem exists_ordered_outer_link (ha : C.outsideBlock.card = 0)
    (hdeep : deepSites C.centers ⊆ C.block) (j : Fin D.size)
    (hne : leftSupport C D j ≠ rightSupport C D j) :
    ∃ xs : List (OwnerNeighbor C D j), xs.Nodup ∧ 2 ≤ xs.length ∧
      xs.head? = some (leftSupport C D j) ∧
      xs.getLast? = some (rightSupport C D j) ∧
      (∀ x, x ∈ xs) ∧
      ∀ x y, (ownerLink C D j).Adj x y ↔
        s(x,y) ∈ (xs.zip xs.tail).map (fun ab => s(ab.1,ab.2)) := by
  apply DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.exists_ordered_path_of_endpoint_degrees
    (ownerLink C D j) (leftSupport C D j) (rightSupport C D j) hne
    (owner_link_connected C D ha hdeep j)
  · rw [owner_link_degree C D ha hdeep j]
    simp [hne]
  · rw [owner_link_degree C D ha hdeep j]
    simp [Ne.symm hne]
  · intro x hxl hxr
    rw [owner_link_degree C D ha hdeep j]
    simp [hxl,hxr]

/-- A genuine owner-owner step in this local outer link has its ORIGINAL
OOI face. Both arms and the shell arm retain the same face witness. -/
theorem owner_link_face (j : Fin D.size) (a b : OwnerNeighbor C D j)
    (hab : (ownerLink C D j).Adj a b) :
    ∃ f : C.Face, f.val = {D.vertex j,a.val.val,b.val.val} ∧
      ∀ v ∈ f.val, sqDist (C.faceWitness f) (C.centers v) ≤ C.coveringRadius^2 := by
  obtain ⟨hne,f,hv,ha,hb⟩ := (activeLink_adj_iff a.val b.val).mp hab
  have hab' : a.val.val ≠ b.val.val := fun he => hne (Subtype.ext he)
  have hf := f.eq_three_members (shell_ne_owner C D j a.property)
    (shell_ne_owner C D j b.property) hab' hv ha hb
  exact ⟨f,hf,fun v hv => C.faceWitness_rods f hv⟩

/-- Completeness at the shell vertex: every ORIGINAL incident face
outside the block is one of the two recorded OII faces or an OOI edge of
the exact owner path. No extra exterior nonowner can be omitted at a=0. -/
theorem outside_face_cases (ha0 : C.outsideBlock.card = 0)
    (hdeep : deepSites C.centers ⊆ C.block) (j : Fin D.size)
    (f : C.Face) (hvf : D.vertex j ∈ f.val) (hout : ¬f.val ⊆ C.block) :
    f = D.outsideFace (previous D j) ∨ f = D.outsideFace j ∨
      ∃ a b : OwnerNeighbor C D j, (ownerLink C D j).Adj a b ∧
        f.val = {D.vertex j,a.val.val,b.val.val} := by
  obtain ⟨o,hof,hoB⟩ : ∃ o ∈ f.val, o ∉ C.block := by
    by_contra h
    exact hout (fun x hx => by_contra fun hn => h ⟨x, hx, hn⟩)
  have ho : o ∈ C.owners := by
    by_contra hnot
    exact hoB (C.noOutside_nonowner_mem_block ha0 (mem_interiorSites.mpr hnot))
  obtain ⟨w,hwf,hwv,hwo⟩ := face_exists_third_label f (D.vertex j) o
  have hvo : VoronoiAdjacent C.centers (D.vertex j) o :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f (shell_ne_owner C D j ho) hvf hof
  have hvw : VoronoiAdjacent C.centers (D.vertex j) w :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f hwv.symm hvf hwf
  by_cases hwB : w ∈ C.block
  · obtain ⟨i,hi,hfi,_⟩ := mixed_face_on_rim C D hdeep
      (Finset.mem_inter.mp (D.vertex_mem j)).1 hwB ho hvw f hvf hwf hof
    rcases hi with hi | hi
    · have hij : j = i := D.vertex.injective hi.1
      subst i
      exact Or.inr (Or.inl hfi)
    · have hij : j = finRotate D.size i := D.vertex.injective hi.2
      have hip : i = previous D j := by
        apply (finRotate D.size).injective
        rw [next_previous]
        exact hij.symm
      exact Or.inl (by simpa only [hip] using hfi)
  · have hw : w ∈ C.owners := by
      by_contra hnot
      exact hwB (C.noOutside_nonowner_mem_block ha0 (mem_interiorSites.mpr hnot))
    let a : OwnerNeighbor C D j := ⟨⟨o,hvo⟩,ho⟩
    let b : OwnerNeighbor C D j := ⟨⟨w,hvw⟩,hw⟩
    refine Or.inr (Or.inr ⟨a,b,?_,?_⟩)
    · apply (activeLink_adj_iff a.val b.val).mpr
      refine ⟨?_,f,hvf,hof,hwf⟩
      intro he
      exact hwo (congrArg Subtype.val he).symm
    · exact f.eq_three_members (shell_ne_owner C D j ho) hwv.symm hwo.symm hvf hof hwf












end
end DiskCovering.N27.Lower.Classification.ActualShellOuterLink
