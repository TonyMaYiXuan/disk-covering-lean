module

public import DiskCovering.N21.Lower.Classification.MixedInnerFan
public import DiskCovering.N21.Lower.Classification.MixedAnnulusFinite
public import DiskCovering.N21.Lower.Classification.AnnulusPathBoundary

@[expose] public section

/-!
The complete actual mixed annulus, as the cyclic family of physical fans.

Every listed edge has its real BBI face.  The actual outer-cap theorem
makes that face unique at its unordered owner pair, so distinct inner fans
cannot reuse an outer edge.  The boundary of each fan is its two original
guards.  Summing these boundaries cancels around the actual inner cycle.
The resulting nonempty balanced edge set on the extracted active-owner
ring therefore traverses the entire ring in one common direction.

No independent annulus, ordering, completeness or step-word assumption is
used.  The retained lists include empty fans as one-vertex lists, and all
owner labels are those of the original strict covering.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)
variable (hR : R≤(upperRadius : ℝ)) (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)

include hR hB in
/-- An original BBI owner pair cannot have different inner labels on its
two sides.  A nonboundary pair has the actual BBB cap on the other side. -/
theorem bbi_same_pair_inner_unique (i j : Fin C.cycle.length)
    (a b : Fin D.B) (hab : a≠b) (f g : D.Face)
    (hf : f.val={C.cycle.vertex i,D.boundary.owner a,D.boundary.owner b})
    (hg : g.val={C.cycle.vertex j,D.boundary.owner a,D.boundary.owner b}) : i=j := by
  classical
  have hiI : C.cycle.vertex i∈D.interiorSites :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior i⟩
  have hjI : C.cycle.vertex j∈D.interiorSites :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior j⟩
  have hif : C.cycle.vertex i∈f.val := by rw [hf]; simp
  have hjg : C.cycle.vertex j∈g.val := by rw [hg]; simp
  have haf : D.boundary.owner a∈f.val := by rw [hf]; simp
  have hbf : D.boundary.owner b∈f.val := by rw [hf]; simp
  have hag : D.boundary.owner a∈g.val := by rw [hg]; simp
  have hbg : D.boundary.owner b∈g.val := by rw [hg]; simp
  have hfg : f=g := by
    rcases hB with h12 | hlarge
    · rcases D.b12_outer_pair_local hR h12 f hab haf hbf with he | he
      · exact D.boundary_pair_unique a f g haf
          (by simpa only [he] using hbf) hag (by simpa only [he] using hbg)
      · exact D.boundary_pair_unique b f g hbf
          (by simpa only [he] using haf) hbg (by simpa only [he] using hag)
    · rcases C.actual_root_cap hR hlarge f hab haf hbf with hforward | hback
      · obtain ⟨E⟩ := hforward
        exact E.mixed_face_unique hab f g hiI hjI hif hjg haf hbf hag hbg
      · obtain ⟨E⟩ := hback
        exact E.mixed_face_unique hab.symm f g hiI hjI hif hjg hbf haf hbg hag
  have himem : C.cycle.vertex i∈g.val := by simpa only [hfg] using hif
  rw [hg] at himem
  simp only [Finset.mem_insert,Finset.mem_singleton] at himem
  rcases himem with he | he | he
  · exact C.cycle.vertex_injective he
  · exact False.elim (C.vertex_is_interior i
      (he.symm ▸ ((D.owner_iff _).mpr ⟨a,rfl⟩)))
  · exact False.elim (C.vertex_is_interior i
      (he.symm ▸ ((D.owner_iff _).mpr ⟨b,rfl⟩)))

def fanEdges (i : Fin C.cycle.length) : Finset (Fin D.B×Fin D.B) :=
  DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges (C.actualOuterFan hR hB i).owners

@[simp] theorem mem_fanEdges (i : Fin C.cycle.length) (a b : Fin D.B) :
    (a,b)∈C.fanEdges hR hB i ↔
      (a,b)∈(C.actualOuterFan hR hB i).owners.zip
        (C.actualOuterFan hR hB i).owners.tail := by
  simp [fanEdges]

def annulusEdges : Finset (Fin D.B×Fin D.B) :=
  Finset.univ.biUnion (C.fanEdges hR hB)

theorem fan_owner_active (i : Fin C.cycle.length) {o : Fin D.B}
    (ho : o∈(C.actualOuterFan hR hB i).owners) : o∈D.activeOwners := by
  apply (D.mem_activeOwners o).mpr
  refine ⟨C.cycle.vertex i,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior i⟩,?_⟩
  exact (siteGraph D.center).adj_symm
    (((C.actualOuterFan hR hB i).neighbor_iff o).mp ho)

theorem fan_edge_active (i : Fin C.cycle.length) {a b : Fin D.B}
    (hab : (a,b)∈C.fanEdges hR hB i) : a∈D.activeOwners ∧ b∈D.activeOwners := by
  have hh := DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.endpoints_mem hab
  exact ⟨C.fan_owner_active hR hB i hh.1,C.fan_owner_active hR hB i hh.2⟩

theorem fan_edge_ne (i : Fin C.cycle.length) {a b : Fin D.B}
    (hab : (a,b)∈C.fanEdges hR hB i) : a≠b :=
  DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edge_ne (C.actualOuterFan hR hB i).nodup hab

/-- Actual-face uniqueness gives disjointness across all inner fans,
even when two different fans have the same guard at a zero step. -/
theorem fan_unordered_edge_unique {i j : Fin C.cycle.length}
    {a b c d : Fin D.B} (hab : (a,b)∈C.fanEdges hR hB i)
    (hcd : (c,d)∈C.fanEdges hR hB j) (he : s(a,b)=s(c,d)) : i=j := by
  have hne := C.fan_edge_ne hR hB i hab
  obtain ⟨f,hf⟩ := (C.actualOuterFan hR hB i).pair_face a b
    ((C.mem_fanEdges hR hB i a b).mp hab)
  obtain ⟨g,hg⟩ := (C.actualOuterFan hR hB j).pair_face c d
    ((C.mem_fanEdges hR hB j c d).mp hcd)
  rcases Sym2.eq_iff.mp he with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · subst c
    subst d
    exact C.bbi_same_pair_inner_unique hR hB i j a b hne f g hf hg
  · subst d
    subst c
    exact C.bbi_same_pair_inner_unique hR hB i j a b hne f g hf
      (by
        rw [hg]
        ext x
        simp only [Finset.mem_insert,Finset.mem_singleton]
        exact or_congr Iff.rfl or_comm)

theorem fan_edges_disjoint :
    (↑(Finset.univ : Finset (Fin C.cycle.length)) : Set (Fin C.cycle.length)).PairwiseDisjoint
      (C.fanEdges hR hB) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  rintro ⟨a,b⟩ hab hab'
  exact hij (C.fan_unordered_edge_unique hR hB hab hab' rfl)

theorem annulus_edge_active {a b : Fin D.B} (hab : (a,b)∈C.annulusEdges hR hB) :
    a∈D.activeOwners ∧ b∈D.activeOwners := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hab
  exact C.fan_edge_active hR hB i hi

theorem annulus_edge_ne {a b : Fin D.B} (hab : (a,b)∈C.annulusEdges hR hB) : a≠b := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hab
  exact C.fan_edge_ne hR hB i hi

theorem annulus_no_reverse {a b : Fin D.B} (hab : (a,b)∈C.annulusEdges hR hB) :
    (b,a)∉C.annulusEdges hR hB := by
  intro hba
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hab
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hba
  have hij := C.fan_unordered_edge_unique hR hB hi hj (by exact Sym2.eq_swap)
  subst j
  exact DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.no_reverse (C.actualOuterFan hR hB i).nodup hi hj

/-- The physical closed word is represented as its disjoint consecutive
fan edges.  Every original guard cancels with the next fan's first guard. -/
theorem annulus_flux (f : Fin D.B→ℤ) :
    (∑ e∈C.annulusEdges hR hB, (f e.1-f e.2))=0 := by
  rw [annulusEdges,Finset.sum_biUnion (C.fan_edges_disjoint hR hB)]
  have hfan (i : Fin C.cycle.length) :
      (∑ e∈C.fanEdges hR hB i, (f e.1-f e.2))=
        f (C.support (C.fanPrev i)).owner-f (C.support i).owner := by
    rw [fanEdges,DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.flux f _ (C.actualOuterFan hR hB i).nodup,
      (C.actualOuterFan hR hB i).first,(C.actualOuterFan hR hB i).last]
    rfl
  simp_rw [hfan]
  rw [Finset.sum_sub_distrib]
  have hs : (∑ i : Fin C.cycle.length,f (C.support (C.fanPrev i)).owner)=
      ∑ i : Fin C.cycle.length,f (C.support i).owner :=
    Equiv.sum_comp (finRotate C.cycle.length).symm (fun i=>f (C.support i).owner)
  rw [hs,sub_self]

theorem annulus_balanced : Balanced (C.annulusEdges hR hB) :=
  DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.balanced_of_flux _ (C.annulus_flux hR hB)

theorem annulus_edges_nonempty : (C.annulusEdges hR hB).Nonempty := by
  classical
  by_contra hne
  have he : C.annulusEdges hR hB=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  have hguards : ∀ i : Fin C.cycle.length,
      (C.support (C.fanPrev i)).owner=(C.support i).owner := by
    intro i
    have hEi : C.fanEdges hR hB i=∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨e,hei⟩
      have hm : e∈C.annulusEdges hR hB :=
        Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hei⟩
      rw [he] at hm
      simp at hm
    obtain ⟨o,ho⟩ := DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.singleton_of_edges_empty
      (C.actualOuterFan hR hB i).nonempty hEi
    have hfirst := (C.actualOuterFan hR hB i).first
    have hlast := (C.actualOuterFan hR hB i).last
    simp only [ho,List.head?_cons,List.getLast?_singleton,Option.some.injEq] at hfirst hlast
    exact hfirst.symm.trans hlast
  let z : Fin C.cycle.length := ⟨0,C.cycle.length_pos⟩
  have hall : ∀ i : Fin C.cycle.length,(C.support i).owner=(C.support z).owner := by
    apply DiskCovering.N21.Lower.Classification.MixedAnnulusFinite.rotate_all C.cycle.length_pos
      (fun i=>(C.support i).owner=(C.support z).owner) ?_ z rfl
    intro i hi
    have hh := hguards (finRotate C.cycle.length i)
    rw [C.fanPrev_next] at hh
    exact hh.symm.trans hi
  have hsub : C.supportOwners⊆{(C.support z).owner} := by
    intro o ho
    obtain ⟨i,rfl⟩ := (C.mem_supportOwners o).mp ho
    exact Finset.mem_singleton.mpr (hall i)
  have hc := Finset.card_le_card hsub
  have hK := C.six_le_support_count hR hB
  change C.K≤({(C.support z).owner} : Finset (Fin D.B)).card at hc
  simp only [Finset.card_singleton] at hc
  omega

/-- A total map is used only on proved active labels.  Its value at an
inactive label is immaterial; every subsequent edge theorem proves the
active membership before applying its inverse identity. -/
def annulusRank (o : Fin D.B) : Fin D.activeCount :=
  if ho : o∈D.activeOwners then D.activeRank o ho
  else ⟨0,by have hh := C.active_count_six hR hB; omega⟩

theorem annulusRank_inverse {o : Fin D.B} (ho : o∈D.activeOwners) :
    D.activeOrder (C.annulusRank hR hB o)=o := by
  simp only [annulusRank,dite_eq_left ho]
  exact D.activeOrder_rank o ho

theorem annulusRank_injective {a b : Fin D.B}
    (ha : a∈D.activeOwners) (hb : b∈D.activeOwners)
    (he : C.annulusRank hR hB a=C.annulusRank hR hB b) : a=b := by
  have hh := congrArg D.activeOrder he
  rwa [C.annulusRank_inverse hR hB ha,C.annulusRank_inverse hR hB hb] at hh

def rankedEdge (e : Fin D.B×Fin D.B) : Fin D.activeCount×Fin D.activeCount :=
  (C.annulusRank hR hB e.1,C.annulusRank hR hB e.2)

def rankedAnnulusEdges : Finset (Fin D.activeCount×Fin D.activeCount) :=
  (C.annulusEdges hR hB).image (C.rankedEdge hR hB)

theorem rankedEdge_injective : Set.InjOn (C.rankedEdge hR hB) (C.annulusEdges hR hB) := by
  intro e he f hf hef
  have heA := C.annulus_edge_active hR hB he
  have hfA := C.annulus_edge_active hR hB hf
  exact Prod.ext
    (C.annulusRank_injective hR hB heA.1 hfA.1 (congrArg Prod.fst hef))
    (C.annulusRank_injective hR hB heA.2 hfA.2 (congrArg Prod.snd hef))

theorem ranked_annulus_balanced : Balanced (C.rankedAnnulusEdges hR hB) := by
  apply DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.balanced_of_flux
  intro f
  rw [rankedAnnulusEdges,Finset.sum_image (C.rankedEdge_injective hR hB)]
  exact C.annulus_flux hR hB (fun o=>f (C.annulusRank hR hB o))

theorem ranked_annulus_no_reverse (a b : Fin D.activeCount)
    (hab : (a,b)∈C.rankedAnnulusEdges hR hB) :
    (b,a)∉C.rankedAnnulusEdges hR hB := by
  intro hba
  obtain ⟨e,he,hee⟩ := Finset.mem_image.mp hab
  obtain ⟨f,hf,hff⟩ := Finset.mem_image.mp hba
  have heA := C.annulus_edge_active hR hB he
  have hfA := C.annulus_edge_active hR hB hf
  have h0 : f.1=e.2 := C.annulusRank_injective hR hB hfA.1 heA.2
    ((congrArg Prod.fst hff).trans (congrArg Prod.snd hee).symm)
  have h1 : f.2=e.1 := C.annulusRank_injective hR hB hfA.2 heA.1
    ((congrArg Prod.snd hff).trans (congrArg Prod.fst hee).symm)
  have hfe : f=e.swap := Prod.ext h0 h1
  rw [hfe] at hf
  exact C.annulus_no_reverse hR hB he hf

theorem ranked_annulus_support (a b : Fin D.activeCount)
    (hab : (a,b)∈C.rankedAnnulusEdges hR hB) :
    ∃ k : Fin D.activeCount,
      (a=k ∧ b=finRotate D.activeCount k) ∨
      (b=k ∧ a=finRotate D.activeCount k) := by
  obtain ⟨⟨u,v⟩,huv,he⟩ := Finset.mem_image.mp hab
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp huv
  have hA := C.fan_edge_active hR hB i hi
  have hne := C.fan_edge_ne hR hB i hi
  obtain ⟨f,hf⟩ := (C.actualOuterFan hR hB i).pair_face u v
    ((C.mem_fanEdges hR hB i u v).mp hi)
  have hrankne : C.annulusRank hR hB u≠C.annulusRank hR hB v :=
    fun hh=>hne (C.annulusRank_injective hR hB hA.1 hA.2 hh)
  have hiI : C.cycle.vertex i∈D.interiorSites :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior i⟩
  have huf : D.boundary.owner (D.activeOrder (C.annulusRank hR hB u))∈f.val := by
    rw [C.annulusRank_inverse hR hB hA.1,hf]
    simp
  have hvf : D.boundary.owner (D.activeOrder (C.annulusRank hR hB v))∈f.val := by
    rw [C.annulusRank_inverse hR hB hA.2,hf]
    simp
  have hadj := C.bbi_active_ring_edge_all hR hB f hiI (by rw [hf];simp)
    hrankne huf hvf
  have hu : C.annulusRank hR hB u=a := congrArg Prod.fst he
  have hv : C.annulusRank hR hB v=b := congrArg Prod.snd he
  rcases hadj with hh | hh
  · exact ⟨a,Or.inl ⟨rfl,by simpa only [hu,hv] using hh⟩⟩
  · exact ⟨b,Or.inr ⟨rfl,by simpa only [hu,hv] using hh⟩⟩

/-- All actual fans together cover every active outer edge exactly once,
and their orientation agrees on the entire original annulus. -/
theorem annulus_ring_full_direction :
    (∀ k : Fin D.activeCount,(k,finRotate D.activeCount k)∈C.rankedAnnulusEdges hR hB) ∨
      (∀ k : Fin D.activeCount,(finRotate D.activeCount k,k)∈C.rankedAnnulusEdges hR hB) := by
  apply DiskCovering.N21.Lower.Classification.MixedAnnulusFinite.ring_full_of_balanced_nonempty
    (by have := C.active_count_six hR hB;omega)
    (C.rankedAnnulusEdges hR hB) (C.ranked_annulus_balanced hR hB)
    (C.ranked_annulus_no_reverse hR hB) (C.ranked_annulus_support hR hB)
  exact Finset.image_nonempty.mpr (C.annulus_edges_nonempty hR hB)

/-- The edge family is exactly one traversal of the active owner ring.
This identity supports sums of the original responsibility step weights. -/
theorem annulus_ring_eq :
    C.rankedAnnulusEdges hR hB=
      Finset.univ.image (fun k : Fin D.activeCount=>(k,finRotate D.activeCount k)) ∨
    C.rankedAnnulusEdges hR hB=
      Finset.univ.image (fun k : Fin D.activeCount=>(finRotate D.activeCount k,k)) := by
  classical
  rcases C.annulus_ring_full_direction hR hB with hforward | hbackward
  · left
    apply Finset.Subset.antisymm
    · rintro ⟨a,b⟩ hab
      obtain ⟨k,hk|hk⟩ := C.ranked_annulus_support hR hB a b hab
      · exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,Prod.ext hk.1.symm hk.2.symm⟩
      · have hrev : (finRotate D.activeCount k,k)∈C.rankedAnnulusEdges hR hB := by
          simpa only [hk.1,hk.2] using hab
        exact False.elim (C.ranked_annulus_no_reverse hR hB _ _ (hforward k) hrev)
    · intro e he
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
      exact hforward k
  · right
    apply Finset.Subset.antisymm
    · rintro ⟨a,b⟩ hab
      obtain ⟨k,hk|hk⟩ := C.ranked_annulus_support hR hB a b hab
      · have hrev : (k,finRotate D.activeCount k)∈C.rankedAnnulusEdges hR hB := by
          simpa only [hk.1,hk.2] using hab
        exact False.elim (C.ranked_annulus_no_reverse hR hB _ _ (hbackward k) hrev)
      · exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,Prod.ext hk.2.symm hk.1.symm⟩
    · intro e he
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
      exact hbackward k

/-- The common orientation is recorded once for all the original fan
lists.  Coverage refers to actual consecutive owner pairs in those lists,
not to an abstract graph with independently selected vertices. -/
theorem actual_fans_one_direction : ∃ reversed : Bool,
    (∀ i : Fin C.cycle.length,∀ a b : Fin D.B,
      (a,b)∈C.fanEdges hR hB i →
        if reversed then C.annulusRank hR hB a=
          finRotate D.activeCount (C.annulusRank hR hB b)
        else C.annulusRank hR hB b=
          finRotate D.activeCount (C.annulusRank hR hB a)) ∧
    (∀ k : Fin D.activeCount,∃ i : Fin C.cycle.length,∃ a b : Fin D.B,
      (a,b)∈C.fanEdges hR hB i ∧
        if reversed then
          C.annulusRank hR hB a=finRotate D.activeCount k ∧ C.annulusRank hR hB b=k
        else C.annulusRank hR hB a=k ∧ C.annulusRank hR hB b=finRotate D.activeCount k) := by
  classical
  have hmem {i : Fin C.cycle.length} {a b : Fin D.B}
      (hab : (a,b)∈C.fanEdges hR hB i) :
      (C.annulusRank hR hB a,C.annulusRank hR hB b)∈C.rankedAnnulusEdges hR hB :=
    Finset.mem_image.mpr ⟨(a,b),Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hab⟩,rfl⟩
  rcases C.annulus_ring_eq hR hB with he | he
  · refine ⟨false,?_,?_⟩
    · intro i a b hab
      have hh := hmem hab
      rw [he] at hh
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hh
      have h0 := congrArg Prod.fst hk
      have h1 := congrArg Prod.snd hk
      change k = C.annulusRank hR hB a at h0
      change finRotate D.activeCount k = C.annulusRank hR hB b at h1
      change C.annulusRank hR hB b = finRotate D.activeCount (C.annulusRank hR hB a)
      rw [← h0]
      exact h1.symm
    · intro k
      have hk : (k,finRotate D.activeCount k)∈C.rankedAnnulusEdges hR hB := by
        rw [he]
        exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
      obtain ⟨⟨a,b⟩,hab,hpair⟩ := Finset.mem_image.mp hk
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hab
      exact ⟨i,a,b,hi,congrArg Prod.fst hpair,congrArg Prod.snd hpair⟩
  · refine ⟨true,?_,?_⟩
    · intro i a b hab
      have hh := hmem hab
      rw [he] at hh
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hh
      have h0 := congrArg Prod.fst hk
      have h1 := congrArg Prod.snd hk
      change finRotate D.activeCount k = C.annulusRank hR hB a at h0
      change k = C.annulusRank hR hB b at h1
      change C.annulusRank hR hB a = finRotate D.activeCount (C.annulusRank hR hB b)
      rw [← h1]
      exact h0.symm
    · intro k
      have hk : (finRotate D.activeCount k,k)∈C.rankedAnnulusEdges hR hB := by
        rw [he]
        exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
      obtain ⟨⟨a,b⟩,hab,hpair⟩ := Finset.mem_image.mp hk
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hab
      exact ⟨i,a,b,hi,congrArg Prod.fst hpair,congrArg Prod.snd hpair⟩

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N21.Lower.Classification
