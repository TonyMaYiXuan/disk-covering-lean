module

public import DiskCovering.N21.Lower.Classification.InnerPatch
public import DiskCovering.N21.Lower.Classification.OuterCapLinks
public import DiskCovering.Geometry.FiniteComplex.FiniteLink
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkMaxDegree

@[expose] public section

/-!
The outer part of an actual interior Voronoi link is one complete path.

The cut of the full two-regular link is computed from the complete actual
III rim.  Its two crossing faces are the original supports on the two
incident rim edges.  Finite odd-degree parity joins the two outer cut
vertices; connectedness of the full physical link then excludes any extra
outer component.  Equal cut vertices give the one-vertex, zero-edge fan.

All lists below retain original owner labels and all original BBI faces.
No annular embedding or prescribed fan connectivity is an input.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators
noncomputable section

namespace LinkCut

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two crossing edges of a connected two-regular graph determine a
single spanning path on either side.  The two vertices on the retained
side may coincide; the two vertices on the removed side are distinct. -/
theorem ordered_complement (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ x, G.degree x=2)
    (P : V→Prop) [DecidablePred P] (a b u v : V)
    (ha : P a) (hb : P b) (hu : ¬P u) (hv : ¬P v) (huv : u≠v)
    (hcut : ∀ x y, P x→¬P y→
      (G.Adj x y ↔ (x=a ∧ y=u) ∨ (x=b ∧ y=v))) :
    ∃ xs : List {x // P x}, xs.Nodup ∧ xs≠[] ∧
      xs.head?=some ⟨a,ha⟩ ∧ xs.getLast?=some ⟨b,hb⟩ ∧
      (∀ x,x∈xs) ∧
      ∀ x y, (G.induce {z | P z}).Adj x y ↔
        s(x,y)∈(xs.zip xs.tail).map (fun ab=>s(ab.1,ab.2)) := by
  classical
  let H : SimpleGraph {x // P x} := G.induce {z | P z}
  let A : {x // P x} := ⟨a,ha⟩
  let B : {x // P x} := ⟨b,hb⟩
  have hdegree (x : {x // P x}) :
      H.degree x + ((if x.val=a then 1 else 0)+(if x.val=b then 1 else 0))=2 := by
    let F := G.neighborFinset x.val
    have hcard : (H.neighborFinset x).card=(F.filter P).card := by
      apply Finset.card_bij (fun y _=>y.val)
      · intro y hy
        exact Finset.mem_filter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hy),y.property⟩
      · intro y hy z hz he
        exact Subtype.ext he
      · intro y hy
        exact ⟨⟨y,(Finset.mem_filter.mp hy).2⟩,
          (H.mem_neighborFinset _ _).mpr
            ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hy).1),rfl⟩
    have hcross : F.filter (fun y=>¬P y)=
        (if x.val=a then {u} else ∅) ∪ (if x.val=b then {v} else ∅) := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_union]
      constructor
      · rintro ⟨hxy,hy⟩
        rcases (hcut x.val y x.property hy).mp
            ((G.mem_neighborFinset _ _).mp hxy) with hh | hh
        · exact Or.inl (by simp [hh.1,hh.2])
        · exact Or.inr (by simp [hh.1,hh.2])
      · intro hy
        rcases hy with hy | hy
        · by_cases hxa : x.val=a
          · have hyu : y=u := by simpa [hxa] using hy
            subst y
            exact ⟨(G.mem_neighborFinset _ _).mpr
              ((hcut x.val u x.property hu).mpr (Or.inl ⟨hxa,rfl⟩)),hu⟩
          · simp [hxa] at hy
        · by_cases hxb : x.val=b
          · have hyv : y=v := by simpa [hxb] using hy
            subst y
            exact ⟨(G.mem_neighborFinset _ _).mpr
              ((hcut x.val v x.property hv).mpr (Or.inr ⟨hxb,rfl⟩)),hv⟩
          · simp [hxb] at hy
    have hcrosscard : (F.filter (fun y=>¬P y)).card=
        (if x.val=a then 1 else 0)+(if x.val=b then 1 else 0) := by
      rw [hcross]
      by_cases hab : a=b
      · subst b
        by_cases hxa : x.val=a <;> simp [hxa,huv]
      · by_cases hxa : x.val=a <;> by_cases hxb : x.val=b <;>
          simp_all
    have hdisj : Disjoint (F.filter P) (F.filter (fun y=>¬P y)) := by
      apply Finset.disjoint_left.mpr
      intro y hy hn
      exact (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hy).2
    have hunion : F.filter P ∪ F.filter (fun y=>¬P y)=F := by
      ext y
      simp only [Finset.mem_union,Finset.mem_filter]
      tauto
    calc
      _ = (F.filter P).card+(F.filter (fun y=>¬P y)).card := by
        rw [←H.card_neighborFinset_eq_degree,hcard,hcrosscard]
      _ = F.card := by rw [←Finset.card_union_of_disjoint hdisj,hunion]
      _ = 2 := by
        change (G.neighborFinset x.val).card=2
        rw [G.card_neighborFinset_eq_degree,hdeg]
  have hAB : H.Reachable A B := by
    by_cases hab : a=b
    · have hAB' : A=B := Subtype.ext hab
      simpa only [hAB'] using (show H.Reachable B B from SimpleGraph.Reachable.rfl)
    · have hda : H.degree A=1 := by
        have hh := hdegree A
        simp [A,hab] at hh
        omega
      apply Geometry.FiniteComplex.FiniteLinkGraph.reachable_of_only_two_odd H A B
      · rw [hda]
        decide
      · intro x hx
        by_cases hxa : x=A
        · exact Or.inl hxa
        by_cases hxb : x=B
        · exact Or.inr hxb
        have hxav : x.val≠a := fun he=>hxa (Subtype.ext he)
        have hxbv : x.val≠b := fun he=>hxb (Subtype.ext he)
        have hdx : H.degree x=2 := by simpa [hxav,hxbv] using hdegree x
        rw [hdx] at hx
        norm_num at hx
  have hHconn : H.Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable H).mpr
    refine ⟨A,?_⟩
    intro target
    let S : V→Prop := fun z=>¬P z ∨ ∃ hz : P z,H.Reachable A ⟨z,hz⟩
    have hA : S a := Or.inr ⟨ha,SimpleGraph.Reachable.rfl⟩
    have hstep {x y : V} (hx : S x) (hxy : G.Adj x y) : S y := by
      by_cases hy : P y
      · right
        refine ⟨hy,?_⟩
        rcases hx with hx | ⟨hx,hreach⟩
        · rcases (hcut y x hy hx).mp (G.adj_symm hxy) with hh | hh
          · have he : (⟨y,hy⟩ : {z // P z})=A := Subtype.ext hh.1
            simpa only [he] using (show H.Reachable A A from SimpleGraph.Reachable.rfl)
          · have he : (⟨y,hy⟩ : {z // P z})=B := Subtype.ext hh.1
            simpa only [he] using hAB
        · exact hreach.trans ((show H.Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy).reachable)
      · exact Or.inl hy
    have hwalk : ∀ {x y : V}, G.Walk x y→S x→S y := by
      intro x y p
      induction p with
      | nil => exact id
      | cons h p ih => exact fun hx=>ih (hstep hx h)
    obtain ⟨p⟩ := hconn.preconnected a target.val
    rcases hwalk p hA with hh | ⟨h,hreach⟩
    · exact False.elim (hh target.property)
    · exact hreach
  by_cases hab : a=b
  · have hda : H.degree A=0 := by
      have hh := hdegree A
      simp [A,hab] at hh
      omega
    have hall : ∀ x : {z // P z},x=A := by
      intro x
      by_contra hx
      have hh := Geometry.FiniteComplex.FiniteLinkMaxDegree.degree_pos_of_connected
        H hHconn A x (Ne.symm hx)
      omega
    refine ⟨[A],by simp,by simp,by simp [A],?_,?_,?_⟩
    · have he : A=B := Subtype.ext hab
      simp [he,B]
    · intro x
      simp [hall x]
    · intro x y
      rw [hall x,hall y]
      simp
  · have hABne : A≠B := fun he=>hab (congrArg Subtype.val he)
    have hda : H.degree A=1 := by
      have hh := hdegree A
      simp [A,hab] at hh
      omega
    have hdb : H.degree B=1 := by
      have hh := hdegree B
      simp [B,Ne.symm hab] at hh
      omega
    have hrest (x : {z // P z}) (hxa : x≠A) (hxb : x≠B) : H.degree x=2 := by
      have hxav : x.val≠a := fun he=>hxa (Subtype.ext he)
      have hxbv : x.val≠b := fun he=>hxb (Subtype.ext he)
      simpa [hxav,hxbv] using hdegree x
    obtain ⟨xs,hnd,hlen,hfirst,hlast,hall,hedges⟩ :=
      Geometry.FiniteComplex.FiniteLinkOrder.exists_ordered_path_of_endpoint_degrees H A B hABne
        hHconn hda hdb hrest
    refine ⟨xs,hnd,?_,hfirst,hlast,hall,hedges⟩
    intro he
    simp [he] at hlen

end LinkCut

namespace StrictVoronoiCover.ActualAngularCycle

open Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralPatchIncidence Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

def fanPrev (i : Fin C.cycle.length) : Fin C.cycle.length :=
  (finRotate C.cycle.length).symm i

/-- A complete physical outer fan.  `owners` contains no closing duplicate.
The one-element list is precisely the permitted zero-edge fan. -/
structure ActualOuterFan (i : Fin C.cycle.length) where
  owners : List (Fin D.B)
  nodup : owners.Nodup
  nonempty : owners≠[]
  first : owners.head?=some (C.support (C.fanPrev i)).owner
  last : owners.getLast?=some (C.support i).owner
  neighbor_iff : ∀ o,o∈owners ↔
    VoronoiAdjacent D.center (C.cycle.vertex i) (D.boundary.owner o)
  pair_ne : ∀ a b,(a,b)∈owners.zip owners.tail→a≠b
  pair_face : ∀ a b,(a,b)∈owners.zip owners.tail→
    ∃ f : D.Face,f.val={C.cycle.vertex i,D.boundary.owner a,D.boundary.owner b}
  face_complete : ∀ (f : D.Face) (a b : Fin D.B),a≠b→
    f.val={C.cycle.vertex i,D.boundary.owner a,D.boundary.owner b}→
    s(a,b)∈(owners.zip owners.tail).map (fun ab=>s(ab.1,ab.2))

@[simp] theorem next_fanPrev (i : Fin C.cycle.length) :
    finRotate C.cycle.length (C.fanPrev i)=i :=
  (finRotate C.cycle.length).apply_symm_apply i

@[simp] theorem fanPrev_next (i : Fin C.cycle.length) :
    C.fanPrev (finRotate C.cycle.length i)=i :=
  (finRotate C.cycle.length).symm_apply_apply i

theorem fanPrev_ne_next (i : Fin C.cycle.length) :
    C.fanPrev i≠finRotate C.cycle.length i := by
  intro he
  have hleft := C.cycle.edge_mem (C.fanPrev i)
  have hright := C.cycle.edge_mem i
  rw [C.next_fanPrev] at hleft
  apply (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).2 _ hleft
  simpa only [Prod.swap_prod_mk,he] using hright

theorem support_inside_ne_outside (i : Fin C.cycle.length) :
    (C.support i).inside≠(C.support i).outside := by
  intro he
  have ho : D.boundary.owner (C.support i).owner∈(C.support i).inside.val := by
    rw [he,(C.support i).outside_eq]
    simp
  exact ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) _).mp (C.support i).insideIII _ ho
    ((D.owner_iff _).mpr ⟨(C.support i).owner,rfl⟩)

/-- The second real face of a rim edge is its selected physical IIO
support.  This is uniqueness in the complete actual face family. -/
theorem cycle_outside_face_unique (i : Fin C.cycle.length)
    (f : D.Face) (hf : f∉(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D))
    (hi : C.cycle.vertex i∈f.val)
    (hn : C.cycle.vertex (finRotate C.cycle.length i)∈f.val) :
    f=(C.support i).outside := by
  rcases D.pair_faces_exhausted (C.support i).edge_ne
    (C.support i).inside (C.support i).outside (C.support_inside_ne_outside i)
    (by rw [(C.support i).inside_eq]; simp)
    (by rw [(C.support i).inside_eq]; simp)
    (by rw [(C.support i).outside_eq]; simp)
    (by rw [(C.support i).outside_eq]; simp) f hi hn with he | he
  · exact False.elim (hf (he.symm ▸ (C.support i).insideIII))
  · exact he

/-- A mixed face at a core vertex crosses the III boundary at one of its
two incident original rim edges.  The face and its boundary owner are
identified, not only their abstract graph roles. -/
theorem mixed_face_is_support (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    (i : Fin C.cycle.length) {a : Fin D.m} {o : Fin D.B}
    (ha : a∈D.interiorSites)
    (hva : VoronoiAdjacent D.center (C.cycle.vertex i) a)
    (f : D.Face) (hvf : C.cycle.vertex i∈f.val) (haf : a∈f.val)
    (hof : D.boundary.owner o∈f.val) :
    (a=C.cycle.vertex (C.fanPrev i) ∧ f=(C.support (C.fanPrev i)).outside ∧
      o=(C.support (C.fanPrev i)).owner) ∨
    (a=C.cycle.vertex (finRotate C.cycle.length i) ∧ f=(C.support i).outside ∧
      o=(C.support i).owner) := by
  classical
  have hv : C.cycle.vertex i∈D.interiorSites :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior i⟩
  have hfo : f∉(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) := by
    intro hf
    exact ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) f).mp hf _ hof ((D.owner_iff _).mpr ⟨o,rfl⟩)
  obtain ⟨g,hvg,hag,hg⟩ := C.actual_inner_edge_has_face hR hB hv ha hva
  have hgf : g≠f := fun he=>hfo (he ▸ hg)
  have hpair : pairFaces D.center D.interiorSites (C.cycle.vertex i) a={g} := by
    ext q
    simp only [Finset.mem_singleton]
    constructor
    · intro hq
      have hh := mem_pairFaces.mp hq
      rcases D.pair_faces_exhausted hva.1 g f hgf hvg hag hvf haf
          q hh.2.1 hh.2.2 with he | he
      · exact he
      · exact False.elim (hfo (he ▸ (D.mem_IIIfaces_iff_subset q).mpr hh.1))
    · intro he
      subst q
      exact mem_pairFaces.mpr ⟨(D.mem_IIIfaces_iff_subset g).mp hg,hvg,hag⟩
  have hrim := rim_of_pair_card_one D.normalizedCover hva.1
    (by rw [hpair]; simp)
  have hboundary :
      (C.cycle.vertex i,a)∈C.cycle.edges ∨ (a,C.cycle.vertex i)∈C.cycle.edges := by
    have hrim' : (C.cycle.vertex i,a)∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D) ∨
        (a,C.cycle.vertex i)∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D) := by
      simpa only [D.III_boundary_eq_rim] using hrim
    have hsub : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D) ⊆ C.cycle.edges :=
      (C.inner_patch_complete hR hB).subset
    exact hrim'.imp (fun h => hsub h) (fun h => hsub h)
  have howner {j : Fin C.cycle.length} (he : f=(C.support j).outside) :
      o=(C.support j).owner := by
    have ho := hof
    rw [he,(C.support j).outside_eq] at ho
    simp only [Finset.mem_insert,Finset.mem_singleton] at ho
    rcases ho with ho | ho | ho
    · exact False.elim (C.vertex_is_interior j
        (ho ▸ ((D.owner_iff _).mpr ⟨o,rfl⟩)))
    · exact False.elim (C.vertex_is_interior (finRotate C.cycle.length j)
        (ho ▸ ((D.owner_iff _).mpr ⟨o,rfl⟩)))
    · exact D.owner_injective ho
  rcases hboundary with hforward | hback
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hforward
    have hji : j=i := C.cycle.vertex_injective (congrArg Prod.fst hj)
    subst j
    have han : a=C.cycle.vertex (finRotate C.cycle.length i) :=
      (congrArg Prod.snd hj).symm
    have he := C.cycle_outside_face_unique i f hfo hvf (by simpa only [←han] using haf)
    exact Or.inr ⟨han,he,howner he⟩
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hback
    have hnext : finRotate C.cycle.length j=i :=
      C.cycle.vertex_injective (congrArg Prod.snd hj)
    have hji : j=C.fanPrev i := by
      apply (finRotate C.cycle.length).injective
      simpa only [C.next_fanPrev] using hnext
    have hap : a=C.cycle.vertex (C.fanPrev i) := by
      simpa only [hji] using (congrArg Prod.fst hj).symm
    have he := C.cycle_outside_face_unique (C.fanPrev i) f hfo
      (by simpa only [←hap] using haf) (by simpa only [C.next_fanPrev] using hvf)
    exact Or.inl ⟨hap,he,howner he⟩

def fanLeftInner (i : Fin C.cycle.length) : Neighbor D.center (C.cycle.vertex i) :=
  ⟨C.cycle.vertex (C.fanPrev i),by
    have hh := (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_actual_edge D) _ (C.cycle.edge_mem (C.fanPrev i))
    rw [C.next_fanPrev] at hh
    exact (siteGraph D.center).adj_symm hh⟩

def fanRightInner (i : Fin C.cycle.length) : Neighbor D.center (C.cycle.vertex i) :=
  ⟨C.cycle.vertex (finRotate C.cycle.length i),
    (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_actual_edge D) _ (C.cycle.edge_mem i)⟩

theorem support_owner_adjacent_left (i : Fin C.cycle.length) :
    VoronoiAdjacent D.center (C.cycle.vertex i)
      (D.boundary.owner (C.support i).owner) := by
  refine ⟨?_,D.witness (C.support i).outside,?_,?_⟩
  · intro he
    exact C.vertex_is_interior i (he.symm ▸ ((D.owner_iff _).mpr ⟨(C.support i).owner,rfl⟩))
  · apply D.witness_nearest
    rw [(C.support i).outside_eq]
    simp
  · apply D.witness_nearest
    rw [(C.support i).outside_eq]
    simp

theorem support_owner_adjacent_right (i : Fin C.cycle.length) :
    VoronoiAdjacent D.center (C.cycle.vertex (finRotate C.cycle.length i))
      (D.boundary.owner (C.support i).owner) := by
  refine ⟨?_,D.witness (C.support i).outside,?_,?_⟩
  · intro he
    exact C.vertex_is_interior (finRotate C.cycle.length i)
      (he.symm ▸ ((D.owner_iff _).mpr ⟨(C.support i).owner,rfl⟩))
  · apply D.witness_nearest
    rw [(C.support i).outside_eq]
    simp
  · apply D.witness_nearest
    rw [(C.support i).outside_eq]
    simp

def fanLeftGuard (i : Fin C.cycle.length) : Neighbor D.center (C.cycle.vertex i) :=
  ⟨D.boundary.owner (C.support (C.fanPrev i)).owner,by
    simpa only [C.next_fanPrev] using C.support_owner_adjacent_right (C.fanPrev i)⟩

def fanRightGuard (i : Fin C.cycle.length) : Neighbor D.center (C.cycle.vertex i) :=
  ⟨D.boundary.owner (C.support i).owner,C.support_owner_adjacent_left i⟩

/-- Exact crossing-edge identity in the full physical link. -/
theorem fan_link_cut (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) (i : Fin C.cycle.length)
    (x y : Neighbor D.center (C.cycle.vertex i))
    (hx : x.val∈D.boundaryOwners) (hy : y.val∉D.boundaryOwners) :
    (activeLink D.center (C.cycle.vertex i)).Adj x y ↔
      (x=C.fanLeftGuard i ∧ y=C.fanLeftInner i) ∨
      (x=C.fanRightGuard i ∧ y=C.fanRightInner i) := by
  constructor
  · intro hxy
    obtain ⟨hne,f,hvf,hxf,hyf⟩ := (activeLink_adj_iff x y).mp hxy
    obtain ⟨o,ho⟩ := (D.owner_iff x.val).mp hx
    rcases C.mixed_face_is_support hR hB i (o := o)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hy⟩) y.property
      f hvf hyf (by simpa only [ho] using hxf) with hh | hh
    · exact Or.inl ⟨Subtype.ext (ho.symm.trans (congrArg D.boundary.owner hh.2.2)),
        Subtype.ext hh.1⟩
    · exact Or.inr ⟨Subtype.ext (ho.symm.trans (congrArg D.boundary.owner hh.2.2)),
        Subtype.ext hh.1⟩
  · intro hh
    have hne : x≠y := by
      intro he
      exact hy (by simpa only [he] using hx)
    apply (activeLink_adj_iff x y).mpr
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨hne,(C.support (C.fanPrev i)).outside,?_,?_,?_⟩
      all_goals rw [(C.support (C.fanPrev i)).outside_eq]; simp [fanLeftGuard,fanLeftInner,C.next_fanPrev]
    · refine ⟨hne,(C.support i).outside,?_,?_,?_⟩
      all_goals rw [(C.support i).outside_eq]; simp [fanRightGuard,fanRightInner]

/-- Existence of the complete outer fan is proved from the original strict
cover.  In particular no `ActualOuterFan` datum is requested from the
geometric classification caller. -/
theorem actual_outer_fan_exists (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) (i : Fin C.cycle.length) :
    Nonempty (C.ActualOuterFan i) := by
  classical
  let P : Neighbor D.center (C.cycle.vertex i)→Prop :=
    fun x=>x.val∈D.boundaryOwners
  let Y := {x : Neighbor D.center (C.cycle.vertex i) // P x}
  have hleft : P (C.fanLeftGuard i) :=
    (D.owner_iff _).mpr ⟨(C.support (C.fanPrev i)).owner,rfl⟩
  have hright : P (C.fanRightGuard i) :=
    (D.owner_iff _).mpr ⟨(C.support i).owner,rfl⟩
  have hlin : ¬P (C.fanLeftInner i) := C.vertex_is_interior (C.fanPrev i)
  have hrin : ¬P (C.fanRightInner i) := C.vertex_is_interior (finRotate C.cycle.length i)
  have hinnerne : C.fanLeftInner i≠C.fanRightInner i := by
    intro he
    exact C.fanPrev_ne_next i
      (C.cycle.vertex_injective (congrArg Subtype.val he))
  let L : Y := ⟨C.fanLeftGuard i,hleft⟩
  let Q : Y := ⟨C.fanRightGuard i,hright⟩
  obtain ⟨xs,hnd,hne,hfirst,hlast,hall,hedges⟩ :=
    DiskCovering.N21.Lower.Classification.LinkCut.ordered_complement (activeLink D.center (C.cycle.vertex i))
      (activeLink_connected D.normalizedCover (C.vertex_is_interior i))
      (activeLink_degree_two D.normalizedCover (C.vertex_is_interior i))
      P (C.fanLeftGuard i) (C.fanRightGuard i) (C.fanLeftInner i) (C.fanRightInner i)
      hleft hright hlin hrin hinnerne (C.fan_link_cut hR hB i)
  let owner : Y→Fin D.B := fun x=>Classical.choose ((D.owner_iff x.val.val).mp x.property)
  have owner_spec (x : Y) : D.boundary.owner (owner x)=x.val.val :=
    Classical.choose_spec ((D.owner_iff x.val.val).mp x.property)
  have owner_injective : Function.Injective owner := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact (owner_spec x).symm.trans ((congrArg D.boundary.owner he).trans (owner_spec y))
  have owner_left : owner L=(C.support (C.fanPrev i)).owner := by
    apply D.owner_injective
    exact owner_spec L
  have owner_right : owner Q=(C.support i).owner := by
    apply D.owner_injective
    exact owner_spec Q
  have hpairs_all : ∀ ys : List Y,(ys.map owner).zip (ys.map owner).tail=
      (ys.zip ys.tail).map (fun xy=>(owner xy.1,owner xy.2)) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      cases ys with
      | nil => rfl
      | cons y ys => simpa using congrArg (List.cons (owner x,owner y)) ih
  have hpairs := hpairs_all xs
  have hmapnd : ∀ ys : List Y,ys.Nodup→(ys.map owner).Nodup := by
    intro ys
    induction ys with
    | nil => simp
    | cons x ys ih =>
      intro h
      have hh := List.nodup_cons.mp h
      apply List.nodup_cons.mpr
      refine ⟨?_,ih hh.2⟩
      intro hx
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
      have hyx := owner_injective he
      exact hh.1 (hyx ▸ hy)
  have hlink {x y : Y} (hxy : (x,y)∈xs.zip xs.tail) :
      (activeLink D.center (C.cycle.vertex i)).Adj x.val y.val :=
    (hedges x y).mpr (List.mem_map.mpr ⟨(x,y),hxy,rfl⟩)
  have hpairlift {a b : Fin D.B} (hab : (a,b)∈(xs.map owner).zip (xs.map owner).tail) :
      ∃ x y : Y,(x,y)∈xs.zip xs.tail ∧ owner x=a ∧ owner y=b := by
    rw [hpairs] at hab
    obtain ⟨⟨x,y⟩,hxy,he⟩ := List.mem_map.mp hab
    exact ⟨x,y,hxy,congrArg Prod.fst he,congrArg Prod.snd he⟩
  have hsite_ne (o : Fin D.B) : C.cycle.vertex i≠D.boundary.owner o := by
    intro he
    exact C.vertex_is_interior i (he.symm ▸ ((D.owner_iff _).mpr ⟨o,rfl⟩))
  refine ⟨{
    owners := xs.map owner
    nodup := hmapnd xs hnd
    nonempty := by simpa using hne
    first := ?_
    last := ?_
    neighbor_iff := ?_
    pair_ne := ?_
    pair_face := ?_
    face_complete := ?_ }⟩
  · have hf : xs.head?=some L := hfirst
    simp [List.head?_map,hf,owner_left]
  · have hl : xs.getLast?=some Q := hlast
    simp [List.getLast?_map,hl,owner_right]
  · intro o
    constructor
    · intro ho
      obtain ⟨x,hx,he⟩ := List.mem_map.mp ho
      have hs : D.boundary.owner o=x.val.val := by simpa only [he] using owner_spec x
      simpa only [hs] using x.val.property
    · intro ho
      let x : Y := ⟨⟨D.boundary.owner o,ho⟩,(D.owner_iff _).mpr ⟨o,rfl⟩⟩
      have hx : owner x=o := D.owner_injective (owner_spec x)
      exact List.mem_map.mpr ⟨x,hall x,hx⟩
  · intro a b hab
    obtain ⟨x,y,hxy,hxa,hyb⟩ := hpairlift hab
    intro he
    have howner : owner x=owner y := hxa.trans (he.trans hyb.symm)
    have hxyEq := owner_injective howner
    exact (hlink hxy).ne (congrArg Subtype.val hxyEq)
  · intro a b hab
    obtain ⟨x,y,hxy,hxa,hyb⟩ := hpairlift hab
    obtain ⟨hne,f,hvf,hxf,hyf⟩ := (activeLink_adj_iff x.val y.val).mp (hlink hxy)
    have hsites : x.val.val≠y.val.val := fun he=>hne (Subtype.ext he)
    have hf := DiskCovering.N21.Lower.Classification.ActualFace.eq_three_members f x.val.property.1 y.val.property.1
      hsites hvf hxf hyf
    have hxs : x.val.val=D.boundary.owner a := by rw [←owner_spec x,hxa]
    have hys : y.val.val=D.boundary.owner b := by rw [←owner_spec y,hyb]
    exact ⟨f,by simpa only [hxs,hys] using hf⟩
  · intro f a b hab hf
    have hfa : D.boundary.owner a∈f.val := by rw [hf]; simp
    have hfb : D.boundary.owner b∈f.val := by rw [hf]; simp
    have hfv : C.cycle.vertex i∈f.val := by rw [hf]; simp
    let x : Y := ⟨⟨D.boundary.owner a,⟨hsite_ne a,D.witness f,
      D.witness_nearest f hfv,D.witness_nearest f hfa⟩⟩,(D.owner_iff _).mpr ⟨a,rfl⟩⟩
    let y : Y := ⟨⟨D.boundary.owner b,⟨hsite_ne b,D.witness f,
      D.witness_nearest f hfv,D.witness_nearest f hfb⟩⟩,(D.owner_iff _).mpr ⟨b,rfl⟩⟩
    have hx : owner x=a := D.owner_injective (owner_spec x)
    have hy : owner y=b := D.owner_injective (owner_spec y)
    have hxy : (activeLink D.center (C.cycle.vertex i)).Adj x.val y.val := by
      apply (activeLink_adj_iff x.val y.val).mpr
      refine ⟨?_,f,hfv,hfa,hfb⟩
      intro he
      exact hab (D.owner_injective (congrArg Subtype.val he))
    obtain ⟨⟨u,v⟩,huv,he⟩ := List.mem_map.mp ((hedges x y).mp hxy)
    have hmapped : s(owner u,owner v)=s(a,b) := by
      have hh := congrArg (Sym2.map owner) he
      change s(owner u,owner v)=s(owner x,owner y) at hh
      simpa only [hx,hy] using hh
    apply List.mem_map.mpr
    refine ⟨(owner u,owner v),?_,hmapped⟩
    rw [hpairs]
    exact List.mem_map.mpr ⟨(u,v),huv,rfl⟩

/-- The canonical choice is made only after actual existence, with every
source face and original owner label retained by the proved record. -/
def actualOuterFan (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) (i : Fin C.cycle.length) : C.ActualOuterFan i :=
  Classical.choice (C.actual_outer_fan_exists hR hB i)

end StrictVoronoiCover.ActualAngularCycle

end
end DiskCovering.N21.Lower.Classification
