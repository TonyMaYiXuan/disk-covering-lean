module

public import DiskCovering.N20.Lower.Classification.NormalForms.ActualCaps
public import DiskCovering.N20.Lower.Classification.NormalForms.MixedChain
public import DiskCovering.N20.Lower.Classification.NormalForms.MixedWord

@[expose] public section

/-! Exact F₂ boundaries of the original outer caps.  Every local chain is
computed on the original actual edge subtype.  Replacing each BBI root
chord by its complete short owner path gives a closed outer chain. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.ActualCaps
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} {D : Data R}

def outerRing (hRU : R ≤ radiusUpper) : ActualRing D.prepared.toPreparedCover where
  n := D.cycle.count
  three_le := by have := D.owners_lower; omega
  vertex := D.cycle.owner
  injective := D.cycle.owner_injective
  adjacent := by
    intro i
    have h := (D.boundaryModel hRU).boundary_step_edge i
    have he : D.cycle.next i=finRotate D.cycle.count i :=
      (D.boundaryModel hRU).next_eq_finRotate i
    change VoronoiAdjacent D.prepared.center (D.cycle.owner i) (D.cycle.owner (D.cycle.next i)) at h
    rw [he] at h
    exact h

theorem outerRing_edge_val (hRU : R ≤ radiusUpper) (i : Fin D.cycle.count) :
    ((outerRing (D:=D) hRU).edge i).val=
      s(D.cycle.owner i,D.cycle.owner (D.cycle.next i)) := by
  have he : D.cycle.next i=finRotate D.cycle.count i := (D.boundaryModel hRU).next_eq_finRotate i
  change s(D.cycle.owner i,D.cycle.owner (finRotate D.cycle.count i))=_
  rw [←he]

def faceBoundary (S : Finset (ActualFace D.prepared.center)) :
    ActualEdge D.prepared.center → ZMod 2 := ∑ f ∈ S,actualEdgeFaceBoundary f

theorem faceBoundary_closed (S : Finset (ActualFace D.prepared.center)) :
    (incidence (@actualEdgeSrc D.prepared.m D.prepared.center)
      (@actualEdgeDst D.prepared.m D.prepared.center)).mulVecLin (faceBoundary S)=0 := by
  unfold faceBoundary
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro f hf
  exact actualFaceBoundary_closed D.prepared.general_position.no_three f

def deltaEdge (e : ActualEdge D.prepared.center) :
    ActualEdge D.prepared.center → ZMod 2 := fun d => if e=d then 1 else 0

namespace ShortRoot
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {f : BBIFace D} (s : ShortRoot f)

def rootEdge : ActualEdge D.prepared.center :=
  ⟨s(arcSite s.start 0,arcSite s.start s.span),by
    exact (SimpleGraph.mem_edgeSet (G := DiskCovering.N20.Lower.Classification.SupportedCycle.actualLinkSkeleton D.prepared.center)).2
      s.root_adjacency⟩

theorem rootEdge_val : s.rootEdge.val=s(D.cycle.owner s.start,D.cycle.owner s.finish) := by
  change s(arcSite s.start 0,arcSite s.start s.span)=_
  simp only [arcSite,arcIndex_zero,s.arc_finish]

def path (hRU : R ≤ radiusUpper) : ActualEdge D.prepared.center → ZMod 2 :=
  ∑ t : Fin s.span,deltaEdge ((outerRing (D:=D) hRU).edge (arcIndex s.start t.val))

theorem path_apply (hRU : R ≤ radiusUpper) (e : ActualEdge D.prepared.center) :
    s.path hRU e=∑ t : Fin s.span,
      if (outerRing (D:=D) hRU).edge (arcIndex s.start t.val)=e then 1 else 0 := by
  simp only [path,Finset.sum_apply,deltaEdge]

theorem ring_path_edge (hRU : R ≤ radiusUpper) (hspan : 2 ≤ s.span) (i : Fin s.span) :
    (s.ring hRU hspan).edge i.castSucc=
      (outerRing (D:=D) hRU).edge (arcIndex s.start i.val) := by
  apply Subtype.ext
  rw [outerRing_edge_val]
  have hn : (finRotate (s.span+1) i.castSucc).val=i.val+1 := by
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    apply Nat.mod_eq_of_lt
    change i.val+1 < s.span+1
    exact Nat.succ_lt_succ i.isLt
  change s(arcSite s.start i.val,arcSite s.start (finRotate (s.span+1) i.castSucc).val)=_
  rw [hn]
  simp only [arcSite,arcIndex_step]

theorem ring_last_edge (hRU : R ≤ radiusUpper) (hspan : 2 ≤ s.span) :
    (s.ring hRU hspan).edge (Fin.last s.span)=s.rootEdge := by
  apply Subtype.ext
  have hn : (finRotate (s.span+1) (Fin.last s.span)).val=0 := by
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    simp
  change s(arcSite s.start s.span,arcSite s.start
      (finRotate (s.span+1) (Fin.last s.span)).val)=s(arcSite s.start 0,arcSite s.start s.span)
  rw [hn]
  exact Sym2.eq_swap

/-- The complete local filling has precisely the short outer path and
its original root chord as boundary. The span-one case has empty filling
and cancels its two copies of the same true boundary edge. -/
theorem cap_boundary (hRU : R ≤ radiusUpper) :
    faceBoundary (s.capFaces hRU)=s.path hRU+deltaEdge s.rootEdge := by
  classical
  funext e
  simp only [faceBoundary,Finset.sum_apply,Pi.add_apply]
  by_cases hspan : 2 ≤ s.span
  · simp only [capFaces,dite_eq_left hspan]
    rw [(s.ring hRU hspan).boundary_apply,SupportedCycle.ActualRing.chain]
    change (∑ i : Fin (s.span+1),if (s.ring hRU hspan).edge i=e then (1 : ZMod 2) else 0)=_
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin s.span,if (s.ring hRU hspan).edge i.castSucc=e then (1 : ZMod 2) else 0)+
      (if (s.ring hRU hspan).edge (Fin.last s.span)=e then 1 else 0)=_
    simp only [s.ring_path_edge,s.ring_last_edge,s.path_apply,deltaEdge]
  · have hs : s.span=1 := by have := s.span_pos; omega
    have heq : (outerRing (D:=D) hRU).edge s.start=s.rootEdge := by
      apply Subtype.ext
      rw [outerRing_edge_val,s.rootEdge_val]
      have hn : D.cycle.next s.start=s.finish := by
        apply Fin.ext
        change (s.start.val+1)%D.cycle.count=s.finish.val
        simpa only [hs] using s.finish_eq.symm
      rw [hn]
    simp only [capFaces,dite_eq_right hspan,Finset.sum_empty,s.path_apply]
    rw [hs]
    simp only [Fin.sum_univ_one,Fin.val_zero,arcIndex_zero,heq,deltaEdge]
    exact (DiskCovering.N20.Lower.Classification.NormalForms.InnerEdgeClosure.add_self_two _).symm

theorem path_nonzero_support (hRU : R ≤ radiusUpper) (e : ActualEdge D.prepared.center)
    (he : s.path hRU e≠0) : ∃ i : Fin D.cycle.count,(outerRing (D:=D) hRU).edge i=e := by
  by_contra hn
  apply he
  rw [s.path_apply]
  apply Finset.sum_eq_zero
  intro t _
  exact ite_eq_right (fun ht => hn ⟨arcIndex s.start t.val,ht⟩)

theorem rootEdge_outer {v : Fin D.prepared.m} (hv : v ∈ s.rootEdge.val) :
    v ∈ unitBoundaryCells D.prepared.center := by
  rw [s.rootEdge_val,Sym2.mem_iff] at hv
  rcases hv with hv | hv
  · exact (D.cycle.owner_range v).2 ⟨s.start,hv.symm⟩
  · exact (D.cycle.owner_range v).2 ⟨s.finish,hv.symm⟩

theorem rootEdge_incident : s.rootEdge.val ∈ f.val.linkTriangle.edges := by
  rw [s.rootEdge_val,f.val.linkTriangle_edge]
  refine ⟨?_,?_,?_⟩
  · have h := s.root_adjacency.1
    simpa only [arcSite,arcIndex_zero,s.arc_finish] using h
  · rw [s.face_eq]; simp
  · rw [s.face_eq]; simp

theorem outer_member {v : Fin D.prepared.m}
    (hv : v ∈ f.val.val) (ho : v ∈ unitBoundaryCells D.prepared.center) :
    v=D.cycle.owner s.start ∨ v=D.cycle.owner s.finish := by
  rw [s.face_eq] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with hv | hv | hv
  · exact Or.inl hv
  · exact Or.inr hv
  · exact False.elim (s.inner_not_outer (hv ▸ ho))

theorem rootEdge_eq_of_outer_edge (e : ActualEdge D.prepared.center)
    (ha : actualEdgeSrc e ∈ unitBoundaryCells D.prepared.center)
    (hb : actualEdgeDst e ∈ unitBoundaryCells D.prepared.center)
    (he : e.val ∈ f.val.linkTriangle.edges) : s.rootEdge=e := by
  have hp := (f.val.linkTriangle_edge (actualEdgeSrc e) (actualEdgeDst e)).1
    (by simpa only [actualEdge_endpoints] using he)
  have hsrc := s.outer_member hp.2.1 ha
  have hdst := s.outer_member hp.2.2 hb
  apply Subtype.ext
  rw [s.rootEdge_val,←actualEdge_endpoints e]
  rcases hsrc with hsrc | hsrc <;> rcases hdst with hdst | hdst
  · exact False.elim (hp.1 (hsrc.trans hdst.symm))
  · rw [hsrc,hdst]
  · rw [hsrc,hdst]
    exact Sym2.eq_swap
  · exact False.elim (hp.1 (hsrc.trans hdst.symm))

theorem boundary_eq_root_on_outer (e : ActualEdge D.prepared.center)
    (ha : actualEdgeSrc e ∈ unitBoundaryCells D.prepared.center)
    (hb : actualEdgeDst e ∈ unitBoundaryCells D.prepared.center) :
    actualEdgeFaceBoundary f.val e=deltaEdge s.rootEdge e := by
  have he : e.val ∈ f.val.linkTriangle.edges ↔ s.rootEdge=e := by
    constructor
    · exact s.rootEdge_eq_of_outer_edge e ha hb
    · intro h
      simpa only [←h] using s.rootEdge_incident
  simp only [actualEdgeFaceBoundary,deltaEdge,he]

theorem path_at_owner (E : GuardedCycle D) (hRU : R ≤ radiusUpper)
    (hs : s=shortRoot E hRU f) (i : Fin D.cycle.count) :
    s.path hRU ((outerRing (D:=D) hRU).edge i)=
      if i.val ∈ (record E hRU f).steps then 1 else 0 := by
  classical
  subst s
  let s := shortRoot E hRU f
  rw [s.path_apply]
  have hinj : Function.Injective (fun t : Fin s.span => arcIndex s.start t.val) := by
    intro a b he
    apply Fin.ext
    let p := s.start.val
    have hp : p < D.cycle.count := s.start.isLt
    have ha := a.isLt
    have hb := b.isLt
    have hs := s.span_le_three
    have hl := D.owners_lower
    have hu := D.owners_upper
    have heq := congrArg Fin.val he
    change (p+a.val)%D.cycle.count=(p+b.val)%D.cycle.count at heq
    have hcases : D.cycle.count=12 ∨ D.cycle.count=13 ∨ D.cycle.count=14 := by omega
    rcases hcases with hc | hc | hc
    all_goals
      rw [hc] at hp heq
      omega
  by_cases hi : i.val ∈ (record E hRU f).steps
  · rw [ite_eq_left hi]
    obtain ⟨t,ht⟩ := (mem_record_steps E hRU f i).1 hi
    have hsingle : (∑ u : Fin s.span,
        if (outerRing (D:=D) hRU).edge (arcIndex s.start u.val)=
          (outerRing (D:=D) hRU).edge i then (1 : ZMod 2) else 0)=
        if (outerRing (D:=D) hRU).edge (arcIndex s.start t.val)=
          (outerRing (D:=D) hRU).edge i then 1 else 0 := by
      apply Finset.sum_eq_single t
      · intro u _ hut
        have hn : (outerRing (D:=D) hRU).edge (arcIndex s.start u.val) ≠
            (outerRing (D:=D) hRU).edge i := by
          intro he
          exact hut (hinj (((outerRing (D:=D) hRU).edge_injective he).trans ht.symm))
        simp [hn]
      · simp
    rw [hsingle]
    change arcIndex s.start t.val=i at ht
    simp only [ht,eq_self,ite_true]
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro t _
    have hn : (outerRing (D:=D) hRU).edge (arcIndex s.start t.val) ≠
        (outerRing (D:=D) hRU).edge i := by
      intro he
      exact hi ((mem_record_steps E hRU f i).2
        ⟨t,(outerRing (D:=D) hRU).edge_injective he⟩)
    exact ite_eq_right hn

end ShortRoot

/-- All actual faces with at least one inner site. -/
def nonOuterCoefficient (f : ActualFace D.prepared.center) : ZMod 2 :=
  if ∃ v ∈ f.val,v ∉ unitBoundaryCells D.prepared.center then 1 else 0

theorem nonOuterCoefficient_of_inner {f : ActualFace D.prepared.center}
    {v : Fin D.prepared.m} (hv : v ∈ f.val) (hi : v ∉ unitBoundaryCells D.prepared.center) :
    nonOuterCoefficient f=1 := ite_eq_left ⟨v,hv,hi⟩

theorem nonOuterCoefficient_of_all_outer {f : ActualFace D.prepared.center}
    (hf : ∀ v ∈ f.val,v ∈ unitBoundaryCells D.prepared.center) :
    nonOuterCoefficient f=0 := by
  apply ite_eq_right
  rintro ⟨v,hv,hi⟩
  exact hi (hf v hv)

theorem nonOuterCoefficient_bbi (f : BBIFace D) : nonOuterCoefficient f.val=1 := by
  obtain ⟨i,j,v,hij,hv,hf⟩ := f.property
  apply nonOuterCoefficient_of_inner (v:=v) _ hv
  rw [hf]
  simp

theorem bbi_of_outer_pair_inner (f : ActualFace D.prepared.center)
    (a b v : Fin D.prepared.m) (hab : a≠b)
    (ha : a ∈ unitBoundaryCells D.prepared.center)
    (hb : b ∈ unitBoundaryCells D.prepared.center)
    (hv : v ∉ unitBoundaryCells D.prepared.center)
    (haf : a ∈ f.val) (hbf : b ∈ f.val) (hvf : v ∈ f.val) : BBI f := by
  obtain ⟨i,hi⟩ := (D.cycle.owner_range a).1 ha
  obtain ⟨j,hj⟩ := (D.cycle.owner_range b).1 hb
  refine ⟨i,j,v,?_,hv,?_⟩
  · intro h
    exact hab (hi.symm.trans ((congrArg D.cycle.owner h).trans hj))
  · rw [hi,hj]
    exact DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.face_eq_three f a b v hab
      (fun h => hv (h ▸ ha)) (fun h => hv (h ▸ hb)) haf hbf hvf

theorem sum_bbi (g : ActualFace D.prepared.center → ZMod 2) :
    (∑ f : BBIFace D,g f.val)=
      ∑ f : ActualFace D.prepared.center,if BBI f then g f else 0 := by
  classical
  rw [←Finset.sum_filter]
  apply Finset.sum_bij (fun f _ => f.val)
  · intro f _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.property⟩
  · intro f _ g _ he
    exact Subtype.ext he
  · intro f hf
    exact ⟨⟨f,(Finset.mem_filter.mp hf).2⟩,Finset.mem_univ _,rfl⟩
  · intro f _
    rfl

theorem actual_total_boundary (hRU : R ≤ radiusUpper) :
    DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary (fun _ : ActualFace D.prepared.center => (1 : ZMod 2))=
      (outerRing (D:=D) hRU).chain := by
  classical
  funext e
  let M := D.boundaryModel hRU
  have hc := M.actualLink_pair_incidence D.prepared.general_position.no_three
    D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
    (actualEdgeSrc e) (actualEdgeDst e) (actualEdge_adj e)
  rw [actualEdge_endpoints] at hc
  have hboundary : ({actualEdgeSrc e,actualEdgeDst e} : Finset (Fin D.prepared.m)) ∈ M.boundaryEdges ↔
      ∃ i,(outerRing (D:=D) hRU).edge i=e := by
    constructor
    · intro he
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
      refine ⟨i,Subtype.ext ?_⟩
      rw [outerRing_edge_val hRU i]
      apply Geometry.UnitDiskVoronoi.sym2SiteSet_injective
      rw [←actualEdge_endpoints e]
      change ({D.cycle.owner i,D.cycle.owner (D.cycle.next i)} : Finset _)={actualEdgeSrc e,actualEdgeDst e} at hi
      simpa only [Sym2.toFinset_mk_eq] using hi
    · rintro ⟨i,hi⟩
      refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
      have he := congrArg (fun d : ActualEdge D.prepared.center => d.val.toFinset) hi
      rw [outerRing_edge_val hRU i,←actualEdge_endpoints e] at he
      change ({D.cycle.owner i,D.cycle.owner (D.cycle.next i)} : Finset _)={actualEdgeSrc e,actualEdgeDst e}
      simpa only [Sym2.toFinset_mk_eq] using he
  have hsum : DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary (fun _ : ActualFace D.prepared.center => (1 : ZMod 2)) e=
      ((Finset.univ.filter (fun f : ActualFace D.prepared.center => e.val ∈ f.linkTriangle.edges)).card : ZMod 2) := by
    simp only [DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary,Finset.sum_apply,one_smul,actualEdgeFaceBoundary]
    rw [←Finset.sum_filter]
    simp
  rw [hsum,hc,(outerRing (D:=D) hRU).chain_apply]
  simp only [←hboundary]
  split_ifs <;> decide +kernel

theorem nonOuter_boundary_inner_zero (hRU : R ≤ radiusUpper)
    (e : ActualEdge D.prepared.center) (v : Fin D.prepared.m)
    (hv : v ∈ e.val) (hi : v ∉ unitBoundaryCells D.prepared.center) :
    DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary (@nonOuterCoefficient R D) e=0 := by
  classical
  have hnon : ¬∃ i,(outerRing (D:=D) hRU).edge i=e := by
    rintro ⟨i,he⟩
    rw [←he,outerRing_edge_val hRU i,Sym2.mem_iff] at hv
    rcases hv with hv | hv
    · exact hi ((D.cycle.owner_range v).2 ⟨i,hv.symm⟩)
    · exact hi ((D.cycle.owner_range v).2 ⟨D.cycle.next i,hv.symm⟩)
  have heq : DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary (@nonOuterCoefficient R D) e=
      DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary (fun _ : ActualFace D.prepared.center => (1 : ZMod 2)) e := by
    simp only [DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro f _
    by_cases he : e.val ∈ f.linkTriangle.edges
    · have hp := (f.linkTriangle_edge (actualEdgeSrc e) (actualEdgeDst e)).1
        (by simpa only [actualEdge_endpoints] using he)
      have hvf : v ∈ f.val := by
        rcases (actualEdge_mem e v).2 hv with rfl | rfl
        · exact hp.2.1
        · exact hp.2.2
      rw [nonOuterCoefficient_of_inner hvf hi]
    · simp [actualEdgeFaceBoundary,he]
  rw [heq,actual_total_boundary hRU,(outerRing (D:=D) hRU).chain_apply,ite_eq_right hnon]

theorem nonOuter_boundary_roots (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary (@nonOuterCoefficient R D)=
      ∑ f : BBIFace D,deltaEdge (shortRoot E hRU f).rootEdge := by
  classical
  funext e
  by_cases ha : actualEdgeSrc e ∈ unitBoundaryCells D.prepared.center
  · by_cases hb : actualEdgeDst e ∈ unitBoundaryCells D.prepared.center
    · have hreduce : DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary (@nonOuterCoefficient R D) e=
          ∑ f : BBIFace D,actualEdgeFaceBoundary f.val e := by
        rw [sum_bbi (D := D) (fun f => actualEdgeFaceBoundary f e)]
        simp only [DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro f _
        by_cases hf : BBI f
        · rw [ite_eq_left hf,nonOuterCoefficient_bbi (⟨f,hf⟩ : BBIFace D),one_mul]
        · rw [ite_eq_right hf]
          by_cases he : e.val ∈ f.linkTriangle.edges
          · have hp := (f.linkTriangle_edge (actualEdgeSrc e) (actualEdgeDst e)).1
              (by simpa only [actualEdge_endpoints] using he)
            have hn : ¬∃ v ∈ f.val,v ∉ unitBoundaryCells D.prepared.center := by
              rintro ⟨v,hv,hvi⟩
              exact hf (bbi_of_outer_pair_inner f _ _ v hp.1 ha hb hvi hp.2.1 hp.2.2 hv)
            simp [nonOuterCoefficient,hn]
          · simp [actualEdgeFaceBoundary,he]
      rw [hreduce]
      simp only [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro f _
      exact (shortRoot E hRU f).boundary_eq_root_on_outer e ha hb
    · rw [nonOuter_boundary_inner_zero hRU e (actualEdgeDst e)
        ((actualEdge_mem e _).1 (Or.inr rfl)) hb]
      simp only [Finset.sum_apply]
      symm
      apply Finset.sum_eq_zero
      intro f _
      apply ite_eq_right
      intro he
      exact hb ((shortRoot E hRU f).rootEdge_outer
        (by rw [he]; exact (actualEdge_mem e _).1 (Or.inr rfl)))
  · rw [nonOuter_boundary_inner_zero hRU e (actualEdgeSrc e)
      ((actualEdge_mem e _).1 (Or.inl rfl)) ha]
    simp only [Finset.sum_apply]
    symm
    apply Finset.sum_eq_zero
    intro f _
    apply ite_eq_right
    intro he
    exact ha ((shortRoot E hRU f).rootEdge_outer
      (by rw [he]; exact (actualEdge_mem e _).1 (Or.inl rfl)))

def capCoefficient (E : GuardedCycle D) (hRU : R ≤ radiusUpper)
    (g : ActualFace D.prepared.center) : ZMod 2 :=
  ∑ f : BBIFace D,if g ∈ (shortRoot E hRU f).capFaces hRU then 1 else 0

def assemblyCoefficient (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    ActualFace D.prepared.center → ZMod 2 :=
  nonOuterCoefficient+capCoefficient E hRU

def outerPaths (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    ActualEdge D.prepared.center → ZMod 2 :=
  ∑ f : BBIFace D,(shortRoot E hRU f).path hRU

theorem capCoefficient_boundary (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary (capCoefficient E hRU)=
      ∑ f : BBIFace D,faceBoundary ((shortRoot E hRU f).capFaces hRU) := by
  classical
  funext e
  simp only [DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,capCoefficient]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  simp only [ite_mul,one_mul,zero_mul,←Finset.sum_filter]
  change (∑ g ∈ Finset.univ.filter (fun g => g ∈ (shortRoot E hRU f).capFaces hRU),
    actualEdgeFaceBoundary g e)=_
  have hfilter : Finset.univ.filter (fun g => g ∈ (shortRoot E hRU f).capFaces hRU)=
      (shortRoot E hRU f).capFaces hRU := by ext g; simp
  rw [hfilter]
  simp only [faceBoundary,Finset.sum_apply]

theorem boundary_add (a b : ActualFace D.prepared.center → ZMod 2) :
    DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary (a+b)=DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary a+DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary b := by
  simp only [DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem assembly_boundary (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary (assemblyCoefficient E hRU)=outerPaths E hRU := by
  rw [assemblyCoefficient,boundary_add,nonOuter_boundary_roots E hRU,capCoefficient_boundary E hRU]
  simp only [ShortRoot.cap_boundary,Finset.sum_add_distrib]
  have htwice : (∑ f : BBIFace D,deltaEdge (shortRoot E hRU f).rootEdge)+
      (∑ f : BBIFace D,deltaEdge (shortRoot E hRU f).rootEdge)=0 := by
    funext e
    exact DiskCovering.N20.Lower.Classification.NormalForms.InnerEdgeClosure.add_self_two _
  change _=∑ f : BBIFace D,(shortRoot E hRU f).path hRU
  calc
    _ = (∑ f : BBIFace D,(shortRoot E hRU f).path hRU)+
        ((∑ f : BBIFace D,deltaEdge (shortRoot E hRU f).rootEdge)+
          (∑ f : BBIFace D,deltaEdge (shortRoot E hRU f).rootEdge)) := by abel
    _ = _ := by rw [htwice,add_zero]

theorem outerPaths_closed (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    (incidence (@actualEdgeSrc D.prepared.m D.prepared.center)
      (@actualEdgeDst D.prepared.m D.prepared.center)).mulVecLin (outerPaths E hRU)=0 := by
  rw [←assembly_boundary]
  exact DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.boundary_closed D.prepared.toPreparedCover _

theorem bbi_nonempty (E : GuardedCycle D) (hRU : R ≤ radiusUpper) : Nonempty (BBIFace D) := by
  obtain ⟨W⟩ := DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.order_exists E hRU
  obtain ⟨f,hf⟩ := W.exists_bbi E hRU
  exact ⟨⟨f,hf⟩⟩

theorem outerPaths_support (E : GuardedCycle D) (hRU : R ≤ radiusUpper)
    (e : ActualEdge D.prepared.center) (he : outerPaths E hRU e≠0) :
    ∃ i : Fin D.cycle.count,(outerRing (D:=D) hRU).edge i=e := by
  by_contra hn
  apply he
  simp only [outerPaths,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro f _
  by_contra hh
  exact hn ((shortRoot E hRU f).path_nonzero_support hRU e hh)

theorem outerPaths_nonzero (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    ∃ e : ActualEdge D.prepared.center,outerPaths E hRU e≠0 := by
  classical
  obtain ⟨f⟩ := bbi_nonempty E hRU
  let s := shortRoot E hRU f
  let i := s.start
  have hi : i.val ∈ (record E hRU f).steps := by
    apply (mem_record_steps E hRU f i).2
    exact ⟨⟨0,(shortRoot E hRU f).span_pos⟩,arcIndex_zero s.start⟩
  have hone : s.path hRU ((outerRing (D:=D) hRU).edge i)=1 := by
    rw [s.path_at_owner E hRU rfl i,ite_eq_left hi]
  have hother (g : BBIFace D) (hgf : g≠f) :
      (shortRoot E hRU g).path hRU ((outerRing (D:=D) hRU).edge i)=0 := by
    rw [(shortRoot E hRU g).path_at_owner E hRU rfl i]
    apply ite_eq_right
    intro hg
    exact Finset.disjoint_left.mp (record_steps_disjoint E hRU hgf) hg hi
  refine ⟨(outerRing (D:=D) hRU).edge i,?_⟩
  have he : outerPaths E hRU ((outerRing (D:=D) hRU).edge i)=1 := by
    simp only [outerPaths,Finset.sum_apply]
    rw [←hone]
    apply Finset.sum_eq_single f
    · intro g _ hgf
      exact hother g hgf
    · simp
  rw [he]
  norm_num

/-- All original outer edges are used, with their literal F₂ coefficient
one. Closedness, nonemptiness and support on the real owner ring suffice. -/
theorem outerPaths_eq_ring (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    outerPaths E hRU=(outerRing (D:=D) hRU).chain :=
  (outerRing (D:=D) hRU).supported_nonzero_chain_eq (outerPaths E hRU)
    (outerPaths_closed E hRU) (outerPaths_support E hRU) (outerPaths_nonzero E hRU)

theorem every_owner_step (E : GuardedCycle D) (hRU : R ≤ radiusUpper)
    (i : Fin D.cycle.count) : ∃ f : BBIFace D,i.val ∈ (record E hRU f).steps := by
  classical
  by_contra hn
  have hz : outerPaths E hRU ((outerRing (D:=D) hRU).edge i)=0 := by
    simp only [outerPaths,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro f _
    rw [(shortRoot E hRU f).path_at_owner E hRU rfl i]
    exact ite_eq_right (fun hf => hn ⟨f,hf⟩)
  rw [outerPaths_eq_ring,(outerRing (D:=D) hRU).chain_apply,
    ite_eq_left ⟨i,rfl⟩] at hz
  norm_num at hz

theorem record_steps_cover (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    Finset.univ.biUnion (fun f : BBIFace D => (record E hRU f).steps)=
      Finset.range D.cycle.count := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp hi
    exact (DiskCovering.N20.Lower.Classification.NormalForms.CapCompatibility.patch_facts ⟨D.owners_lower,D.owners_upper⟩
      (record E hRU f).position.isLt (record E hRU f).valid
      ⟨(record E hRU f).owner_inner,(record E hRU f).owner.isLt⟩).2.1 hf
  · intro hi
    obtain ⟨f,hf⟩ := every_owner_step E hRU ⟨i,Finset.mem_range.mp hi⟩
    exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,hf⟩

/-- Full original-face coefficients are recovered, not merely their
boundary or a subset of candidate triangles. -/
theorem assemblyCoefficient_one (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    assemblyCoefficient E hRU=(fun _ : ActualFace D.prepared.center => (1 : ZMod 2)) := by
  obtain ⟨u,hu,hunique⟩ := actual_cycle_existsUnique_filling D.prepared.toPreparedCover
    (outerRing (D:=D) hRU).chain (outerRing (D:=D) hRU).chain_closed
  have ha : (∑ f,assemblyCoefficient E hRU f • actualEdgeFaceBoundary f)=
      (outerRing (D:=D) hRU).chain :=
    (assembly_boundary E hRU).trans (outerPaths_eq_ring E hRU)
  have hb : (∑ f,(1 : ZMod 2) • actualEdgeFaceBoundary f)=
      (outerRing (D:=D) hRU).chain := actual_total_boundary hRU
  exact (hunique _ ha).trans (hunique _ hb).symm

theorem cap_faces_complete (E : GuardedCycle D) (hRU : R ≤ radiusUpper)
    (g : ActualFace D.prepared.center) :
    (∀ v ∈ g.val,v ∈ unitBoundaryCells D.prepared.center) ↔
      ∃ f : BBIFace D,g ∈ (shortRoot E hRU f).capFaces hRU := by
  classical
  constructor
  · intro hg
    by_contra hn
    have hcap : capCoefficient E hRU g=0 := by
      unfold capCoefficient
      apply Finset.sum_eq_zero
      intro f _
      exact ite_eq_right (fun hf => hn ⟨f,hf⟩)
    have he := congrFun (assemblyCoefficient_one E hRU) g
    change nonOuterCoefficient g+capCoefficient E hRU g=1 at he
    rw [nonOuterCoefficient_of_all_outer hg,hcap,zero_add] at he
    norm_num at he
  · rintro ⟨f,hf⟩
    exact (shortRoot E hRU f).cap_all_outer E hRU hf

theorem cap_faces_union (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    Finset.univ.biUnion (fun f : BBIFace D => (shortRoot E hRU f).capFaces hRU)=
      Finset.univ.filter (fun g : ActualFace D.prepared.center =>
        ∀ v ∈ g.val,v ∈ unitBoundaryCells D.prepared.center) := by
  classical
  ext g
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_filter]
  exact (cap_faces_complete E hRU g).symm

/-- Every actual face is retained as a genuine III face, an actual mixed
face, or a face of one of the complete outer caps. -/
theorem actual_faces_partition (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    (Finset.univ : Finset (ActualFace D.prepared.center))=
      E.filling ∪ Finset.univ.filter DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.Mixed ∪
        Finset.univ.biUnion (fun f : BBIFace D => (shortRoot E hRU f).capFaces hRU) := by
  classical
  ext g
  simp only [Finset.mem_univ,true_iff]
  by_cases ho : ∃ v ∈ g.val,v ∈ unitBoundaryCells D.prepared.center
  · by_cases hi : ∃ v ∈ g.val,v ∉ unitBoundaryCells D.prepared.center
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,hi⟩
    · apply Finset.mem_union_right
      obtain ⟨f,hf⟩ := (cap_faces_complete E hRU g).1 (by
        intro v hv
        by_contra hn
        exact hi ⟨v,hv,hn⟩)
      exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,hf⟩
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    rw [E.filling_eq_innerFaces hRU]
    apply mem_innerFaces.mpr
    intro v hv
    apply Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr
    exact fun h => ho ⟨v,hv,h⟩

theorem records_full_weight (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    (∑ f : BBIFace D,((record E hRU f).cap.removed+1))=D.cycle.count := by
  apply DiskCovering.N20.Lower.Classification.NormalForms.CapCompatibility.family_full_weight ⟨D.owners_lower,D.owners_upper⟩
    (record E hRU) (DiskCovering.N20.Lower.Classification.NormalForms.ActualModel.faces D (E.ownerFirstLabels hRU))
    (actual_incidence_bounds E hRU) (record_patch_subset E hRU) (record_root_injective E hRU)
  intro i hi
  obtain ⟨f,hf⟩ := every_owner_step E hRU ⟨i,hi⟩
  refine ⟨f,?_⟩
  exact ((DiskCovering.N20.Lower.Classification.NormalForms.CapCompatibility.patch_facts ⟨D.owners_lower,D.owners_upper⟩
    (record E hRU f).position.isLt (record E hRU f).valid
    ⟨(record E hRU f).owner_inner,(record E hRU f).owner.isLt⟩).2.2 i hi).1 hf

end
end DiskCovering.N20.Lower.Classification.NormalForms.ActualCaps
