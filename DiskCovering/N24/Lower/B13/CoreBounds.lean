module

public import DiskCovering.N24.Lower.B13.CoreLabels

@[expose] public section

namespace DiskCovering.N24.Lower.B13.CoreBounds
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B13.CoreLabels DiskCovering.N24.Lower.B13.CoreExtension DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators

def incident (P : Family (Fin 11)) (v : Fin 11) := P.filter (fun f=>v∈f.image Prod.fst)
def keep (P : Family (Fin 11)) (left : ℕ) : Bool :=
  decide ((pending nineRim P).card≤3*left ∧
    (∀ i : Fin 11,(incident P i).card ≤ (if i.val < 9 then 5 else 6)) ∧
    (∀ i : Fin 2,5≤(incident P (Fin.natAdd 9 i)).card+left))

open scoped Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B13.Central.Patch D) (L : Labels D C)

def physical (v : Fin 11) := (original D C).filter (fun f=>L.site v∈f.val)
def whole (v : Fin 11) := Finset.univ.filter (fun f : VoronoiFace D.center=>L.site v∈f.val)

theorem site_mem (v : Fin 11) : L.site v∈originalBlock C.root := by
  rw [←L.image]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem occurs {f : VoronoiFace D.center} (hf : f∈original D C) (v : Fin 11) :
    v∈(encoded D C L f).image Prod.fst ↔ L.site v∈f.val := by
  let s:=positiveTriangle f
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp h
    have H := (encoded_iff D C L hf e).mp he
    obtain ⟨_,_,a,_,_⟩:= directed_edge_owners D.normalizedCover f H
    exact a
  · intro h
    have H : L.site v∈s.vertices := by rw [positiveTriangle_vertices]; exact h
    have get {a b : Fin D.m} (eq : L.site v=a) (h : (a,b)∈directed D f) :
        v∈(encoded D C L f).image Prod.fst := by
      refine Finset.mem_image.mpr ⟨code D C L (a,b),Finset.mem_image_of_mem _ h,?_⟩
      change index D C L a=v
      rw [←eq,inverse]
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at H
    rcases H with a|b|c
    · exact get a (show (s.a,s.b)∈directedEdges s from by simp [directedEdges])
    · exact get b (show (s.b,s.c)∈directedEdges s from by simp [directedEdges])
    · exact get c (show (s.c,s.a)∈directedEdges s from by simp [directedEdges])

theorem incidence_card (v : Fin 11) : (incident (family D C L) v).card=(physical D C L v).card := by
  have eq : incident (family D C L) v=(physical D C L v).image (encoded D C L) := by
    ext t
    constructor
    · intro ht
      obtain ⟨orig,hit⟩:=Finset.mem_filter.mp ht
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp orig
      exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,(occurs D C L hf v).mp hit⟩,rfl⟩
    · intro ht
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ht
      obtain ⟨orig,hit⟩:=Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ orig,(occurs D C L orig v).mpr hit⟩
  rw [eq,Finset.card_image_of_injOn]
  exact (DiskCovering.N24.Lower.B13.CoreLabels.injOn D C L).mono (Finset.filter_subset _ _)

theorem whole_card (v : Fin 11) : (whole D C L v).card=(neighbors D.center (L.site v)).card := by
  have hi:=originalBlock_subset C.root (site_mem D C L v)
  have H:=incident_card_eq_neighbor_card D.normalizedCover (mem_interiorSites.mp hi)
  change Fintype.card {f : VoronoiFace D.center // L.site v∈f.val}=_ at H
  rwa [Fintype.card_subtype] at H

private theorem upper (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) (v : Fin 11) :
    (physical D C L v).card ≤ (if v.val < 9 then 5 else 6) := by
  have hi:=originalBlock_subset C.root (site_mem D C L v)
  have maxD := (DiskCovering.N24.Lower.B13.Degree.range D hu hb hm (L.site v) (mem_interiorSites.mp hi)).2
  have z := (DiskCovering.N24.Lower.B13.Central.nine_shells D hu hb hm C).2.2.2
  have notSeven : (neighbors D.center (L.site v)).card≠7 := by
    intro seven
    have mem : L.site v∈DiskCovering.N24.Lower.B13.Central.sevens D := Finset.mem_filter.mpr ⟨hi,seven⟩
    exact (Finset.notMem_empty _ : L.site v∉(∅ : Finset (Fin D.m))) ((Finset.card_eq_zero.mp z) ▸ mem)
  have card:=whole_card D C L v
  have sub : physical D C L v⊆whole D C L v := by
    intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hf).2⟩
  split
  next isShell =>
    let i : Fin 9:=⟨v.val,isShell⟩
    obtain ⟨j,_,site⟩:=L.shell i
    have e : Fin.castAdd 2 i=v := Fin.ext rfl
    rw [e] at site
    let f:=C.rim.outsideFace j
    have incidence : f∈whole D C L v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [site,C.rim.outside_vertices]; simp⟩
    have out : f∉physical D C L v := by
      intro fmem
      have hs : C.rim.support j∈f.val := by rw [C.rim.outside_vertices]; simp
      have inQ := (Finset.mem_filter.mp (Finset.mem_filter.mp fmem).1).2 hs
      exact mem_interiorSites.mp (originalBlock_subset C.root inQ) (C.rim.support_outer j)
    have lt:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun q=>out (q.symm ▸ incidence)⟩)
    omega
  next => have le:=Finset.card_le_card sub; omega

private theorem lower (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) (j : Fin 2) :
    5≤(physical D C L (Fin.natAdd 9 j)).card := by
  let v:=Fin.natAdd 9 j
  have dep:=Finset.mem_sdiff.mp (L.deep j)
  have eq : physical D C L v=whole D C L v := by
    ext f
    constructor
    · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
    · intro h
      have hf:=(Finset.mem_filter.mp h).2
      have sub:=DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover C.root (site_mem D C L v) dep.2 f hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub⟩,hf⟩
  change 5≤(physical D C L v).card
  rw [eq,whole_card]
  exact (DiskCovering.N24.Lower.B13.Degree.range D hu hb hm _ (mem_interiorSites.mp dep.1)).1

private theorem face_card {f : Face (Fin 11)} (hf : f∈family D C L) : f.card≤3 := by
  obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
  have bound := Finset.card_image_le (s:=directed D g) (f:=code D C L)
  have size : (directed D g).card≤3 := by
    let t:=positiveTriangle g
    change ({(t.a,t.b),(t.b,t.c),(t.c,t.a)} : Finset _).card≤3
    have h:=Finset.card_insert_le (t.b,t.c) {(t.c,t.a)}
    rw [Finset.card_singleton] at h
    have h₂:=Finset.card_insert_le (t.a,t.b) {(t.b,t.c),(t.c,t.a)}
    omega
  exact bound.trans size

theorem keep_complete (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24)
    (P : Family (Fin 11)) (hp : P⊆family D C L) :
    keep P ((family D C L).card-P.card)=true := by
  let F:=family D C L
  let T:=F\P
  have rem : T.card=F.card-P.card := Finset.card_sdiff_of_subset hp
  have sub {v} : incident P v⊆incident F v := by
    intro f hf; exact Finset.mem_filter.mpr ⟨hp (Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2⟩
  unfold keep
  apply decide_eq_true
  refine ⟨?_,fun v=>(Finset.card_le_card sub).trans ((incidence_card D C L v).le.trans (upper D C L hu hb hm v)),?_⟩
  · rw [←rim_eq D C L hu hb hm]
    have H:=Finset.card_le_card (pending_subset (realization D C L) hp)
    have B:=Finset.card_biUnion_le_card_mul T id 3 (fun f hf=>face_card D C L (Finset.mem_sdiff.mp hf).1)
    change _≤3*(F.card-P.card)
    change _≤(edges T).card at H
    change (edges T).card≤T.card*3 at B
    omega
  · intro i
    let v:=Fin.natAdd 9 i
    have d : incident F v\incident P v⊆T := by
      intro f hf
      obtain ⟨hf,hn⟩:=Finset.mem_sdiff.mp hf
      obtain ⟨inF,hv⟩:=Finset.mem_filter.mp hf
      exact Finset.mem_sdiff.mpr ⟨inF,fun isP=>hn (Finset.mem_filter.mpr ⟨isP,hv⟩)⟩
    have h:=Finset.card_le_card d
    have n:=Finset.card_sdiff_add_card_eq_card (sub (v:=v))
    have lo: 5≤(incident F v).card := (lower D C L hu hb hm i).trans_eq (incidence_card D C L v).symm
    change 5≤(incident P v).card+(F.card-P.card)
    omega

/-- The finite nine-rim search receives the eleven actual oriented faces
of every hypothetical normalized B13 competitor. -/
theorem transfers (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24)
    (leaf : Family (Fin 11)→Bool) (pass : check (List.finRange 11) nineRim keep leaf 11 ∅=true) :
    leaf (family D C L)=true := by
  rw [←rim_eq D C L hu hb hm] at pass
  exact sound (realization D C L) (keep_complete D C L hu hb hm) (Finset.empty_subset _)
    (by rw [Finset.card_empty,family_card D C L hu hb hm]) pass

end
end DiskCovering.N24.Lower.B13.CoreBounds
