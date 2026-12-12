module

public import DiskCovering.N20.Lower.Classification.NormalForms.ActualOuterChords
public import DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling
public import DiskCovering.N20.Lower.Classification.NormalForms.CapCompatibility
public import DiskCovering.N20.Lower.Classification.ModelTransport
public import DiskCovering.N20.Lower.Classification.SupportedCycle.OwnerFirstLabels

@[expose] public section

/-! Extract the complete short cap attached to every original BBI face.
The cap starts from a true BB chord, uses the original cyclic owner path,
and contains the full unique actual F₂ filling of that short outer ring. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.ActualCaps
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle DiskCovering.N20.Lower.Classification.CoreEnumeration DiskCovering.N20.Lower.Classification.NormalForms.ActualOuterChords
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} {D : Data R}

def BBI (f : ActualFace D.prepared.center) : Prop :=
  ∃ i j : Fin D.cycle.count,∃ v : Fin D.prepared.m,
    i ≠ j ∧ v ∉ unitBoundaryCells D.prepared.center ∧
      f.val={D.cycle.owner i,D.cycle.owner j,v}

abbrev BBIFace (D : Data R) := {f : ActualFace D.prepared.center // BBI f}

private theorem adjacent_symm {m : ℕ} {c : Fin m → Point} {i j : Fin m}
    (h : VoronoiAdjacent c i j) : VoronoiAdjacent c j i := by
  obtain ⟨hne,q,hqi,hqj⟩ := h
  exact ⟨hne.symm,q,hqj,hqi⟩

structure ShortRoot (f : BBIFace D) where
  start : Fin D.cycle.count
  finish : Fin D.cycle.count
  span : ℕ
  span_pos : 1 ≤ span
  span_small : span ≤ D.cycle.count-11
  finish_eq : finish.val=(start.val+span)%D.cycle.count
  inner : Fin D.prepared.m
  inner_not_outer : inner ∉ unitBoundaryCells D.prepared.center
  face_eq : f.val.val={D.cycle.owner start,D.cycle.owner finish,inner}

theorem exists_shortRoot (E : GuardedCycle D) (hRU : R ≤ radiusUpper) (f : BBIFace D) :
    Nonempty (ShortRoot f) := by
  classical
  obtain ⟨i,j,v,hij,hv,hf⟩ := f.property
  have hia : D.cycle.owner i ∈ f.val.val := by rw [hf]; simp
  have hja : D.cycle.owner j ∈ f.val.val := by rw [hf]; simp
  have hadj : VoronoiAdjacent D.prepared.center (D.cycle.owner i) (D.cycle.owner j) :=
    ⟨D.cycle.owner_injective.ne hij,f.val.witness,
      f.val.witness_mem D.prepared.general_position.no_three _ hia,
      f.val.witness_mem D.prepared.general_position.no_three _ hja⟩
  obtain ⟨p,q,d,hpq,hd,hsmall,hq⟩ := actual_outer_chord_short E hRU i j hij hadj
  refine ⟨⟨p,q,d,hd,hsmall,hq,v,hv,?_⟩⟩
  rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hf
  · rw [hf]
    ext a
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto

def shortRoot (E : GuardedCycle D) (hRU : R ≤ radiusUpper) (f : BBIFace D) : ShortRoot f :=
  Classical.choice (exists_shortRoot E hRU f)

def arcIndex (p : Fin D.cycle.count) (t : ℕ) : Fin D.cycle.count :=
  ⟨(p.val+t)%D.cycle.count,Nat.mod_lt _ (by have := D.owners_lower; omega)⟩

@[simp] theorem arcIndex_zero (p : Fin D.cycle.count) : arcIndex p 0=p := by
  apply Fin.ext
  simp [arcIndex,Nat.mod_eq_of_lt p.isLt]

theorem arcIndex_step (p : Fin D.cycle.count) (t : ℕ) :
    arcIndex p (t+1)=D.cycle.next (arcIndex p t) := by
  apply Fin.ext
  change (p.val+(t+1))%D.cycle.count=(((p.val+t)%D.cycle.count)+1)%D.cycle.count
  rw [Nat.mod_add_mod]
  simp only [Nat.add_assoc]

def arcSite (p : Fin D.cycle.count) (t : ℕ) : Fin D.prepared.m :=
  D.cycle.owner (arcIndex p t)

theorem arcSite_outer (p : Fin D.cycle.count) (t : ℕ) :
    arcSite p t ∈ unitBoundaryCells D.prepared.center :=
  (D.cycle.owner_range _).2 ⟨arcIndex p t,rfl⟩

theorem arcSite_adjacent (hRU : R ≤ radiusUpper) (p : Fin D.cycle.count) (t : ℕ) :
    VoronoiAdjacent D.prepared.center (arcSite p t) (arcSite p (t+1)) := by
  have h := (D.boundaryModel hRU).boundary_step_edge (arcIndex p t)
  change VoronoiAdjacent D.prepared.center (arcSite p t) (D.cycle.owner (D.cycle.next (arcIndex p t))) at h
  rw [← arcIndex_step] at h
  exact h

namespace ShortRoot
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {f : BBIFace D} (s : ShortRoot f)

theorem span_le_three : s.span ≤ 3 := by
  have := D.owners_upper
  have := s.span_small
  omega

theorem span_lt_boundary : s.span < D.cycle.count := by
  have := s.span_small
  have := D.owners_lower
  omega

theorem arc_finish : arcIndex s.start s.span=s.finish := Fin.ext s.finish_eq.symm

theorem root_adjacency :
    VoronoiAdjacent D.prepared.center (arcSite s.start 0) (arcSite s.start s.span) := by
  have hstart : D.cycle.owner s.start ∈ f.val.val := by rw [s.face_eq]; simp
  have hfinish : D.cycle.owner s.finish ∈ f.val.val := by rw [s.face_eq]; simp
  have hne : s.start ≠ s.finish := by
    intro he
    let p := s.start.val
    have hp : p < D.cycle.count := s.start.isLt
    have hspan := s.span_pos
    have hsmall := s.span_le_three
    have hB := D.owners_lower
    have hBu := D.owners_upper
    have heq := s.finish_eq
    rw [← he] at heq
    change p=(p+s.span)%D.cycle.count at heq
    have hcases : D.cycle.count=12 ∨ D.cycle.count=13 ∨ D.cycle.count=14 := by omega
    rcases hcases with hcount | hcount | hcount
    all_goals
      rw [hcount] at heq hp
      omega
  simpa only [arcSite,arcIndex_zero,s.arc_finish] using
    (show VoronoiAdjacent D.prepared.center (D.cycle.owner s.start) (D.cycle.owner s.finish) from
      ⟨D.cycle.owner_injective.ne hne,f.val.witness,
        f.val.witness_mem D.prepared.general_position.no_three _ hstart,
        f.val.witness_mem D.prepared.general_position.no_three _ hfinish⟩)

/-- The actual short owner path plus the true closing chord. -/
def ring (hRU : R ≤ radiusUpper) (hspan : 2 ≤ s.span) : ActualRing D.prepared.toPreparedCover where
  n := s.span+1
  three_le := by omega
  vertex := fun i => arcSite s.start i.val
  injective := by
    intro i j he
    let p := s.start.val
    have hp : p < D.cycle.count := s.start.isLt
    have hi := i.isLt
    have hj := j.isLt
    have hs := s.span_le_three
    have hBl := D.owners_lower
    have hBu := D.owners_upper
    have heq := congrArg Fin.val (D.cycle.owner_injective he)
    change (p+i.val)%D.cycle.count=(p+j.val)%D.cycle.count at heq
    apply Fin.ext
    have hcases : D.cycle.count=12 ∨ D.cycle.count=13 ∨ D.cycle.count=14 := by omega
    rcases hcases with hcount | hcount | hcount
    all_goals
      rw [hcount] at heq hp
      omega
  adjacent := by
    intro i
    have hi := i.isLt
    by_cases hlast : i.val=s.span
    · have hn : (finRotate (s.span+1) i).val=0 := by
        rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hlast]
        simp
      change VoronoiAdjacent D.prepared.center (arcSite s.start i.val)
        (arcSite s.start (finRotate (s.span+1) i).val)
      rw [hlast,hn]
      exact adjacent_symm s.root_adjacency
    · have hn : (finRotate (s.span+1) i).val=i.val+1 := by
        rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
        exact Nat.mod_eq_of_lt (by omega)
      change VoronoiAdjacent D.prepared.center (arcSite s.start i.val)
        (arcSite s.start (finRotate (s.span+1) i).val)
      rw [hn]
      exact arcSite_adjacent hRU s.start i.val

theorem ring_small (hRU : R ≤ radiusUpper) (hspan : 2 ≤ s.span) : (s.ring hRU hspan).n ≤ 4 := by
  have := s.span_le_three
  change s.span+1 ≤ 4
  omega

theorem ring_outer (hRU : R ≤ radiusUpper) (hspan : 2 ≤ s.span)
    (i : Fin (s.ring hRU hspan).n) :
    (s.ring hRU hspan).vertex i ∈ unitBoundaryCells D.prepared.center :=
  arcSite_outer s.start i.val

def capFaces (hRU : R ≤ radiusUpper) : Finset (ActualFace D.prepared.center) :=
  if h : 2 ≤ s.span then (s.ring hRU h).filling else ∅

def localCap (hRU : R ≤ radiusUpper) : Cap :=
  if h : 2 ≤ s.span then DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.cap (s.ring hRU h) else DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.emptyCap

theorem cap_vertices (E : GuardedCycle D) (hRU : R ≤ radiusUpper)
    {g : ActualFace D.prepared.center} (hg : g ∈ s.capFaces hRU) :
    ∀ v ∈ g.val,∃ t : Fin (s.span+1),arcSite s.start t.val=v := by
  by_cases h : 2 ≤ s.span
  · simp only [capFaces,dite_eq_left h] at hg
    intro v hv
    exact DiskCovering.N20.Lower.Classification.NormalForms.ShortOuterRing.filling_vertices E hRU (s.ring hRU h)
      (s.ring_small hRU h) (s.ring_outer hRU h) hg hv
  · simp [capFaces,h] at hg

theorem cap_all_outer (E : GuardedCycle D) (hRU : R ≤ radiusUpper)
    {g : ActualFace D.prepared.center} (hg : g ∈ s.capFaces hRU) :
    ∀ v ∈ g.val,v ∈ unitBoundaryCells D.prepared.center := by
  intro v hv
  obtain ⟨t,ht⟩ := s.cap_vertices E hRU hg v hv
  rw [← ht]
  exact arcSite_outer s.start t.val

theorem localCap_removed (hRU : R ≤ radiusUpper) : (s.localCap hRU).removed=s.span-1 := by
  by_cases h : 2 ≤ s.span
  · simp only [localCap,dite_eq_left h,DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.cap,ring]
    omega
  · have hs : s.span=1 := by have := s.span_pos; omega
    simp [localCap,DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.emptyCap,hs]

theorem localCap_presented (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    CapPresented (D.cycle.count-12) (s.localCap hRU) := by
  have hremoved : (s.localCap hRU).removed ≤ D.cycle.count-12 := by
    rw [s.localCap_removed]
    have := s.span_pos
    have := s.span_small
    have := D.owners_lower
    omega
  refine ⟨hremoved,?_⟩
  by_cases h : 2 ≤ s.span
  · have hp := (DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.actual_cap_presented E hRU (s.ring hRU h)
      (s.ring_small hRU h) (s.ring_outer hRU h)).1.2
    simpa only [localCap,dite_eq_left h] using hp
  · simpa only [localCap,dite_eq_right h] using
      (DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.emptyCap_presented (D.cycle.count-12)).2

theorem localCap_options (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    s.localCap hRU ∈ capOptions (D.cycle.count-12) :=
  capOptions_complete (s.localCap_presented E hRU)

/-- Full face binding before any global relabelling. Every triangle in
the finite cap is exactly one original actual face, and conversely. -/
theorem localCap_binding (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    (s.localCap hRU).filling.image (fun t => t.image (arcSite s.start))=
      (s.capFaces hRU).image Subtype.val := by
  classical
  by_cases h : 2 ≤ s.span
  · let A := s.ring hRU h
    have hv : ∀ g ∈ A.filling,∀ v ∈ g.val,∃ i,A.vertex i=v := by
      intro g hg v hvg
      exact DiskCovering.N20.Lower.Classification.NormalForms.ShortOuterRing.filling_vertices E hRU A (s.ring_small hRU h)
        (s.ring_outer hRU h) hg hvg
    have hface (g : ActualFace D.prepared.center) (hg : g ∈ A.filling) :
        (DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.relabelFace A g).image (arcSite s.start)=g.val := by
      unfold DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.relabelFace
      rw [Finset.image_image]
      apply Finset.Subset.antisymm
      · intro v hvm
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hvm
        have he := DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.vertex_ringIndex A (hv g hg w hw)
        change arcSite s.start (DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.ringIndex A w).val=w at he
        change arcSite s.start (DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.ringIndex A w).val∈g.val
        rwa [he]
      · intro v hvf
        apply Finset.mem_image.mpr
        refine ⟨v,hvf,?_⟩
        exact DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.vertex_ringIndex A (hv g hg v hvf)
    change ((if h' : 2 ≤ s.span then DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.cap (s.ring hRU h')
      else DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.emptyCap).filling.image (fun t => t.image (arcSite s.start)))=_
    simp only [dite_eq_left h,DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.cap,DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.fillingComplex,capFaces]
    rw [Finset.image_image]
    apply Finset.image_congr
    intro g hg
    exact hface g hg
  · simp [localCap,capFaces,h,DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.emptyCap]

theorem cap_disjoint_root (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    f.val ∉ s.capFaces hRU := by
  intro hf
  have hi : s.inner ∈ f.val.val := by rw [s.face_eq]; simp
  exact s.inner_not_outer (s.cap_all_outer E hRU hf s.inner hi)

end ShortRoot

/-- Original owner order is retained; inner labels are the supported
cycle labels followed by the possible unique deep label. -/
def labelFace (E : GuardedCycle D) (f : ActualFace D.prepared.center) : DiskCovering.N20.Lower.Classification.CoreEnumeration.Face :=
  f.val.image E.ownerFirstNat

theorem labelFace_injective (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    Function.Injective (labelFace E) :=
  SupportedCycle.OrientedState.faceImage_injective E.ownerFirstNat (E.ownerFirstNat_injective hRU)

def record (E : GuardedCycle D) (hRU : R ≤ radiusUpper) (f : BBIFace D) :
    DiskCovering.N20.Lower.Classification.NormalForms.CapCompatibility.Record D.cycle.count where
  position := (shortRoot E hRU f).start
  owner := E.ownerFirstLabels hRU (shortRoot E hRU f).inner
  owner_inner := by
    have hn := (shortRoot E hRU f).inner_not_outer
    have hiff := E.ownerFirstLabels_boundary_iff hRU (shortRoot E hRU f).inner
    exact Nat.le_of_not_gt (fun hlt => hn (hiff.mpr hlt))
  cap := (shortRoot E hRU f).localCap hRU
  valid := (shortRoot E hRU f).localCap_options E hRU

theorem record_removed (E : GuardedCycle D) (hRU : R ≤ radiusUpper) (f : BBIFace D) :
    (record E hRU f).cap.removed+1=(shortRoot E hRU f).span := by
  change ((shortRoot E hRU f).localCap hRU).removed+1=_
  rw [(shortRoot E hRU f).localCap_removed]
  have := (shortRoot E hRU f).span_pos
  omega

theorem record_root (E : GuardedCycle D) (hRU : R ≤ radiusUpper) (f : BBIFace D) :
    (record E hRU f).root=labelFace E f.val := by
  let s := shortRoot E hRU f
  have hremoved := record_removed E hRU f
  change DiskCovering.N20.Lower.Classification.CoreEnumeration.triangle s.start.val
    ((s.start.val+(record E hRU f).cap.removed+1)%D.cycle.count)
      (E.ownerFirstLabels hRU s.inner).val=f.val.val.image E.ownerFirstNat
  rw [Nat.add_assoc,hremoved,←s.finish_eq,s.face_eq]
  simp [DiskCovering.N20.Lower.Classification.CoreEnumeration.triangle,E.ownerFirstNat_owner]

theorem record_outerCap (E : GuardedCycle D) (hRU : R ≤ radiusUpper) (f : BBIFace D) :
    outerCap D.cycle.count (record E hRU f).position.val (record E hRU f).cap=
      ((shortRoot E hRU f).capFaces hRU).image (labelFace E) := by
  let s := shortRoot E hRU f
  have hpoint (i : ℕ) : E.ownerFirstNat (arcSite s.start i)=
      (s.start.val+i)%D.cycle.count := E.ownerFirstNat_owner (arcIndex s.start i)
  have hb := congrArg
    (fun S : Finset (Finset (Fin D.prepared.m)) => S.image (fun t => t.image E.ownerFirstNat))
    (s.localCap_binding E hRU)
  simp only [Finset.image_image,Function.comp_def,hpoint] at hb
  exact hb

theorem record_patch (E : GuardedCycle D) (hRU : R ≤ radiusUpper) (f : BBIFace D) :
    (record E hRU f).patch=
      ((shortRoot E hRU f).capFaces hRU).image (labelFace E) ∪ {labelFace E f.val} := by
  change outerCap _ _ _ ∪ {(record E hRU f).root}=_
  rw [record_outerCap,record_root]

theorem record_patch_subset (E : GuardedCycle D) (hRU : R ≤ radiusUpper) (f : BBIFace D) :
    (record E hRU f).patch ⊆ DiskCovering.N20.Lower.Classification.NormalForms.ActualModel.faces D (E.ownerFirstLabels hRU) := by
  intro t ht
  rw [record_patch] at ht
  rcases Finset.mem_union.mp ht with ht | ht
  · obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨g,Finset.mem_univ _,rfl⟩
  · have he := Finset.mem_singleton.mp ht
    rw [he]
    exact Finset.mem_image.mpr ⟨f.val,Finset.mem_univ _,rfl⟩

theorem record_root_injective (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    Function.Injective (fun f : BBIFace D => (record E hRU f).root) := by
  intro f g h
  simp only [record_root] at h
  exact Subtype.ext (labelFace_injective E hRU h)

theorem actual_incidence_bounds (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    DiskCovering.N20.Lower.Classification.NormalForms.CapCompatibility.IncidenceBounds D.cycle.count
      (DiskCovering.N20.Lower.Classification.NormalForms.ActualModel.faces D (E.ownerFirstLabels hRU)) := by
  apply DiskCovering.N20.Lower.Classification.NormalForms.CapCompatibility.incidenceBounds_of_global (fun _ h => h)
  · exact DiskCovering.N20.Lower.Classification.NormalForms.ActualModel.pair_count_le_two D (E.ownerFirstLabels hRU) hRU
  · intro i hi
    have h := DiskCovering.N20.Lower.Classification.NormalForms.ActualModel.boundary_pair_count_eq_one D (E.ownerFirstLabels hRU)
      hRU (⟨i,hi⟩ : Fin D.cycle.count)
    simp only [DiskCovering.N20.Lower.Classification.NormalForms.ActualModel.label,E.ownerFirstLabels_owner] at h
    change ((DiskCovering.N20.Lower.Classification.NormalForms.ActualModel.faces D (E.ownerFirstLabels hRU)).filter
      (fun f => i ∈ f ∧ (i+1)%D.cycle.count ∈ f)).card=1 at h
    exact h.le

/-- Every two distinct original BBI faces have disjoint complete owner
paths. This consumes the full cap fillings and the original actual
incidence counts; no maximal-cap premise is needed. -/
theorem record_steps_disjoint (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    Pairwise (fun f g : BBIFace D =>
      Disjoint (record E hRU f).steps (record E hRU g).steps) :=
  DiskCovering.N20.Lower.Classification.NormalForms.CapCompatibility.family_steps_disjoint ⟨D.owners_lower,D.owners_upper⟩
    (record E hRU) (DiskCovering.N20.Lower.Classification.NormalForms.ActualModel.faces D (E.ownerFirstLabels hRU))
    (actual_incidence_bounds E hRU) (record_patch_subset E hRU)
    (record_root_injective E hRU)

theorem mem_record_steps (E : GuardedCycle D) (hRU : R ≤ radiusUpper)
    (f : BBIFace D) (i : Fin D.cycle.count) :
    i.val ∈ (record E hRU f).steps ↔
      ∃ t : Fin (shortRoot E hRU f).span,
        arcIndex (shortRoot E hRU f).start t.val=i := by
  classical
  change i.val ∈ (Finset.range ((record E hRU f).cap.removed+1)).image
    (fun t => ((record E hRU f).position.val+t)%D.cycle.count) ↔ _
  rw [record_removed]
  constructor
  · intro hi
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hi
    exact ⟨⟨t,Finset.mem_range.mp ht⟩,Fin.ext he⟩
  · rintro ⟨t,ht⟩
    exact Finset.mem_image.mpr ⟨t.val,Finset.mem_range.mpr t.isLt,congrArg Fin.val ht⟩

end
end DiskCovering.N20.Lower.Classification.NormalForms.ActualCaps
