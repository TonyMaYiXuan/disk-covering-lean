module

public import DiskCovering.N24.Lower.B14.FootprintBudgets

@[expose] public section

namespace DiskCovering.N24.Lower.B14.NoAttachment
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N24.Lower.B14.OwnerFan
open DiskCovering.N24.Lower.B14.Footprint DiskCovering.Geometry.Radial.BoundaryPathSpan DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

def block (s : Fin C.rim.size) :=
  chunk D (guard D C (previous C.rim s)) (span D C s)

theorem run_forward (a b : Fin D.B) : run D a (forward a b)=b := by
  apply Fin.ext
  change ((finRotate D.B)^[forward a b] a).val=b.val
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
  dsimp only [forward]
  split_ifs with h
  · rw [show a.val+(b.val-a.val)=b.val by omega,Nat.mod_eq_of_lt b.isLt]
  · rw [show a.val+(D.B-a.val+b.val)=D.B+b.val by have := a.isLt; omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt b.isLt]

theorem neighbors (s : Fin C.rim.size) :
    VoronoiAdjacent D.center (C.rim.vertex s) (D.boundary.owner (guard D C (previous C.rim s))) ∧
    VoronoiAdjacent D.center (C.rim.vertex s) (D.boundary.owner (guard D C s)) := by
  have own (t : Fin C.rim.size) := guard_label D C t
  have adj (t i : Fin C.rim.size) (mem : C.rim.vertex i ∈ (C.rim.outsideFace t).val) :
      VoronoiAdjacent D.center (C.rim.vertex i) (D.boundary.owner (guard D C t)) := by
    let f := C.rim.outsideFace t
    have bound : C.rim.vertex i ∉ unitBoundaryCells D.center := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.vertex_internal C.root C.rim i
    have om : C.rim.support t∈f.val := by rw [C.rim.outside_vertices]; simp
    rw [own]
    exact ⟨fun eq=>bound (eq ▸ C.rim.support_outer t),D.witness f,D.witness_nearest f mem,D.witness_nearest f om⟩
  constructor
  · apply adj
    rw [C.rim.outside_vertices,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous]; simp
  · apply adj
    rw [C.rim.outside_vertices]; simp

theorem block_in_disk (hR : R≤comparisonRadius) (hb : D.B=14)
    (h₀ : (outerNonowners C).card=0) (s : Fin C.rim.size) :
    Covers D (block D C s) (D.center (C.rim.vertex s)) (3*comparisonRadius) := by
  apply block_cover D hR _ _ _ (span_le D hR hb C h₀ s) (neighbors D C s).1
  rw [span,run_forward]
  exact (neighbors D C s).2

def wide (s : Fin C.rim.size) := block D C s ∪ block D C (finRotate C.rim.size s)

theorem wide_face (hR : R≤comparisonRadius) (hb : D.B=14) (h₀ : (outerNonowners C).card=0)
    (s : Fin C.rim.size) : OnFace D (C.rim.outsideFace s) (wide D C s) := by
  have v := C.rim.outside_vertices s
  exact join_face D (paid_vertex D (by rw [v]; simp) (block_in_disk D C hR hb h₀ s))
    (paid_vertex D (by rw [v]; simp) (block_in_disk D C hR hb h₀ (finRotate C.rim.size s)))

theorem legal_footprints (hR : R≤comparisonRadius) (hb : D.B=14) (h₀ : (outerNonowners C).card=0) :
    (∀ s,(wide D C s).card≤6) ∧
    (∀ s t,(block D C s).card=4 → (block D C t).card=4 → ¬Disjoint (block D C s) (block D C t)) ∧
    (∀ s t,(wide D C s).card=6 → (block D C t).card=4 → ¬Disjoint (wide D C s) (block D C t)) ∧
    (∀ s t,(wide D C s).card=6 → (wide D C t).card=6 → ¬Disjoint (wide D C s) (wide D C t)) := by
  have mark (s) : D.boundary.owner (guard D C s)∈(C.rim.outsideFace s).val := by
    rw [guard_label,C.rim.outside_vertices]; simp
  exact ⟨fun s=>no_face_seven D hR hb (wide_face D C hR hb h₀ s),
    fun s t sc tc=>two_four_intersect D hR hb sc tc (block_in_disk D C hR hb h₀ s) (block_in_disk D C hR hb h₀ t),
    fun s t sc tc=>six_four_intersect D hR hb sc tc (mark s) (wide_face D C hR hb h₀ s) (block_in_disk D C hR hb h₀ t),
    fun s t sc tc=>two_six_intersect D hR hb sc tc (mark s) (mark t) (wide_face D C hR hb h₀ s) (wide_face D C hR hb h₀ t)⟩

/-- Each triple of distinct vertices of the square of the actual 14-cycle
forms exactly one consecutive triple, including the two cyclic seams. -/
private theorem trio :
    ∀ a b c : Fin 14,a≠b → a≠c → b≠c → cyclicSpan a b≤2 → cyclicSpan a c≤2 →
      cyclicSpan b c≤2 → ∃ i : Fin 14, ({a,b,c} : Finset (Fin 14))={i,finRotate 14 i,finRotate 14 (finRotate 14 i)} := by
  decide +kernel

private theorem all_owner_ear (hR : R≤comparisonRadius) (hb : D.B=14) (f : VoronoiFace D.center)
    (all : ∀ v∈f.val,v∈unitBoundaryCells D.center) :
    ∃ i : Fin D.B,f.val={D.boundary.owner i,D.boundary.owner (D.boundary.next i),
      D.boundary.owner (D.boundary.next (D.boundary.next i))} := by
  let a (k : Fin 3) := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary) ⟨f.labels k,all _ (f.labels_mem k)⟩
  have eq (k : Fin 3) : D.boundary.owner (a k)=f.labels k := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _
  have inj : Function.Injective a := fun i j e=>f.labels.injective ((eq i).symm.trans ((congrArg D.boundary.owner e).trans (eq j)))
  have close (i j : Fin 3) (ij : i≠j) : cyclicSpan (a i) (a j)≤2 := by
    apply edge_span D hR hb
    rw [eq,eq]
    exact ⟨f.labels.injective.ne ij,D.witness f,D.witness_nearest f (f.labels_mem i),D.witness_nearest f (f.labels_mem j)⟩
  have concrete (u v : Fin D.B) : cyclicSpan (u.cast hb) (v.cast hb)=cyclicSpan u v := by
    change min _ (14 - (u.val - v.val + (v.val - u.val))) =
      min _ (D.B - (u.val - v.val + (v.val - u.val)))
    exact congrArg (fun n : ℕ => min (u.val - v.val + (v.val - u.val))
      (n - (u.val - v.val + (v.val - u.val)))) hb.symm
  let x (k : Fin 3) := (a k).cast hb
  have xin : Function.Injective x := fun i j e=>inj (Fin.ext (congrArg (fun k : Fin 14 => k.val) e))
  have near (i j : Fin 3) (ne : i≠j) : cyclicSpan (x i) (x j)≤2 := by
    change cyclicSpan ((a i).cast hb) ((a j).cast hb)≤2
    rw [concrete]; exact close i j ne
  obtain ⟨k,hk⟩ := trio (x 0) (x 1) (x 2) (xin.ne (by decide)) (xin.ne (by decide)) (xin.ne (by decide))
    (near 0 1 (by decide)) (near 0 2 (by decide)) (near 1 2 (by decide))
  let pull (q : Fin 14) : Fin D.B := q.cast hb.symm
  let node (q : Fin 14) := D.boundary.owner (pull q)
  have base (i) : node (x i) = f.labels i := eq i
  have next (t : Fin 14) : pull (finRotate 14 t) = D.boundary.next (pull t) := Fin.ext (by
    change (finRotate 14 t).val=(t.val+1)%D.B
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hb])
  have image := congrArg (Finset.image node) hk
  simp only [Finset.image_insert,Finset.image_singleton,base] at image
  have fe : {f.labels 0,f.labels 1,f.labels 2}=f.val := by ext i; simpa only [Finset.mem_insert,Finset.mem_singleton] using (f.mem_iff_labels i).symm
  rw [fe] at image
  exact ⟨pull k,by simpa only [node,next] using image⟩

/-- The exhaustive original-face classification of a no-attachment annulus.
All non-owner faces on the outside are in the genuine oriented shell
stars; the rest comprise the sole optional three-owner ear. -/
theorem face_cases (hR : R≤comparisonRadius) (hb : D.B=14) (h₀ : (outerNonowners C).card=0)
    (f : VoronoiFace D.center) :
    f.val⊆originalBlock C.root ∨
    (∃ s,∃ k : Fin ((star D C s).length-1),(star D C s).face k=f) ∨
    ∃ i : Fin D.B,f.val={D.boundary.owner i,D.boundary.owner (D.boundary.next i),
      D.boundary.owner (D.boundary.next (D.boundary.next i))} := by
  by_cases core : f.val⊆originalBlock C.root
  · exact Or.inl core
  right
  by_cases own : ∀ v∈f.val, v∈unitBoundaryCells D.center
  · exact Or.inr (all_owner_ear D hR hb f own)
  left
  push Not at own
  obtain ⟨v,hvf,hint⟩ := own
  have int := mem_interiorSites.mpr hint
  have mQ : v∈originalBlock C.root := by
    by_contra out
    have mem : v∈outerNonowners C := Finset.mem_sdiff.mpr ⟨int,out⟩
    rw [Finset.card_eq_zero.mp h₀] at mem; exact Finset.notMem_empty _ mem
  have shell : v∈shellSites D.center := by
    by_contra no
    exact core (DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover C.root mQ no f hvf)
  have img : v∈Finset.univ.image C.rim.vertex := C.rim.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨mQ,shell⟩
  obtain ⟨s,_,hs⟩ := Finset.mem_image.mp img
  refine ⟨s,(star D C s).face_complete f core (hs.symm ▸ hvf)⟩

end
end DiskCovering.N24.Lower.B14.NoAttachment
