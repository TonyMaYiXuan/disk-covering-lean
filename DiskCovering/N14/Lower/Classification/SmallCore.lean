module

public import DiskCovering.N14.Lower.Classification.RadialCapacity
public import DiskCovering.N14.Lower.Classification.CapacityExclusion
public import DiskCovering.N14.Lower.Geometry.RadonFour

@[expose] public section

/-! Complete small-core reduction on the actual inner face family.  Four
distinct existing labels are used only as a coordinate chart for subsets;
the cover itself is neither padded nor changed. Every retained boundary
edge is supported by its other actual Voronoi face. -/
namespace DiskCovering.N14.Lower.Classification.SmallCore
open DiskCovering.Geometry.Basic (InTriangle PerturbationCurve cross length vsub)
open DiskCovering.Geometry.Rod (orient orient_reverse orient_sum triangle_of_halfplanes)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Radial.SmallCarrierRadial
noncomputable section

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

def next {n : ℕ} (hn : 0<n) (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n,Nat.mod_lt _ hn⟩

structure TriangleCore where
  label : Fin 3 → Fin D.prepared.m
  injective : Function.Injective label
  inner : ∀ i, label i ∉ D.prepared.toPreparedCover.boundaryOwners
  carrier : ∀ p, length p≤coreRadius →
    InTriangle (D.prepared.center (label 0)) (D.prepared.center (label 1))
      (D.prepared.center (label 2)) p
  edge : Fin 3 → GuardedEdge D
  edge_left : ∀ i, (edge i).left=label i
  edge_right : ∀ i, (edge i).right=label (next (by decide) i)

structure QuadrilateralCore where
  label : Fin 4 → Fin D.prepared.m
  injective : Function.Injective label
  inner : ∀ i, label i ∉ D.prepared.toPreparedCover.boundaryOwners
  opposite : orient (D.prepared.center (label 0)) (D.prepared.center (label 2))
      (D.prepared.center (label 1))*
    orient (D.prepared.center (label 0)) (D.prepared.center (label 2))
      (D.prepared.center (label 3))<0
  first_face : ∃ f : D.prepared.toPreparedCover.Face,
    f.val={label 0,label 1,label 2}
  second_face : ∃ f : D.prepared.toPreparedCover.Face,
    f.val={label 0,label 2,label 3}
  complete : ∀ f : D.prepared.toPreparedCover.Face,
    D.IsInnerFace f ↔
      f.val={label 0,label 1,label 2} ∨ f.val={label 0,label 2,label 3}
  carrier : ∀ p, length p≤coreRadius →
    InTriangle (D.prepared.center (label 0)) (D.prepared.center (label 2))
      (D.prepared.center (label 1)) p ∨
    InTriangle (D.prepared.center (label 2)) (D.prepared.center (label 0))
      (D.prepared.center (label 3)) p
  edge : Fin 4 → GuardedEdge D
  edge_left : ∀ i, (edge i).left=label i
  edge_right : ∀ i, (edge i).right=label (next (by decide) i)

theorem TriangleCore.radial (K : TriangleCore D) :
    RadialCover (List.ofFn (fun i => (K.edge i).edgePoint)) := by
  have hn : orient (D.prepared.center (K.label 0)) (D.prepared.center (K.label 1))
      (D.prepared.center (K.label 2))≠0 := by
    exact D.prepared.general_position.no_three _ _ _
      (K.injective.ne (by decide)) (K.injective.ne (by decide)) (K.injective.ne (by decide))
  have hr := triangle_radial_of_disk_ne_zero hn coreRadius_pos K.carrier
  have he (i : Fin 3) : (K.edge i).edgePoint=
      (D.prepared.center (K.label i),D.prepared.center (K.label (next (by decide) i))) := by
    rw [DiskCovering.N14.Lower.Classification.GuardedEdge.edgePoint,K.edge_left,K.edge_right]
  simp_rw [he]
  exact hr

theorem QuadrilateralCore.radial (K : QuadrilateralCore D) :
    RadialCover (List.ofFn (fun i => (K.edge i).edgePoint)) := by
  have hr := two_triangles_radial_of_opposite K.opposite coreRadius_pos K.carrier
  have he (i : Fin 4) : (K.edge i).edgePoint=
      (D.prepared.center (K.label i),D.prepared.center (K.label (next (by decide) i))) := by
    rw [DiskCovering.N14.Lower.Classification.GuardedEdge.edgePoint,K.edge_left,K.edge_right]
  simp_rw [he]
  exact hr

/-- Auxiliary coordinates on four different existing sites. Only the
three or four actual inner sites need to occur in its range. -/
structure Chart where
  site : Fin 4 → Fin D.prepared.m
  injective : Function.Injective site
  contains_inner : ∀ i, i ∉ D.prepared.toPreparedCover.boundaryOwners → ∃ k, site k=i

namespace Chart
open DiskCovering.Geometry.Basic (length)
variable {D}

def active (H : Chart D) : Finset (Fin 4) := by
  classical
  exact Finset.univ.filter fun k => ∃ f : D.prepared.toPreparedCover.Face,
    D.IsInnerFace f ∧ f.val=DiskCovering.N14.Lower.Geometry.RadonFour.labels H.site k

theorem mem_active (H : Chart D) (k : Fin 4) : k∈H.active ↔
    ∃ f : D.prepared.toPreparedCover.Face,
      D.IsInnerFace f ∧ f.val=DiskCovering.N14.Lower.Geometry.RadonFour.labels H.site k := by
  classical
  simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem triple_subset (s : Finset (Fin 4)) (hs : s.card=3) :
    ∃ k, s=Finset.univ.erase k := by
  have h : ∀ s : Finset (Fin 4), s.card=3 →∃k,s=Finset.univ.erase k := by decide +kernel
  exact h s hs

theorem face_omit (H : Chart D) (f : D.prepared.toPreparedCover.Face)
    (hf : D.IsInnerFace f) : ∃ k∈H.active, f.val=DiskCovering.N14.Lower.Geometry.RadonFour.labels H.site k := by
  classical
  let s : Finset (Fin 4) := Finset.univ.filter (fun k => H.site k∈f.val)
  have hs : s.image H.site=f.val := by
    ext i
    constructor
    · intro hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hk).2
    · intro hi
      obtain ⟨k,hk⟩ := H.contains_inner i (hf i hi)
      exact Finset.mem_image.mpr ⟨k,by simp [s,hk,hi],hk⟩
  have hcard : s.card=3 := by
    rw [← Finset.card_image_of_injective s H.injective,hs,f.card]
  obtain ⟨k,hk⟩ := triple_subset s hcard
  have he : f.val=DiskCovering.N14.Lower.Geometry.RadonFour.labels H.site k := by rw [← hs,hk]; rfl
  exact ⟨k,(H.mem_active k).2 ⟨f,hf,he⟩,he⟩

theorem inner_iff (H : Chart D) (f : D.prepared.toPreparedCover.Face) :
    D.IsInnerFace f ↔ ∃k∈H.active, f.val=DiskCovering.N14.Lower.Geometry.RadonFour.labels H.site k := by
  constructor
  · exact H.face_omit f
  · rintro ⟨k,hk,he⟩
    obtain ⟨g,hg,hge⟩ := (H.mem_active k).1 hk
    have hfg : f=g := Subtype.ext (he.trans hge.symm)
    exact hfg.symm ▸ hg

theorem active_subset (H : Chart D) :
    H.active⊆DiskCovering.N14.Lower.Geometry.RadonFour.actualOmissions D.prepared.toPreparedCover H.site := by
  intro k hk
  obtain ⟨f,hf,he⟩ := (H.mem_active k).1 hk
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rw [← he]
  exact f.property

theorem active_card (H : Chart D) : H.active.card≤3 :=
  (Finset.card_le_card H.active_subset).trans
    (DiskCovering.N14.Lower.Geometry.RadonFour.actual_omissions_card_le_three D.prepared.toPreparedCover H.site H.injective)

theorem active_nonempty (H : Chart D) (hρ : ρ<radiusMajorant) : H.active.Nonempty := by
  obtain ⟨f,hf⟩ := D.innerFaces_nonempty hρ
  obtain ⟨k,hk,_⟩ := H.face_omit f ((D.mem_innerFaces f).1 hf)
  exact ⟨k,hk⟩

theorem same_sign (H : Chart D) {i j : Fin 4}
    (hi : i∈H.active) (hj : j∈H.active) (hij : i≠j) :
    0<DiskCovering.N14.Lower.Geometry.RadonFour.coefficient (D.prepared.center∘H.site) i *
      DiskCovering.N14.Lower.Geometry.RadonFour.coefficient (D.prepared.center∘H.site) j :=
  DiskCovering.N14.Lower.Geometry.RadonFour.actual_omissions_same_sign D.prepared.toPreparedCover H.site H.injective
    i (H.active_subset hi) j (H.active_subset hj) hij

theorem site_inner (H : Chart D) {i : Fin 4}
    (hi : ∃ k∈H.active, i≠k) : H.site i∉D.prepared.toPreparedCover.boundaryOwners := by
  obtain ⟨k,hk,hik⟩ := hi
  obtain ⟨f,hf,he⟩ := (H.mem_active k).1 hk
  apply hf
  rw [he]
  exact (DiskCovering.N14.Lower.Geometry.RadonFour.mem_labels H.site H.injective k i).2 hik

theorem carrier (H : Chart D) (hρ : ρ<radiusMajorant) (p : Point)
    (hp : length p≤coreRadius) : ∃ k∈H.active,
    p∈convexHull ℝ (↑((DiskCovering.N14.Lower.Geometry.RadonFour.labels H.site k).image D.prepared.center) : Set Point) := by
  obtain ⟨f,hf,hinner⟩ := D.closed_core_carrier hρ p hp
  obtain ⟨k,hk,he⟩ := H.face_omit f hinner
  exact ⟨k,hk,by rw [← he]; exact hf⟩

def UniqueEdge (s : Finset (Fin 4)) (i j : Fin 4) : Prop :=
  i≠j ∧ ∃ k∈s, i≠k ∧ j≠k ∧ ∀ l∈s, i≠l → j≠l → l=k

instance (s : Finset (Fin 4)) (i j : Fin 4) : Decidable (UniqueEdge s i j) := by
  unfold UniqueEdge
  infer_instance

theorem edge_exists (H : Chart D) (i j : Fin 4) (h : UniqueEdge H.active i j) :
    ∃ E : GuardedEdge D, E.left=H.site i ∧ E.right=H.site j := by
  obtain ⟨hij,k,hk,hik,hjk,hunique⟩ := h
  obtain ⟨f,hf,he⟩ := (H.mem_active k).1 hk
  have hi : H.site i∈f.val := by rw [he]; exact (DiskCovering.N14.Lower.Geometry.RadonFour.mem_labels H.site H.injective k i).2 hik
  have hj : H.site j∈f.val := by rw [he]; exact (DiskCovering.N14.Lower.Geometry.RadonFour.mem_labels H.site H.injective k j).2 hjk
  have hone (g : D.prepared.toPreparedCover.Face) (hg : D.IsInnerFace g)
      (hig : H.site i∈g.val) (hjg : H.site j∈g.val) : g=f := by
    obtain ⟨l,hl,hgl⟩ := H.face_omit g hg
    have hil : i≠l := (DiskCovering.N14.Lower.Geometry.RadonFour.mem_labels H.site H.injective l i).1 (hgl ▸ hig)
    have hjl : j≠l := (DiskCovering.N14.Lower.Geometry.RadonFour.mem_labels H.site H.injective l j).1 (hgl ▸ hjg)
    have hlk := hunique l hl hil hjl
    exact Subtype.ext (hgl.trans (by rw [hlk,← he]))
  obtain ⟨guard,g,hgf,hg,_,_,_⟩ := D.boundary_edge_guard f hf (H.injective.ne hij) hi hj hone
  refine ⟨⟨H.site i,H.site j,g,guard,?_,?_,?_⟩,rfl,rfl⟩ <;> rw [hg] <;> simp

def edge (H : Chart D) (i j : Fin 4) (h : UniqueEdge H.active i j) : GuardedEdge D :=
  Classical.choose (H.edge_exists i j h)

theorem edge_left (H : Chart D) (i j : Fin 4) (h : UniqueEdge H.active i j) :
    (H.edge i j h).left=H.site i := (Classical.choose_spec (H.edge_exists i j h)).1
theorem edge_right (H : Chart D) (i j : Fin 4) (h : UniqueEdge H.active i j) :
    (H.edge i j h).right=H.site j := (Classical.choose_spec (H.edge_exists i j h)).2

theorem labels_zero (H : Chart D) :
    DiskCovering.N14.Lower.Geometry.RadonFour.labels H.site 0={H.site 1,H.site 2,H.site 3} := by
  have h : (Finset.univ.erase (0 : Fin 4))={1,2,3} := by decide +kernel
  rw [DiskCovering.N14.Lower.Geometry.RadonFour.labels,h]
  simp
theorem labels_one (H : Chart D) :
    DiskCovering.N14.Lower.Geometry.RadonFour.labels H.site 1={H.site 0,H.site 2,H.site 3} := by
  have h : (Finset.univ.erase (1 : Fin 4))={0,2,3} := by decide +kernel
  rw [DiskCovering.N14.Lower.Geometry.RadonFour.labels,h]
  simp
theorem labels_two (H : Chart D) :
    DiskCovering.N14.Lower.Geometry.RadonFour.labels H.site 2={H.site 0,H.site 1,H.site 3} := by
  have h : (Finset.univ.erase (2 : Fin 4))={0,1,3} := by decide +kernel
  rw [DiskCovering.N14.Lower.Geometry.RadonFour.labels,h]
  simp

def reindex (H : Chart D) (σ : Equiv.Perm (Fin 4)) : Chart D where
  site := H.site∘σ
  injective := H.injective.comp σ.injective
  contains_inner i hi := by
    obtain ⟨j,hj⟩ := H.contains_inner i hi
    exact ⟨σ.symm j,by simpa using hj⟩

theorem labels_reindex (H : Chart D) (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    DiskCovering.N14.Lower.Geometry.RadonFour.labels (H.reindex σ).site k = DiskCovering.N14.Lower.Geometry.RadonFour.labels H.site (σ k) := by
  classical
  ext i
  constructor
  · rintro hi
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hi
    refine Finset.mem_image.mpr ⟨σ j,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,hji⟩
    exact fun he => (Finset.mem_erase.mp hj).1 (σ.injective he)
  · rintro hi
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hi
    refine Finset.mem_image.mpr ⟨σ.symm j,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,?_⟩
    · intro he
      apply (Finset.mem_erase.mp hj).1
      simpa using congrArg σ he
    · simpa only [reindex,Function.comp_apply,Equiv.apply_symm_apply] using hji

theorem active_reindex (H : Chart D) (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    k∈(H.reindex σ).active ↔ σ k∈H.active := by
  rw [(H.reindex σ).mem_active,H.mem_active,H.labels_reindex]

end Chart

theorem chart_exists (hρ : ρ<radiusMajorant) : Nonempty (Chart D) := by
  classical
  let I := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.prepared.center
  have hcount := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card D.prepared.center
  have hboundary := D.boundaryCount_eq_actual_owners
  have htotal := D.boundary_add_inner
  have hfour := D.innerCount_le_four hρ
  have hten := D.ten_le_boundaryCount hρ
  have hB := D.boundaryCount_le_actual_sites
  have hI : I.card≤4 := by
    change (unitBoundaryCells D.prepared.center).card+I.card=D.prepared.m at hcount
    change D.boundaryCount=(unitBoundaryCells D.prepared.center).card at hboundary
    omega
  have hm : 4≤(Finset.univ : Finset (Fin D.prepared.m)).card := by simp; omega
  obtain ⟨s,hIs,_,hs⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ I) hI hm
  let f : Fin 4 ↪o Fin D.prepared.m := s.orderEmbOfFin hs
  refine ⟨⟨f,f.injective,?_⟩⟩
  intro i hi
  have himem : i∈s := hIs (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr hi)
  have hmem : i∈Finset.univ.image f := by
    dsimp only [f]
    rw [Finset.image_orderEmbOfFin_univ]
    exact himem
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hmem
  exact ⟨j,hj⟩

private theorem finite_shapes : ∀ s : Finset (Fin 4), s.Nonempty → s.card≤3 →
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ i, σ i∈s ↔ i∈({0} : Finset (Fin 4))) ∨
      (∀ i, σ i∈s ↔ i∈({0,1} : Finset (Fin 4))) ∨
      (∀ i, σ i∈s ↔ i∈({0,1,2} : Finset (Fin 4))) := by
  decide +kernel

theorem normalized_chart_exists (hρ : ρ<radiusMajorant) :
    ∃ H : Chart D, H.active={0} ∨ H.active={0,1} ∨ H.active={0,1,2} := by
  obtain ⟨H⟩ := chart_exists D hρ
  obtain ⟨σ,hσ⟩ := finite_shapes H.active (H.active_nonempty hρ) H.active_card
  refine ⟨H.reindex σ,?_⟩
  rcases hσ with h | h | h
  · exact Or.inl (Finset.ext (fun i => (H.active_reindex σ i).trans (h i)))
  · exact Or.inr (Or.inl (Finset.ext (fun i => (H.active_reindex σ i).trans (h i))))
  · exact Or.inr (Or.inr (Finset.ext (fun i => (H.active_reindex σ i).trans (h i))))

private def singleIndex : Fin 3 → Fin 4 := ![1,2,3]
private def starIndex : Fin 3 → Fin 4 := ![0,1,2]
private def quadIndex : Fin 4 → Fin 4 := ![2,1,3,0]

private theorem triangle_of_chart (H : Chart D) (index : Fin 3 → Fin 4)
    (hinj : Function.Injective index)
    (hinner : ∀i, ∃k∈H.active,index i≠k)
    (hedge : ∀i, Chart.UniqueEdge H.active (index i) (index (next (by decide) i)))
    (hcore : ∀ p, length p≤coreRadius →
      InTriangle (D.prepared.center (H.site (index 0)))
        (D.prepared.center (H.site (index 1))) (D.prepared.center (H.site (index 2))) p) :
    Nonempty (TriangleCore D) := by
  refine ⟨⟨H.site∘index,H.injective.comp hinj,fun i => H.site_inner (hinner i),hcore,
    (fun i => H.edge (index i) (index (next (by decide) i)) (hedge i)),?_,?_⟩⟩
  · intro i
    exact H.edge_left _ _ _
  · intro i
    exact H.edge_right _ _ _

theorem single_core (hρ : ρ<radiusMajorant) (H : Chart D)
    (hactive : H.active={0}) : Nonempty (TriangleCore D) := by
  apply triangle_of_chart D H singleIndex (by decide +kernel)
  · have h : ∀i : Fin 3, ∃k∈({0} : Finset (Fin 4)),singleIndex i≠k := by decide +kernel
    simpa only [hactive] using h
  · have h : ∀i : Fin 3, Chart.UniqueEdge ({0} : Finset (Fin 4))
        (singleIndex i) (singleIndex (next (by decide) i)) := by decide +kernel
    simpa only [hactive] using h
  · intro p hp
    obtain ⟨k,hk,hp'⟩ := H.carrier hρ p hp
    have hk0 : k=0 := by simpa only [hactive,Finset.mem_singleton] using hk
    subst k
    apply inTriangle_of_mem_convexHull
    change p∈convexHull ℝ ({D.prepared.center (H.site 1),
      D.prepared.center (H.site 2),D.prepared.center (H.site 3)} : Set Point)
    simpa only [H.labels_zero,Finset.image_insert,Finset.image_singleton,
      Finset.coe_insert,Finset.coe_singleton] using hp'

/-- Three omitted coefficients of the same sign force the fourth point
inside their triangle. This is the entire geometric content of the star
case; no generic triangulation theorem is required. -/
private theorem star_center (p : Fin 4 → Point)
    (h01 : 0<DiskCovering.N14.Lower.Geometry.RadonFour.coefficient p 0*DiskCovering.N14.Lower.Geometry.RadonFour.coefficient p 1)
    (h02 : 0<DiskCovering.N14.Lower.Geometry.RadonFour.coefficient p 0*DiskCovering.N14.Lower.Geometry.RadonFour.coefficient p 2) :
    InTriangle (p 0) (p 1) (p 2) (p 3) := by
  have hr0 : DiskCovering.N14.Lower.Geometry.RadonFour.coefficient p 0=orient (p 1) (p 2) (p 3) := rfl
  have hr1 : DiskCovering.N14.Lower.Geometry.RadonFour.coefficient p 1=orient (p 2) (p 0) (p 3) := by
    dsimp [DiskCovering.N14.Lower.Geometry.RadonFour.coefficient,DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r1,
      DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2,DiskCovering.Geometry.Basic.PerturbationCurve.orientation,orient,cross,vsub]
    ring
  have hr2 : DiskCovering.N14.Lower.Geometry.RadonFour.coefficient p 2=orient (p 0) (p 1) (p 3) := rfl
  rw [hr0,hr1] at h01
  rw [hr0,hr2] at h02
  have hn : orient (p 1) (p 2) (p 3)≠0 := by
    intro he
    rw [he,zero_mul] at h01
    exact (lt_irrefl _) h01
  have hsum := orient_sum (p 0) (p 1) (p 2) (p 3)
  rcases lt_or_gt_of_ne hn with h0 | h0
  · have h1 : orient (p 2) (p 0) (p 3)<0 := by
      by_contra! hn
      have := mul_nonpos_of_nonpos_of_nonneg h0.le hn
      linarith
    have h2 : orient (p 0) (p 1) (p 3)<0 := by
      by_contra! hn
      have := mul_nonpos_of_nonpos_of_nonneg h0.le hn
      linarith
    have harea : 0<orient (p 2) (p 1) (p 0) := by
      have he : orient (p 2) (p 1) (p 0) = -orient (p 0) (p 1) (p 2) := by
        dsimp [orient,cross,vsub]
        ring
      rw [he]
      linarith
    apply DiskCovering.Geometry.Rod.MeshCertificate.triangle_reverse.mpr
    exact triangle_of_halfplanes harea
      (by rw [orient_reverse]; linarith)
      (by rw [orient_reverse]; linarith)
      (by rw [orient_reverse]; linarith)
  · have h1 : 0<orient (p 2) (p 0) (p 3) := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos h0.le hn
      linarith
    have h2 : 0<orient (p 0) (p 1) (p 3) := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos h0.le hn
      linarith
    exact triangle_of_halfplanes (by linarith) h2.le h0.le h1.le

theorem star_core (hρ : ρ<radiusMajorant) (H : Chart D)
    (hactive : H.active={0,1,2}) : Nonempty (TriangleCore D) := by
  have h01 := H.same_sign (i := 0) (j := 1) (by simp [hactive]) (by simp [hactive]) (by decide)
  have h02 := H.same_sign (i := 0) (j := 2) (by simp [hactive]) (by simp [hactive]) (by decide)
  have hu := star_center (D.prepared.center∘H.site) h01 h02
  have harea : orient (D.prepared.center (H.site 0)) (D.prepared.center (H.site 1))
      (D.prepared.center (H.site 2))≠0 :=
    D.prepared.general_position.no_three _ _ _ (H.injective.ne (by decide))
      (H.injective.ne (by decide)) (H.injective.ne (by decide))
  apply triangle_of_chart D H starIndex (by decide +kernel)
  · have h : ∀i : Fin 3, ∃k∈({0,1,2} : Finset (Fin 4)),starIndex i≠k := by decide +kernel
    simpa only [hactive] using h
  · have h : ∀i : Fin 3, Chart.UniqueEdge ({0,1,2} : Finset (Fin 4))
        (starIndex i) (starIndex (next (by decide) i)) := by decide +kernel
    simpa only [hactive] using h
  · intro p hp
    apply star_subset_triangle_ne_zero harea hu
    obtain ⟨k,hk,hp'⟩ := H.carrier hρ p hp
    have hk' : k=0 ∨ k=1 ∨ k=2 := by simpa only
      [hactive,Finset.mem_insert,Finset.mem_singleton] using hk
    rcases hk' with rfl | rfl | rfl
    · have ht : InTriangle (D.prepared.center (H.site 1))
          (D.prepared.center (H.site 2)) (D.prepared.center (H.site 3)) p := by
        apply inTriangle_of_mem_convexHull
        simpa only [H.labels_zero,Finset.image_insert,Finset.image_singleton,
          Finset.coe_insert,Finset.coe_singleton] using hp'
      exact Or.inr (Or.inl (DiskCovering.Geometry.Rod.MeshCertificate.triangle_cycle.mp
        (DiskCovering.Geometry.Rod.MeshCertificate.triangle_cycle.mp ht)))
    · have ht : InTriangle (D.prepared.center (H.site 0))
          (D.prepared.center (H.site 2)) (D.prepared.center (H.site 3)) p := by
        apply inTriangle_of_mem_convexHull
        simpa only [H.labels_one,Finset.image_insert,Finset.image_singleton,
          Finset.coe_insert,Finset.coe_singleton] using hp'
      exact Or.inr (Or.inr (DiskCovering.Geometry.Rod.MeshCertificate.triangle_reverse.mp ht))
    · have ht : InTriangle (D.prepared.center (H.site 0))
          (D.prepared.center (H.site 1)) (D.prepared.center (H.site 3)) p := by
        apply inTriangle_of_mem_convexHull
        simpa only [H.labels_two,Finset.image_insert,Finset.image_singleton,
          Finset.coe_insert,Finset.coe_singleton] using hp'
      exact Or.inl (DiskCovering.Geometry.Rod.MeshCertificate.triangle_cycle.mp (DiskCovering.Geometry.Rod.MeshCertificate.triangle_cycle.mp ht))

theorem pair_core (hρ : ρ<radiusMajorant) (H : Chart D)
    (hactive : H.active={0,1}) : Nonempty (QuadrilateralCore D) := by
  let label : Fin 4 → Fin D.prepared.m := H.site∘quadIndex
  have hinner : ∀i : Fin 4, ∃k∈H.active,quadIndex i≠k := by
    have h : ∀i : Fin 4, ∃k∈({0,1} : Finset (Fin 4)),quadIndex i≠k := by decide +kernel
    simpa only [hactive] using h
  have hedge : ∀i : Fin 4, Chart.UniqueEdge H.active
      (quadIndex i) (quadIndex (next (by decide) i)) := by
    have h : ∀i : Fin 4, Chart.UniqueEdge ({0,1} : Finset (Fin 4))
        (quadIndex i) (quadIndex (next (by decide) i)) := by decide +kernel
    simpa only [hactive] using h
  refine ⟨⟨label,H.injective.comp (by decide +kernel),
    fun i => H.site_inner (hinner i),?_,?_,?_,?_,?_,
    (fun i => H.edge (quadIndex i) (quadIndex (next (by decide) i)) (hedge i)),?_,?_⟩⟩
  · have h := H.same_sign (i := 0) (j := 1)
      (by simp [hactive]) (by simp [hactive]) (by decide)
    have he : DiskCovering.N14.Lower.Geometry.RadonFour.coefficient (D.prepared.center∘H.site) 0 *
        DiskCovering.N14.Lower.Geometry.RadonFour.coefficient (D.prepared.center∘H.site) 1 =
      -(orient (D.prepared.center (label 0)) (D.prepared.center (label 2))
          (D.prepared.center (label 1))*
        orient (D.prepared.center (label 0)) (D.prepared.center (label 2))
          (D.prepared.center (label 3))) := by
      dsimp [label,quadIndex,DiskCovering.N14.Lower.Geometry.RadonFour.coefficient,DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r0,
        DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.r1,DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.orient2,
        DiskCovering.Geometry.Basic.PerturbationCurve.orientation,orient,cross,vsub]
      ring
    rw [he] at h
    linarith
  · obtain ⟨f,_,hf⟩ := (H.mem_active 0).mp (by simp [hactive])
    exact ⟨f, by
      convert! hf using 1
      ext v
      simp [label, quadIndex, H.labels_zero]
      tauto⟩
  · obtain ⟨f,_,hf⟩ := (H.mem_active 1).mp (by simp [hactive])
    exact ⟨f, by
      convert! hf using 1
      ext v
      simp [label, quadIndex, H.labels_one]
      tauto⟩
  · intro f
    rw [H.inner_iff]
    constructor
    · rintro ⟨k,hk,he⟩
      have hk' : k=0 ∨ k=1 := by simpa only [hactive,Finset.mem_insert,Finset.mem_singleton] using hk
      rcases hk' with rfl | rfl
      · apply Or.inl
        convert! he using 1
        ext v
        simp [label, quadIndex, H.labels_zero]
        tauto
      · apply Or.inr
        convert! he using 1
        ext v
        simp [label, quadIndex, H.labels_one]
        tauto
    · intro hf
      rcases hf with hf | hf
      · refine ⟨0,by simp [hactive],?_⟩
        convert! hf using 1
        ext v
        simp [label, quadIndex, H.labels_zero]
        tauto
      · refine ⟨1,by simp [hactive],?_⟩
        convert! hf using 1
        ext v
        simp [label, quadIndex, H.labels_one]
        tauto
  · intro p hp
    obtain ⟨k,hk,hp'⟩ := H.carrier hρ p hp
    have hk' : k=0 ∨ k=1 := by simpa only [hactive,Finset.mem_insert,Finset.mem_singleton] using hk
    rcases hk' with rfl | rfl
    · have ht : InTriangle (D.prepared.center (H.site 1))
          (D.prepared.center (H.site 2)) (D.prepared.center (H.site 3)) p := by
        apply inTriangle_of_mem_convexHull
        simpa only [H.labels_zero,Finset.image_insert,Finset.image_singleton,
          Finset.coe_insert,Finset.coe_singleton] using hp'
      exact Or.inl (DiskCovering.Geometry.Rod.MeshCertificate.triangle_cycle.mp ht)
    · have ht : InTriangle (D.prepared.center (H.site 0))
          (D.prepared.center (H.site 2)) (D.prepared.center (H.site 3)) p := by
        apply inTriangle_of_mem_convexHull
        simpa only [H.labels_one,Finset.image_insert,Finset.image_singleton,
          Finset.coe_insert,Finset.coe_singleton] using hp'
      exact Or.inr (DiskCovering.Geometry.Rod.MeshCertificate.triangle_reverse.mp ht)
  · intro i
    exact H.edge_left _ _ _
  · intro i
    exact H.edge_right _ _ _

/-- Every strict prepared competitor has a genuine three-edge or four-edge
core boundary. The single-face and three-face star cases are both delivered
as a three-edge boundary, with each edge's own real BII witness. -/
theorem small_core (hρ : ρ<radiusMajorant) :
    Nonempty (TriangleCore D) ∨ Nonempty (QuadrilateralCore D) := by
  obtain ⟨H,hH⟩ := normalized_chart_exists D hρ
  rcases hH with h | h | h
  · exact Or.inl (single_core D hρ H h)
  · exact Or.inr (pair_core D hρ H h)
  · exact Or.inl (star_core D hρ H h)

theorem QuadrilateralCore.fourteen (K : QuadrilateralCore D)
    (hB : D.boundaryCount=10) : D.prepared.m=14 := by
  classical
  let I := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.prepared.center
  have hsub : Finset.univ.image K.label⊆I := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (K.inner j)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ K.injective] at hc
  have hc' : 4≤I.card := by simpa using hc
  have ht := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card D.prepared.center
  have hb := D.boundaryCount_eq_actual_owners
  change D.boundaryCount=(unitBoundaryCells D.prepared.center).card at hb
  change (unitBoundaryCells D.prepared.center).card+I.card=D.prepared.m at ht
  have hm := D.prepared.within_budget
  omega

theorem QuadrilateralCore.guards_injective (K : QuadrilateralCore D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10) :
    Function.Injective (fun i => (K.edge i).guard) :=
  DiskCovering.N14.Lower.Classification.CapacityExclusion.quadrilateral_guards_injective hρ hB K.label K.edge
    K.edge_left K.edge_right (QuadrilateralCore.radial D K)

/-- Capacity removes both triangular possibilities, leaving exactly the
four-site carrier and all fourteen original prepared sites. -/
theorem B10_quad (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10) :
    Nonempty (QuadrilateralCore D) ∧ D.prepared.m=14 := by
  rcases small_core D hρ with h | h
  · obtain ⟨K⟩ := h
    exact (DiskCovering.N14.Lower.Classification.CapacityExclusion.triangle_impossible hρ hB K.label K.edge
      K.edge_left K.edge_right (TriangleCore.radial D K)).elim
  · obtain ⟨K⟩ := h
    exact ⟨⟨K⟩,QuadrilateralCore.fourteen D K hB⟩

theorem B11_triangle (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11) :
    Nonempty (TriangleCore D) := by
  classical
  rcases small_core D hρ with h | h
  · exact h
  · obtain ⟨K⟩ := h
    let I := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.prepared.center
    have hsub : Finset.univ.image K.label⊆I := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (K.inner j)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ K.injective] at hc
    have hc' : 4≤I.card := by simpa using hc
    have ht := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card D.prepared.center
    have hb := D.boundaryCount_eq_actual_owners
    change D.boundaryCount=(unitBoundaryCells D.prepared.center).card at hb
    change (unitBoundaryCells D.prepared.center).card+I.card=D.prepared.m at ht
    have hm := D.prepared.within_budget
    omega

end
end DiskCovering.N14.Lower.Classification.SmallCore
