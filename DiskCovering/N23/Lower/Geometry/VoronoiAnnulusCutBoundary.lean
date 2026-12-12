module

public import DiskCovering.N23.Lower.Geometry.VoronoiAnnulusCutEdges

@[expose] public section

/-!
The full, explicit copied boundary: the opened outer owner cycle, the
opened reversed central rim, and the two sides of the cut.  The equality
is proved from the boundary computed using every copied original face.
It is valid before specializing the two cycle lengths.
-/

namespace DiskCovering.N23.Lower.Geometry.VoronoiAnnulusCut
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut (Vertex of_actual ownerIndex)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

def outerBoundaryEdge {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (C : BoundaryCycle c) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data c Q) (cut : Fin D.size)
    (j : Fin C.count) : Vertex n × Vertex n :=
  (Sum.inl (C.owner j), if C.next j = ownerIndex C D cut then Sum.inr 0
    else Sum.inl (C.owner (C.next j)))

def innerBoundaryEdge {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data c Q) (cut j : Fin D.size) : Vertex n × Vertex n :=
  (Sum.inl (D.vertex (finRotate D.size j)), if j = cut then Sum.inr 1 else Sum.inl (D.vertex j))

def boundaryEdges {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (C : BoundaryCycle c) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data c Q) (cut : Fin D.size) :
    Finset (Vertex n × Vertex n) :=
  Finset.univ.image (outerBoundaryEdge C D cut) ∪
    Finset.univ.image (innerBoundaryEdge D cut) ∪
      {(Sum.inr 0,Sum.inl (D.vertex cut)),
        (Sum.inr 1,Sum.inl (C.owner (ownerIndex C D cut)))}

theorem owner_ne_rim {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (C : BoundaryCycle c) (hQI : Q ⊆ interiorSites c)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data c Q) (j : Fin C.count) (k : Fin D.size) :
    C.owner j ≠ D.vertex k := by
  intro he
  exact (mem_interiorSites.mp (hQI (Finset.mem_inter.mp (D.vertex_mem k)).1)) (he ▸ C.owner_boundary j)

theorem outer_face_exterior {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (C : BoundaryCycle c) (hQI : Q ⊆ interiorSites c)
    (f : VoronoiFace c) {j : Fin C.count} (hj : C.owner j ∈ f.val) : ¬ f.val ⊆ Q := by
  intro hf
  exact (mem_interiorSites.mp (hQI (hf hj))) (C.owner_boundary j)

section Actual

variable {n : ℕ} {c : Fin n → Point} {r : ℝ}
variable (h : NormalizedCover c r) (root : InteriorVertex c)
variable (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
variable (hcard : 3 ≤ (originalBlock root).card)
variable (C : BoundaryCycle c) (hr : r < 1/2)
variable (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data c (originalBlock root)) (cut : Fin D.size)

local notation "K" => of_actual h root hroot hdeep hcard C hr D cut

private theorem K_outer : (K).outer = C.owner (ownerIndex C D cut) := rfl
private theorem K_outerLast :
    (K).outerLast = C.owner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev C (ownerIndex C D cut)) := rfl
private theorem K_inner : (K).inner = D.vertex cut := rfl
private theorem K_innerFirst :
    (K).innerFirst = D.vertex (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D cut) := rfl

private theorem allowed_of_mem_filter {p : VoronoiFace c → Prop} {dec : DecidablePred p}
    {f : VoronoiFace c} (hf : f ∈ @Finset.filter _ p dec Finset.univ) : p f := by
  let := dec
  exact (Finset.mem_filter.mp hf).2

theorem copy_outer_boundary (j : Fin C.count) (f : VoronoiFace c)
    (he : (C.owner j,C.owner (C.next j)) ∈ directedEdges (positiveTriangle f)) :
    ((K).copy f (C.owner j),(K).copy f (C.owner (C.next j))) = outerBoundaryEdge C D cut j := by
  obtain ⟨_, _, hsrc, hdst, _⟩ := directed_edge_owners h f he
  have hsrcCopy : (K).copy f (C.owner j) = Sum.inl (C.owner j) := by
    by_cases hj : j = ownerIndex C D cut
    · subst j
      exact (Data.copy_outer_initial (K)) f hsrc hdst
    · apply (K).copy_other f
      · exact fun hh => hj (C.owner_injective hh)
      · exact owner_ne_rim C (originalBlock_subset root) D j cut
  have hdstCopy : (K).copy f (C.owner (C.next j)) =
      if C.next j = ownerIndex C D cut then Sum.inr 0 else Sum.inl (C.owner (C.next j)) := by
    by_cases hj : C.next j = ownerIndex C D cut
    · rw [ite_eq_left hj, hj]
      apply (Data.copy_outer_terminal (K)) f (by rw [K_outer, ← hj]; exact hdst)
      have hprev := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.eq_prev_of_next C hj
      rw [K_outerLast, ← hprev]
      exact hsrc
    · rw [ite_eq_right hj]
      apply (K).copy_other f
      · exact fun hh => hj (C.owner_injective hh)
      · exact owner_ne_rim C (originalBlock_subset root) D (C.next j) cut
  exact Prod.ext hsrcCopy hdstCopy

theorem copy_inner_boundary (j : Fin D.size) (f : VoronoiFace c)
    (hf : ¬ f.val ⊆ originalBlock root)
    (he : (D.vertex (finRotate D.size j),D.vertex j) ∈ directedEdges (positiveTriangle f)) :
    ((K).copy f (D.vertex (finRotate D.size j)),(K).copy f (D.vertex j)) = innerBoundaryEdge D cut j := by
  obtain ⟨_, _, hsrc, hdst, _⟩ := directed_edge_owners h f he
  have hsrcCopy : (K).copy f (D.vertex (finRotate D.size j)) =
      Sum.inl (D.vertex (finRotate D.size j)) := by
    by_cases hj : finRotate D.size j = cut
    · rw [hj]
      apply (Data.copy_inner_initial (K)) f hf (by rw [K_inner, ← hj]; exact hsrc)
      have hprev : j = DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D cut := by
        apply (finRotate D.size).injective
        rw [hj,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous]
      rw [K_innerFirst, ← hprev]
      exact hdst
    · apply (K).copy_other f
      · exact (owner_ne_rim C (originalBlock_subset root) D
          (ownerIndex C D cut) (finRotate D.size j)).symm
      · exact fun hh => hj (D.vertex.injective hh)
  have hdstCopy : (K).copy f (D.vertex j) =
      if j = cut then Sum.inr 1 else Sum.inl (D.vertex j) := by
    by_cases hj : j = cut
    · subst j
      rw [ite_eq_left rfl]
      exact (Data.copy_inner_terminal (K)) f hf hdst hsrc
    · rw [ite_eq_right hj]
      apply (K).copy_other f
      · exact (owner_ne_rim C (originalBlock_subset root) D (ownerIndex C D cut) j).symm
      · exact fun hh => hj (D.vertex.injective hh)
  exact Prod.ext hsrcCopy hdstCopy

theorem original_boundary_eq : (Data.originalBoundary (K)) =
    DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges C ∪ (rim c (originalBlock root)).image Prod.swap := by
  unfold Data.originalBoundary
  convert (exterior_boundary_partition h C hr (originalBlock root)
    (originalBlock_subset root) D).1
  ext f
  simp [exteriorFaces]

/-- The boundary calculated from all copied original faces is exactly the
two opened cycles and the two gluing edges. -/
theorem computed_boundary : (Data.boundary (K)) = boundaryEdges C D cut := by
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    have hf' : ¬ f.val ⊆ originalBlock root := allowed_of_mem_filter hf
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hef
    rcases ((Data.boundary_copy_iff (K)) h f hf' hab).mp he with hbase | hcut
    · rw [original_boundary_eq h root hroot hdeep hcard C hr D cut] at hbase
      rcases Finset.mem_union.mp hbase with houter | hinner
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp houter
        have hj₀ := congrArg Prod.fst hj
        have hj₁ := congrArg Prod.snd hj
        rw [← hj₀,← hj₁]
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,
          (copy_outer_boundary h root hroot hdeep hcard C hr D cut j f
            (by rw [hj]; exact hab)).symm⟩
      · obtain ⟨d, hd, hde⟩ := Finset.mem_image.mp hinner
        rw [D.rim_complete] at hd
        obtain ⟨j,_,hjd⟩ := Finset.mem_image.mp hd
        have hpair : (D.vertex (finRotate D.size j),D.vertex j) = (a,b) := by
          simpa only [Prod.swap] using (congrArg Prod.swap hjd).trans hde
        have hj₀ := congrArg Prod.fst hpair
        have hj₁ := congrArg Prod.snd hpair
        rw [← hj₀,← hj₁]
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,
          (copy_inner_boundary h root hroot hdeep hcard C hr D cut j f hf'
            (by rw [hpair]; exact hab)).symm⟩
    · obtain ⟨_, _, haf, hbf, _⟩ := directed_edge_owners h f hab
      apply Finset.mem_union_right
      rcases hcut with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · have ho : (K).outer ∈ f.val := by simpa only [ha] using haf
        have hi : (K).inner ∈ f.val := by simpa only [hb] using hbf
        have hdir : ((K).outer,(K).inner) ∈ directedEdges (positiveTriangle f) := by
          simpa only [ha,hb] using hab
        have hs : (K).outerAfter f := ((Data.outerAfter_direction (K)) h f ho hi).mpr hdir
        rw [ha,hb,(K).cut_copy_pair h f hf' ho hi,ite_eq_left hs]
        exact Finset.mem_insert_self _ _
      · have hi : (K).inner ∈ f.val := by simpa only [ha] using haf
        have ho : (K).outer ∈ f.val := by simpa only [hb] using hbf
        have hdir : ((K).inner,(K).outer) ∈ directedEdges (positiveTriangle f) := by
          simpa only [ha,hb] using hab
        have hs : ¬ (K).outerAfter f := by
          intro hs
          exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse h f hdir
            (((Data.outerAfter_direction (K)) h f ho hi).mp hs)
        have hp := (K).cut_copy_pair h f hf' ho hi
        rw [ite_eq_right hs] at hp
        have hp' := congrArg Prod.swap hp
        dsimp only [Prod.swap] at hp'
        rw [ha,hb]
        change ((K).copy f (K).inner,(K).copy f (K).outer) ∈ _
        rw [hp', K_outer]
        simp
  · intro he
    rcases Finset.mem_union.mp he with hcycles | hcut
    · rcases Finset.mem_union.mp hcycles with houter | hinner
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp houter
        obtain ⟨f,hf⟩ := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outer_edge_face C h hr j
        obtain ⟨_, _, hsrc, _, _⟩ := directed_edge_owners h f hf
        have hf' := outer_face_exterior C (originalBlock_subset root) f hsrc
        have hbase : (C.owner j,C.owner (C.next j)) ∈ (Data.originalBoundary (K)) := by
          rw [original_boundary_eq h root hroot hdeep hcard C hr D cut]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
        rw [← copy_outer_boundary h root hroot hdeep hcard C hr D cut j f hf]
        exact ((Data.boundary_copy_iff (K)) h f hf' hf).mpr (Or.inl hbase)
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hinner
        have hf' := D.outside_not_subset (originalBlock_subset root) j
        have hbase : (D.vertex (finRotate D.size j),D.vertex j) ∈ (Data.originalBoundary (K)) := by
          rw [original_boundary_eq h root hroot hdeep hcard C hr D cut]
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr
            ⟨(D.vertex j,D.vertex (finRotate D.size j)),DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem D j,rfl⟩
        rw [← copy_inner_boundary h root hroot hdeep hcard C hr D cut j
          (D.outsideFace j) hf' (D.outside_edge j)]
        exact ((Data.boundary_copy_iff (K)) h (D.outsideFace j) hf' (D.outside_edge j)).mpr (Or.inl hbase)
    · have hc := (Data.cut_directions_mem (K)) h
      simp only [Finset.mem_insert,Finset.mem_singleton] at hcut
      rcases hcut with rfl | rfl
      · obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp hc.1
        have hf' : ¬ f.val ⊆ originalBlock root := allowed_of_mem_filter hf
        obtain ⟨_, _, ho, hi, _⟩ := directed_edge_owners h f hfe
        have hs : (K).outerAfter f := ((Data.outerAfter_direction (K)) h f ho hi).mpr hfe
        have hb := ((Data.boundary_copy_iff (K)) h f hf' hfe).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
        rw [(K).cut_copy_pair h f hf' ho hi,ite_eq_left hs] at hb
        exact hb
      · obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp hc.2
        have hf' : ¬ f.val ⊆ originalBlock root := allowed_of_mem_filter hf
        obtain ⟨_, _, hi, ho, _⟩ := directed_edge_owners h f hfe
        have hs : ¬ (K).outerAfter f := by
          intro hh
          exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse h f hfe
            (((Data.outerAfter_direction (K)) h f ho hi).mp hh)
        have hb := ((Data.boundary_copy_iff (K)) h f hf' hfe).mpr (Or.inr (Or.inr ⟨rfl,rfl⟩))
        have hp := congrArg Prod.swap ((K).cut_copy_pair h f hf' ho hi)
        rw [ite_eq_right hs] at hp
        dsimp only [Prod.swap] at hp
        rw [hp] at hb
        exact hb

end Actual


end
end DiskCovering.N23.Lower.Geometry.VoronoiAnnulusCut
