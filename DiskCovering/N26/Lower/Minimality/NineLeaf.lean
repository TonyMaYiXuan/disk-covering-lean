module

public import DiskCovering.N26.Lower.Minimality.NineRings
meta import DiskCovering.N26.Lower.Minimality.NineRings

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.NineLeaf
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Classification.ActualCentral
open DiskCovering.N26.Lower.Minimality.LocalStars DiskCovering.N26.Lower.Minimality.OwnerCuts DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N26.Lower.Minimality.AttachmentGraph
open scoped Classical
noncomputable section

private theorem offset15 {b : ℕ} (hb : b=15) (i j : Fin b) (ne : i≠j) (close : inTwo i j) :
    j=finRotate b i ∨ j=finRotate b (finRotate b i) ∨ i=finRotate b j ∨ i=finRotate b (finRotate b j) := by
  subst b; revert i j; native_decide

private theorem short_grows {b : ℕ} (hb : b=15) (a i j : Fin b)
    (small : distance (finCongr hb a) (finCongr hb i) ≤ 4)
    (edge : j=finRotate b i ∨ j=finRotate b (finRotate b i))
    (near : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a j≤4) :
    distance (finCongr hb a) (finCongr hb i)+1 ≤ distance (finCongr hb a) (finCongr hb j) ∧
      distance (finCongr hb a) (finCongr hb j)≤4 := by
  subst b; revert a i j; native_decide

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hb : D.B=15) (hR : R≤workingUpper)

include hb hR in
/-- An actual OOI face advances one or two positive original owner
steps. A directed step returning across an ear would duplicate the
ear's own positively oriented edge. -/
theorem micro_forward {z : Fin D.m} (zI : z∈interiorSites D.center) {a b : Fin D.B}
    (face : TrueFace D (D.boundary.owner a) (D.boundary.owner b) z) :
    b=D.boundary.next a ∨ b=D.boundary.next (D.boundary.next a) := by
  let B := D.boundary
  have edge := face.adjacent D
  have near := DiskCovering.N26.Lower.Minimality.BoundaryCaps26.adjacent_span B D.normalizedCover (D.rho_lt.trans_le hR).le D.within_budget
    (Or.inr hb) a b edge
  have h := offset15 hb a b (fun eq => edge.1 (congrArg B.owner eq)) near
  have step (j : Fin D.B) : finRotate D.B j=B.next j := ((DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate B) j).symm
  have two (j : Fin D.B) : finRotate D.B (finRotate D.B j)=B.next (B.next j) :=
    (congrArg (finRotate D.B) (step j)).trans (step (B.next j))
  rcases h with e|e|e|e
  · exact Or.inl (e.trans (step a))
  · exact Or.inr (e.trans (two a))
  · have backIndex : a=B.next b := e.trans (step b)
    obtain ⟨f,hf,dir⟩ := face
    have ha : D.boundary.owner a∈f.val := by rw [hf]; simp
    have hh : D.boundary.owner b∈f.val := by rw [hf]; simp
    have back := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed B D.normalizedCover D.rho_half b f hh (backIndex ▸ ha)
    exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f dir (backIndex.symm ▸ back)).elim
  · have afterEar : a=B.next (B.next b) := e.trans (two b)
    clear e
    subst a
    obtain ⟨g,_,_,gg,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar.exists_faces B D.normalizedCover D.rho_half
      D.normalizedCover D.prepared.private_points (by change 4≤D.B; omega) b edge
    let s := B.next b
    let t := B.next s
    have ba := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed B D.normalizedCover D.rho_half b g
      (by rw [gg]; simp) (by rw [gg]; simp)
    have tr : B.owner t∈(positiveTriangle g).vertices := by rw [positiveTriangle_vertices,gg]; simp [t,s]
    have ne : B.owner s≠B.owner t := B.neighbor_labels_ne (by change 2≤D.B; omega) s
    have back := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover g) ba tr
      edge.1 ne.symm).2
    obtain ⟨f,hf,dir⟩ := face
    have eq := directed_edge_unique D.normalizedCover f g _ dir back
    have zz : z∈g.val := eq ▸ (show z∈f.val by rw [hf]; simp)
    rw [gg] at zz
    simp only [Finset.mem_insert,Finset.mem_singleton] at zz
    rcases zz with he|he|he <;> exact (mem_interiorSites.mp zI (he.symm ▸ B.owner_boundary _)).elim

include hb hR in
/-- No original nonowner has a star entirely made of owners. Every
successive pair would advance one or two outer steps, while every
neighbor stays within four steps of the first through the central site. -/
theorem star_has_inner {z : Fin D.m} (zI : z∈interiorSites D.center) (S : Star D z) :
    ∃ j : Fin S.size,S.vertex j∈interiorSites D.center := by
  by_contra! all
  have own (j : Fin S.size) : S.vertex j∈unitBoundaryCells D.center := by
    by_contra no
    exact all j (mem_interiorSites.mpr no)
  let origin : Fin S.size := ⟨0,by have := S.four; omega⟩
  let a := fun k : ℕ => ((D.owner_iff _).mp (own (S.atN origin k))).choose
  have label (k : ℕ) : D.boundary.owner (a k)=S.node origin k :=
    ((D.owner_iff _).mp (own (S.atN origin k))).choose_spec
  have radial (k : ℕ) : VoronoiAdjacent D.center z (D.boundary.owner (a k)) := by
    rw [label]; exact S.adjacent _
  have step' (k : ℕ) : a (k+1)=finRotate D.B (a k) ∨ a (k+1)=finRotate D.B (finRotate D.B (a k)) := by
    have side := (S.row origin k).rotate D
    rw [←label,←label] at side
    simpa only [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] using micro_forward D hb hR zI side
  have boundsAt (k : ℕ) : k≤distance (finCongr hb (a 0)) (finCongr hb (a k)) ∧
      distance (finCongr hb (a 0)) (finCongr hb (a k))≤4 := by
    induction k with
    | zero =>
      have x := (finCongr hb (a 0)).isLt
      simp [distance,show (a 0).val+15-(a 0).val=15 by omega]
    | succ k ih =>
      have near := span_two_fifteen D hR hb (radial 0).symm (radial (k+1))
      have grow := short_grows hb (a 0) (a k) (a (k+1)) ih.2 (step' k) near
      exact ⟨by omega,grow.2⟩
  have hh := boundsAt 5
  omega

include hb hR in
/-- In a nonsaturated nine-shell competitor the unique exterior point
is joined to precisely one original inner neighbor, and that neighbor
is on the central rim. -/
theorem leaf_neighbor (A : Frame D.center D.rho D.boundary) (hm : D.m=26) (h9 : A.rim.size=9)
    (notFull : originalBlock A.root≠interiorSites D.center) :
    ∃ (x : Fin D.m) (i : Fin A.rim.size),extra A.root={x} ∧
      innerNeighbors D.center x={A.rim.vertex i} ∧ (deepSites D.center).card=1 := by
  rcases DiskCovering.N26.Lower.Minimality.NineRings.block_cases D A hb hm h9 with full|⟨x,ex,_,_,deepCount,_⟩
  · exact (notFull full.1).elim
  have xE : x∈extra A.root := by rw [ex]; simp
  have xI := (Finset.mem_sdiff.mp xE).1
  obtain ⟨S⟩ := star_exists D xI
  obtain ⟨j,jI⟩ := star_has_inner D hb hR xI S
  let v := S.vertex j
  let w := S.vertex (finRotate S.size j)
  have mem : v∈innerNeighbors D.center x := Finset.mem_inter.mpr ⟨mem_neighbors.mpr (S.adjacent j),jI⟩
  have bound := low_degree A.root xE
  rw [ex,Finset.card_singleton] at bound
  have eq : innerNeighbors D.center x={v} := by
    apply (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr mem) _).symm
    simpa using bound
  have wv : w≠v := S.vertex.injective.ne (DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := S.four; omega) j)
  have wO : w∈unitBoundaryCells D.center := by
    by_contra no
    have h : w∈innerNeighbors D.center x := Finset.mem_inter.mpr ⟨mem_neighbors.mpr (S.adjacent _),mem_interiorSites.mpr no⟩
    rw [eq,Finset.mem_singleton] at h
    exact wv h
  have vw : VoronoiAdjacent D.center v w := ((S.row j 0).rotate D).adjacent D
  have shell : v∈shellSites D.center := Finset.mem_filter.mpr ⟨jI,w,wO,vw⟩
  have vQ : v∈originalBlock A.root := by
    by_contra outside
    have ee : v∈extra A.root := Finset.mem_sdiff.mpr ⟨jI,outside⟩
    rw [ex,Finset.mem_singleton] at ee
    exact (S.adjacent j).1 ee.symm
  have both := Finset.mem_inter.mpr (And.intro vQ shell)
  rw [←A.rim.vertex_image] at both
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp both
  exact ⟨x,i,ex,hi.symm ▸ eq,deepCount⟩

end
end DiskCovering.N26.Lower.Minimality.NineLeaf
