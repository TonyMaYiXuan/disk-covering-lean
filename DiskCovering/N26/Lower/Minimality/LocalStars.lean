module

public import DiskCovering.N26.Lower.Minimality.AttachmentGraph
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar
public import DiskCovering.Geometry.Radial.BoundaryPathSpan

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.LocalStars
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Classification.ActualCentral
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N26.Lower.Residual Residual.FanTopology DiskCovering.N26.Lower.Minimality.RimSelection
open scoped Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R)

def TrueFace (a b c : Fin D.m) : Prop :=
  ∃ f : D.Face, f.val={a,b,c} ∧ (a,b)∈directedEdges (positiveTriangle f)

theorem TrueFace.rotate {a b c : Fin D.m} (h : TrueFace D a b c) : TrueFace D b c a := by
  obtain ⟨f,hf,edge⟩ := h
  obtain ⟨v,hv,ha,hb,hab,hbv,hav,_⟩ := directed_edge_owners D.normalizedCover f edge
  have vc : v=c := by simpa only [hf,Finset.mem_insert,Finset.mem_singleton,Ne.symm hav,Ne.symm hbv,
      false_or] using hv
  subst v
  have m : c∈(positiveTriangle f).vertices := (positiveTriangle_vertices f).symm ▸ hv
  exact ⟨f,hf.trans (by ext z; simp [or_comm,or_left_comm]),
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover f) edge m hav.symm hbv.symm).1⟩

theorem TrueFace.adjacent {a b c : Fin D.m} (h : TrueFace D a b c) : VoronoiAdjacent D.center a b := by
  obtain ⟨f,_,e⟩ := h
  obtain ⟨_,_,ha,hb,ne,_⟩ := directed_edge_owners D.normalizedCover f e
  exact ⟨ne,f.witness,f.witness_mem D.normalizedCover.no_three_collinear a ha,
    f.witness_mem D.normalizedCover.no_three_collinear b hb⟩

theorem next_owner {z : Fin D.m} {a b : Fin D.B} (hR : R≤workingUpper) (hb : D.B=14)
    (h : TrueFace D (D.boundary.owner a) (D.boundary.owner b) z) : b=D.boundary.next a := by
  rcases DiskCovering.N26.Lower.Minimality.BoundaryCaps26.fourteen_no_owner_chord D hR D.within_budget hb a b (h.adjacent D) with e|e
  · exact e
  · obtain ⟨f,hf,dir⟩ := h
    have ha : D.boundary.owner a∈f.val := by rw [hf]; simp
    have hb' : D.boundary.owner b∈f.val := by rw [hf]; simp
    have back := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed D.boundary D.normalizedCover D.rho_half b f
      hb' (e ▸ ha)
    exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f dir (e.symm ▸ back)).elim

/-- Two actual spokes to the same site support at most three original owner
steps. This also excludes two length-two arms on one triangular attachment. -/
theorem span_two {z : Fin D.m} (hR : R≤workingUpper) (hb : D.B=14)
    {i j : Fin D.B} (iz : VoronoiAdjacent D.center (D.boundary.owner i) z)
    (zj : VoronoiAdjacent D.center z (D.boundary.owner j)) : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan i j≤3 := by
  let p : (siteGraph D.center).Walk (D.boundary.owner i) (D.boundary.owner j) :=
    .cons iz (.cons zj .nil)
  have cut : (3:ℝ)*workingUpper < Real.sin ((Real.pi/2)/2) := by
    rw [show (Real.pi/2)/2=Real.pi/4 by ring,Real.sin_pi_div_four]
    have two := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
    dsimp [workingUpper]
    nlinarith only [two,Real.sqrt_nonneg 2]
  have hs (a : Fin D.B) : (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) a≤(76/1000 : ℝ) := by
    have h := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical D.boundary) D.normalizedCover D.rho_half
      (DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering (D.rho_lt.trans_le hR).le) a
    exact h.2.trans (Classification.SupportTangents.max_arc_le.trans (by norm_num [Classification.SupportTangents.arcCap]))
  have hc : D.boundary.count = D.B := rfl
  have lim := DiskCovering.Geometry.Radial.BoundaryPathSpan.BoundaryCycle.owner_path_span D.boundary D.covering
    (U:=workingUpper) (A:=76/1000) (θ:=Real.pi/2) (ℓ:=2) (M:=9)
    (D.rho_lt.trans_le hR).le (by norm_num) hs (by positivity) (by linarith [Real.pi_pos])
    (by rw [show (((2:ℕ):ℝ)+1)=3 by norm_num]; exact cut)
    (by norm_num; linarith [Real.pi_pos]) (by omega) (by omega) p (Nat.le_refl 2)
  omega

/-- Two actual spokes to the same site support at most four original owner
steps. This bound uses the original fifteen-owner cycle. -/
theorem span_two_fifteen {z : Fin D.m} (hR : R≤workingUpper) (hb : D.B=15)
    {i j : Fin D.B} (iz : VoronoiAdjacent D.center (D.boundary.owner i) z)
    (zj : VoronoiAdjacent D.center z (D.boundary.owner j)) : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan i j≤4 := by
  let p : (siteGraph D.center).Walk (D.boundary.owner i) (D.boundary.owner j) :=
    .cons iz (.cons zj .nil)
  have cut : (3:ℝ)*workingUpper < Real.sin ((Real.pi/2)/2) := by
    rw [show (Real.pi/2)/2=Real.pi/4 by ring,Real.sin_pi_div_four]
    have two := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
    dsimp [workingUpper]
    nlinarith only [two,Real.sqrt_nonneg 2]
  have hs (a : Fin D.B) : (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) a≤(76/1000 : ℝ) := by
    have h := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical D.boundary) D.normalizedCover D.rho_half
      (DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering (D.rho_lt.trans_le hR).le) a
    exact h.2.trans (Classification.SupportTangents.max_arc_le.trans (by norm_num [Classification.SupportTangents.arcCap]))
  have hc : D.boundary.count = D.B := rfl
  have lim := DiskCovering.Geometry.Radial.BoundaryPathSpan.BoundaryCycle.owner_path_span D.boundary D.covering
    (U:=workingUpper) (A:=76/1000) (θ:=Real.pi/2) (ℓ:=2) (M:=9)
    (D.rho_lt.trans_le hR).le (by norm_num) hs (by positivity) (by linarith [Real.pi_pos])
    (by rw [show (((2:ℕ):ℝ)+1)=3 by norm_num]; exact cut)
    (by norm_num; linarith [Real.pi_pos]) (by omega) (by omega) p (Nat.le_refl 2)
  omega


structure Star (z : Fin D.m) where
  size : ℕ
  four : 4≤size
  vertex : Fin size ↪ Fin D.m
  adjacent : ∀ i,VoronoiAdjacent D.center z (vertex i)
  face : Fin size ≃ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace D.center z
  vertices : ∀ i,(face i).val.val={z,vertex i,vertex (finRotate size i)}
  radial : ∀ i,(z,vertex i)∈directedEdges (positiveTriangle (face i).val)

theorem star_exists {z : Fin D.m} (zi : z∈interiorSites D.center) : Nonempty (Star D z) := by
  let k := (neighbors D.center z).card
  have hz := mem_interiorSites.mp zi
  have low := interior_degree_at_least_four D.normalizedCover D.prepared.private_points z hz
  obtain ⟨v,F,cycle⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle (k:=k) D.normalizedCover hz rfl
  let w := fun j : Fin k => (v j).val
  have inject : Function.Injective w := by
    intro i j eq
    have e : v i=v j := Subtype.ext eq
    exact F.injective (by rw [(cycle i).2,(cycle j).2,e])
  refine ⟨⟨k,low,⟨w,inject⟩,fun j => (v j).property,F,?_,?_⟩⟩
  · intro j
    rw [(cycle j).2]
    simpa [w,(cycle j).1] using (step D.normalizedCover hz (v j)).complete_faces
  · intro j
    rw [(cycle j).2]
    exact (step D.normalizedCover hz (v j)).radial_edge

namespace Star
variable {D} {z : Fin D.m} (S : Star D z)

def atN (i : Fin S.size) (j : ℕ) := ((finRotate S.size)^[j] i)
def node (i : Fin S.size) (j : ℕ) := S.vertex (S.atN i j)

theorem next (i : Fin S.size) (j : ℕ) : S.atN i (j+1)=finRotate S.size (S.atN i j) :=
  Function.iterate_succ_apply' _ _ _

theorem row (i : Fin S.size) (j : ℕ) : TrueFace D z (S.node i j) (S.node i (j+1)) :=
  ⟨(S.face (S.atN i j)).val,by simpa [node,S.next] using S.vertices (S.atN i j),S.radial (S.atN i j)⟩

theorem distinct (i : Fin S.size) {j k : ℕ} (hj : j<S.size) (hk : k<S.size)
    (ne : j≠k) : S.node i j≠S.node i k := by
  intro e
  have h : rotateAt i (⟨j,hj⟩ : Fin S.size)=rotateAt i (⟨k,hk⟩ : Fin S.size) := S.vertex.injective e
  exact ne (congrArg Fin.val ((rotateAt_bijective i).injective h))

theorem periodic (i : Fin S.size) : S.node i S.size=S.node i 0 := by
  apply congrArg S.vertex
  apply Fin.ext
  simp only [atN,finRotate_iterate_val,Nat.add_mod_right,Nat.add_zero]

theorem third_after {i : Fin S.size} {b c : Fin D.m} (eq : S.vertex i=b)
    (h : TrueFace D z b c) : S.vertex (finRotate S.size i)=c := by
  obtain ⟨f,hf,edge⟩ := h
  have same := directed_edge_unique D.normalizedCover f (S.face i).val (z,b) edge (eq ▸ S.radial i)
  have mem : S.vertex (finRotate S.size i)∈f.val := by rw [same,S.vertices]; simp
  have e : VoronoiAdjacent D.center z (S.vertex (finRotate S.size i)) := S.adjacent _
  have n₂ : S.vertex (finRotate S.size i)≠b := fun h => (DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne
    (by have := S.four; omega) i) (S.vertex.injective (h.trans eq.symm))
  simpa only [hf,Finset.mem_insert,Finset.mem_singleton,e.1.symm,n₂,false_or] using mem

end Star
end
end DiskCovering.N26.Lower.Minimality.LocalStars
