module

public import DiskCovering.N27.Lower.Classification.ActualSectorFilling
public import DiskCovering.N27.Lower.Classification.OuterFanGrammar
public import DiskCovering.N27.Lower.Classification.CycleFilling
public import DiskCovering.Geometry.UnitDiskVoronoi.ActualLinks
public import DiskCovering.N27.Lower.Classification.PhysicalSupports
public import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.Geometry.Circle.CircleArcConvexity
public import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
public import DiskCovering.Geometry.FiniteComplex.FiniteIntervalCover
public import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.Geometry.Circle.HarmonicCircleMass
public import DiskCovering.Geometry.CentralPatch.DiskRayCone
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNeighborCircle
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink

@[expose] public section

open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one upperRadius)

section
/-! One injective finite labeling of the SAME physical closed sector.
Index zero is its original shell vertex. The remaining indices are the
complete original forward owner arc, including both endpoints. -/
namespace DiskCovering.N27.Lower.Classification.ActualSectorLabels

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N27.Lower.Classification.AnnularCutFilling DiskCovering.N27.Lower.Classification.SupportRunOrder DiskCovering.N27.Lower.Classification.ActualSectorFilling DiskCovering.N27.Lower.Classification.ActualOuterArc
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
variable (L : ActualSupportLift C D) (j : Fin D.size)

def count : ℕ := 1 + (width C D L j + 1)

def site : Fin (count C D L j) → Fin C.siteCount :=
  Fin.addCases (fun _ : Fin 1 => D.vertex j)
    (fun k : Fin (width C D L j+1) => ownerPoint C (start C D L j) k.val)

@[simp] theorem site_shell (i : Fin 1) :
    site C D L j (i.castAdd (width C D L j+1)) = D.vertex j := by
  simp only [site,Fin.addCases_left]

@[simp] theorem site_owner (i : Fin (width C D L j+1)) :
    site C D L j (Fin.natAdd 1 i) = ownerPoint C (start C D L j) i.val := by
  simp only [site,Fin.addCases_right]

theorem owner_point_injective : Function.Injective
    (fun k : Fin (width C D L j+1) => ownerPoint C (start C D L j) k.val) := by
  intro a b he
  have hpoint := C.ownerCycle.owner_injective he
  have ha := owner_position_point C (start C D L j)
    ⟨a.val,by have := a.isLt; have := width_lt C D L j; omega⟩
  have hb := owner_position_point C (start C D L j)
    ⟨b.val,by have := b.isLt; have := width_lt C D L j; omega⟩
  apply Fin.ext
  exact ha.symm.trans ((congrArg (DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j)) hpoint).trans hb)

theorem site_injective : Function.Injective (site C D L j) := by
  have hdis (i : Fin 1) (k : Fin (width C D L j+1)) :
      D.vertex j ≠ ownerPoint C (start C D L j) k.val := by
    intro he
    have hv := mem_interiorSites.mp (C.block_subset_nonowners
      (Finset.mem_inter.mp (D.vertex_mem j)).1)
    exact hv (he.symm ▸ C.ownerCycle.owner_boundary _)
  intro a
  refine Fin.addCases ?_ ?_ a
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b _
      exact congrArg (Fin.castAdd (width C D L j+1)) (Subsingleton.elim a b)
    · intro b he
      exact False.elim (hdis a b (by simpa only [site_shell,site_owner] using he))
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b he
      exact False.elim (hdis b a (by simpa only [site_shell,site_owner] using he.symm))
    · intro b he
      exact congrArg (Fin.natAdd 1)
        (owner_point_injective C D L j (by simpa only [site_owner] using he))

theorem site_mem (i : Fin (count C D L j)) : site C D L j i ∈ carrier C D L j := by
  refine Fin.addCases ?_ ?_ i
  · intro i
    rw [site_shell]
    exact Finset.mem_insert_self _ _
  · intro k
    rw [site_owner]
    apply Finset.mem_insert_of_mem
    apply (mem_ownerArc C D L j _).mpr
    have hp := owner_position_point C (start C D L j)
      ⟨k.val,by have := k.isLt; have := width_lt C D L j; omega⟩
    rw [hp]
    dsimp only
    exact Nat.lt_succ_iff.mp k.isLt

theorem site_surjective (v : Fin C.siteCount) (hv : v ∈ carrier C D L j) :
    ∃ i : Fin (count C D L j), site C D L j i = v := by
  rcases Finset.mem_insert.mp hv with he | hv
  · exact ⟨(0 : Fin 1).castAdd (width C D L j+1),(site_shell C D L j 0).trans he.symm⟩
  · obtain ⟨o,ho,hv⟩ := Finset.mem_image.mp hv
    have hp := (Finset.mem_filter.mp ho).2
    let k : Fin (width C D L j+1) := ⟨DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) o,by omega⟩
    refine ⟨Fin.natAdd 1 k,?_⟩
    rw [site_owner]
    change C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.ShellArcData.point (start C D L j)
      (DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) o)) = v
    rw [owner_point_position]
    exact hv

theorem site_image_eq : Finset.univ.image (site C D L j) = carrier C D L j := by
  ext v
  constructor
  · rintro hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact site_mem C D L j i
  · intro hv
    obtain ⟨i,hi⟩ := site_surjective C D L j v hv
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩

theorem carrier_card : (carrier C D L j).card = count C D L j := by
  rw [←site_image_eq,Finset.card_image_of_injective _ (site_injective C D L j)]
  simp

theorem count_bounds (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hwidth : 0 < width C D L j) : 3 ≤ count C D L j ∧ count C D L j ≤ 7 := by
  have hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17 := by
    rw [C.ownerCycle_count]
    rcases hp with h|h|h|h <;> omega
  have hh := DiskCovering.N27.Lower.Classification.SupportWordBounds.single_step C D hB L (DiskCovering.N27.Lower.Classification.ActualShellOuterLink.previous D j)
  change width C D L j ≤ C.ownerCycle.count-12 at hh
  unfold count
  rcases hB with hB | hB <;> omega

/-- All original edges on these labels, before any necessary-subgraph
reduction. The finite gate sees this graph and its full spoke incidences. -/
def actualGraph : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Graph (count C D L j) :=
  (DiskCovering.N27.Lower.Classification.OuterFanGrammar.allEdges (count C D L j)).filter (fun e =>
    VoronoiAdjacent C.centers (site C D L j e.1) (site C D L j e.2))

theorem actualGraph_subset : actualGraph C D L j ⊆
    DiskCovering.N27.Lower.Classification.OuterFanGrammar.allEdges (count C D L j) := Finset.filter_subset _ _

theorem actualGraph_edge (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge (count C D L j)) :
    e ∈ actualGraph C D L j ↔ e.1 < e.2 ∧
      VoronoiAdjacent C.centers (site C D L j e.1) (site C D L j e.2) := by
  simp only [actualGraph,DiskCovering.N27.Lower.Classification.OuterFanGrammar.allEdges,Finset.mem_filter,
    Finset.mem_univ,true_and]

theorem boundary_adjacent (a b : Fin (count C D L j))
    (hab : a < b)
    (hside : a.val+1=b.val ∨ (a.val=0 ∧ b.val+1=count C D L j)) :
    VoronoiAdjacent C.centers (site C D L j a) (site C D L j b) := by
  revert b
  refine Fin.addCases ?_ ?_ a
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b hab _
      have ha := a.isLt
      have hb := b.isLt
      change a.val < b.val at hab
      omega
    · intro b hab hside
      rw [site_shell,site_owner]
      have ha : a.val = 0 := by have := a.isLt; omega
      simp only [Fin.val_castAdd,Fin.val_natAdd,ha,count] at hside
      rcases hside with hfirst | hlast
      · have hb : b.val = 0 := by omega
        rw [hb]
        exact left_adjacent C D L j
      · have hb : b.val = width C D L j := by omega
        rw [hb]
        exact right_adjacent C D L j
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b hab _
      have hb := b.isLt
      change 1+a.val < b.val at hab
      omega
    · intro b hab hside
      rw [site_owner,site_owner]
      simp only [Fin.val_natAdd,count] at hside
      have hb : b.val = a.val+1 := by omega
      rw [hb]
      exact owner_step C (start C D L j) a.val

/-- The original support spokes, every owner gap, and the last-first side
are all genuine edges before the finite Catalan gate is invoked. -/
theorem boundary_subset_actualGraph :
    DiskCovering.N27.Lower.Classification.OuterFanGrammar.boundary (count C D L j) ⊆ actualGraph C D L j := by
  intro e he
  have hh : e.1 < e.2 ∧ (e.1.val+1=e.2.val ∨
      (e.1.val=0 ∧ e.2.val+1=count C D L j)) := (Finset.mem_filter.mp he).2
  exact (actualGraph_edge C D L j e).mpr
    ⟨hh.1,boundary_adjacent C D L j e.1 e.2 hh.1 hh.2⟩








end
end DiskCovering.N27.Lower.Classification.ActualSectorLabels
end

section
/-! The complete links of the original N27 faces are those of the shared
radial diagram on the same centers and the same owner cycle. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
open DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

private def radialDiagram : RadialDiagram C.centers C.coveringRadius :=
  ⟨C.prepared.normalizedCover, C.radius_lt_half, C.ownerCycle⟩

theorem ownerNext_eq_rotate (i : Fin C.ownerCycle.count) :
    C.ownerCycle.next i = finRotate C.ownerCycle.count i := by
  apply Fin.ext
  simpa [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next] using
    (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm

theorem ownerCycle_count_ge_fourteen : 14 ≤ C.ownerCycle.count := by
  rw [C.ownerCycle_count]
  exact C.owners_range.1

def ownerBoundaryPairs : Finset (Finset (Fin C.siteCount)) :=
  (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C.ownerCycle)

theorem ownerCycle_step_adjacent (i : Fin C.ownerCycle.count) :
    (actualLinkSkeleton C.centers).Adj (C.ownerCycle.owner i)
      (C.ownerCycle.owner (C.ownerCycle.next i)) :=
  C.radialDiagram.boundaryCycleIndex_step_edge i

theorem pair_mem_ownerBoundaryPairs_iff {i j : Fin C.siteCount} (hij : i ≠ j) :
    ({i,j} : Finset (Fin C.siteCount)) ∈ C.ownerBoundaryPairs ↔
      ∃ p, sqNorm p = 1 ∧ VoronoiCell C.centers i p ∧ VoronoiCell C.centers j p :=
  C.radialDiagram.pair_mem_boundaryEdges_iff C.prepared.general_position.no_boundary_three hij

theorem actualLink_edge_has_face (i j : Fin C.siteCount)
    (hadj : (actualLinkSkeleton C.centers).Adj i j) :
    ∃ f : C.Face, i ∈ (ActualFaceGeometry.Face.linkTriangle f).vertices ∧ j ∈ (ActualFaceGeometry.Face.linkTriangle f).vertices :=
  C.radialDiagram.actualLink_edge_has_face C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three i j hadj

theorem actualLink_pair_incidence (i j : Fin C.siteCount)
    (hadj : (actualLinkSkeleton C.centers).Adj i j) :
    (Finset.univ.filter (fun f : C.Face => s(i,j) ∈ (ActualFaceGeometry.Face.linkTriangle f).edges)).card =
      if ({i,j} : Finset (Fin C.siteCount)) ∈ C.ownerBoundaryPairs then 1 else 2 :=
  C.radialDiagram.actualLink_pair_incidence C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three i j hadj

theorem actualLink_boundary_edges_at_owner (i : Fin C.ownerCycle.count) (e : Sym2 (Fin C.siteCount)) :
    (e.toFinset ∈ C.ownerBoundaryPairs ∧ C.ownerCycle.owner i ∈ e) ↔
      e = s(C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i)) ∨
      e = s(C.ownerCycle.owner ((finRotate C.ownerCycle.count).symm i), C.ownerCycle.owner i) :=
  C.radialDiagram.actualLink_boundary_edges_at_owner i e

theorem actualLink_boundary_faces_reachable
    (i : Fin C.ownerCycle.count) (f g : C.Face)
    (hf : s(C.ownerCycle.owner ((finRotate C.ownerCycle.count).symm i),
      C.ownerCycle.owner i) ∈ (ActualFaceGeometry.Face.linkTriangle f).edges)
    (hg : s(C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i)) ∈
      (ActualFaceGeometry.Face.linkTriangle g).edges) :
    (DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f : C.Face => fun e => e ∈ (ActualFaceGeometry.Face.linkTriangle f).edges)).Reachable f g :=
  C.radialDiagram.actualLink_boundary_faces_reachable C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three i f g hf hg

theorem actualLink_boundary_face_unique (i : Fin C.ownerCycle.count) :
    ∃! f : C.Face, s(C.ownerCycle.owner i,
      C.ownerCycle.owner (C.ownerCycle.next i)) ∈ (ActualFaceGeometry.Face.linkTriangle f).edges :=
  C.radialDiagram.actualLink_boundary_face_unique C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three i

def actualLink_boundaryFace (i : Fin C.ownerCycle.count) : C.Face :=
  (C.actualLink_boundary_face_unique i).choose

theorem actualLink_boundaryFace_incident (i : Fin C.ownerCycle.count) :
    s(C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i)) ∈
      (ActualFaceGeometry.Face.linkTriangle (C.actualLink_boundaryFace i)).edges :=
  (C.actualLink_boundary_face_unique i).choose_spec.1

theorem actualLink_faces_connected :
    (DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f : C.Face => fun e => e ∈ (ActualFaceGeometry.Face.linkTriangle f).edges)).Connected :=
  C.radialDiagram.actualLink_faces_connected C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three

theorem actualLink_vertex_has_face (i : Fin C.siteCount) :
    ∃ f : C.Face, i ∈ (ActualFaceGeometry.Face.linkTriangle f).vertices := by
  have hm : 2 ≤ C.siteCount := by
    have hp := C.owner_nonowner_partition
    have hb := C.owners_range.1
    omega
  exact C.radialDiagram.actualLink_vertex_has_face hm C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three i

theorem actualLink_connected (v : Fin C.siteCount) :
    ∀ a b, (actualLinkSkeleton C.centers).Adj v a →
      (actualLinkSkeleton C.centers).Adj v b →
      (triangleLinkGraph (fun f : C.Face => ActualFaceGeometry.Face.linkTriangle f) v).Reachable a b :=
  C.radialDiagram.actualLink_connected C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three v



end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-!
# Actual-owner pointwise support prices

The original scaled radius o=|c|/U is replaced by the identical unscaled
coordinate d=|c|. Thus q=asin(U/(d-U)), g=asin(2U/d), and the complete
boundary half-footprint is acos((1+d²-U²)/(2d)). The 512 closed cells cover
the entire interval [1-U,1]. The actual responsibility half-arc is proved
to lie below that footprint from its two actual endpoints.

The final charge uses one entry per physical owner, including owners whose
supporting edges are nonconsecutive. Global direction coverage is supplied
separately by the actual enclosing shell; it is not asserted by a scalar
certificate or multiplied by the number of repeated edges.
-/
namespace DiskCovering.N27.Lower.Classification
open DiskCovering.Geometry.Basic (blend dot dot_comm length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqDist_eq sqNorm sqNorm_nonneg vsmul vsub)
namespace SupportPrices

open DiskCovering.N27.Lower.Classification.SupportPriceData DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Circle.CircleArcConvexity
open scoped BigOperators
noncomputable section

theorem sqDist_swap (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

/-- A genuine disk away from the origin occupies one cap centered on the
direction of its own center. This is a common cap, not a sum of endpoint
or pairwise angular diameters. -/
theorem angle_le_arcsin_of_disk {p c : Point} {r : ℝ}
    (hr : 0 ≤ r) (hc : r < length c) (hp : sqDist p c ≤ r^2) :
    DiskCovering.Geometry.Basic.VectorAngle.angle c p ≤ Real.arcsin (r/length c) := by
  let θ := DiskCovering.Geometry.Basic.VectorAngle.angle c p
  have hc0 : 0 < length c := hr.trans_lt hc
  have hsmall : r^2 < (length c)^2 := by nlinarith [length_nonneg c]
  have hdistance : sqDist p c = (length p)^2+(length c)^2-2*dot c p := by
    rw [length_sq,length_sq,sqDist_eq,dot_comm p c]
  have hdot : 0 < dot c p := by nlinarith [sq_nonneg (length p)]
  have hgram := DiskCovering.Geometry.Basic.VectorAngle.gram c p
  have hcos : 0 < Real.cos θ := by
    by_contra! hn
    have hm := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (length_nonneg c) (length_nonneg p)) hn
    change length c*length p*Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle c p) ≤ 0 at hm
    rw [← hgram] at hm
    linarith
  have hθ := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc c p
  have hhalf : θ ≤ Real.pi/2 := by
    by_contra! hn
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi/2) hθ.2 hn
    rw [Real.cos_pi_div_two] at h
    linarith
  have hcircle := congrArg (fun x : ℝ => (length c)^2*x)
    (Real.sin_sq_add_cos_sq θ)
  have hid : sqDist p c =
      (length p-length c*Real.cos θ)^2+(length c*Real.sin θ)^2 := by
    change dot c p = length c*length p*Real.cos θ at hgram
    nlinarith [hdistance,hgram,hcircle]
  have hsin0 : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hsinR : length c*Real.sin θ ≤ r := by
    have hn := mul_nonneg hc0.le hsin0
    nlinarith [hid,sq_nonneg (length p-length c*Real.cos θ)]
  have hsin : Real.sin θ ≤ r/length c :=
    (le_div_iff₀ hc0).2 (by nlinarith)
  have h := Real.arcsin_le_arcsin hsin
  rw [Real.arcsin_sin (by linarith [hθ.1,Real.pi_pos]) hhalf] at h
  exact h

theorem blend_in_disk {p q w : Point} {r t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : sqDist w p ≤ r^2) (hq : sqDist w q ≤ r^2) :
    sqDist (blend t p q) w ≤ r^2 := by
  have hid : sqDist (blend t p q) w =
      t*sqDist w p+(1-t)*sqDist w q-t*(1-t)*sqDist p q := by
    unfold sqDist blend
    ring
  have h0 := mul_le_mul_of_nonneg_left hp ht0
  have h1 := mul_le_mul_of_nonneg_left hq (show 0 ≤ 1-t by linarith)
  have h2 := mul_nonneg (mul_nonneg ht0 (show 0 ≤ 1-t by linarith))
    (sqNorm_nonneg (vsub p q))
  change 0 ≤ t*(1-t)*sqDist p q at h2
  nlinarith

/-- Equality of the real cosines supplies an actual integer full-turn
translation. The two sine factors retain both possible signs. -/
theorem exists_integer_shift_of_cos {δ η : ℝ} (hη : 0 ≤ η)
    (hcos : Real.cos δ = Real.cos η) :
    ∃ k : ℤ, |δ-(k : ℝ)*(2*Real.pi)| = η := by
  have hδ : δ = (δ+η)/2+(δ-η)/2 := by ring
  have hη' : η = (δ+η)/2-(δ-η)/2 := by ring
  have hc : Real.cos ((δ+η)/2+(δ-η)/2) =
      Real.cos ((δ+η)/2-(δ-η)/2) := by simpa only [← hδ,← hη'] using hcos
  rw [Real.cos_add,Real.cos_sub] at hc
  have hp : Real.sin ((δ-η)/2)*Real.sin ((δ+η)/2) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with hm | hp
  · obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hm
    refine ⟨k,?_⟩
    have he : δ-(k : ℝ)*(2*Real.pi) = η := by linarith
    rw [he,abs_of_nonneg hη]
  · obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hp
    refine ⟨k,?_⟩
    have he : δ-(k : ℝ)*(2*Real.pi) = -η := by linarith
    rw [he,abs_neg,abs_of_nonneg hη]

/-- A common actual angular cap becomes a cap in one common real angle
coordinate, allowing an integer full-turn translation for each tested ray. -/
theorem integer_cap_of_ray {c p : Point} {φ θ s b : ℝ}
    (hc : 0 < length c)
    (hcphase : c = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length c) φ)
    (hs : 0 < s) (hpray : p = vsmul s (unitPoint θ))
    (hcap : DiskCovering.Geometry.Basic.VectorAngle.angle c p ≤ b) :
    ∃ k : ℤ, |θ-(φ+(k : ℝ)*(2*Real.pi))| ≤ b := by
  have hp : p = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint s θ := by
    rw [hpray]
    apply Prod.ext <;> simp [vsmul,unitPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint]
  have hlength : length p = s := by
    have hn : sqNorm p = s^2 := by
      rw [hp,DiskCovering.Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint]
    nlinarith [length_sq p,length_nonneg p]
  have hd : dot c p = length c*s*Real.cos (θ-φ) := by
    calc
      _ = dot (DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length c) φ)
          (DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint s θ) := congrArg₂ dot hcphase hp
      _ = _ := DiskCovering.Geometry.Wheel.PolarChordDistance.dot_polarPoint _ _ _ _
  have hg := DiskCovering.Geometry.Basic.VectorAngle.gram c p
  rw [hlength] at hg
  have hcos : Real.cos (θ-φ) = Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle c p) :=
    mul_left_cancel₀ (mul_ne_zero (ne_of_gt hc) (ne_of_gt hs)) (hd.symm.trans hg)
  obtain ⟨k,hk⟩ := exists_integer_shift_of_cos (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc c p).1 hcos
  refine ⟨k,?_⟩
  calc
    _ = |(θ-φ)-(k : ℝ)*(2*Real.pi)| := by congr 1 ; ring
    _ = DiskCovering.Geometry.Basic.VectorAngle.angle c p := hk
    _ ≤ b := hcap

end
end SupportPrices

namespace ActualCompetitor

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.N27.Lower.Classification.SupportPrices
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- Every point of an actual supported shell segment lies in the actual
face-witness disk. The witness and the third owner retain their identities. -/
theorem supportSegment_in_witness_disk (i : Fin C.boundaryCycleOfBlock.length)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    sqDist (blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
      (C.centers (C.boundaryCycleOfBlock.vertex
        (finRotate C.boundaryCycleOfBlock.length i))))
      (C.cycleSupportWitness i) ≤ C.coveringRadius^2 := by
  have h := C.cycleSupport_three_rods i
  exact DiskCovering.N27.Lower.Classification.SupportPrices.blend_in_disk ht0 ht1 h.1 h.2.1

theorem cycleSupportWitness_radial_lower (i : Fin C.boundaryCycleOfBlock.length) :
    C.ownerRadial (C.cycleSupportOwner i)-upperRadius ≤
      length (C.cycleSupportWitness i) := by
  have hrod := (C.cycleSupport_three_rods i).2.2
  have hlength := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le
    C.radius_nonneg hrod
  have htriangle := length_vsub_triangle
    (C.centers (C.ownerEnumeration (C.cycleSupportOwner i)))
    (C.cycleSupportWitness i) (0,0)
  rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,
    DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,
    length_vsub_swap (C.centers (C.ownerEnumeration (C.cycleSupportOwner i)))
      (C.cycleSupportWitness i)] at htriangle
  change C.ownerRadial (C.cycleSupportOwner i) ≤
    length (vsub (C.cycleSupportWitness i)
      (C.centers (C.ownerEnumeration (C.cycleSupportOwner i))))+
      length (C.cycleSupportWitness i) at htriangle
  linarith [C.below_upper]

/-- The single-edge cap is centered at its actual face witness. -/
theorem supportSegment_single_cap (i : Fin C.boundaryCycleOfBlock.length)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    DiskCovering.Geometry.Basic.VectorAngle.angle (C.cycleSupportWitness i)
      (blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
        (C.centers (C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i)))) ≤
      C.singleSupportCapacity (C.cycleSupportOwner i) := by
  have hd := (C.ownerRadial_mem (C.cycleSupportOwner i)).1
  have hw := C.cycleSupportWitness_radial_lower i
  have hden : 0 < C.ownerRadial (C.cycleSupportOwner i)-upperRadius := by
    linarith [upperRadius_lt_quarter]
  have hfar : upperRadius < length (C.cycleSupportWitness i) := by
    linarith [upperRadius_lt_quarter]
  have hrad : C.coveringRadius^2 ≤ upperRadius^2 := by
    nlinarith [C.radius_nonneg,C.below_upper,upperRadius_pos]
  have h := DiskCovering.N27.Lower.Classification.SupportPrices.angle_le_arcsin_of_disk upperRadius_pos.le hfar
    ((C.supportSegment_in_witness_disk i ht0 ht1).trans hrad)
  apply h.trans
  apply Real.arcsin_le_arcsin
  apply (div_le_div_iff₀ (upperRadius_pos.trans hfar) hden).2
  nlinarith [upperRadius_pos]

/-- All segments assigned to one physical owner lie in this SAME angular
cap about that owner. Repeated or nonadjacent occurrences create no copies. -/
theorem supportSegment_multiple_cap (i : Fin C.boundaryCycleOfBlock.length)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    DiskCovering.Geometry.Basic.VectorAngle.angle (C.centers (C.ownerEnumeration (C.cycleSupportOwner i)))
      (blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
        (C.centers (C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i)))) ≤
      C.multipleSupportCapacity (C.cycleSupportOwner i) := by
  have hp := C.supportSegment_in_witness_disk i ht0 ht1
  have ho := (C.cycleSupport_three_rods i).2.2
  rw [DiskCovering.N27.Lower.Classification.SupportPrices.sqDist_swap] at ho
  have hdist := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hp ho
  have hrad : 4*C.coveringRadius^2 ≤ (2*upperRadius)^2 := by
    nlinarith [C.radius_nonneg,C.below_upper,upperRadius_pos]
  have hfar : 2*upperRadius < C.ownerRadial (C.cycleSupportOwner i) := by
    have h := (C.ownerRadial_mem (C.cycleSupportOwner i)).1
    linarith [upperRadius_lt_quarter]
  exact DiskCovering.N27.Lower.Classification.SupportPrices.angle_le_arcsin_of_disk (by linarith [upperRadius_pos]) hfar
    (hdist.trans hrad)

theorem singleSupport_price (o : Fin C.owners.card) :
    C.singleSupportCapacity o+(4/5)*C.ownerHalfAngle o < 107/200 := by
  have hp := DiskCovering.N27.Lower.Classification.SupportPrices.single_price (C.ownerRadial_mem o)
  have hb := C.ownerHalfAngle_le_footprint o
  dsimp [singleSupportCapacity]
  linarith

theorem multipleSupport_price (o : Fin C.owners.card) :
    C.multipleSupportCapacity o+(4/5)*C.ownerHalfAngle o < 73/100 := by
  have hp := DiskCovering.N27.Lower.Classification.SupportPrices.multiple_price (C.ownerRadial_mem o)
  have hb := C.ownerHalfAngle_le_footprint o
  dsimp [multipleSupportCapacity]
  linarith

/-- A single slot for each original owner label. The multi-edge branch
uses one common disk of radius 2U about that owner, not a sum of edge caps. -/
def physicalSupportCharge (o : Fin C.owners.card) : ℝ :=
  if DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner o = 1 then
    C.singleSupportCapacity o else C.multipleSupportCapacity o

theorem physicalSupport_single_price (o : Fin C.owners.card)
    (ho : DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner o = 1) :
    C.physicalSupportCharge o+(4/5)*C.ownerHalfAngle o < 107/200 := by
  simpa only [physicalSupportCharge,ho,ite_true] using C.singleSupport_price o

theorem physicalSupport_multiple_price (o : Fin C.owners.card)
    (ho : 2 ≤ DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner o) :
    C.physicalSupportCharge o+(4/5)*C.ownerHalfAngle o < 73/100 := by
  have hn : DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner o ≠ 1 := by omega
  simpa only [physicalSupportCharge,hn,ite_false] using C.multipleSupport_price o

theorem supportOwner_used (i : Fin C.boundaryCycleOfBlock.length) :
    C.cycleSupportOwner i ∈ DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩

theorem supportRepresentative_exists (o : Fin C.owners.card)
    (ho : o ∈ DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner) :
    ∃ i : Fin C.boundaryCycleOfBlock.length, C.cycleSupportOwner i = o := by
  obtain ⟨i,_hi,hio⟩ := Finset.mem_image.mp ho
  exact ⟨i,hio⟩

def supportRepresentative (o : Fin C.owners.card)
    (ho : o ∈ DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner) :
    Fin C.boundaryCycleOfBlock.length :=
  (C.supportRepresentative_exists o ho).choose

theorem supportRepresentative_owner (o : Fin C.owners.card)
    (ho : o ∈ DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner) :
    C.cycleSupportOwner (C.supportRepresentative o ho) = o :=
  (C.supportRepresentative_exists o ho).choose_spec

theorem supportRepresentative_unique (o : Fin C.owners.card)
    (ho : o ∈ DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner)
    (hm : DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner o = 1)
    (i : Fin C.boundaryCycleOfBlock.length) (hi : C.cycleSupportOwner i = o) :
    i = C.supportRepresentative o ho := by
  have hf : (Finset.univ.filter fun j => C.cycleSupportOwner j = o).card = 1 := hm
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hf
  have hi' : i ∈ ({j} : Finset (Fin C.boundaryCycleOfBlock.length)) := by
    rw [← hj]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
  have hj' : C.supportRepresentative o ho ∈
      ({j} : Finset (Fin C.boundaryCycleOfBlock.length)) := by
    rw [← hj]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,C.supportRepresentative_owner o ho⟩
  exact (Finset.mem_singleton.mp hi').trans (Finset.mem_singleton.mp hj').symm

/-- One cap center per physical owner: the unique supporting witness for
a single support, or the physical owner itself for all repeated supports. -/
def physicalCapCenter (o : Fin C.owners.card) : Point :=
  if ho : o ∈ DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner then
    if DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner o = 1 then
      C.cycleSupportWitness (C.supportRepresentative o ho)
    else C.centers (C.ownerEnumeration o)
  else C.centers (C.ownerEnumeration o)

theorem physicalCapCenter_pos (o : Fin C.owners.card) :
    0 < length (C.physicalCapCenter o) := by
  have hoPos : 0 < length (C.centers (C.ownerEnumeration o)) := by
    have h := (C.ownerRadial_mem o).1
    change 1-upperRadius ≤ length (C.centers (C.ownerEnumeration o)) at h
    linarith [upperRadius_lt_one]
  unfold physicalCapCenter
  split_ifs with ho hm
  · have h := C.cycleSupportWitness_radial_lower (C.supportRepresentative o ho)
    rw [C.supportRepresentative_owner] at h
    have hd := (C.ownerRadial_mem o).1
    linarith [upperRadius_lt_quarter]
  · exact hoPos
  · exact hoPos

def physicalCapPhase (o : Fin C.owners.card) : ℝ :=
  (DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (C.physicalCapCenter_pos o)).choose

theorem physicalCapPhase_mem (o : Fin C.owners.card) :
    C.physicalCapPhase o ∈ Set.Ico (0 : ℝ) (2*Real.pi) :=
  (DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (C.physicalCapCenter_pos o)).choose_spec.1

theorem physicalCapPhase_represents (o : Fin C.owners.card) :
    C.physicalCapCenter o = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint
      (length (C.physicalCapCenter o)) (C.physicalCapPhase o) :=
  (DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (C.physicalCapCenter_pos o)).choose_spec.2

theorem physicalSupportCharge_mem (o : Fin C.owners.card) :
    0 ≤ C.physicalSupportCharge o ∧ C.physicalSupportCharge o ≤ Real.pi := by
  have hd := (C.ownerRadial_mem o).1
  have hd0 : 0 < C.ownerRadial o := by linarith [upperRadius_lt_one]
  have hden : 0 < C.ownerRadial o-upperRadius := by linarith [upperRadius_lt_quarter]
  unfold physicalSupportCharge
  split_ifs
  · change 0 ≤ Real.arcsin (upperRadius/(C.ownerRadial o-upperRadius)) ∧
      Real.arcsin (upperRadius/(C.ownerRadial o-upperRadius)) ≤ Real.pi
    exact ⟨Real.arcsin_nonneg.mpr (div_nonneg upperRadius_pos.le hden.le),
      (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])⟩
  · change 0 ≤ Real.arcsin (2*upperRadius/C.ownerRadial o) ∧
      Real.arcsin (2*upperRadius/C.ownerRadial o) ≤ Real.pi
    exact ⟨Real.arcsin_nonneg.mpr (div_nonneg (by linarith [upperRadius_pos]) hd0.le),
      (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])⟩

theorem supportSegment_physical_cap (i : Fin C.boundaryCycleOfBlock.length)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    DiskCovering.Geometry.Basic.VectorAngle.angle (C.physicalCapCenter (C.cycleSupportOwner i))
      (blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
        (C.centers (C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i)))) ≤
      C.physicalSupportCharge (C.cycleSupportOwner i) := by
  have ho := C.supportOwner_used i
  by_cases hm : DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner (C.cycleSupportOwner i) = 1
  · have he := C.supportRepresentative_unique (C.cycleSupportOwner i) ho hm i rfl
    simp only [physicalCapCenter,dite_eq_left ho,hm,ite_true,physicalSupportCharge]
    rw [← he]
    exact C.supportSegment_single_cap i ht0 ht1
  · simpa only [physicalCapCenter,dite_eq_left ho,hm,ite_false,physicalSupportCharge] using
      C.supportSegment_multiple_cap i ht0 ht1

/-- The single common direction coordinate and finite circle-cover theorem
sum the actual physical caps once. The input here is an actual shell-ray
intersection; no angular budget or winding equality is assumed. -/
theorem physical_direction_budget_of_shell_rays
    (hrays : ∀ u : Point, sqNorm u = 1 →
      ∃ i : Fin C.boundaryCycleOfBlock.length, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ∃ s : ℝ, 0 < s ∧
        blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
          (C.centers (C.boundaryCycleOfBlock.vertex
            (finRotate C.boundaryCycleOfBlock.length i))) = vsmul s u) :
    Real.pi ≤ ∑ o ∈ DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner,
      C.physicalSupportCharge o := by
  apply DiskCovering.Geometry.FiniteComplex.FiniteIntervalCover.pi_le_sum_of_circle_cover
    (DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner) C.physicalCapPhase C.physicalSupportCharge
  · intro o _ho
    exact ⟨(C.physicalCapPhase_mem o).1,(C.physicalCapPhase_mem o).2.le⟩
  · intro o _ho
    exact C.physicalSupportCharge_mem o
  · intro θ _hθ0 _hθ1
    obtain ⟨i,t,ht0,ht1,s,hs,hpoint⟩ := hrays (unitPoint θ) (unitPoint_sqNorm θ)
    obtain ⟨k,hk⟩ := DiskCovering.N27.Lower.Classification.SupportPrices.integer_cap_of_ray
      (C.physicalCapCenter_pos (C.cycleSupportOwner i))
      (C.physicalCapPhase_represents (C.cycleSupportOwner i)) hs hpoint
      (C.supportSegment_physical_cap i ht0 ht1)
    exact ⟨C.cycleSupportOwner i,C.supportOwner_used i,k,hk⟩

/-- Only the actual shell's direction-cover theorem remains at this
interface. The two pointwise prices are now proved from the actual cover. -/
theorem interfaceShell_ge_nine_of_physical_directions (hB : C.owners.card ≤ 15)
    (hcover : Real.pi ≤ ∑ o ∈ DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner,
      C.physicalSupportCharge o) : 9 ≤ C.interfaceShell.card := by
  apply C.interfaceShell_ge_nine_of_direction_prices hB C.physicalSupportCharge hcover
  · intro o _ho hm
    exact C.physicalSupport_single_price o hm
  · intro o _ho hm
    exact C.physicalSupport_multiple_price o hm

theorem interfaceShell_ge_nine_of_shell_rays (hB : C.owners.card ≤ 15)
    (hrays : ∀ u : Point, sqNorm u = 1 →
      ∃ i : Fin C.boundaryCycleOfBlock.length, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ∃ s : ℝ, 0 < s ∧
        blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
          (C.centers (C.boundaryCycleOfBlock.vertex
            (finRotate C.boundaryCycleOfBlock.length i))) = vsmul s u) :
    9 ≤ C.interfaceShell.card :=
  C.interfaceShell_ge_nine_of_physical_directions hB
    (C.physical_direction_budget_of_shell_rays hrays)

end
end ActualCompetitor








end DiskCovering.N27.Lower.Classification
end

section
/-! The entire actual face family, transported through one bijection of
site labels. No proposed triangulation is an input. Every transported
face, pair incidence and three-clique remains tied to the same competitor. -/
namespace DiskCovering.N27.Lower.Classification
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open scoped Classical
noncomputable section

structure ActualFaceAtlas {R : ℝ} (C : ActualCompetitor R) (N : ℕ) where
  vertex : Fin N → Fin C.siteCount
  vertex_bijective : Function.Bijective vertex

namespace ActualFaceAtlas
variable {R : ℝ} {N : ℕ} {C : ActualCompetitor R} (E : ActualFaceAtlas C N)

def siteEquiv : Fin N ≃ Fin C.siteCount :=
  Equiv.ofBijective E.vertex ⟨E.vertex_bijective.1,E.vertex_bijective.2⟩

def normalizedFace (f : C.Face) : Finset (Fin N) :=
  Finset.univ.filter (fun a => E.vertex a∈f.val)

@[simp] theorem mem_normalizedFace (f : C.Face) (a : Fin N) :
    a∈E.normalizedFace f ↔ E.vertex a∈f.val := by simp [normalizedFace]

theorem normalizedFace_image (f : C.Face) :
    E.normalizedFace f=f.val.image E.siteEquiv.symm := by
  ext a
  constructor
  · intro ha
    exact Finset.mem_image.mpr ⟨E.vertex a,(E.mem_normalizedFace f a).mp ha,
      E.siteEquiv.symm_apply_apply a⟩
  · rintro ha
    obtain ⟨v,hv,hva⟩ := Finset.mem_image.mp ha
    subst a
    apply (E.mem_normalizedFace f _).mpr
    change E.siteEquiv (E.siteEquiv.symm v)∈f.val
    simpa only [Equiv.apply_symm_apply] using hv

theorem normalizedFace_card (f : C.Face) : (E.normalizedFace f).card=3 := by
  rw [E.normalizedFace_image,Finset.card_image_of_injective _ E.siteEquiv.symm.injective]
  exact f.card

theorem normalizedFace_injective : Function.Injective E.normalizedFace := by
  intro f g hfg
  apply Subtype.ext
  ext v
  obtain ⟨a,rfl⟩ := E.vertex_bijective.2 v
  rw [← E.mem_normalizedFace,← E.mem_normalizedFace,hfg]

def actualFaces : Finset (Finset (Fin N)) := Finset.univ.image E.normalizedFace

theorem image_vertex_normalized (f : C.Face) : (E.normalizedFace f).image E.vertex=f.val := by
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    exact (E.mem_normalizedFace f a).mp ha
  · intro hv
    obtain ⟨a,rfl⟩ := E.vertex_bijective.2 v
    exact Finset.mem_image.mpr ⟨a,(E.mem_normalizedFace f a).mpr hv,rfl⟩

theorem actualFace_exists {f : Finset (Fin N)} (hf : f∈E.actualFaces) :
    ∃ g : C.Face, g.val=f.image E.vertex := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
  exact ⟨g,(E.image_vertex_normalized g).symm⟩

theorem actualFaces_card_three {f : Finset (Fin N)} (hf : f∈E.actualFaces) : f.card=3 := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
  exact E.normalizedFace_card g

theorem actualFaces_pair {f : Finset (Fin N)} (hf : f∈E.actualFaces)
    {a b : Fin N} (ha : a∈f) (hb : b∈f) (hne : a≠b) :
    VoronoiAdjacent C.centers (E.vertex a) (E.vertex b) := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
  exact C.face_adjacency g ((E.mem_normalizedFace g a).mp ha)
    ((E.mem_normalizedFace g b).mp hb) (fun h => hne (E.vertex_bijective.1 h))

theorem normalizedFace_triangle (f : C.Face) (a b c : Fin N)
    (hf : f.val={E.vertex a,E.vertex b,E.vertex c}) :
    E.normalizedFace f={a,b,c} := by
  ext v
  simp only [E.mem_normalizedFace,hf,Finset.mem_insert,Finset.mem_singleton,
    (E.vertex_bijective.1).eq_iff]

theorem actualFaces_triangle {a b c : Fin N}
    (hab : VoronoiAdjacent C.centers (E.vertex a) (E.vertex b))
    (hbc : VoronoiAdjacent C.centers (E.vertex b) (E.vertex c))
    (hca : VoronoiAdjacent C.centers (E.vertex c) (E.vertex a)) :
    ({a,b,c} : Finset (Fin N))∈E.actualFaces := by
  obtain ⟨f,hf⟩ := C.clique_has_actual_face hab hbc hca
  exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,E.normalizedFace_triangle f a b c hf⟩

def incidence (F : Finset (Finset (Fin N))) (a b : Fin N) : ℕ :=
  (F.filter (fun f => a∈f ∧ b∈f)).card

theorem incidence_comm (F : Finset (Finset (Fin N))) (a b : Fin N) :
    incidence F a b=incidence F b a := by
  unfold incidence
  congr 1
  ext f
  simp only [Finset.mem_filter,and_comm]

theorem incidence_transport (a b : Fin N) (hne : a≠b) :
    incidence E.actualFaces a b=
      (Finset.univ.filter (fun f : C.Face =>
        s(E.vertex a,E.vertex b)∈f.linkTriangle.edges)).card := by
  unfold incidence actualFaces
  rw [Finset.filter_image,Finset.card_image_of_injective _ E.normalizedFace_injective]
  apply congrArg Finset.card
  ext f
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,E.mem_normalizedFace,
    ActualFaceGeometry.Face.linkTriangle_edge]
  exact ⟨fun h => ⟨fun he => hne (E.vertex_bijective.1 he),h⟩,fun h => h.2⟩

theorem not_boundary_of_nonowner {a b : Fin C.siteCount} (ha : a∉C.owners) :
    ({a,b} : Finset (Fin C.siteCount))∉C.ownerBoundaryPairs := by
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  have hm : a ∈ ({a,b} : Finset (Fin C.siteCount)) := by simp
  rw [← hi] at hm
  change a∈({C.ownerCycle.owner i,C.ownerCycle.owner (C.ownerCycle.next i)} :
      Finset (Fin C.siteCount)) at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact ha ((C.ownerCycle_exact _).mpr ⟨i,rfl⟩)
  · exact ha ((C.ownerCycle_exact _).mpr ⟨C.ownerCycle.next i,rfl⟩)

theorem incidence_zero_or_two (a b : Fin N) (hne : a≠b)
    (ha : E.vertex a∉C.owners) :
    incidence E.actualFaces a b=0 ∨ incidence E.actualFaces a b=2 := by
  by_cases he : VoronoiAdjacent C.centers (E.vertex a) (E.vertex b)
  · right
    rw [E.incidence_transport a b hne,C.actualLink_pair_incidence _ _ he,
      ite_eq_right (not_boundary_of_nonowner (C:=C) ha)]
  · left
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have h := Finset.mem_filter.mp hf
    exact he (E.actualFaces_pair h.1 h.2.1 h.2.2 hne)

theorem actualFaces_pos_incidence_adj (a b : Fin N) (hne : a≠b)
    (h : 0 < incidence E.actualFaces a b) :
    VoronoiAdjacent C.centers (E.vertex a) (E.vertex b) := by
  obtain ⟨f,hf⟩ := Finset.card_pos.mp h
  have hm := Finset.mem_filter.mp hf
  exact E.actualFaces_pair hm.1 hm.2.1 hm.2.2 hne


end ActualFaceAtlas
end
end DiskCovering.N27.Lower.Classification
end

section
/-!
Support of the actual F₂ filling of the selected central simple cycle.

The coefficients refer to the complete original face set.  An edge through
an actual boundary owner cannot be an edge of the central cycle, since
both ends of that cycle lie in the original nonowner block.  The actual
one-or-two-face incidence equations and the connected owner stars then
force every owner-containing face to have coefficient zero.
-/

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R)

def actualPairEdge (i j : Fin C.siteCount)
    (hadj : (actualLinkSkeleton C.centers).Adj i j) : ActualEdge C.centers :=
  ⟨s(i,j), by simpa only [SimpleGraph.mem_edgeSet] using hadj⟩

theorem actualLink_chosen_face_members (i j : Fin C.siteCount)
    (hadj : (actualLinkSkeleton C.centers).Adj i j) :
    let f := (C.actualLink_edge_has_face i j hadj).choose
    i ∈ f.val ∧ j ∈ f.val := by
  let f := (C.actualLink_edge_has_face i j hadj).choose
  change i ∈ f.val ∧ j ∈ f.val
  rw [← DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_vertices f]
  exact (C.actualLink_edge_has_face i j hadj).choose_spec

def blockFillingCoeff : C.Face → ZMod 2 :=
  C.blockCycle_unique_actual_filling.choose

theorem blockFillingCoeff_spec :
    (∑ f, C.blockFillingCoeff f • actualEdgeFaceBoundary f) = C.blockCycleChain :=
  C.blockCycle_unique_actual_filling.choose_spec.1

def blockFillingFaces : Finset C.Face :=
  Finset.univ.filter (fun f => C.blockFillingCoeff f ≠ 0)

/-- The same global filling equation evaluated on one original edge. -/
theorem blockFilling_edge_equation (e : ActualEdge C.centers) :
    (∑ f ∈ Finset.univ.filter (fun f : C.Face => e.val ∈ f.linkTriangle.edges),
      C.blockFillingCoeff f) = C.blockCycleChain e := by
  have he := congrFun C.blockFillingCoeff_spec e
  simpa only [Finset.sum_apply, Pi.smul_apply, actualEdgeFaceBoundary,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_filter] using he

theorem actualEdge_face_card_le_two (e : ActualEdge C.centers) :
    (Finset.univ.filter (fun f : C.Face => e.val ∈ f.linkTriangle.edges)).card ≤ 2 := by
  rw [← actualEdge_endpoints e,
    actualLink_pair_faces_card C.centers (actualEdgeSrc e) (actualEdgeDst e)
      (actualEdge_ne e)]
  exact voronoiPairFaces_card_le_two C.centers
    C.prepared.general_position.injective C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three
    (actualEdge_ne e)

/-- A non-cycle edge shared by two original faces transports their
coefficients without changing them.  This uses the complete incidence
bound; it does not discard a possible third face by assumption. -/
theorem blockFilling_eq_of_shared_zero_edge (e : ActualEdge C.centers)
    (f g : C.Face) (hf : e.val ∈ f.linkTriangle.edges)
    (hg : e.val ∈ g.linkTriangle.edges) (hz : C.blockCycleChain e = 0) :
    C.blockFillingCoeff f = C.blockFillingCoeff g := by
  by_cases hfg : f = g
  · simp only [hfg]
  let S := Finset.univ.filter (fun h : C.Face => e.val ∈ h.linkTriangle.edges)
  have hsub : ({f,g} : Finset C.Face) ⊆ S := by
    intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have hset : S = {f,g} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_insert_of_notMem (by simpa using hfg), Finset.card_singleton]
    exact C.actualEdge_face_card_le_two e
  have he := C.blockFilling_edge_equation e
  change (∑ h ∈ S, C.blockFillingCoeff h) = C.blockCycleChain e at he
  rw [hset,hz] at he
  have he' : C.blockFillingCoeff f + C.blockFillingCoeff g = 0 := by
    simpa [hfg] using he
  have hh := eq_neg_of_add_eq_zero_left he'
  simpa only [ZMod.neg_eq_self_mod_two] using hh

theorem blockCycleEdge_endpoints_nonowners (i : Fin C.boundaryCycleOfBlock.length)
    {v : Fin C.siteCount} (hv : v ∈ (C.blockCycleEdge i).val) :
    v ∈ C.nonowners := by
  have hblock := C.blockBoundary_internal_face (C.boundaryCycleOfBlock.edge_mem i)
  change v ∈ s(C.boundaryCycleOfBlock.vertex i,
    C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length i)) at hv
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact C.block_subset_nonowners hblock.2.1
  · exact C.block_subset_nonowners hblock.2.2.1

/-- Every original edge through a real owner has zero central-cycle value. -/
theorem ownerEdge_chain_zero (e : ActualEdge C.centers) {o : Fin C.siteCount}
    (ho : o ∈ C.owners) (hoe : o ∈ e.val) : C.blockCycleChain e = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hne : C.blockCycleEdge i ≠ e := by
    intro heq
    have hm : o ∈ (C.blockCycleEdge i).val := by simpa only [heq] using hoe
    have hn := C.blockCycleEdge_endpoints_nonowners i hm
    exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hn) ho
  simp only [hne, ite_false]

theorem blockFilling_eq_of_shared_owner_edge {o a : Fin C.siteCount}
    (ho : o ∈ C.owners) (hoa : o ≠ a) (f g : C.Face)
    (hof : o ∈ f.val) (haf : a ∈ f.val) (hog : o ∈ g.val) (hag : a ∈ g.val) :
    C.blockFillingCoeff f = C.blockFillingCoeff g := by
  let e := C.actualPairEdge o a (C.face_adjacency f hof haf hoa)
  apply C.blockFilling_eq_of_shared_zero_edge e f g
  · exact (f.linkTriangle_edge o a).mpr ⟨hoa,hof,haf⟩
  · exact (g.linkTriangle_edge o a).mpr ⟨hoa,hog,hag⟩
  · exact C.ownerEdge_chain_zero e ho (by simp [e,actualPairEdge])

/-- All original faces through a fixed true owner have the same filling
coefficient.  Connectivity here is the proven physical neighbor link. -/
theorem blockFilling_constant_on_owner_faces {o : Fin C.siteCount}
    (ho : o ∈ C.owners) (f g : C.Face) (hof : o ∈ f.val) (hog : o ∈ g.val) :
    C.blockFillingCoeff f = C.blockFillingCoeff g := by
  let value : Fin C.siteCount → ZMod 2 := fun a =>
    if h : (actualLinkSkeleton C.centers).Adj o a then
      C.blockFillingCoeff (C.actualLink_edge_has_face o a h).choose else 0
  have hvalue (a : Fin C.siteCount) (h : C.Face)
      (hoa : o ≠ a) (hoh : o ∈ h.val) (hah : a ∈ h.val) :
      value a = C.blockFillingCoeff h := by
    have hadj : (actualLinkSkeleton C.centers).Adj o a := C.face_adjacency h hoh hah hoa
    simp only [value, dite_eq_left hadj]
    have hs := C.actualLink_chosen_face_members o a hadj
    exact C.blockFilling_eq_of_shared_owner_edge ho hoa _ h hs.1 hs.2 hoh hah
  have hstep {a b : Fin C.siteCount}
      (hab : (triangleLinkGraph (fun h : C.Face => h.linkTriangle) o).Adj a b) :
      value a = value b := by
    obtain ⟨_hab,hao,hbo,h,hoh,hah,hbh⟩ := hab
    rw [ActualFaceGeometry.Face.linkTriangle_vertices] at hoh hah hbh
    exact (hvalue a h hao.symm hoh hah).trans (hvalue b h hbo.symm hoh hbh).symm
  have hconstant {a b : Fin C.siteCount}
      (hreach : (triangleLinkGraph (fun h : C.Face => h.linkTriangle) o).Reachable a b) :
      value a = value b := by
    obtain ⟨walk⟩ := hreach
    induction walk with
    | nil => rfl
    | cons hedge walk ih => exact (hstep hedge).trans ih
  obtain ⟨a,haf,hao,_⟩ := face_exists_third_label f o o
  obtain ⟨b,hbg,hbo,_⟩ := face_exists_third_label g o o
  have hadj := C.face_adjacency f hof haf hao.symm
  have hbadj := C.face_adjacency g hog hbg hbo.symm
  have hab := C.actualLink_connected o a b hadj hbadj
  exact (hvalue a f hao.symm hof haf).symm.trans
    ((hconstant hab).trans (hvalue b g hbo.symm hog hbg))

theorem blockFilling_boundaryFace_zero (i : Fin C.ownerCycle.count) :
    C.blockFillingCoeff (C.actualLink_boundaryFace i) = 0 := by
  let e := C.actualPairEdge (C.ownerCycle.owner i)
    (C.ownerCycle.owner (C.ownerCycle.next i)) (C.ownerCycle_step_adjacent i)
  have hset : Finset.univ.filter (fun f : C.Face => e.val ∈ f.linkTriangle.edges) =
      {C.actualLink_boundaryFace i} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · exact (C.actualLink_boundary_face_unique i).choose_spec.2 f
    · rintro rfl
      exact C.actualLink_boundaryFace_incident i
  have he := C.blockFilling_edge_equation e
  rw [hset] at he
  have hz := C.ownerEdge_chain_zero e (C.ownerCycle.owner_boundary i)
    (by simp [e,actualPairEdge])
  simpa only [Finset.sum_singleton,hz] using he

/-- No face of the actual F₂ filling contains a true boundary owner. -/
theorem blockFilling_zero_of_owner (f : C.Face) {o : Fin C.siteCount}
    (ho : o ∈ C.owners) (hof : o ∈ f.val) : C.blockFillingCoeff f = 0 := by
  obtain ⟨i,hi⟩ := (C.ownerCycle_exact o).mp ho
  let g := C.actualLink_boundaryFace i
  have hp := (g.linkTriangle_edge (C.ownerCycle.owner i)
    (C.ownerCycle.owner (C.ownerCycle.next i))).mp (C.actualLink_boundaryFace_incident i)
  have hog : o ∈ g.val := hi ▸ hp.2.1
  exact (C.blockFilling_constant_on_owner_faces ho f g hof hog).trans
    (C.blockFilling_boundaryFace_zero i)

theorem blockFillingFaces_nonowners {f : C.Face} (hf : f ∈ C.blockFillingFaces) :
    f.val ⊆ C.nonowners := by
  intro o hof
  apply DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr
  intro ho
  exact (Finset.mem_filter.mp hf).2 (C.blockFilling_zero_of_owner f ho hof)

theorem actualEdge_faces_eq_pair (e : ActualEdge C.centers)
    (f g : C.Face) (hfg : f ≠ g)
    (hf : e.val ∈ f.linkTriangle.edges) (hg : e.val ∈ g.linkTriangle.edges) :
    Finset.univ.filter (fun h : C.Face => e.val ∈ h.linkTriangle.edges) = {f,g} := by
  have hsub : ({f,g} : Finset C.Face) ⊆
      Finset.univ.filter (fun h : C.Face => e.val ∈ h.linkTriangle.edges) := by
    intro h hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by assumption⟩
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  simpa [hfg] using C.actualEdge_face_card_le_two e

/-- A filling face on a selected cycle edge is the genuine inner block
face: the other actual face contains an owner and has coefficient zero. -/
theorem blockFilling_face_of_cycleEdge (i : Fin C.boundaryCycleOfBlock.length)
    (f : C.Face) (hf : f ∈ C.blockFillingFaces)
    (he : (C.blockCycleEdge i).val ∈ f.linkTriangle.edges) : f ∈ C.blockFaces := by
  let a := C.boundaryCycleOfBlock.vertex i
  let b := C.boundaryCycleOfBlock.vertex
    (finRotate C.boundaryCycleOfBlock.length i)
  obtain ⟨hab,_ha,_hb,g,hgB,hge⟩ :=
    C.blockBoundary_internal_face (C.boundaryCycleOfBlock.edge_mem i)
  have hgp := (g.positive_edge_iff_pair (a,b) hab).mp (Or.inl hge)
  have hgedge : (C.blockCycleEdge i).val ∈ g.linkTriangle.edges :=
    (g.linkTriangle_edge a b).mpr ⟨hab,hgp.1,hgp.2⟩
  obtain ⟨h,o,hah,hbh,hoh,hoout,ho⟩ :=
    C.blockBoundary_external_face (C.boundaryCycleOfBlock.edge_mem i)
  have hhedge : (C.blockCycleEdge i).val ∈ h.linkTriangle.edges :=
    (h.linkTriangle_edge a b).mpr ⟨hab,hah,hbh⟩
  have hgh : g ≠ h := by
    intro heq
    exact hoout ((C.mem_blockFaces g).mp hgB (heq.symm ▸ hoh))
  have hpair := C.actualEdge_faces_eq_pair (C.blockCycleEdge i) g h hgh hgedge hhedge
  have hmem : f ∈ ({g,h} : Finset C.Face) := by
    rw [← hpair]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact hgB
  · exact False.elim ((Finset.mem_filter.mp hf).2 (C.blockFilling_zero_of_owner f ho hoh))

/-- A filled nonowner face across a block edge stays in the same original
block, by its two distinct block neighbors. -/
theorem blockFilling_face_closed_across_edge (e : ActualEdge C.centers)
    (f g : C.Face) (hf : f ∈ C.blockFillingFaces) (hg : g ∈ C.blockFaces)
    (hfe : e.val ∈ f.linkTriangle.edges) (hge : e.val ∈ g.linkTriangle.edges) :
    f ∈ C.blockFaces := by
  have hfi : actualEdgeSrc e ∈ f.val := by
    rw [← f.linkTriangle_vertices]
    exact f.linkTriangle.edge_endpoint_mem hfe
      ((actualEdge_mem e (actualEdgeSrc e)).mp (Or.inl rfl))
  have hfj : actualEdgeDst e ∈ f.val := by
    rw [← f.linkTriangle_vertices]
    exact f.linkTriangle.edge_endpoint_mem hfe
      ((actualEdge_mem e (actualEdgeDst e)).mp (Or.inr rfl))
  have hgi : actualEdgeSrc e ∈ g.val := by
    rw [← g.linkTriangle_vertices]
    exact g.linkTriangle.edge_endpoint_mem hge
      ((actualEdge_mem e (actualEdgeSrc e)).mp (Or.inl rfl))
  have hgj : actualEdgeDst e ∈ g.val := by
    rw [← g.linkTriangle_vertices]
    exact g.linkTriangle.edge_endpoint_mem hge
      ((actualEdge_mem e (actualEdgeDst e)).mp (Or.inr rfl))
  have hiB := (C.mem_blockFaces g).mp hg hgi
  have hjB := (C.mem_blockFaces g).mp hg hgj
  apply (C.mem_blockFaces f).mpr
  intro k hk
  by_cases hki : k = actualEdgeSrc e
  · simpa only [hki] using hiB
  by_cases hkj : k = actualEdgeDst e
  · simpa only [hkj] using hjB
  exact C.block_closed_under_two_neighbors hiB hjB (actualEdge_ne e)
    (C.blockFillingFaces_nonowners hf hk)
    (C.face_adjacency f hk hfi hki) (C.face_adjacency f hk hfj hkj)

/-- The unique actual filling uses only actual faces of the original
central block.  Free-edge elimination is applied to the putative bad
filled faces; its free edge cannot be a cycle edge, and every other face
on it has zero coefficient.  Its own nonzero coefficient then contradicts
the original F₂ edge equation. -/
theorem blockFillingFaces_subset_blockFaces : C.blockFillingFaces ⊆ C.blockFaces := by
  classical
  intro target htarget
  by_contra htargetB
  let bad := C.blockFillingFaces.filter (fun f => f ∉ C.blockFaces)
  have hbad : bad.Nonempty := ⟨target,Finset.mem_filter.mpr ⟨htarget,htargetB⟩⟩
  obtain ⟨pair,hcard⟩ := actualLink_faces_free C.prepared.general_position.injective
    C.prepared.general_position.no_three C.prepared.general_position.no_four
    C.prepared.general_position.no_boundary_three bad hbad
  obtain ⟨f,hfset⟩ := Finset.card_eq_one.mp hcard
  have hfmem : f ∈ bad.filter (fun g => pair ∈ g.linkTriangle.edges) := by
    rw [hfset]
    exact Finset.mem_singleton_self _
  have hfbad := (Finset.mem_filter.mp hfmem).1
  have hfe := (Finset.mem_filter.mp hfmem).2
  have hfFill : f ∈ C.blockFillingFaces := (Finset.mem_filter.mp hfbad).1
  have hfNot : f ∉ C.blockFaces := (Finset.mem_filter.mp hfbad).2
  have hedge : pair ∈ (actualLinkSkeleton C.centers).edgeSet :=
    (f.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton C.centers)).mp
      (f.linkTriangle_valid C.prepared.general_position.no_three) pair hfe
  let e : ActualEdge C.centers := ⟨pair,hedge⟩
  have hzero : C.blockCycleChain e = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : C.blockCycleEdge i ≠ e := by
      intro heq
      have hm : (C.blockCycleEdge i).val ∈ f.linkTriangle.edges := by
        simpa only [heq] using hfe
      exact hfNot (C.blockFilling_face_of_cycleEdge i f hfFill hm)
    simp only [hne,ite_false]
  have hother (g : C.Face) (hge : e.val ∈ g.linkTriangle.edges) (hgf : g ≠ f) :
      C.blockFillingCoeff g = 0 := by
    by_contra hgz
    have hgFill : g ∈ C.blockFillingFaces :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgz⟩
    by_cases hgB : g ∈ C.blockFaces
    · exact hfNot (C.blockFilling_face_closed_across_edge e f g hfFill hgB hfe hge)
    · have hgbad : g ∈ bad := Finset.mem_filter.mpr ⟨hgFill,hgB⟩
      have hgmem : g ∈ bad.filter (fun h => pair ∈ h.linkTriangle.edges) :=
        Finset.mem_filter.mpr ⟨hgbad,hge⟩
      rw [hfset] at hgmem
      exact hgf (Finset.mem_singleton.mp hgmem)
  have hsum : (∑ g ∈ Finset.univ.filter
      (fun g : C.Face => e.val ∈ g.linkTriangle.edges), C.blockFillingCoeff g) =
      C.blockFillingCoeff f := by
    apply Finset.sum_eq_single f
    · intro g hg hgf
      exact hother g (Finset.mem_filter.mp hg).2 hgf
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfe⟩))
  have he := C.blockFilling_edge_equation e
  rw [hsum,hzero] at he
  exact (Finset.mem_filter.mp hfFill).2 he




end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-!
The continuous owner-tail adapter, in the original unit-disk scale.
The source one-deep prices check shell radii only up to 1-U.  Actual owner
blocks permit larger shell radii.  This file proves that their endpoint
angle term and every declared concentric-circle term decrease throughout
that tail.  OneDeepGeometry proves that their actual star-circle footprint
is empty there.  No finite two-dimensional price certificate is asserted.
-/
namespace DiskCovering.N27.Lower.Classification.OneDeepTail
open DiskCovering.Geometry.Basic (dot dot_comm length length_nonneg length_sq sqDist_eq sqNorm)
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.N27.Lower.Classification.OneDeepGeometry
open scoped BigOperators
noncomputable section

def circleCos (r t : ℝ) : ℝ := (r^2+t^2-upperRadius^2)/(2*r*t)

/-- Arccos already returns zero beyond an empty external circle footprint.
The physical binding below is stated directly as an actual angle bound. -/
def circleHalfCapacity (r t : ℝ) : ℝ := Real.arccos (circleCos r t)

def endpointCapacity (v t : ℝ) : ℝ :=
  if v^2 ≤ t^2-upperRadius^2 then Real.arcsin (upperRadius/t)
  else circleHalfCapacity v t

theorem circleHalfCapacity_symm (r t : ℝ) :
    circleHalfCapacity r t = circleHalfCapacity t r := by
  unfold circleHalfCapacity circleCos
  rw [show r^2+t^2-upperRadius^2 = t^2+r^2-upperRadius^2 by ring,
    show 2*r*t = 2*t*r by ring]

theorem circleCos_mono {r a b : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hab : a ≤ b) (hpeak : r^2-upperRadius^2 ≤ a^2) :
    circleCos r a ≤ circleCos r b := by
  have hb : 0 < b := ha.trans_le hab
  have habSq : a^2 ≤ a*b := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hab)]
  have hprod := mul_nonneg (sub_nonneg.mpr hab)
    (sub_nonneg.mpr (hpeak.trans habSq))
  have hscaled := mul_nonneg (show 0 ≤ 2*r by positivity) hprod
  unfold circleCos
  apply (div_le_div_iff₀ (by positivity : 0 < 2*r*a)
    (by positivity : 0 < 2*r*b)).2
  nlinarith only [hscaled]

theorem circleHalfCapacity_antitone {r a b : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hab : a ≤ b) (hpeak : r^2-upperRadius^2 ≤ a^2) :
    circleHalfCapacity r b ≤ circleHalfCapacity r a :=
  Real.antitone_arccos (circleCos_mono hr ha hab hpeak)

/-- Directly bound a real covered point on a real concentric circle. -/
theorem circleCos_le_of_disk {p c : Point} {r : ℝ} (hr : 0 < r)
    (hc : 0 < length c) (hp : sqNorm p = r^2)
    (hdist : sqDist p c ≤ upperRadius^2) :
    circleCos r (length c) ≤ Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle c p) := by
  have hplen : length p = r := by nlinarith [length_sq p,length_nonneg p]
  have hgram := DiskCovering.Geometry.Basic.VectorAngle.gram c p
  rw [hplen] at hgram
  have hd : sqDist p c = r^2+(length c)^2-2*dot c p := by
    rw [sqDist_eq,hp,← length_sq c,dot_comm p c]
  unfold circleCos
  apply (div_le_iff₀ (by positivity : 0 < 2*r*length c)).2
  nlinarith [hd,hgram]

theorem circleHalfCapacity_of_disk {p c : Point} {r : ℝ} (hr : 0 < r)
    (hc : 0 < length c) (hp : sqNorm p = r^2)
    (hdist : sqDist p c ≤ upperRadius^2) :
    DiskCovering.Geometry.Basic.VectorAngle.angle c p ≤ circleHalfCapacity r (length c) := by
  have h := Real.antitone_arccos (circleCos_le_of_disk hr hc hp hdist)
  rw [Real.arccos_cos (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc c p).1
    (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc c p).2] at h
  exact h

theorem radial_arcsin_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.arcsin (upperRadius/b) ≤ Real.arcsin (upperRadius/a) := by
  apply Real.arcsin_le_arcsin
  exact (div_le_div_iff₀ (ha.trans_le hab) ha).2
    (mul_le_mul_of_nonneg_left hab upperRadius_pos.le)

/-- Exact agreement of the two endpoint branches.  The proof uses the
unit-circle identity at their common point, not a continuity assumption. -/
theorem endpoint_junction {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hsq : t^2 = v^2+upperRadius^2) :
    circleHalfCapacity v t = Real.arcsin (upperRadius/t) := by
  have hvne := ne_of_gt hv
  have htne := ne_of_gt ht
  have hquot0 : 0 ≤ upperRadius/t := div_nonneg upperRadius_pos.le ht.le
  have hquot1 : upperRadius/t ≤ 1 := by
    apply (div_le_iff₀ ht).2
    nlinarith [upperRadius_pos,sq_nonneg v]
  have hnorm : (upperRadius/t)^2+(v/t)^2 = 1 := by
    field_simp [htne]
    nlinarith [hsq]
  have hcircle := Real.sin_sq_add_cos_sq (Real.arcsin (upperRadius/t))
  rw [Real.sin_arcsin (by linarith : -1 ≤ upperRadius/t) hquot1] at hcircle
  have hcos0 := Real.cos_arcsin_nonneg (upperRadius/t)
  have hcos : Real.cos (Real.arcsin (upperRadius/t)) = v/t := by
    nlinarith [div_pos hv ht]
  have hparam : circleCos v t = v/t := by
    calc
      _ = (2*v^2)/(2*v*t) := by
        unfold circleCos
        congr 1
        nlinarith [hsq]
      _ = _ := by field_simp [hvne,htne]
  unfold circleHalfCapacity
  rw [hparam,← hcos]
  exact Real.arccos_cos (Real.arcsin_nonneg.mpr hquot0)
    ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos]))

/-- Both branches of the actual endpoint envelope decrease for t ≥ v.
The mixed branch is joined at sqrt(v²+U²), retaining the common endpoint. -/
theorem endpointCapacity_antitone {v a b : ℝ} (hv : 0 < v)
    (hva : v ≤ a) (hab : a ≤ b) :
    endpointCapacity v b ≤ endpointCapacity v a := by
  have ha : 0 < a := hv.trans_le hva
  have hb : 0 < b := ha.trans_le hab
  have hvasq : v^2 ≤ a^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hva) (add_nonneg hv.le ha.le)]
  have habsq : a^2 ≤ b^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha.le hb.le)]
  by_cases hA : v^2 ≤ a^2-upperRadius^2
  · have hB : v^2 ≤ b^2-upperRadius^2 := by linarith
    rw [endpointCapacity,ite_eq_left hB,endpointCapacity,ite_eq_left hA]
    exact radial_arcsin_antitone ha hab
  · by_cases hB : v^2 ≤ b^2-upperRadius^2
    · rw [endpointCapacity,ite_eq_left hB,endpointCapacity,ite_eq_right hA]
      let t := Real.sqrt (v^2+upperRadius^2)
      have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have htSq : t^2 = v^2+upperRadius^2 := Real.sq_sqrt (by positivity)
      have hat : a ≤ t := by nlinarith
      have htb : t ≤ b := by nlinarith
      calc
        _ ≤ Real.arcsin (upperRadius/t) := radial_arcsin_antitone ht htb
        _ = circleHalfCapacity v t := (endpoint_junction hv ht htSq).symm
        _ ≤ _ := circleHalfCapacity_antitone hv ha hat (by nlinarith [sq_nonneg upperRadius])
    · rw [endpointCapacity,ite_eq_right hB,endpointCapacity,ite_eq_right hA]
      exact circleHalfCapacity_antitone hv ha hab (by nlinarith [sq_nonneg upperRadius])

/-- The endpoint envelope bounds the actual angle at an original
face witness.  Only the real witness distance and its true radial lower
bound enter this theorem. -/
theorem endpointCapacity_of_disk {p w : Point} {v : ℝ}
    (hv : 0 < v) (hp : upperRadius < length p) (hw : v ≤ length w)
    (hdist : sqDist p w ≤ upperRadius^2) :
    DiskCovering.Geometry.Basic.VectorAngle.angle w p ≤ endpointCapacity v (length p) := by
  have hp0 : 0 < length p := upperRadius_pos.trans hp
  have hw0 : 0 < length w := hv.trans_le hw
  by_cases hbranch : v^2 ≤ (length p)^2-upperRadius^2
  · rw [endpointCapacity,ite_eq_left hbranch]
    have h := DiskCovering.N27.Lower.Classification.SupportPrices.angle_le_arcsin_of_disk upperRadius_pos.le hp
      (by rw [DiskCovering.N27.Lower.Classification.SupportPrices.sqDist_swap]; exact hdist)
    simpa only [DiskCovering.Geometry.Basic.VectorAngle.angle_symm p w] using h
  · rw [endpointCapacity,ite_eq_right hbranch]
    have hmono := circleCos_mono hp0 hv hw (le_of_lt (lt_of_not_ge hbranch))
    have hactual := circleCos_le_of_disk hp0 hw0 (length_sq p).symm hdist
    have h := Real.antitone_arccos (hmono.trans hactual)
    rw [Real.arccos_cos (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc w p).1
      (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc w p).2] at h
    change DiskCovering.Geometry.Basic.VectorAngle.angle w p ≤ circleHalfCapacity (length p) v at h
    simpa only [circleHalfCapacity_symm (length p) v] using h

/-- This one rational inequality covers every test-circle radius used in
the four source price tables: their largest scaled radius is 17/5. -/
theorem paper_test_radius_peak {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ (17/5)*upperRadius) :
    r^2-upperRadius^2 < tailRadius^2 := by
  have hbound : ((17/5)*upperRadius)^2-upperRadius^2 < tailRadius^2 := by
    norm_num [tailRadius,upperRadius,upperRadiusQ]
  have hsq : r^2 ≤ ((17/5)*upperRadius)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ (17/5)*upperRadius+r by linarith [upperRadius_pos,hr0])]
  linarith

theorem circleHalfCapacity_tail {r t : ℝ} (hr0 : 0 < r)
    (hr : r ≤ (17/5)*upperRadius) (ht : tailRadius ≤ t) :
    circleHalfCapacity r t ≤ circleHalfCapacity r tailRadius :=
  circleHalfCapacity_antitone hr0 (by
    norm_num [tailRadius,upperRadius,upperRadiusQ]) ht (paper_test_radius_peak hr0 hr).le

theorem endpointCapacity_tail {o t : ℝ}
    (ho : o ∈ Set.Icc tailRadius 1) (ht : tailRadius ≤ t) :
    endpointCapacity (o-upperRadius) t ≤ endpointCapacity (o-upperRadius) tailRadius := by
  apply endpointCapacity_antitone
  · have h := ho.1
    dsimp [tailRadius] at h
    linarith [upperRadius_lt_quarter]
  · have h := ho.2
    dsimp [tailRadius]
    linarith
  · exact ht

/-- All same-center concentric-circle charges extend together.  Their
weights remain the original nonnegative coefficients. -/
theorem concentric_price_tail {ι : Type*} (s : Finset ι) (r w : ι → ℝ) {t : ℝ}
    (hr0 : ∀ i ∈ s, 0 < r i) (hr : ∀ i ∈ s, r i ≤ (17/5)*upperRadius)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : tailRadius ≤ t) :
    (∑ i ∈ s, w i*circleHalfCapacity (r i) t) ≤
      ∑ i ∈ s, w i*circleHalfCapacity (r i) tailRadius := by
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
    (circleHalfCapacity_tail (hr0 i hi) (hr i hi) ht) (hw i hi))

end
end DiskCovering.N27.Lower.Classification.OneDeepTail

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.N27.Lower.Classification.OneDeepGeometry DiskCovering.N27.Lower.Classification.OneDeepTail
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem supportEndpoint_angle_le (i : Fin C.boundaryCycleOfBlock.length) :
    DiskCovering.Geometry.Basic.VectorAngle.angle (C.cycleSupportWitness i)
      (C.centers (C.boundaryCycleOfBlock.vertex i)) ≤
      endpointCapacity (C.ownerRadial (C.cycleSupportOwner i)-upperRadius)
        (length (C.centers (C.boundaryCycleOfBlock.vertex i))) := by
  have howner := (C.ownerRadial_mem (C.cycleSupportOwner i)).1
  have hshell := (C.blockBoundary_interface (C.boundaryCycleOfBlock.edge_mem i)).1
  have hfar := C.interfaceShell_radial_lower hshell
  apply endpointCapacity_of_disk
  · linarith [upperRadius_lt_quarter]
  · linarith [C.below_upper,upperRadius_lt_quarter]
  · exact C.cycleSupportWitness_radial_lower i
  · have h := (C.cycleSupport_three_rods i).1
    rw [DiskCovering.N27.Lower.Classification.SupportPrices.sqDist_swap]
    have hrad : C.coveringRadius^2 ≤ upperRadius^2 := by
      nlinarith [C.radius_nonneg,C.below_upper,upperRadius_pos]
    exact h.trans hrad

theorem supportEndpoint_second_angle_le (i : Fin C.boundaryCycleOfBlock.length) :
    DiskCovering.Geometry.Basic.VectorAngle.angle (C.cycleSupportWitness i)
      (C.centers (C.boundaryCycleOfBlock.vertex
        (finRotate C.boundaryCycleOfBlock.length i))) ≤
      endpointCapacity (C.ownerRadial (C.cycleSupportOwner i)-upperRadius)
        (length (C.centers (C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i)))) := by
  have howner := (C.ownerRadial_mem (C.cycleSupportOwner i)).1
  have hshell := (C.blockBoundary_interface (C.boundaryCycleOfBlock.edge_mem i)).2
  have hfar := C.interfaceShell_radial_lower hshell
  apply endpointCapacity_of_disk
  · linarith [upperRadius_lt_quarter]
  · linarith [C.below_upper,upperRadius_lt_quarter]
  · exact C.cycleSupportWitness_radial_lower i
  · have h := (C.cycleSupport_three_rods i).2.1
    rw [DiskCovering.N27.Lower.Classification.SupportPrices.sqDist_swap]
    have hrad : C.coveringRadius^2 ≤ upperRadius^2 := by
      nlinarith [C.radius_nonneg,C.below_upper,upperRadius_pos]
    exact h.trans hrad

/-- The same actual owner radius controls the entire tail of each
supported endpoint; no radial-owner identification is made. -/
theorem supportEndpoint_tail (i : Fin C.boundaryCycleOfBlock.length)
    (ht : tailRadius ≤ length (C.centers (C.boundaryCycleOfBlock.vertex i))) :
    DiskCovering.Geometry.Basic.VectorAngle.angle (C.cycleSupportWitness i)
      (C.centers (C.boundaryCycleOfBlock.vertex i)) ≤
      endpointCapacity (C.ownerRadial (C.cycleSupportOwner i)-upperRadius) tailRadius :=
  (C.supportEndpoint_angle_le i).trans
    (endpointCapacity_tail (C.ownerRadial_mem (C.cycleSupportOwner i)) ht)

theorem supportEndpoint_second_tail (i : Fin C.boundaryCycleOfBlock.length)
    (ht : tailRadius ≤ length (C.centers (C.boundaryCycleOfBlock.vertex
      (finRotate C.boundaryCycleOfBlock.length i)))) :
    DiskCovering.Geometry.Basic.VectorAngle.angle (C.cycleSupportWitness i)
      (C.centers (C.boundaryCycleOfBlock.vertex
        (finRotate C.boundaryCycleOfBlock.length i))) ≤
      endpointCapacity (C.ownerRadial (C.cycleSupportOwner i)-upperRadius) tailRadius :=
  (C.supportEndpoint_second_angle_le i).trans
    (endpointCapacity_tail (C.ownerRadial_mem (C.cycleSupportOwner i)) ht)

end




end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! The positive-density circle budget on the one actual deep center.
Every summand uses the original physical shell label.  Scaling by the
fixed proved upper radius is only an adapter to the supplied rational
tables; the covering radius and target retain their original meaning. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepMass
open DiskCovering.Geometry.Basic (dot dot_comm length length_nonneg length_sq sqDist_eq sqNorm_scale vsmul vsub)
open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.Circle.HarmonicCircleMass
open scoped BigOperators
noncomputable section

def scaled (p : Point) : Point := vsmul (1 / upperRadius) p
def outerRadius : ℝ := 1 / upperRadius
def shellLower : ℝ := outerRadius - 3
def eccentricity : ℝ := 5 - outerRadius

theorem length_scaled (p : Point) : length (scaled p) = length p / upperRadius := by
  have hnorm : (length (scaled p)) ^ 2 = (length p / upperRadius) ^ 2 := by
    rw [length_sq, scaled, sqNorm_scale, ← length_sq p]
    ring
  nlinarith [length_nonneg (scaled p),
    div_nonneg (length_nonneg p) upperRadius_pos.le]

theorem scaled_sqDist (p q : Point) :
    sqDist (scaled p) (scaled q) = sqDist p q / upperRadius ^ 2 := by
  dsimp [scaled, sqDist, vsmul]
  ring

theorem scaled_difference (p q : Point) : vsub (scaled p) (scaled q) = scaled (vsub p q) := by
  apply Prod.ext <;> simp [scaled, vsub, vsmul] <;> ring

theorem shellLower_gt_eccentricity : eccentricity < shellLower := by
  norm_num [eccentricity, shellLower, outerRadius, upperRadius, upperRadiusQ]

theorem eccentricity_pos : 0 < eccentricity := by
  norm_num [eccentricity, outerRadius, upperRadius, upperRadiusQ]

theorem covered_unit_angle {d : Point} {θ : ℝ}
    (hd : 0 < length d) (hcover : sqDist (unitPoint θ) d ≤ 1) :
    DiskCovering.Geometry.Basic.VectorAngle.angle d (unitPoint θ) ≤ Real.arccos (length d / 2) := by
  have hgram := DiskCovering.Geometry.Basic.VectorAngle.gram d (unitPoint θ)
  rw [unitPoint_length, mul_one] at hgram
  have hdist : sqDist (unitPoint θ) d = 1 + (length d) ^ 2 -
      2 * dot d (unitPoint θ) := by
    rw [sqDist_eq, unitPoint_sqNorm, ← length_sq d, dot_comm (unitPoint θ) d]
  have hcos : length d / 2 ≤ Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle d (unitPoint θ)) := by
    by_contra h
    push Not at h
    nlinarith [hcover, hdist, hgram, hd]
  have h := Real.antitone_arccos hcos
  rw [Real.arccos_cos (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc d (unitPoint θ)).1
    (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc d (unitPoint θ)).2] at h
  exact h

end
end DiskCovering.N27.Lower.Classification.OneDeepMass

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length length_vsub_triangle sqNorm vadd vsmul vsub)
open DiskCovering.N27.Lower.Classification.OneDeepMass DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.Circle.HarmonicCircleMass
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def scaledDeep : Point := scaled (C.centers C.originLabel)
def scaledSite (j : Fin C.siteCount) : Point := scaled (C.centers j)

theorem scaledDeep_eccentricity (hdeep : C.blockDeep.card = 1) :
    length C.scaledDeep ≤ eccentricity := by
  have h := C.oneDeep_eccentricity hdeep
  rw [scaledDeep, length_scaled]
  apply (div_le_iff₀ upperRadius_pos).2
  unfold eccentricity outerRadius
  have he : (5 - 1 / upperRadius) * upperRadius = 5 * upperRadius - 1 := by
    field_simp [upperRadius_pos.ne']
  rw [he]
  exact h

theorem scaledShell_lower {j : Fin C.siteCount} (hj : j ∈ C.interfaceShell) :
    shellLower ≤ length (C.scaledSite j) := by
  have h := C.interfaceShell_radial_lower hj
  rw [scaledSite, length_scaled]
  apply (le_div_iff₀ upperRadius_pos).2
  have he : shellLower * upperRadius = 1 - 3 * upperRadius := by
    unfold shellLower outerRadius
    field_simp [upperRadius_pos.ne']
  rw [he]
  linarith [C.below_upper]

theorem scaledShell_deep_distance_pos (hdeep : C.blockDeep.card = 1)
    {j : Fin C.siteCount} (hj : j ∈ C.interfaceShell) :
    0 < length (vsub (C.scaledSite j) C.scaledDeep) := by
  have hz (p : Point) : vsub p (0, 0) = p := by apply Prod.ext <;> simp [vsub]
  have ht := length_vsub_triangle (C.scaledSite j) C.scaledDeep (0, 0)
  rw [hz, hz] at ht
  linarith [C.scaledShell_lower hj, C.scaledDeep_eccentricity hdeep,
    shellLower_gt_eccentricity]

/-- The same original interface-shell disks cover every direction on the same
translated circle.  This is a complete circle statement, not sampling. -/
theorem scaledStarCircle_covered (hdeep : C.blockDeep.card = 1) (θ : ℝ) :
    ∃ j ∈ C.interfaceShell,
      sqDist (unitPoint θ) (vsub (C.scaledSite j) C.scaledDeep) ≤ 1 := by
  let p := vadd (C.centers C.originLabel) (vsmul upperRadius (unitPoint θ))
  have hp : sqDist p (C.centers C.originLabel) = upperRadius ^ 2 := by
    have hn := unitPoint_sqNorm θ
    dsimp [p, sqDist, vadd, vsmul, sqNorm] at *
    nlinarith only [congrArg (fun a : ℝ => upperRadius ^ 2 * a) hn]
  obtain ⟨j, hj, hd⟩ := C.oneDeep_starCircle_covered hdeep hp
  have he : sqDist (unitPoint θ) (vsub (C.scaledSite j) C.scaledDeep) =
      sqDist p (C.centers j) / upperRadius ^ 2 := by
    dsimp [scaledSite, scaledDeep, scaled, p, sqDist, vsub, vadd, vsmul]
    field_simp [upperRadius_pos.ne']
    ring
  refine ⟨j, hj, ?_⟩
  rw [he]
  apply (div_le_one (sq_pos_of_pos upperRadius_pos)).2
  have hrad : C.coveringRadius ^ 2 ≤ upperRadius ^ 2 := by
    nlinarith [C.radius_nonneg, C.below_upper, upperRadius_pos]
  exact hd.trans hrad

def starPhase (j : Fin C.siteCount) : ℝ :=
  DiskCovering.Geometry.CentralPatch.DiskRayCone.phase (vsub (C.scaledSite j) C.scaledDeep)
def starHalfAngle (j : Fin C.siteCount) : ℝ :=
  Real.arccos (length (vsub (C.scaledSite j) C.scaledDeep) / 2)
def starMass (b c : ℝ) (j : Fin C.siteCount) : ℝ :=
  capMass b c (length (C.scaledSite j))
    (length (vsub (C.scaledSite j) C.scaledDeep)) (sqNorm C.scaledDeep)

theorem starMass_eq_halfMass (hdeep : C.blockDeep.card = 1) (b c : ℝ)
    {j : Fin C.siteCount} (hj : j ∈ C.interfaceShell) :
    C.starMass b c j =
      (primitive b c C.scaledDeep (C.starPhase j + C.starHalfAngle j) -
        primitive b c C.scaledDeep (C.starPhase j - C.starHalfAngle j)) / 2 := by
  by_cases hsmall : length (vsub (C.scaledSite j) C.scaledDeep) ≤ 2
  · exact capMass_eq_halfMass (C.scaledShell_deep_distance_pos hdeep hj)
      (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep _ (C.scaledShell_deep_distance_pos hdeep hj)) hsmall
  · have hlarge := le_of_lt (lt_of_not_ge hsmall)
    have ha : C.starHalfAngle j = 0 :=
      Real.arccos_of_one_le (by linarith)
    rw [starMass, capMass_zero hlarge, ha]
    ring

/-- Full physical weighted-circle budget.  The density is certified once
for the one actual deep center and used by every shell summand. -/
theorem oneDeep_starMass_budget (hdeep : C.blockDeep.card = 1)
    (b c h : ℝ) (hc : 0 < c) (hh : 0 ≤ h)
    (hX : sqNorm C.scaledDeep ≤ h ^ 2) (hpositive : 0 ≤ densityMinimum b c h) :
    Real.pi ≤ ∑ j ∈ C.interfaceShell, C.starMass b c j := by
  have hbudget := DiskCovering.Geometry.Circle.WeightedCircularCaps.pi_le_sum_halfMass C.interfaceShell
    C.starPhase C.starHalfAngle (primitive b c C.scaledDeep)
    (primitive_monotone hc hh hX hpositive) (primitive_period b c C.scaledDeep)
    (by
      intro j hj
      exact ⟨(DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_mem _).1, (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_mem _).2.le⟩)
    (by
      intro j hj
      exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
    (by
      intro θ hθ0 hθ1
      obtain ⟨j, hj, hcover⟩ := C.scaledStarCircle_covered hdeep θ
      have hfar := C.scaledShell_deep_distance_pos hdeep hj
      have hangle := covered_unit_angle hfar hcover
      obtain ⟨z, hz⟩ := DiskCovering.N27.Lower.Classification.SupportPrices.integer_cap_of_ray hfar
        (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep _ hfar) (show (0 : ℝ) < 1 by norm_num)
        (show unitPoint θ = vsmul 1 (unitPoint θ) by apply Prod.ext <;> simp [vsmul])
        hangle
      exact ⟨j, hj, z, hz⟩)
  calc
    Real.pi ≤ _ := hbudget
    _ = _ := Finset.sum_congr rfl (fun j hj => (C.starMass_eq_halfMass hdeep b c hj).symm)

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! The complete actual neighbor set of the unique deep label.  Its
enlarged disks already cover the deep test circle.  All incident faces
and their single physical labels are retained in the genuine cyclic link.
This module is independent of the owner count, shell length, attachments,
and of any proposed finite central graph. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length sqNorm unitDisk_iff vadd vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N27.Lower.Classification.OneDeepMass DiskCovering.Geometry.Circle.HarmonicCircleMass DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def deepNeighbors : Finset (Fin C.siteCount) :=
  DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers C.originLabel

theorem mem_deepNeighbors (j : Fin C.siteCount) :
    j ∈ C.deepNeighbors ↔ VoronoiAdjacent C.centers C.originLabel j :=
  DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors

theorem originLabel_nonowner : C.originLabel ∉ C.owners :=
  mem_interiorSites.mp ((Finset.mem_sdiff.mp C.originLabel_deep).1)

theorem oneDeep_neighbor_mem_shell (hdeep : C.blockDeep.card = 1)
    {j : Fin C.siteCount} (hj : j ∈ C.deepNeighbors) : j ∈ C.interfaceShell := by
  have hadj := (C.mem_deepNeighbors j).mp hj
  have hblock : j ∈ C.block := C.cutData.deep_neighbors C.originLabel
    C.originLabel_mem_block (Finset.mem_sdiff.mp C.originLabel_deep).2 j hadj
  rcases C.oneDeep_block_member hdeep hblock with hs | he
  · exact hs
  · exact False.elim (hadj.1 he.symm)

theorem oneDeep_neighbors_subset_shell (hdeep : C.blockDeep.card = 1) :
    C.deepNeighbors ⊆ C.interfaceShell := fun _ hj => C.oneDeep_neighbor_mem_shell hdeep hj

theorem deepNeighbors_card_ge_four : 4 ≤ C.deepNeighbors.card :=
  DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four C.prepared.normalizedCover
    C.prepared.private_points C.originLabel C.originLabel_nonowner

theorem oneDeep_neighborCircle_covered (_hdeep : C.blockDeep.card = 1)
    {p : Point} (hp : sqDist p (C.centers C.originLabel) = upperRadius ^ 2) :
    ∃ j ∈ C.deepNeighbors, sqDist p (C.centers j) ≤ upperRadius ^ 2 := by
  obtain ⟨j, hj, hd⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNeighborCircle.circle_covered_by_neighbors
    C.prepared.cover C.radius_nonneg C.below_upper C.prepared.general_position.injective
    (i := C.originLabel) (by
      apply (unitDisk_iff _).mpr
      have h := C.prepared.radial_wall C.originLabel
      nlinarith [sq_nonneg C.coveringRadius]) C.originLabel_nonowner hp
  exact ⟨j, (C.mem_deepNeighbors j).mpr hj, hd⟩

theorem scaledNeighborCircle_covered (hdeep : C.blockDeep.card = 1) (θ : ℝ) :
    ∃ j ∈ C.deepNeighbors,
      sqDist (unitPoint θ) (vsub (C.scaledSite j) C.scaledDeep) ≤ 1 := by
  let p := vadd (C.centers C.originLabel) (vsmul upperRadius (unitPoint θ))
  have hp : sqDist p (C.centers C.originLabel) = upperRadius ^ 2 := by
    have hn := unitPoint_sqNorm θ
    dsimp [p, sqDist, vadd, vsmul, sqNorm] at *
    nlinarith only [congrArg (fun a : ℝ => upperRadius ^ 2 * a) hn]
  obtain ⟨j, hj, hd⟩ := C.oneDeep_neighborCircle_covered hdeep hp
  have he : sqDist (unitPoint θ) (vsub (C.scaledSite j) C.scaledDeep) =
      sqDist p (C.centers j) / upperRadius ^ 2 := by
    dsimp [scaledSite, scaledDeep, scaled, p, sqDist, vsub, vadd, vsmul]
    field_simp [upperRadius_pos.ne']
    ring
  refine ⟨j, hj, ?_⟩
  rw [he]
  exact (div_le_one (sq_pos_of_pos upperRadius_pos)).2 hd

/-- The actual neighbors alone pay the complete positive-density circle.
Every nonneighbor shell retains all its other responsibilities. -/
theorem oneDeep_neighborMass_budget (hdeep : C.blockDeep.card = 1)
    (b c h : ℝ) (hc : 0 < c) (hh : 0 ≤ h)
    (hX : sqNorm C.scaledDeep ≤ h ^ 2) (hpositive : 0 ≤ densityMinimum b c h) :
    Real.pi ≤ ∑ j ∈ C.deepNeighbors, C.starMass b c j := by
  have hbudget := DiskCovering.Geometry.Circle.WeightedCircularCaps.pi_le_sum_halfMass C.deepNeighbors
    C.starPhase C.starHalfAngle (primitive b c C.scaledDeep)
    (primitive_monotone hc hh hX hpositive) (primitive_period b c C.scaledDeep)
    (by
      intro j hj
      exact ⟨(DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_mem _).1, (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_mem _).2.le⟩)
    (by
      intro j hj
      exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
    (by
      intro θ hθ0 hθ1
      obtain ⟨j, hj, hcover⟩ := C.scaledNeighborCircle_covered hdeep θ
      have hfar := C.scaledShell_deep_distance_pos hdeep (C.oneDeep_neighbor_mem_shell hdeep hj)
      have hangle := covered_unit_angle hfar hcover
      obtain ⟨z, hz⟩ := DiskCovering.N27.Lower.Classification.SupportPrices.integer_cap_of_ray hfar
        (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep _ hfar) (show (0 : ℝ) < 1 by norm_num)
        (show unitPoint θ = vsmul 1 (unitPoint θ) by apply Prod.ext <;> simp [vsmul])
        hangle
      exact ⟨j, hj, z, hz⟩)
  calc
    Real.pi ≤ _ := hbudget
    _ = _ := Finset.sum_congr rfl (fun j hj =>
      (C.starMass_eq_halfMass hdeep b c (C.oneDeep_neighbor_mem_shell hdeep hj)).symm)

/-- The complete actual cyclic star, with no proposed order or selected
triangulation supplied as an input.  The extra assertion puts every one
of its original neighbors on the autonomous shell. -/
theorem oneDeep_ordered_link (hdeep : C.blockDeep.card = 1) :
    ∃ xs : List (Neighbor C.centers C.originLabel), xs.Nodup ∧ 4 ≤ xs.length ∧
      (∀ x, x ∈ xs) ∧
      (∀ x ∈ xs, x.val ∈ C.interfaceShell) ∧
      (∀ x y, (activeLink C.centers C.originLabel).Adj x y ↔
        s(x,y) ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map (fun ab => s(ab.1,ab.2))) ∧
      (Finset.univ.filter (fun f : C.Face => C.originLabel ∈ f.val)).image Subtype.val =
        ((DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map
          (fun ab => ({C.originLabel,ab.1.val,ab.2.val} : Finset (Fin C.siteCount)))).toFinset := by
  obtain ⟨xs, hnodup, hthree, hcomplete, hedges, hfaces⟩ :=
    exists_ordered_internal_link C.prepared.normalizedCover C.originLabel_nonowner
  have himage : xs.toFinset.image Subtype.val = C.deepNeighbors := by
    ext j
    constructor
    · intro hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
      exact (C.mem_deepNeighbors x.val).mpr x.property
    · intro hj
      let x : Neighbor C.centers C.originLabel := ⟨j, (C.mem_deepNeighbors j).mp hj⟩
      exact Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr (hcomplete x), rfl⟩
  have hlength : xs.length = C.deepNeighbors.card := by
    rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective,
      List.toFinset_card_of_nodup hnodup]
  refine ⟨xs, hnodup, ?_, hcomplete, ?_, hedges, hfaces⟩
  · rw [hlength]
    exact C.deepNeighbors_card_ge_four
  · intro x hx
    exact C.oneDeep_neighbor_mem_shell hdeep ((C.mem_deepNeighbors x.val).mpr x.property)


end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end
