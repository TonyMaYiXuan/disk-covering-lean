module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.DirectedBoundary
public import DiskCovering.N20.Lower.Classification.SupportedCycle.PairIncidence
public import DiskCovering.N20.Lower.Classification.ActualEntrance

@[expose] public section

/-!
The real III-face boundary.  Every surviving oriented edge has its actual
III face on the left and its actual BII face, physical owner and shared
Voronoi witness on the right.  No supplied triangulation or guard table is
used.  Balance and antisymmetric-weight cancellation come from the complete
actual face set.
-/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (PreparedCover blend cross length length_le_of_sq_le length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

noncomputable section

def innerFaces {m : ℕ} (c : Fin m → Point) : Finset (ActualFace c) := by
  classical
  exact Finset.univ.filter fun f => ∀ i ∈ f.val, i ∈ interiorSites c

theorem mem_innerFaces {m : ℕ} {c : Fin m → Point} {f : ActualFace c} :
    f ∈ innerFaces c ↔ ∀ i ∈ f.val, i ∈ interiorSites c := by
  classical
  simp [innerFaces]

def innerBoundary {m : ℕ} (c : Fin m → Point) : Finset (Fin m × Fin m) :=
  actualDirectedBoundary (innerFaces c)

variable {N : ℕ} {ρ : ℝ} (C : PreparedCover N ρ)

theorem innerBoundary_balanced : Geometry.FiniteComplex.FiniteDirectedCycles.Balanced (innerBoundary C.center) := by
  intro i
  exact actualDirectedBoundary_balanced C.general_position.injective
    C.general_position.no_three C.general_position.no_four C.general_position.no_boundary_three
    (innerFaces C.center) i

theorem innerBoundary_simple :
    (∀ i, (i,i) ∉ innerBoundary C.center) ∧
    (∀ i j, (i,j) ∈ innerBoundary C.center → (j,i) ∉ innerBoundary C.center) := by
  have h := actualDirectedBoundary_simple C.general_position.no_three (innerFaces C.center)
  exact ⟨fun i hi => h.1 (i,i) hi rfl,fun i j hi => h.2 (i,j) hi⟩

theorem innerBoundary_labels {e : Fin C.m × Fin C.m}
    (he : e ∈ innerBoundary C.center) :
    e.1 ∈ interiorSites C.center ∧ e.2 ∈ interiorSites C.center := by
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
  obtain ⟨_,t,_,_,hi,hj,_,_⟩ := f.positive_edge_side C.general_position.no_three e hef
  have hinner := mem_innerFaces.mp hf
  exact ⟨hinner e.1 hi,hinner e.2 hj⟩

/-- A surviving III edge has a second actual face because neither endpoint
can own a unit-circle point.  Its reverse orientation does not survive in
the III family, so its third site is a real boundary owner. -/
theorem innerBoundary_guard {e : Fin C.m × Fin C.m}
    (he : e ∈ innerBoundary C.center) :
    ∃ f g : ActualFace C.center, ∃ b t : Fin C.m,
      f ∈ innerFaces C.center ∧ e ∈ f.positiveEdges ∧
      b ∈ unitBoundaryCells C.center ∧
      e.1 ∈ g.val ∧ e.2 ∈ g.val ∧ b ∈ g.val ∧
      e.1 ≠ e.2 ∧ e.1 ≠ b ∧ e.2 ≠ b ∧
      t ∈ f.val ∧
      0 < cross (vsub (C.center e.2) (C.center e.1))
        (vsub (C.center t) (C.center e.1)) ∧
      cross (vsub (C.center e.2) (C.center e.1))
        (vsub (C.center b) (C.center e.1)) < 0 := by
  classical
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
  obtain ⟨hij,t,hit,hjt,hif,hjf,htf,hleft⟩ :=
    f.positive_edge_side C.general_position.no_three e hef
  have hi := (mem_innerFaces.mp hf) e.1 hif
  have hj := (mem_innerFaces.mp hf) e.2 hjf
  have hnot : ∀ p, sqNorm p=1 →
      ¬(VoronoiCell C.center e.1 p ∧ VoronoiCell C.center e.2 p) := by
    intro p hp hcells
    apply (mem_interiorSites.mp hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,hcells.1⟩
  have hcount := pair_faces_eq_two_of_no_boundary C.center C.general_position.injective
    C.normalized C.general_position.no_three C.general_position.no_four
    C.general_position.no_boundary_three hij
    ⟨f.witness,f.witness_mem C.general_position.no_three e.1 hif,
      f.witness_mem C.general_position.no_three e.2 hjf⟩ hnot
  have hfmem : f.val ∈ voronoiPairFaces C.center e.1 e.2 := by
    simp [voronoiPairFaces,f.property,hif,hjf]
  have hcard : ((voronoiPairFaces C.center e.1 e.2).erase f.val).card = 1 := by
    rw [Finset.card_erase_of_mem hfmem,hcount]
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (by omega :
    0 < ((voronoiPairFaces C.center e.1 e.2).erase f.val).card)
  obtain ⟨hsf,hs⟩ := Finset.mem_erase.mp hs
  have hs' := Finset.mem_filter.mp hs
  let g : ActualFace C.center := ⟨s,hs'.1⟩
  have hig : e.1 ∈ g.val := hs'.2.1
  have hjg : e.2 ∈ g.val := hs'.2.2
  have hfg : f ≠ g := by
    intro h
    exact hsf (congrArg Subtype.val h).symm
  have hreverse : e.swap ∈ g.positiveEdges := by
    rcases (g.positive_edge_iff_pair e hij).2 ⟨hig,hjg⟩ with hsame | hrev
    · exact False.elim (hfg (positive_actual_edge_unique C.general_position.injective
        C.general_position.no_three C.general_position.no_four
        C.general_position.no_boundary_three f g e hef hsame))
    · exact hrev
  have hgnot : g ∉ innerFaces C.center := by
    intro hg
    exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr ⟨g,hg,hreverse⟩)
  have hb : ∃ b ∈ g.val, b ∉ interiorSites C.center := by
    by_contra hn
    push Not at hn
    exact hgnot (mem_innerFaces.mpr hn)
  obtain ⟨b,hbg,hbI⟩ := hb
  have hbB : b ∈ unitBoundaryCells C.center := by
    by_contra hn
    exact hbI (mem_interiorSites.mpr hn)
  have hib : e.1 ≠ b := by intro heq; exact hbI (heq ▸ hi)
  have hjb : e.2 ≠ b := by intro heq; exact hbI (heq ▸ hj)
  have hopposite := f.distinct_shared_pair_opposite C.general_position.injective
    C.general_position.no_three C.general_position.no_four
    C.general_position.no_boundary_three g hfg hij hit hjt hib hjb
    hif hjf htf hig hjg hbg
  have hright : cross (vsub (C.center e.2) (C.center e.1))
      (vsub (C.center b) (C.center e.1)) < 0 := by nlinarith
  exact ⟨f,g,b,t,hf,hef,hbB,hig,hjg,hbg,hij,hib,hjb,htf,hleft,hright⟩

/-- Same-witness formulation consumed by capacities. -/
theorem innerBoundary_actual_guard {e : Fin C.m × Fin C.m}
    (he : e ∈ innerBoundary C.center) :
    ∃ b ∈ unitBoundaryCells C.center, ∃ g : ActualFace C.center,
      e.1 ∈ g.val ∧ e.2 ∈ g.val ∧ b ∈ g.val ∧
      sqDist g.witness (C.center e.1) ≤ ρ^2 ∧
      sqDist g.witness (C.center e.2) ≤ ρ^2 ∧
      sqDist g.witness (C.center b) ≤ ρ^2 := by
  obtain ⟨f,g,b,t,hf,hef,hb,hi,hj,hbg,_⟩ := innerBoundary_guard C he
  exact ⟨b,hb,g,hi,hj,hbg,C.faceWitness_rods g hi,
    C.faceWitness_rods g hj,C.faceWitness_rods g hbg⟩

/-- Every point of a surviving II edge is uniformly separated from the
origin.  This allows angular weights to be evaluated only after the double
III edges have canceled, even when such canceled edges pass through zero. -/
theorem innerBoundary_clearance {e : Fin C.m × Fin C.m}
    (he : e ∈ innerBoundary C.center) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1-3*ρ ≤ length (blend t (C.center e.1) (C.center e.2)) := by
  obtain ⟨b,hb,g,hi,hj,hbg,hwi,hwj,hwb⟩ := innerBoundary_actual_guard C he
  let p := blend t (C.center e.1) (C.center e.2)
  have hdist : sqDist p g.witness ≤ ρ^2 := by
    have hid : sqDist p g.witness =
        t*sqDist g.witness (C.center e.1)+(1-t)*sqDist g.witness (C.center e.2)-
        t*(1-t)*sqDist (C.center e.1) (C.center e.2) := by
      dsimp [p,blend,sqDist]
      ring
    have h1 := mul_le_mul_of_nonneg_left hwi ht
    have h2 := mul_le_mul_of_nonneg_left hwj (sub_nonneg.mpr ht1)
    have hnonneg : 0 ≤ t*(1-t)*sqDist (C.center e.1) (C.center e.2) :=
      mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht1)) (by unfold sqDist; positivity)
    linarith
  have hwb' : sqDist (C.center b) g.witness ≤ ρ^2 := by
    convert hwb using 1
    dsimp [sqDist]
    ring
  have hpb := Geometry.Circle.CircleSampleCount.same_disk_distance hdist hwb'
  have hlen : length (vsub p (C.center b)) ≤ 2*ρ :=
    length_le_of_sq_le (by linarith [C.cover.1]) (by
      change sqDist p (C.center b) ≤ (2*ρ)^2
      nlinarith only [hpb])
  have hfar := boundary_center_far C.cover hb
  have htri := length_vsub_triangle (C.center b) p (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap] at htri
  change 1-3*ρ ≤ length p
  linarith

theorem innerBoundary_avoids_origin (hρ : ρ < 1/3)
    {e : Fin C.m × Fin C.m} (he : e ∈ innerBoundary C.center)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    blend t (C.center e.1) (C.center e.2) ≠ (0,0) := by
  intro hz
  have h := innerBoundary_clearance C he ht ht1
  rw [hz] at h
  norm_num [length,sqNorm] at h
  linarith

theorem innerBoundary_sum (w : Fin C.m × Fin C.m → ℝ)
    (hw : ∀ e, w e.swap = -w e) :
    (∑ e ∈ innerBoundary C.center, w e) =
      ∑ f ∈ innerFaces C.center, ∑ e ∈ f.positiveEdges, w e :=
  actualDirectedBoundary_sum C.general_position.injective C.general_position.no_three
    C.general_position.no_four C.general_position.no_boundary_three (innerFaces C.center) w hw

/-- A genuine nonzero-weight cycle is extracted from actual III faces.
The angular-weight application still needs the continuous angular identity;
it is not silently inferred from positive Euclidean area. -/
theorem inner_cycle_of_nonzero_weight (w : Fin C.m → Fin C.m → ℝ)
    (hw : ∀ i j, w j i = -w i j)
    (hsum : (∑ f ∈ innerFaces C.center, ∑ e ∈ f.positiveEdges, w e.1 e.2) ≠ 0) :
    ∃ cycle : Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle (innerBoundary C.center),
      3 ≤ cycle.length ∧ cycle.length ≤ (interiorSites C.center).card ∧
      (∑ i : Fin cycle.length,
        w (cycle.vertex i) (cycle.vertex (finRotate cycle.length i))) ≠ 0 := by
  have hboundary : (∑ e ∈ innerBoundary C.center, w e.1 e.2) ≠ 0 := by
    rw [innerBoundary_sum C (fun e => w e.1 e.2) (fun e => hw e.1 e.2)]
    exact hsum
  obtain ⟨cycle,hcycle⟩ := Geometry.FiniteComplex.FiniteDirectedCycles.exists_nonzero_weight_cycle
    (innerBoundary C.center) w (innerBoundary_balanced C) hboundary
  have hsimple := innerBoundary_simple C
  refine ⟨cycle,cycle.length_ge_three hsimple.1 hsimple.2,?_,hcycle⟩
  let labels := Finset.univ.image cycle.vertex
  have hsub : labels ⊆ interiorSites C.center := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact (innerBoundary_labels C (cycle.edge_mem i)).1
  have hcard := Finset.card_le_card hsub
  simpa [labels,Finset.card_image_of_injective _ cycle.vertex_injective] using hcard

end
end DiskCovering.N20.Lower.Classification.SupportedCycle
