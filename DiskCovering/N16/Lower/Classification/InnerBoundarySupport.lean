module

public import DiskCovering.N16.Lower.Classification.BoundaryAngleWeight
public import DiskCovering.N16.Lower.Classification.PairIncidence

@[expose] public section

/-! Every uncanceled III-face edge has an actual opposite face with a
boundary owner and therefore an origin-free geometric witness. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length length_nonneg length_sq sqNorm vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem inner_boundary_has_outer_face {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers) (hcenters : ∀ i, inUnitDisk (centers i))
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (e : Fin m × Fin m) (he : e ∈ actualDirectedBoundary (innerVoronoiFaces centers)) :
    ∃ (g : VoronoiFace centers) (k : Fin m) (q : Point),
      e.swap ∈ g.positiveEdges ∧ k ∈ g.val ∧
        sqNorm q = 1 ∧ VoronoiCell centers k q := by
  classical
  have hkeep := Finset.mem_filter.mp he
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp hkeep.1
  have hinner : ∀ i ∈ f.val, ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers i q :=
    (Finset.mem_filter.mp hf).2
  obtain ⟨hne, _, _, _, hi, hj, _, _⟩ := f.positive_edge_side hnoThree e hef
  have hnot : ∀ q, sqNorm q = 1 →
      ¬ (VoronoiCell centers e.1 q ∧ VoronoiCell centers e.2 q) := by
    intro q hq hc
    exact hinner e.1 hi ⟨q, hq, hc.1⟩
  have hpair : (voronoiPairFaces centers e.1 e.2).card = 2 :=
    pair_faces_eq_two_of_no_boundary centers hinj hcenters hnoThree hnoFour
      hnoBoundary hne ⟨f.witness, f.witness_mem hnoThree e.1 hi,
        f.witness_mem hnoThree e.2 hj⟩ hnot
  have hcard : 1 < (voronoiPairFaces centers e.1 e.2).card := by rw [hpair]; decide
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  have hother : ∃ s ∈ voronoiPairFaces centers e.1 e.2, s ≠ f.val := by
    by_cases haf : a = f.val
    · exact ⟨b, hb, fun hbf => hab (haf.trans hbf.symm)⟩
    · exact ⟨a, ha, haf⟩
  obtain ⟨s, hs, hsf⟩ := hother
  have hs' : s ∈ voronoiFaces centers ∧ e.1 ∈ s ∧ e.2 ∈ s := by
    simpa [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces] using hs
  let g : VoronoiFace centers := ⟨s, hs'.1⟩
  have hgf : f ≠ g := by
    intro heq
    exact hsf (congrArg Subtype.val heq).symm
  have hge : e ∉ g.positiveEdges := by
    intro hge
    exact hgf (positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary f g e hef hge)
  have hrev : e.swap ∈ g.positiveEdges := by
    rcases (g.positive_edge_iff_pair e hne).mpr ⟨hs'.2.1, hs'.2.2⟩ with h | h
    · exact (hge h).elim
    · exact h
  have hgn : g ∉ innerVoronoiFaces centers := by
    intro hg
    apply hkeep.2
    exact Finset.mem_biUnion.mpr ⟨g, hg, hrev⟩
  have hsome : ¬ ∀ i ∈ g.val, ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers i q := by
    intro h
    exact hgn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  push Not at hsome
  obtain ⟨k, hk, q, hq, hcell⟩ := hsome
  exact ⟨g, k, q, hrev, hk, hq, hcell⟩

/-- The true residual edge's support is the actual opposite face witness;
its endpoints, owner, equal distances and rods are not certificate data. -/
theorem inner_boundary_actual_support {m : ℕ} {centers : Fin m → Point} {r : ℝ}
    (hcover : covers m centers r) (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (e : Fin m × Fin m) (he : e ∈ actualDirectedBoundary (innerVoronoiFaces centers)) :
    ∃ (k : Fin m) (p q : Point), sqNorm q = 1 ∧ VoronoiCell centers k q ∧
      sqDist p (centers e.1) = sqDist p (centers k) ∧
      sqDist p (centers e.2) = sqDist p (centers k) ∧
      length (vsub p (centers e.1)) ≤ r ∧
      length (vsub p (centers e.2)) ≤ r ∧
      length (vsub p (centers k)) ≤ r ∧ length (vsub q (centers k)) ≤ r := by
  obtain ⟨g, k, q, hge, hk, hq, hcell⟩ :=
    inner_boundary_has_outer_face hinj hcenters hnoThree hnoFour hnoBoundary e he
  obtain ⟨_, _, _, _, hj, hi, _, _⟩ := g.positive_edge_side hnoThree e.swap hge
  have hp1 := g.witness_mem hnoThree e.1 hi
  have hp2 := g.witness_mem hnoThree e.2 hj
  have hpk := g.witness_mem hnoThree k hk
  have hrods := (g.witness_rods hcover hnoThree hnoFour hnoBoundary).2
  have hqrod : length (vsub q (centers k)) ≤ r := by
    have hsq := cell_distance_le hcover hcell
    have hlength : length (vsub q (centers k))^2 = sqDist q (centers k) := by
      rw [length_sq]
      dsimp [sqDist, sqNorm, vsub]
    nlinarith [length_nonneg (vsub q (centers k)), hcover.1]
  refine ⟨k, g.witness, q, hq, hcell, ?_, ?_, hrods _ hi, hrods _ hj, hrods _ hk, hqrod⟩
  · exact le_antisymm (hp1.2 k) (hpk.2 e.1)
  · exact le_antisymm (hp2.2 k) (hpk.2 e.2)

/-- All retained III boundary edges have a real supporting disk which avoids
zero, so only these edges receive principal-angle and segment semantics. -/
theorem inner_boundary_angle_and_segment {m : ℕ} {centers : Fin m → Point} {r : ℝ}
    (hcover : covers m centers r) (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hsmall : 3*r < 1) (e : Fin m × Fin m)
    (he : e ∈ actualDirectedBoundary (innerVoronoiFaces centers)) :
    boundaryAngleWeight centers e = signedIncrement (centers e.1) (centers e.2) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        vadd (vsmul (1-t) (centers e.1)) (vsmul t (centers e.2)) ≠ (0,0)) := by
  obtain ⟨k, p, q, hq, _, _, _, h1, h2, hk, hqk⟩ :=
    inner_boundary_actual_support hcover hinj hcenters hnoThree hnoFour hnoBoundary e he
  have hfar := boundary_supported_witness_far hq hcover.1 hsmall hqk hk
  have hs1 : sqDist (centers e.1) p ≤ r^2 := by
    have hlen : length (vsub p (centers e.1))^2 = sqDist (centers e.1) p := by
      rw [length_sq]
      dsimp [sqDist, sqNorm, vsub]
      ring
    nlinarith [length_nonneg (vsub p (centers e.1)), hcover.1]
  have hs2 : sqDist (centers e.2) p ≤ r^2 := by
    have hlen : length (vsub p (centers e.2))^2 = sqDist (centers e.2) p := by
      rw [length_sq]
      dsimp [sqDist, sqNorm, vsub]
      ring
    nlinarith [length_nonneg (vsub p (centers e.2)), hcover.1]
  have hne := (actualDirectedBoundary_simple hnoThree (innerVoronoiFaces centers)).1 e he
  exact ⟨boundaryAngleWeight_eq_signed centers e hne hfar hs1 hs2,
    fun t ht ht1 => segment_avoids_origin_of_common_disk hfar hs1 hs2 t ht ht1⟩

end
end DiskCovering.N16.Lower.Classification
