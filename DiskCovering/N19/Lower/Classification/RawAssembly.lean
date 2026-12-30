module

public import DiskCovering.N19.Lower.Classification.BoundaryNormalization
public import DiskCovering.N19.Lower.Classification.FaceTable

@[expose] public section

/-!
Actual construction of the `RawCircle` object.  All data belong to the one prepared,
bijectively relabeled and commonly rotated cover.  Neither a filled disk nor
owner contiguity is used to extract the positively winding supported circle.
-/

namespace DiskCovering.N19.Lower.Classification.RawAssembly
open Root (radius radius_pos)
open DiskCovering.Geometry.Basic (PerturbationCurve PreparedRadialCover cross length sqNorm unitDisk_iff vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)

open DiskCovering.N19.Lower.Classification.Model DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N19.Lower.Classification.BoundaryNormalization
open scoped BigOperators
noncomputable section

theorem nextIndex_eq_finRotate {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    nextIndex (by omega) j = finRotate k j := by
  apply Fin.ext
  cases k with
  | zero => omega
  | succ k =>
      cases k with
      | zero => omega
      | succ k =>
          simp only [nextIndex, Fin.val_mk, finRotate_apply, Fin.val_add, Fin.val_one]

private theorem canonicalEdge_vertices {m : ℕ} (a b : Fin m) :
    ({(canonicalEdge a b).1, (canonicalEdge a b).2} : Finset (Fin m)) = {a, b} := by
  unfold canonicalEdge
  split_ifs <;> simp [Finset.pair_comm]

private theorem canonicalEdge_eq_of_pair_eq {m : ℕ} {a b u v : Fin m}
    (hab : a ≠ b) (he : ({a, b} : Finset (Fin m)) = {u, v}) :
    canonicalEdge a b = canonicalEdge u v := by
  have ha : a = u ∨ a = v := by
    have hm : a ∈ ({u, v} : Finset (Fin m)) := by rw [← he]; simp
    simpa using hm
  have hb : b = u ∨ b = v := by
    have hm : b ∈ ({u, v} : Finset (Fin m)) := by rw [← he]; simp
    simpa using hm
  apply (DiskCovering.N19.Lower.Classification.FaceTable.canonicalEdge_eq_iff a b u v).mpr
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim (hab (ha.trans hb.symm))
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact False.elim (hab (ha.trans hb.symm))

private theorem canonicalEdge_lt {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    (canonicalEdge a b).1 < (canonicalEdge a b).2 := by
  unfold canonicalEdge
  split_ifs with h
  · exact lt_of_le_of_ne h hab
  · exact lt_of_not_ge h

private theorem actual_edge_lt {m : ℕ} {centers : Fin m → Point}
    {f : Face m} (hf : f ∈ DiskCovering.N19.Lower.Classification.FaceTable.actualFaces centers)
    {e : Edge m} (he : e ∈ faceEdges f) : e.1 < e.2 := by
  have ho := DiskCovering.N19.Lower.Classification.FaceTable.actualFaces_ordered hf
  simp only [faceEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact canonicalEdge_lt (ne_of_lt ho.1)
  · exact canonicalEdge_lt (ne_of_lt ho.2)
  · exact canonicalEdge_lt (ne_of_gt (ho.1.trans ho.2))

private theorem edgeCount_zero_of_not_lt {m : ℕ} (centers : Fin m → Point)
    (e : Edge m) (he : ¬ e.1 < e.2) :
    edgeCount (DiskCovering.N19.Lower.Classification.FaceTable.actualFaces centers) e = 0 := by
  rw [edgeCount, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  have h := Finset.mem_filter.mp hf
  exact he (actual_edge_lt h.1 h.2)

theorem boundary_table_iff {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ)
    (P : BoundaryCycle C.center) (hB : 3 ≤ P.count)
    (a b : Fin (P.count + innerCount C)) :
    canonicalEdge a b ∈ DiskCovering.N19.Lower.Classification.Model.boundaryEdges P.count (innerCount C) (by omega) ↔
      ({a, b} : Finset _) ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges (cycle C P)) := by
  classical
  constructor
  · intro he
    obtain ⟨i, _hi, hi⟩ := Finset.mem_image.mp he
    have hvertices := congrArg (fun e : Edge (P.count + innerCount C) =>
      ({e.1, e.2} : Finset (Fin (P.count + innerCount C)))) hi
    rw [canonicalEdge_vertices, canonicalEdge_vertices] at hvertices
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hvertices⟩
  · intro he
    obtain ⟨i, _hi, hi⟩ := Finset.mem_image.mp he
    have hne := (cycle C P).neighbor_labels_ne (by change 2 ≤ P.count; omega) i
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _,
      canonicalEdge_eq_of_pair_eq hne hi⟩

theorem boundary_edge_counts {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ)
    (P : BoundaryCycle C.center) (hB : 3 ≤ P.count) (hρ : ρ < 1 / 2) :
    ∀ e ∈ DiskCovering.N19.Lower.Classification.Model.boundaryEdges P.count (innerCount C) (by omega),
      edgeCount (DiskCovering.N19.Lower.Classification.FaceTable.actualFaces (normalized C P).center) e = 1 := by
  intro e he
  obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp he
  apply DiskCovering.N19.Lower.Classification.FaceTable.edgeCount_canonical_boundary (cycle C P)
    (normalized C P).normalizedCover hρ
  · exact (cycle C P).neighbor_labels_ne (by change 2 ≤ P.count; omega) i
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem other_edge_counts {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ)
    (P : BoundaryCycle C.center) (hB : 3 ≤ P.count) (hρ : ρ < 1 / 2) :
    ∀ e, e ∉ DiskCovering.N19.Lower.Classification.Model.boundaryEdges P.count (innerCount C) (by omega) →
      edgeCount (DiskCovering.N19.Lower.Classification.FaceTable.actualFaces (normalized C P).center) e = 0 ∨
      edgeCount (DiskCovering.N19.Lower.Classification.FaceTable.actualFaces (normalized C P).center) e = 2 := by
  intro e he
  by_cases hlt : e.1 < e.2
  · have hcan : canonicalEdge e.1 e.2 = e := by
      simp only [canonicalEdge, ite_eq_left hlt.le, Prod.mk.eta]
    have hnot : ({e.1, e.2} : Finset _) ∉ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges (cycle C P)) := by
      intro hm
      exact he (hcan ▸ (boundary_table_iff C P hB _ _).mpr hm)
    rw [← hcan]
    exact DiskCovering.N19.Lower.Classification.FaceTable.edgeCount_canonical_other (cycle C P)
      (normalized C P).normalizedCover hρ (ne_of_lt hlt) hnot
  · exact Or.inl (edgeCount_zero_of_not_lt (normalized C P).center e hlt)

/-- The raw circle uses one prepared cover, with its exact relabeling,
rotation, boundary turns, and actual Voronoi faces and witnesses. -/
structure NormalizedCircle (ρ : ℝ) where
  cover : PreparedRadialCover 19 ρ
  boundary : BoundaryCycle cover.center
  raw : RawCircle ρ
  boundary_count : raw.B = boundary.count
  interior_count : raw.I = innerCount cover
  sites_eq : ∀ i : Fin (raw.B + raw.I),
    raw.sites i = (rotation cover boundary).apply
      (cover.center (oldLabel cover boundary
        (Fin.cast (congrArg₂ Nat.add boundary_count interior_count) i)))
  angles_eq : ∀ i : Fin (raw.B + 1),
    raw.angles i = angles cover boundary (Fin.cast (congrArg (· + 1) boundary_count) i)
  faces_eq : raw.faces = DiskCovering.N19.Lower.Classification.FaceTable.actualFaces raw.sites
  witnesses_eq : raw.faceWitness = DiskCovering.N19.Lower.Classification.FaceTable.witness raw.sites

theorem geometry_with_normalization {centers : Fin 19 → Point} {r : ℝ}
    (hcover : covers 19 centers r) (hsmall : r < radius) :
    ∃ ρ : ℝ, r < ρ ∧ ρ < radius ∧ Nonempty (NormalizedCircle ρ) := by
  classical
  obtain ⟨ρ, hrρ, hρ, C, hzero, hline⟩ :=
    DiskCovering.N19.Lower.Classification.OriginGenericity.prepare_origin_generic hcover hsmall
  have hρpos : 0 < ρ := hcover.1.trans_lt hrρ
  have hhalf : ρ < 1 / 2 := by linarith [DiskCovering.N19.Lower.Classification.PreparedGeometry.radius_lt_one_third]
  let P := C.boundaryCycle hhalf
  let B := P.count
  let I := innerCount C
  let D := normalized C P
  let Q := cycle C P
  have hBmin : 12 ≤ B := by
    change 12 ≤ P.count
    rw [P.count_eq_boundary_card]
    exact DiskCovering.N19.Lower.Classification.PreparedGeometry.boundary_count_lower C hρ
  have hBmax : B ≤ 14 := by
    change P.count ≤ 14
    rw [P.count_eq_boundary_card]
    exact DiskCovering.N19.Lower.Classification.PreparedGeometry.boundary_count_upper C hρ
  have hImin : 5 ≤ I := DiskCovering.N19.Lower.Classification.PreparedGeometry.interior_count_lower C.cover hρ
  have htotal : B + I ≤ 19 := by
    change P.count + innerCount C ≤ 19
    rw [labels_card]
    exact C.within_budget
  have hIcard : (interiorSites D.center).card = I := by
    have hsum := boundary_card_add_interior_card D.center
    have hBcard := Q.count_eq_boundary_card
    change B = (unitBoundaryCells D.center).card at hBcard
    change (unitBoundaryCells D.center).card + (interiorSites D.center).card = B + I at hsum
    omega
  have hzeroD := normalized_nonzero C P hzero
  have hlineD := normalized_origin_generic C P hline
  obtain ⟨d, hkmin, hkle, ⟨w, hw, hwinding⟩, hsupport⟩ :=
    DiskCovering.N19.Lower.Classification.PositiveCycle.exists_supported_positive_cycle D hρ hzeroD hlineD
  have hcle : d.length ≤ I := by simpa only [hIcard] using hkle
  have hinside (j : Fin d.length) : B ≤ (d.vertex j).val := by
    have hm := (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim_endpoints D.normalizedCover (d.edge_mem j)).1
    exact (interior_label_iff C P _).mp hm
  let vertex : Fin d.length → Fin I := fun j =>
    ⟨(d.vertex j).val - B, by
      have hb : (d.vertex j).val < B + I := (d.vertex j).isLt
      have := hinside j
      omega⟩
  have hvertex (j : Fin d.length) : innerIndex B I (vertex j) = d.vertex j := by
    apply Fin.ext
    have := hinside j
    dsimp [innerIndex, vertex]
    omega
  have hnext (j : Fin d.length) : nextIndex (by omega) j = finRotate d.length j :=
    nextIndex_eq_finRotate hkmin j
  choose face owner howner hface hfaceDir using hsupport
  let support : Fin d.length → Fin B := fun j =>
    ⟨(owner j).val, (boundary_label_iff C P _).mp (howner j)⟩
  have hsupportLabel (j : Fin d.length) : boundaryIndex B I (support j) = owner j :=
    Fin.ext rfl
  have hsupportFace (j : Fin d.length) :
      canonicalFace (boundaryIndex B I (support j)) (innerIndex B I (vertex j))
        (innerIndex B I (vertex (nextIndex (by omega) j))) ∈ DiskCovering.N19.Lower.Classification.FaceTable.actualFaces D.center := by
    rw [hsupportLabel, hvertex, hnext, hvertex]
    have hab : owner j ≠ d.vertex j := by
      intro he
      have ho := (boundary_label_iff C P _).mp (howner j)
      rw [he] at ho
      have := hinside j
      omega
    have hac : owner j ≠ d.vertex (finRotate d.length j) := by
      intro he
      have ho := (boundary_label_iff C P _).mp (howner j)
      rw [he] at ho
      have := hinside (finRotate d.length j)
      omega
    have hbc : d.vertex j ≠ d.vertex (finRotate d.length j) := by
      have he := d.edge_mem j
      exact (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim_endpoints D.normalizedCover he).2.2.1
    apply DiskCovering.N19.Lower.Classification.FaceTable.canonicalFace_mem_of_actual (face j) hab hbc hac
    rw [hface j]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨ρ, hrρ, hρ, ⟨⟨C, P, {
    B := B
    I := I
    boundary_min := hBmin
    boundary_max := hBmax
    interior_min := hImin
    site_budget := htotal
    radius_pos := hρpos
    radius_lt := hρ
    sites := D.center
    sites_inside := DiskCovering.N19.Lower.Classification.PreparedGeometry.centers_strictly_inside D hρpos
    radial_wall := fun i => by simpa only [sqDist, sqNorm, sub_zero] using D.radial_wall i
    sites_injective := D.general_position.injective
    origin_off_lines := hlineD
    no_three_collinear := ?_
    no_four_cocircular := D.general_position.no_four
    circumcenters_off_boundary := ?_
    covering := D.cover
    boundary_nearest_iff := ?_
    angles := angles C P
    angle_first := angles_first C P
    angle_last := angles_last C P
    angles_strictMono := angles_strictMono C P
    anchor_left_bound := ?_
    anchor_right_bound := ?_
    responsibility_lt := ?_
    responsibility_sum := ?_
    responsibility_nearest := DiskCovering.N19.Lower.Classification.BoundaryNormalization.responsibility_nearest C P
    inner_core_cover := ?_
    faces := DiskCovering.N19.Lower.Classification.FaceTable.actualFaces D.center
    faces_ordered := fun _ hf => DiskCovering.N19.Lower.Classification.FaceTable.actualFaces_ordered hf
    faceWitness := DiskCovering.N19.Lower.Classification.FaceTable.witness D.center
    face_witness := fun _ hf => DiskCovering.N19.Lower.Classification.FaceTable.actualFaces_witness D.cover D.general_position hf
    faces_complete := DiskCovering.N19.Lower.Classification.FaceTable.actualFaces_complete D.cover D.general_position
    face_intersections := ?_
    boundary_edge_counts := boundary_edge_counts C P (by omega) hhalf
    other_edge_counts := other_edge_counts C P (by omega) hhalf
    k := d.length
    cycle_min := hkmin
    cycle_le := hcle
    cycleIndex := vertex
    cycle_injective := ?_
    winding := w
    winding_pos := hw
    cycle_turn := ?_
    supportOwner := support
    support_face := hsupportFace
    cycle_source := ?_
  }, rfl, rfl, (fun _ => rfl), (fun _ => rfl), rfl, rfl⟩⟩⟩
  · intro i j k hij hjk hik
    simpa only [orientation, DiskCovering.Geometry.Basic.PerturbationCurve.orientation, cross, vsub] using
      D.general_position.no_three i j k hij hjk hik
  · intro i j k hij hjk hik p hijp hikp hp
    apply D.general_position.no_boundary_three i j k hij hjk hik
    exact ⟨p, by simpa only [sqDist, sqNorm, sub_zero] using hp, hijp, hikp⟩
  · intro i
    have hboundary : i ∈ unitBoundaryCells D.center ↔ i.val < B :=
      boundary_label_iff C P i
    constructor
    · rintro ⟨p, hp, hnearest⟩
      apply hboundary.mp
      change i ∈ (Finset.univ.filter (fun j : Fin (B + I) =>
        ∃ p, sqNorm p = 1 ∧ VoronoiCell D.center j p))
      apply Finset.mem_filter.mpr
      have hn : sqNorm p = 1 := by simpa only [sqDist, sqNorm, sub_zero] using hp
      exact ⟨Finset.mem_univ _, p, hn, (unitDisk_iff p).mpr hn.le, hnearest⟩
    · intro hi
      have hm := hboundary.mpr hi
      change i ∈ (Finset.univ.filter (fun j : Fin (B + I) =>
        ∃ p, sqNorm p = 1 ∧ VoronoiCell D.center j p)) at hm
      obtain ⟨_, p, hp, hnearest⟩ := Finset.mem_filter.mp hm
      exact ⟨p, by simpa only [sqDist, sqNorm, sub_zero] using hp, hnearest.2⟩
  · intro i
    rw [unitPoint_left]
    exact cell_distance_le D.cover (Q.arc_endpoints i).1
  · intro i
    rw [unitPoint_right]
    exact cell_distance_le D.cover (Q.arc_endpoints i).2
  · intro i
    rw [responsibility_eq]
    exact DiskCovering.N19.Lower.Classification.PreparedGeometry.boundary_cycle_arc_lt D hρ Q i
  · simp_rw [responsibility_eq]
    exact (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_sum Q)
  · intro p hp
    obtain ⟨i, hi, hd⟩ := DiskCovering.N19.Lower.Classification.PreparedGeometry.central_disk_covered_by_interior D.cover hρ hp
    have hbi := (interior_label_iff C P i).mp hi
    let j : Fin I := ⟨i.val - B, by have := i.isLt; omega⟩
    have he : innerIndex B I j = i := by apply Fin.ext; dsimp [innerIndex, j]; omega
    exact ⟨j, by simpa only [he] using hd⟩
  · intro f hf g hg hfg
    exact DiskCovering.N19.Lower.Classification.FaceTable.actualFaces_intersections D.general_position hf hg
  · intro i j hij
    apply d.vertex_injective
    rw [← hvertex i, ← hvertex j, hij]
  · change (∑ j : Fin d.length,
      DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (D.center (innerIndex B I (vertex j)))
        (D.center (innerIndex B I (vertex (nextIndex (by omega) j))))) =
      2 * Real.pi * (w : ℝ)
    simp_rw [hvertex, hnext]
    exact hwinding
  · intro j
    rw [hvertex, hnext, hvertex]
    exact DiskCovering.N19.Lower.Classification.FaceTable.inner_rim_coefficient D.normalizedCover
      (interior_label_iff C P) (d.edge_mem j)

/-- The original geometry outlet used by conditional callers. -/
theorem geometry : GeometryGoal := by
  intro centers r hcover hsmall
  obtain ⟨ρ, hrρ, hρ, ⟨model⟩⟩ := geometry_with_normalization hcover hsmall
  exact ⟨ρ, hrρ, hρ, ⟨model.raw⟩⟩

end
end DiskCovering.N19.Lower.Classification.RawAssembly
