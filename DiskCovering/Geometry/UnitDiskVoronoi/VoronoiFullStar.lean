module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea

@[expose] public section

/-! A positive cycle in the actual interior link enumerates the full star.
The cycle spends a whole turn, so any omitted original face would make
the sum of angles at the same site exceed a full turn. -/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar
open DiskCovering.Geometry.Basic (cross vsub)

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Basic.VectorAngle Function
open scoped BigOperators Classical

noncomputable section

theorem exists_cycle {n k : ℕ} {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    {z : Fin n} (hz : z ∉ unitBoundaryCells c)
    (hcount : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card = k) :
    ∃ (v : Fin k → Neighbor c z) (F : Fin k ≃ IncidentFace c z),
      ∀ i, (step h hz (v i)).next = v (finRotate k i) ∧ F i = (step h hz (v i)).face := by
  let N := Neighbor c z
  obtain ⟨xs, _, hlen, _, _, _⟩ := exists_ordered_internal_link h hz
  let : Nonempty N := ⟨xs.head (by intro he; simp [he] at hlen)⟩
  let next : N → N := fun v => (step h hz v).next
  obtain ⟨x, hx⟩ := FiniteComplex.FiniteDirectedCycles.finite_successor_has_periodic_point next
  let m := minimalPeriod next x
  have hm : 0 < m := minimalPeriod_pos_of_mem_periodicPts hx
  let q : Fin m → N := fun i => next^[i.val] x
  have hq : Function.Injective q := by
    intro i j he
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt he)
  let face (i : Fin m) := (step h hz (q i)).face
  have hf : Function.Injective face := (step_face_injective h hz).comp hq
  have hreturn : next^[m] x = x := iterate_minimalPeriod
  let u (i : ℕ) := vsub (c (next^[i] x).val) (c z)
  have hu : ∀ i, i < m → 0 < cross (u i) (u (i + 1)) := by
    intro i _
    simpa only [u, iterate_succ_apply', next] using (step h hz (next^[i] x)).positive
  have hcycle := Rod.PositiveCycle.angle_sum_ge_two_pi hm u (by simp [u, hreturn]) hu
  have htotal : Rod.PositiveCycle.total u m = ∑ i : Fin m, faceAngle (face i) := by
    unfold Rod.PositiveCycle.total
    rw [← Fin.sum_univ_eq_sum_range (fun i => angle (u i) (u (i + 1))) m]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [face, q, u, iterate_succ_apply', next] using (step h hz (q i)).angle_eq.symm
  rw [htotal, ← Finset.sum_image hf.injOn] at hcycle
  have hsurj : Function.Surjective face := by
    intro f
    by_contra hno
    let S := Finset.univ.image face
    have hnot : f ∉ S := by simpa [S] using hno
    have hpos : 0 < faceAngle f := (angle_pos_lt_pi_of_cross_ne (face_cross_ne h f)).1
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := faceAngle) (Finset.subset_univ (insert f S))
      (fun t _ _ => (angle_mem_Icc (ray₀ t) (ray₁ t)).1)
    rw [Finset.sum_insert hnot, angle_sum_eq_two_pi h hz] at hsum
    change 2 * Real.pi ≤ ∑ i ∈ S, faceAngle i at hcycle
    linarith only [hsum, hcycle, hpos]
  let F := Equiv.ofBijective face ⟨hf, hsurj⟩
  have hcard : m = Fintype.card (IncidentFace c z) := by simpa using Fintype.card_congr F
  have hmk : m = k := hcard.trans ((incident_card_eq_neighbor_card h hz).trans hcount)
  rw [← hmk]
  refine ⟨q, F, fun i => ⟨?_, rfl⟩⟩
  change next (next^[i.val] x) = next^[(finRotate m i).val] x
  rw [FiniteComplex.FiniteDirectedCycles.finRotate_val]
  calc
    _ = next^[i.val + 1] x := (iterate_succ_apply' next i.val x).symm
    _ = _ := iterate_mod_minimalPeriod_eq.symm

/-- The three directed sides of the selected actual triangle follow its
outgoing spoke, link edge, and incoming spoke in that order. -/
theorem step_edges {n : ℕ} {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    {z : Fin n} (hz : z ∉ unitBoundaryCells c) (v : Neighbor c z) :
    directedEdges (positiveTriangle (step h hz v).face.val) =
      {(z, v.val), (v.val, (step h hz v).next.val), ((step h hz v).next.val, z)} := by
  let s := step h hz v
  let f := s.face.val
  let p := positiveTriangle f
  have hmem (a : Fin n) (ha : a ∈ p.vertices) : a = z ∨ a = v.val ∨ a = s.next.val := by
    simpa only [p, positiveTriangle_vertices, f, s.complete_faces,
      Finset.mem_insert, Finset.mem_singleton] using ha
  have hrad : (z, v.val) ∈ directedEdges p := s.radial_edge
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hrad
  have hp := positiveTriangle_valid h f
  change directedEdges p = {(z, v.val), (v.val, s.next.val), (s.next.val, z)}
  rcases hrad with ⟨hza, hvb⟩ | ⟨hzb, hvc⟩ | ⟨hzc, hva⟩
  · have hc := (hmem p.c (by simp [FiniteComplex.FiniteLinkEuler.Triangle.vertices])).resolve_left
      (fun he => hp.2.2.1 (he.trans hza))
    have hw := hc.resolve_left (fun he => hp.2.1.1 (he.trans hvb).symm)
    rw [directedEdges, ← hza, ← hvb, hw]
  · have ha := (hmem p.a (by simp [FiniteComplex.FiniteLinkEuler.Triangle.vertices])).resolve_left
      (fun he => hp.1.1 (he.trans hzb))
    have hw := ha.resolve_left (fun he => hp.2.2.1 (he.trans hvc).symm)
    rw [directedEdges, ← hzb, ← hvc, hw]
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · have hb := (hmem p.b (by simp [FiniteComplex.FiniteLinkEuler.Triangle.vertices])).resolve_left
      (fun he => hp.2.1.1 (he.trans hzc))
    have hw := hb.resolve_left (fun he => hp.1.1 (he.trans hva).symm)
    rw [directedEdges, ← hzc, ← hva, hw]
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- The exact signed area of the complete star equals the shoelace area of
its original link. The same ordered faces and witnesses bound its sides. -/
theorem link_area_of_cycle {n k : ℕ} {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    {z : Fin n} (hz : z ∉ unitBoundaryCells c)
    (v : Fin k → Neighbor c z) (F : Fin k ≃ IncidentFace c z)
    (cycle : ∀ i, (step h hz (v i)).next = v (finRotate k i) ∧ F i = (step h hz (v i)).face) :
    (∀ i, sqDist (c (v i).val) (c (v (finRotate k i)).val) ≤ 4 * r^2) ∧
    (∑ f : IncidentFace c z, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val) =
      (∑ i, cross (c (v i).val) (c (v (finRotate k i)).val)) / 2 := by
  have verts (i : Fin k) : (F i).val.val = {z, (v i).val, (v (finRotate k i)).val} := by
    rw [(cycle i).2, (step h hz (v i)).complete_faces, (cycle i).1]
  constructor
  · intro i
    let f := (F i).val
    have leg (j : Fin n) (hj : j ∈ f.val) : sqDist f.witness (c j) ≤ r^2 :=
      cell_distance_le h.covering (f.witness_mem h.no_three_collinear j hj)
    have ha := leg (v i).val (by change _ ∈ (F i).val.val; rw [verts]; simp)
    have hb := leg (v (finRotate k i)).val (by change _ ∈ (F i).val.val; rw [verts]; simp)
    dsimp [sqDist] at ha hb ⊢
    nlinarith only [ha, hb, sq_nonneg ((c (v i).val).1 + (c (v (finRotate k i)).val).1 - 2*f.witness.1),
      sq_nonneg ((c (v i).val).2 + (c (v (finRotate k i)).val).2 - 2*f.witness.2)]
  · rw [← F.sum_comp (fun f : IncidentFace c z => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val)]
    have cost (i : Fin k) : 2 * DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (F i).val =
        cross (c z) (c (v i).val) + cross (c (v i).val) (c (v (finRotate k i)).val) +
          cross (c (v (finRotate k i)).val) (c z) := by
      let a := (v i).val
      let b := (v (finRotate k i)).val
      have hza : z ≠ a := (v i).property.1
      have hzb : z ≠ b := (v (finRotate k i)).property.1
      rw [show DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (F i).val =
        (∑ e ∈ ({(z,a),(a,b),(b,z)} : Finset (Fin n × Fin n)), cross (c e.1) (c e.2)) / 2 by
          simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area, (cycle i).2, step_edges h hz (v i), (cycle i).1, a, b]]
      have d₁ : (z,a) ≠ (a,b) := fun he => hza (congrArg Prod.fst he)
      have d₂ : (z,a) ≠ (b,z) := fun he => hzb (congrArg Prod.fst he)
      have d₃ : (a,b) ≠ (b,z) := fun he => hzb (congrArg Prod.snd he).symm
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, d₁, d₂, d₃,
        or_self, not_false_eq_true, Finset.sum_singleton]
      change 2 * ((cross (c z) (c a) + (cross (c a) (c b) + cross (c b) (c z))) / 2) = _
      dsimp only [a, b]
      ring
    have sums := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => cost i)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at sums
    have spokes : (∑ i, cross (c (v (finRotate k i)).val) (c z)) =
        -(∑ i, cross (c z) (c (v i).val)) := by
      rw [Equiv.sum_comp (finRotate k) (fun i => cross (c (v i).val) (c z)), ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [cross]
      ring
    linarith only [sums, spokes]

/-- Existence form for a consumer that only needs the signed link area. -/
theorem link_area {n k : ℕ} {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    {z : Fin n} (hz : z ∉ unitBoundaryCells c)
    (hcount : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card = k) :
    ∃ v : Fin k → Fin n,
      (∀ i, sqDist (c (v i)) (c (v (finRotate k i))) ≤ 4 * r^2) ∧
      (∑ f : IncidentFace c z, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val) =
        (∑ i, cross (c (v i)) (c (v (finRotate k i)))) / 2 := by
  obtain ⟨v, F, cycle⟩ := exists_cycle h hz hcount
  exact ⟨fun i => (v i).val, link_area_of_cycle h hz v F cycle⟩

end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar
