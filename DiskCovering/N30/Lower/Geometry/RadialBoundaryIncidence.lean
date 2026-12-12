module

public import DiskCovering.N30.Lower.Geometry.RadialBoundarySwitches

@[expose] public section

/-! Incidence at the actual boundary switches.  The proof uses the
transverse pair bisector and the original no-boundary-circumcenter
condition.  It does not assume that the finite model is a triangulation. -/

namespace DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry
open DiskCovering.Geometry.Basic (sqNorm unitDisk_iff)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle (BoundaryCycle)

open DiskCovering.Geometry.Radial.RadialNormalization

noncomputable section
variable {n : ℕ} {centers : Fin n → Point} {R : ℝ} (C : BoundaryCycle centers)

private theorem rotatePoint_neg_cancel (a : ℝ) (p : Point) :
    rotatePoint a (rotatePoint (-a) p) = p := by
  have htrig := Real.cos_sq_add_sin_sq (2 * Real.pi * a)
  have ha : 2 * Real.pi * (-a) = -(2 * Real.pi * a) := by ring
  apply Prod.ext <;>
    simp only [rotatePoint, ha, Real.cos_neg, Real.sin_neg] <;>
    nlinarith [congrArg (fun x : ℝ => p.1 * x) htrig,
      congrArg (fun x : ℝ => p.2 * x) htrig]

private theorem boundary_turn_in_period {p : Point} (hp : sqNorm p = 1) :
    ∃ u, C.turns ⟨0, by omega⟩ ≤ u ∧ u ≤ C.turns (Fin.last C.count) ∧
      boundaryPoint u = p := by
  let a := C.turns ⟨0, by omega⟩
  have hr : sqNorm (rotatePoint (-a) p) = 1 := by rw [sqNorm_rotatePoint, hp]
  obtain ⟨v, hv, hpv⟩ := exists_boundary_turn_param hr
  refine ⟨v + a, by dsimp [a]; linarith [hv.1], ?_, ?_⟩
  · rw [C.period]
    dsimp [a]
    linarith [hv.2]
  · rw [← rotatePoint_boundaryPoint, hpv, rotatePoint_neg_cancel]

/-- The finite increasing turn partition covers its entire period. -/
theorem exists_owning_closed_arc {u : ℝ}
    (hlo : C.turns ⟨0, by omega⟩ ≤ u)
    (hhi : u ≤ C.turns (Fin.last C.count)) :
    ∃ i : Fin C.count, u ∈ Set.Icc (C.turns i.castSucc) (C.turns i.succ) := by
  classical
  let S : Finset (Fin C.count) := Finset.univ.filter (fun i => u ≤ C.turns i.succ)
  let last : Fin C.count := ⟨C.count - 1, by have := C.count_pos; omega⟩
  have hlast : last.succ = Fin.last C.count := by
    apply Fin.ext
    dsimp [last]
    have := C.count_pos
    omega
  have hs : S.Nonempty := ⟨last, by simpa [S, hlast] using hhi⟩
  let i := S.min' hs
  have hiright : u ≤ C.turns i.succ := (Finset.mem_filter.mp (S.min'_mem hs)).2
  refine ⟨i, ?_, hiright⟩
  by_cases hi : i.val = 0
  · have he : i.castSucc = (⟨0, by omega⟩ : Fin (C.count + 1)) := Fin.ext hi
    rwa [he]
  · let j : Fin C.count := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hji : j < i := by change i.val - 1 < i.val; omega
    have hjnot : j ∉ S := by
      intro hj
      have hmin := S.min'_le j hj
      exact (not_le_of_gt hji) hmin
    have hj : ¬ u ≤ C.turns j.succ := by simpa only [S, Finset.mem_filter,
      Finset.mem_univ, true_and] using hjnot
    have he : j.succ = i.castSucc := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [he] at hj
    exact (lt_of_not_ge hj).le

/-- A second owner cannot touch the strict interior of an owner's arc:
the pairwise bisector crosses the unit circle there. -/
theorem open_arc_unique_owner (h : NormalizedCover centers R)
    (i : Fin C.count) {u : ℝ}
    (hu : u ∈ Set.Ioo (C.turns i.castSucc) (C.turns i.succ))
    (j : Fin n) (hj : VoronoiCell centers j (boundaryPoint u)) : j = C.owner i := by
  by_contra hji
  have hi := C.owns_arc i u ⟨hu.1.le, hu.2.le⟩
  have htie : boundaryDistanceDifference centers (C.owner i) j u = 0 :=
    sub_eq_zero.mpr (le_antisymm (hi.2 j) (hj.2 (C.owner i)))
  have hcenters : ∀ k, inUnitDisk (centers k) := by
    intro k
    apply (unitDisk_iff _).mpr
    nlinarith [h.radial_wall k, sq_nonneg R]
  let ε := min (u - C.turns i.castSucc) (C.turns i.succ - u)
  have hε : 0 < ε := lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)
  obtain ⟨v, hv, hpos⟩ := exists_positive_side_of_boundary_tie
    centers (C.owner i) j u (Ne.symm hji) h.distinct hcenters ε hε htie
  have habs := abs_lt.mp hv
  have hleft : ε ≤ u - C.turns i.castSucc := min_le_left _ _
  have hright : ε ≤ C.turns i.succ - u := min_le_right _ _
  have hvCell := C.owns_arc i v (show v ∈ Set.Icc
      (C.turns i.castSucc) (C.turns i.succ) by
    constructor <;> linarith [habs.1, habs.2])
  have hnonpos : boundaryDistanceDifference centers (C.owner i) j v ≤ 0 :=
    sub_nonpos.mpr (hvCell.2 j)
  linarith

theorem shared_unit_point_is_switch (h : NormalizedCover centers R)
    {a b : Fin n} (hab : a ≠ b) {p : Point} (hp : sqNorm p = 1)
    (ha : VoronoiCell centers a p) (hb : VoronoiCell centers b p) :
    ∃ i : Fin C.count, C.switch i = p := by
  obtain ⟨u, hlo, hhi, hup⟩ := boundary_turn_in_period C hp
  obtain ⟨i, hi⟩ := exists_owning_closed_arc C hlo hhi
  have ha' : VoronoiCell centers a (boundaryPoint u) := by rwa [hup]
  have hb' : VoronoiCell centers b (boundaryPoint u) := by rwa [hup]
  by_cases hr : u = C.turns i.succ
  · exact ⟨i, by simpa only [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch, ← hr] using hup⟩
  have hl : u = C.turns i.castSucc := by
    by_contra hl
    have hiOpen : u ∈ Set.Ioo (C.turns i.castSucc) (C.turns i.succ) :=
      ⟨lt_of_le_of_ne hi.1 (Ne.symm hl), lt_of_le_of_ne hi.2 hr⟩
    exact hab ((open_arc_unique_owner C h i hiOpen a ha').trans
      (open_arc_unique_owner C h i hiOpen b hb').symm)
  let j := (finRotate C.count).symm i
  have hnext : C.next j = i := by
    rw [next_eq_finRotate C]
    exact (finRotate C.count).apply_symm_apply i
  refine ⟨j, ?_⟩
  rw [C.switch_eq_next_start, hnext, ← hl, hup]

/-- The indices of two distinct owners meeting on the unit circle are
consecutive in the original boundary cycle. -/
theorem shared_unit_indices_adjacent (h : NormalizedCover centers R) (hR : R < 1 / 2)
    (a b : Fin C.count) (hab : a ≠ b) {p : Point} (hp : sqNorm p = 1)
    (ha : VoronoiCell centers (C.owner a) p)
    (hb : VoronoiCell centers (C.owner b) p) : C.next a = b ∨ C.next b = a := by
  obtain ⟨i, hip⟩ := shared_unit_point_is_switch C h
    (fun he => hab (C.owner_injective he)) hp ha hb
  have hc := C.switch_cells i
  rw [hip] at hc
  have hn := C.neighbor_labels_ne (by have := C.seven_le_count h hR; omega) i
  have howner (x : Fin C.count) (hx : VoronoiCell centers (C.owner x) p) :
      x = i ∨ x = C.next i := by
    by_cases hxi : x = i
    · exact Or.inl hxi
    by_cases hxn : x = C.next i
    · exact Or.inr hxn
    have hi : C.owner i ≠ C.owner x := fun he => hxi (C.owner_injective he).symm
    have hnext : C.owner (C.next i) ≠ C.owner x :=
      fun he => hxn (C.owner_injective he).symm
    exact (h.no_boundary_circumcenter (C.owner i) (C.owner (C.next i)) (C.owner x)
      hn hnext hi ⟨p, hp, le_antisymm (hc.1.2 _) (hc.2.2 _),
        le_antisymm (hc.1.2 _) (hx.2 _)⟩).elim
  rcases howner a ha with ha | ha <;> rcases howner b hb with hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · exact Or.inl (by rw [ha, hb])
  · exact Or.inr (by rw [ha, hb])
  · exact (hab (ha.trans hb.symm)).elim

end
end DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry
