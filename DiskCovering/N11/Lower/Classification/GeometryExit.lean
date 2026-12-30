module

public import DiskCovering.N11.Lower.Classification.BoundaryCycle
import Mathlib.Data.List.Enum

@[expose] public section

set_option maxHeartbeats 1000000

namespace DiskCovering.N11.Lower.Classification.ProofTasks
open Geometry.Circle (CircularCap unit_pair_norm_sum)
open Geometry.Basic (blend blend_sqNorm cross dot length length_sq sqDist_pos sqNorm sqNorm_nonneg sqNorm_pos unitDisk_iff vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells unitBoundaryCells_card_lt)

open DiskCovering
open Root
open DiskCovering.N11.Lower.Classification.Classification11
open Frontier.FrontierSupport11
open Geometry.UnitDiskVoronoi
open scoped Topology

noncomputable section

/-! Realize the weak face and rod records on the actual boundary cycle. -/

/-! The next two adapters expose the cyclic turn bounds in the radians used
by `ResidualGeometry.OrderedDomain`.  They are deliberately kept separate
from the finite face/topology construction below. -/

private theorem BoundaryCycle11.ownerEntrySequence_adjacent_angle_gap
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin (model.ownerEntrySequence.length - 1)) :
    0 < 2 * Real.pi *
        (model.entryTurn ⟨i.val + 1, by omega⟩ -
          model.entryTurn ⟨i.val, by omega⟩) ∧
      2 * Real.pi *
        (model.entryTurn ⟨i.val + 1, by omega⟩ -
          model.entryTurn ⟨i.val, by omega⟩) ≤
        (Candidate.CandidateInput.gapCap : ℝ) := by
  let a : Fin model.ownerEntrySequence.length := ⟨i.val, by omega⟩
  let b : Fin model.ownerEntrySequence.length := ⟨i.val + 1, by omega⟩
  have hab : a < b := Fin.lt_def.mpr (by
    dsimp [a, b]
    omega)
  have hstrict : model.entryTurn a < model.entryTurn b :=
    model.entryTurn_strictMono hab
  have hstrict' : model.entryTurn ⟨i.val, by omega⟩ <
      model.entryTurn ⟨i.val + 1, by omega⟩ := by
    simpa [a, b] using hstrict
  have hgap := model.ownerEntrySequence_adjacent_turn_gap_lt_cap i
  have hpi : 0 < 2 * Real.pi := by positivity
  constructor
  · positivity
  · exact (le_of_lt (mul_lt_mul_of_pos_left hgap hpi)).trans
      boundaryTurnCap11_angle_le_gapCap

private theorem BoundaryCycle11.ownerEntrySequence_wrap_angle_gap
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    0 < 2 * Real.pi *
        (model.entryTurn ⟨0, by
          have h := model.ownerEntrySequence_length_bounds
          omega⟩ + 1 - model.entryTurn ⟨
            model.ownerEntrySequence.length - 1, by
              have h := model.ownerEntrySequence_length_bounds
              omega⟩) ∧
      2 * Real.pi *
        (model.entryTurn ⟨0, by
          have h := model.ownerEntrySequence_length_bounds
          omega⟩ + 1 - model.entryTurn ⟨
            model.ownerEntrySequence.length - 1, by
              have h := model.ownerEntrySequence_length_bounds
              omega⟩) ≤
        (Candidate.CandidateInput.gapCap : ℝ) := by
  have hgap := model.ownerEntrySequence_wrap_turn_gap_lt_cap
  have hfirstNonneg : 0 ≤
      model.entryTurn ⟨0, by
        have h := model.ownerEntrySequence_length_bounds
        omega⟩ := by
    simpa [BoundaryCycle11.entryTurn] using
      (model.cut_get_bounds
        (model.ownerEntrySequence.get ⟨0, by
          have h := model.ownerEntrySequence_length_bounds
          omega⟩).val (by omega)).1
  have hlastLtOne :
      model.entryTurn ⟨model.ownerEntrySequence.length - 1, by
        have h := model.ownerEntrySequence_length_bounds
        omega⟩ < 1 := by
    have hlastVal := model.ownerEntrySequence_last_index
    have hlt := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i := model.cuts.length - 2) (j := model.cuts.length - 1)
      (hi := by omega) (hj := by omega) (by omega)
    have hltGet : model.cuts.get ⟨model.cuts.length - 2, by omega⟩ <
        model.cuts.get ⟨model.cuts.length - 1, by omega⟩ := by
      simpa using hlt
    rw [model.last_cut_one] at hltGet
    have hidx : (⟨(model.ownerEntrySequence.get ⟨
        model.ownerEntrySequence.length - 1, by
          have h := model.ownerEntrySequence_length_bounds
          omega⟩).val, by omega⟩ : Fin model.cuts.length) =
        ⟨model.cuts.length - 2, by omega⟩ := Fin.ext hlastVal
    have hentryEq : model.entryTurn ⟨model.ownerEntrySequence.length - 1, by
        have h := model.ownerEntrySequence_length_bounds
        omega⟩ = model.cuts.get ⟨model.cuts.length - 2, by omega⟩ := by
      simpa [BoundaryCycle11.entryTurn] using congrArg model.cuts.get hidx
    rw [hentryEq]
    exact hltGet
  have hwrapPos : 0 <
      model.entryTurn ⟨0, by
        have h := model.ownerEntrySequence_length_bounds
        omega⟩ + 1 - model.entryTurn ⟨
          model.ownerEntrySequence.length - 1, by
            have h := model.ownerEntrySequence_length_bounds
            omega⟩ := by
    linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  constructor
  · exact mul_pos hpi hwrapPos
  · exact (le_of_lt (mul_lt_mul_of_pos_left hgap hpi)).trans
      boundaryTurnCap11_angle_le_gapCap

private noncomputable def BoundaryCycle11.normalizedEntryTurn
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) : ℝ :=
  model.entryTurn i - model.entryTurn ⟨0, by
    have h := model.ownerEntrySequence_length_bounds
    omega⟩

private noncomputable def BoundaryCycle11.normalizedAngles
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    Residual.ResidualGeometry.Angle := fun i =>
      if hi : i.val < model.ownerEntrySequence.length then
        2 * Real.pi * model.normalizedEntryTurn
          ⟨i.val, hi⟩
      else 0

private theorem BoundaryCycle11.normalizedAngles_zero
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    model.normalizedAngles 0 = 0 := by
  simp [BoundaryCycle11.normalizedAngles,
    BoundaryCycle11.normalizedEntryTurn]

private theorem BoundaryCycle11.normalizedEntryTurn_sub
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) :
    model.normalizedEntryTurn i =
      model.entryTurn i - model.entryTurn ⟨0, by
        have h := model.ownerEntrySequence_length_bounds
        omega⟩ := by
  rfl

private theorem BoundaryCycle11.normalizedAngles_orderedDomain
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (data : Residual.ResidualGeometry.CaseData)
    (hB : data.boundaryCount = model.ownerEntrySequence.length) :
    Residual.ResidualGeometry.OrderedDomain data model.normalizedAngles := by
  have hlen : 9 ≤ model.ownerEntrySequence.length ∧
      model.ownerEntrySequence.length ≤ 10 :=
    model.ownerEntrySequence_length_bounds
  constructor
  · exact model.normalizedAngles_zero
  · intro i hi
    have hiLen : i.val < model.ownerEntrySequence.length := by
      rw [← hB]
      exact hi
    by_cases hnext : i.val + 1 < data.boundaryCount
    · have hnextLen : i.val + 1 < model.ownerEntrySequence.length := by
        rw [← hB]
        exact hnext
      have hgap := model.ownerEntrySequence_adjacent_angle_gap
        ⟨i.val, by rw [← hB]; omega⟩
      have hnext10 : i.val + 1 < 10 := by omega
      have hθi : model.normalizedAngles i =
          2 * Real.pi * model.normalizedEntryTurn ⟨i.val, hiLen⟩ := by
        simp [BoundaryCycle11.normalizedAngles, hiLen]
      have hθnext : Residual.ResidualGeometry.angleAt model.normalizedAngles
          (i.val + 1) =
          2 * Real.pi * model.normalizedEntryTurn ⟨i.val + 1, hnextLen⟩ := by
        simp [Residual.ResidualGeometry.angleAt, BoundaryCycle11.normalizedAngles,
          hnext10, hnextLen]
      rw [Residual.ResidualGeometry.gap, ite_eq_left hnext, hθnext, hθi]
      have hdiffEq :
          2 * Real.pi * model.normalizedEntryTurn ⟨i.val + 1, hnextLen⟩ -
              2 * Real.pi * model.normalizedEntryTurn ⟨i.val, hiLen⟩ =
            2 * Real.pi *
              (model.entryTurn ⟨i.val + 1, hnextLen⟩ -
                model.entryTurn ⟨i.val, hiLen⟩) := by
        simp [BoundaryCycle11.normalizedEntryTurn]
        ring
      rw [hdiffEq]
      exact ⟨le_of_lt hgap.1, hgap.2⟩
    · have hlast : i.val + 1 = data.boundaryCount := by omega
      have hlastLen : i.val = model.ownerEntrySequence.length - 1 := by
        omega
      have hgap := model.ownerEntrySequence_wrap_angle_gap
      have hθi : model.normalizedAngles i =
          2 * Real.pi * model.normalizedEntryTurn ⟨i.val, hiLen⟩ := by
        simp [BoundaryCycle11.normalizedAngles, hiLen]
      have hnotnext : ¬ i.val + 1 < data.boundaryCount := by omega
      rw [Residual.ResidualGeometry.gap, ite_eq_right hnotnext, hθi]
      have hwrapEq :
          2 * Real.pi -
              2 * Real.pi * model.normalizedEntryTurn
                ⟨i.val, hiLen⟩ =
            2 * Real.pi *
              (model.entryTurn ⟨0, by
                have h := model.ownerEntrySequence_length_bounds
                omega⟩ + 1 - model.entryTurn ⟨
                  model.ownerEntrySequence.length - 1, by
                    have h := model.ownerEntrySequence_length_bounds
                    omega⟩) := by
        simp [BoundaryCycle11.normalizedEntryTurn, hlastLen]
        ring
      rw [hwrapEq]
      exact ⟨le_of_lt hgap.1, hgap.2⟩

private theorem BoundaryCycle11.geometric_face_budget11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers).length +
        model.ownerEntrySequence.length + 2 ≤ 22 := by
  have hbudget := geometricFace_boundary_budget11 model.cover
    model.radius_below_candidate model.general_position model.wall_radius
      model.no_return
  rw [model.ownerEntrySequence_length]
  exact hbudget

private theorem exists_distinct_unit_cap_point11 {a b : Point}
    (ha : sqNorm a = 1) (hb : sqNorm b = 1) (hab : a ≠ b) :
    ∃ x : Point, sqNorm x = 1 ∧ x ≠ a ∧ x ≠ b ∧ CircularCap a b x := by
  classical
  have ha' : a.1 ^ 2 + a.2 ^ 2 = 1 := by simpa [sqNorm] using ha
  have hb' : b.1 ^ 2 + b.2 ^ 2 = 1 := by simpa [sqNorm] using hb
  by_cases hs : vadd a b = (0, 0)
  · let x : Point := (-a.2, a.1)
    have hxnorm : sqNorm x = 1 := by
      dsimp [x, sqNorm]
      nlinarith [ha']
    have hxa : x ≠ a := by
      intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp [x] at h1 h2
      nlinarith [ha']
    have hb1 : b.1 = -a.1 := by
      have h := congrArg Prod.fst hs
      dsimp [vadd] at h
      linarith
    have hb2 : b.2 = -a.2 := by
      have h := congrArg Prod.snd hs
      dsimp [vadd] at h
      linarith
    have hxb : x ≠ b := by
      intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp [x] at h1 h2
      nlinarith [ha', hb1, hb2]
    refine ⟨x, hxnorm, hxa, hxb, ?_⟩
    refine ⟨(unitDisk_iff x).2 hxnorm.le, ?_⟩
    rw [hs]
    simp [dot]
  · let s : Point := vadd a b
    let L : ℝ := length s
    have hsne : s ≠ (0, 0) := by simpa [s] using hs
    have hspos : 0 < sqNorm s := sqNorm_pos s hsne
    have hLpos : 0 < L := by
      dsimp [L]
      exact Real.sqrt_pos.mpr hspos
    have hLsq : L ^ 2 = sqNorm s := by
      exact length_sq s
    have hsum := unit_pair_norm_sum ha hb
    have hLle : L ≤ 2 := by
      have hv := sqNorm_nonneg (vsub a b)
      nlinarith [hsum]
    let x : Point := vsmul (1 / L) s
    have hxnorm : sqNorm x = 1 := by
      dsimp [x, vsmul, sqNorm]
      rw [show (1 / L * s.1) ^ 2 + (1 / L * s.2) ^ 2 =
        (1 / L) ^ 2 * (s.1 ^ 2 + s.2 ^ 2) by ring]
      rw [show s.1 ^ 2 + s.2 ^ 2 = sqNorm s by rfl, ← hLsq]
      field_simp [ne_of_gt hLpos]
    have hdotx : dot s x = L := by
      dsimp [x, vsmul, dot]
      rw [show s.1 * (1 / L * s.1) + s.2 * (1 / L * s.2) =
        (1 / L) * (s.1 ^ 2 + s.2 ^ 2) by ring]
      rw [show s.1 ^ 2 + s.2 ^ 2 = sqNorm s by rfl, ← hLsq]
      field_simp [ne_of_gt hLpos]
    have hdotA : dot s a = sqNorm s / 2 := by
      dsimp [s, vadd, dot, sqNorm]
      nlinarith [ha', hb']
    have hdotB : dot s b = sqNorm s / 2 := by
      dsimp [s, vadd, dot, sqNorm]
      nlinarith [ha', hb']
    have hvne : vsub a b ≠ (0, 0) := by
      intro h
      apply hab
      apply Prod.ext
      · have h1 := congrArg Prod.fst h
        dsimp [vsub] at h1
        linarith
      · have h2 := congrArg Prod.snd h
        dsimp [vsub] at h2
        linarith
    have hvpos : 0 < sqNorm (vsub a b) := sqNorm_pos _ hvne
    have hnotA : x ≠ a := by
      intro hxa
      have hdot := hdotx
      rw [hxa] at hdot
      have heq : L = sqNorm s / 2 := by linarith [hdot, hdotA]
      have hLtwo : L = 2 := by nlinarith [hLsq, heq, hLpos]
      nlinarith [hsum, hLsq, hvpos, hLtwo]
    have hnotB : x ≠ b := by
      intro hxb
      have hdot := hdotx
      rw [hxb] at hdot
      have heq : L = sqNorm s / 2 := by linarith [hdot, hdotB]
      have hLtwo : L = 2 := by nlinarith [hLsq, heq, hLpos]
      nlinarith [hsum, hLsq, hvpos, hLtwo]
    have hcap : CircularCap a b x := by
      refine ⟨(unitDisk_iff x).2 hxnorm.le, ?_⟩
      rw [hdotA, hdotx]
      nlinarith [hLsq, hLle]
    exact ⟨x, hxnorm, hnotA, hnotB, hcap⟩

private theorem shared_pair_extrema_with_face_and_bounds11
    {centers : Fin 11 → Point}
    (hgp : GeneralPosition11 centers)
    {i j : Fin 11} (hij : i ≠ j)
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p) :
    ∃ pmin pmax,
      VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin ∧
      (∀ q, VoronoiCell centers i q → VoronoiCell centers j q →
        dot (Geometry.UnitDiskVoronoi.pairNormal (centers i) (centers j)) pmin ≤
          dot (Geometry.UnitDiskVoronoi.pairNormal (centers i) (centers j)) q ∧
        dot (Geometry.UnitDiskVoronoi.pairNormal (centers i) (centers j)) q ≤
          dot (Geometry.UnitDiskVoronoi.pairNormal (centers i) (centers j)) pmax) ∧
      (sqNorm pmin = 1 ∨ ∃ f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers,
        i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmin) ∧
      VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax ∧
      (sqNorm pmax = 1 ∨ ∃ f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers,
        i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmax) := by
  obtain ⟨pmin, pmax, hpminI, hpminJ, hpmaxI, hpmaxJ, hbounds⟩ :=
    Geometry.UnitDiskVoronoi.shared_pair_cell_projection_extrema centers hne
  have hmin : ∀ q, VoronoiCell centers i q → VoronoiCell centers j q →
      dot (Geometry.UnitDiskVoronoi.pairNormal (centers i) (centers j)) pmin ≤
        dot (Geometry.UnitDiskVoronoi.pairNormal (centers i) (centers j)) q := by
    intro q hqi hqj
    exact (hbounds q hqi hqj).1
  have hmax : ∀ q, VoronoiCell centers i q → VoronoiCell centers j q →
      dot (Geometry.UnitDiskVoronoi.pairNormal (centers i) (centers j)) q ≤
        dot (Geometry.UnitDiskVoronoi.pairNormal (centers i) (centers j)) pmax := by
    intro q hqi hqj
    exact (hbounds q hqi hqj).2
  have hminType :=
    Geometry.UnitDiskVoronoi.shared_pair_min_projection_has_boundary_or_third_owner
      centers hgp.1 hij hpminI hpminJ hmin
  have hmaxType :=
    Geometry.UnitDiskVoronoi.shared_pair_max_projection_has_boundary_or_third_owner
      centers hgp.1 hij hpmaxI hpmaxJ hmax
  have hminFace : sqNorm pmin = 1 ∨
      ∃ f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers,
        i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmin := by
    rcases hminType with hboundary | ⟨k, hki, hkj, hk⟩
    · exact Or.inl hboundary
    · obtain ⟨f, hval, hwitness⟩ :=
        Geometry.UnitDiskVoronoi.triple_voronoi_tie_mem_faces centers hgp.2.1
          hij (Ne.symm hkj) (Ne.symm hki) hpminI hpminJ hk
      exact Or.inr ⟨f, by rw [hval]; simp, by rw [hval]; simp, hwitness⟩
  have hmaxFace : sqNorm pmax = 1 ∨
      ∃ f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers,
        i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmax := by
    rcases hmaxType with hboundary | ⟨k, hki, hkj, hk⟩
    · exact Or.inl hboundary
    · obtain ⟨f, hval, hwitness⟩ :=
        Geometry.UnitDiskVoronoi.triple_voronoi_tie_mem_faces centers hgp.2.1
          hij (Ne.symm hkj) (Ne.symm hki) hpmaxI hpmaxJ hk
      exact Or.inr ⟨f, by rw [hval]; simp, by rw [hval]; simp, hwitness⟩
  exact ⟨pmin, pmax, hpminI, hpminJ, hbounds, hminFace,
    hpmaxI, hpmaxJ, hmaxFace⟩

private theorem interior_edge_has_geometric_face11
    {centers : Fin 11 → Point}
    (hgp : GeneralPosition11 centers)
    {i j : Fin 11} (hij : voronoiDualGraph centers i j)
    (hiBoundary : i ∉ unitBoundaryCells centers) :
    ∃ f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers,
      i ∈ f.val ∧ j ∈ f.val := by
  obtain ⟨pmin, _, hminI, hminJ, hminType,
    _, _, _⟩ :=
    Geometry.UnitDiskVoronoi.voronoiDualGraph_edge_extrema_types centers
      hgp.1 hgp.2.1 hij
  have noBoundary (p : Point) (hp : sqNorm p = 1)
      (hcell : VoronoiCell centers i p) : False := by
    apply hiBoundary
    simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨p, hp, hcell⟩
  rcases hminType with hminBoundary | ⟨f, hfi, hfj, _⟩
  · exact (noBoundary pmin hminBoundary hminI).elim
  · exact ⟨f, hfi, hfj⟩

private theorem boundary_entry_has_geometric_face11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (j : Fin (model.cuts.length - 1)) (hj : j ∈ model.ownerEntryGaps) :
    ∃ f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers,
      model.gapOwner (model.previousGap j) ∈ f.val ∧
      model.gapOwner j ∈ f.val := by
  let old := model.gapOwner (model.previousGap j)
  let new := model.gapOwner j
  have hchange : old ≠ new := by
    simpa [old, new] using (Finset.mem_filter.mp hj).2
  have hcells := model.ownerEntry_cells j hj
  have hedge : Geometry.UnitDiskVoronoi.voronoiDualGraph centers old new :=
    ⟨hchange, Geometry.UnitDiskVoronoi.boundaryPoint
      (model.cuts.get ⟨j.val, by omega⟩), by simpa [old] using hcells.1,
      by simpa [new] using hcells.2⟩
  obtain ⟨pmin, pmax, hpminOld, hpminNew, hbounds, hminFace,
      hpmaxOld, hpmaxNew, hmaxFace⟩ :=
    shared_pair_extrema_with_face_and_bounds11 model.general_position hchange
      hedge.2
  rcases hminFace with hminBoundary | ⟨f, hfi, hfj, hfw⟩
  · rcases hmaxFace with hmaxBoundary | ⟨f, hfi, hfj, hfw⟩
    · have hownersAt {p : Point} (hpunit : sqNorm p = 1)
          (hold : VoronoiCell centers old p)
          (hnew : VoronoiCell centers new p) :
          ∀ k, VoronoiCell centers k p → k = old ∨ k = new := by
        intro k hk
        by_cases hko : k = old
        · exact Or.inl hko
        by_cases hkn : k = new
        · exact Or.inr hkn
        have hpair : sqDist p (centers old) = sqDist p (centers new) :=
          le_antisymm (hold.2 new) (hnew.2 old)
        have hthird : sqDist p (centers old) = sqDist p (centers k) :=
          le_antisymm (hold.2 k) (hk.2 old)
        exact (model.general_position.2.2.2 old new k hchange
          (by intro h; exact hkn h.symm)
          (by intro h; exact hko h.symm)
          ⟨p, hpunit, hpair, hthird⟩).elim
      have hpminTie : pmin ∈ Geometry.UnitDiskVoronoi.boundaryTiePoints centers :=
        Geometry.UnitDiskVoronoi.boundaryTiePoints_of_two_cells centers hchange
          hminBoundary hpminOld hpminNew
      have hpmaxTie : pmax ∈ Geometry.UnitDiskVoronoi.boundaryTiePoints centers :=
        Geometry.UnitDiskVoronoi.boundaryTiePoints_of_two_cells centers hchange
          hmaxBoundary hpmaxOld hpmaxNew
      obtain ⟨q, _, hqi, hqj, hsegment⟩ :=
        Geometry.UnitDiskVoronoi.boundary_pair_tie_lies_on_nontrivial_shared_edge
          centers model.centers_injective model.centers_in_disk hchange
          hminBoundary hpminOld hpminNew
          (hownersAt hminBoundary hpminOld hpminNew)
      obtain ⟨qMinus, qPlus, _, _, _, _, hprojMinus, hprojPlus,
          hminusOld, hminusNew, hplusOld, hplusNew, _, _, _⟩ := hsegment
      have hprojBoundsMinus := hbounds qMinus hminusOld hminusNew
      have hprojBoundsPlus := hbounds qPlus hplusOld hplusNew
      have hstrict :
          dot (Geometry.UnitDiskVoronoi.pairNormal (centers old) (centers new)) pmin <
            dot (Geometry.UnitDiskVoronoi.pairNormal (centers old) (centers new)) pmax := by
        exact hprojBoundsMinus.1.trans_lt
          (hprojMinus.trans (hprojPlus.trans_le hprojBoundsPlus.2))
      have hpminNePmax : pmin ≠ pmax := by
        intro heq
        rw [heq] at hstrict
        exact (lt_irrefl _ hstrict)
      obtain ⟨u, hu, hpu⟩ := model.boundary_tie_is_owner_entry hpminTie
      obtain ⟨v, hv, hpv⟩ := model.boundary_tie_is_owner_entry hpmaxTie
      obtain ⟨a, ha⟩ := (List.exists_mem_iff_get
        (p := fun x : Fin (model.cuts.length - 1) => x = u)).mp
          ⟨u, (model.ownerEntrySequence_mem u).2 hu, rfl⟩
      obtain ⟨b, hb⟩ := (List.exists_mem_iff_get
        (p := fun x : Fin (model.cuts.length - 1) => x = v)).mp
          ⟨v, (model.ownerEntrySequence_mem v).2 hv, rfl⟩
      have hpointA : boundaryPoint (model.entryTurn a) = pmin := by
        have hval : (model.ownerEntrySequence.get a).val = u.val :=
          congrArg Fin.val ha
        have hidx : (⟨(model.ownerEntrySequence.get a).val, by omega⟩ :
            Fin model.cuts.length) = ⟨u.val, by omega⟩ := Fin.ext hval
        change boundaryPoint
          (model.cuts.get ⟨(model.ownerEntrySequence.get a).val, by omega⟩) = pmin
        rw [hidx]
        simpa using hpu
      have hpointB : boundaryPoint (model.entryTurn b) = pmax := by
        have hval : (model.ownerEntrySequence.get b).val = v.val :=
          congrArg Fin.val hb
        have hidx : (⟨(model.ownerEntrySequence.get b).val, by omega⟩ :
            Fin model.cuts.length) = ⟨v.val, by omega⟩ := Fin.ext hval
        change boundaryPoint
          (model.cuts.get ⟨(model.ownerEntrySequence.get b).val, by omega⟩) = pmax
        rw [hidx]
        simpa using hpv
      have hpairAt {p : Point} (hpunit : sqNorm p = 1)
          (hold : VoronoiCell centers old p)
          (hnew : VoronoiCell centers new p)
          (k : Fin (model.cuts.length - 1)) (hk : k ∈ model.ownerEntryGaps)
          (hkp : boundaryPoint (model.cuts.get ⟨k.val, by omega⟩) = p) :
          model.gapOwner (model.previousGap k) = old ∧
            model.gapOwner k = new ∨
          model.gapOwner (model.previousGap k) = new ∧
            model.gapOwner k = old := by
        have hks := model.ownerEntry_cells k hk
        have hown := hownersAt hpunit hold hnew
        have hks' : VoronoiCell centers (model.gapOwner (model.previousGap k)) p ∧
            VoronoiCell centers (model.gapOwner k) p := by
          rw [hkp] at hks
          exact hks
        have hleft := hown _ hks'.1
        have hright := hown _ hks'.2
        have hneq := (Finset.mem_filter.mp hk).2
        rcases hleft with hleft | hleft <;> rcases hright with hright | hright
        · exact (hneq (hleft.trans hright.symm)).elim
        · exact Or.inl ⟨hleft, hright⟩
        · exact Or.inr ⟨hleft, hright⟩
        · exact (hneq (hleft.trans hright.symm)).elim
      have hminOrient := hpairAt hminBoundary hpminOld hpminNew u hu hpu
      have hmaxOrient := hpairAt hmaxBoundary hpmaxOld hpmaxNew v hv hpv
      have hminOldRel : model.gapOwner (model.previousGap u) =
          model.boundarySite a := by
        calc
          model.gapOwner (model.previousGap u) =
              model.gapOwner (model.previousGap (model.ownerEntrySequence.get a)) := by
                rw [ha]
          _ = model.boundarySite a := (model.entry_old_new a).1
      have hminNewRel : model.gapOwner u =
          model.boundarySite (model.nextEntryIndex a) := by
        calc
          model.gapOwner u = model.gapOwner (model.ownerEntrySequence.get a) := by
            rw [ha]
          _ = model.boundarySite (model.nextEntryIndex a) := (model.entry_old_new a).2
      have hmaxOldRel : model.gapOwner (model.previousGap v) =
          model.boundarySite b := by
        calc
          model.gapOwner (model.previousGap v) =
              model.gapOwner (model.previousGap (model.ownerEntrySequence.get b)) := by
                rw [hb]
          _ = model.boundarySite b := (model.entry_old_new b).1
      have hmaxNewRel : model.gapOwner v =
          model.boundarySite (model.nextEntryIndex b) := by
        calc
          model.gapOwner v = model.gapOwner (model.ownerEntrySequence.get b) := by
            rw [hb]
          _ = model.boundarySite (model.nextEntryIndex b) := (model.entry_old_new b).2
      have hminSite :
          (model.boundarySite a = old ∧
            model.boundarySite (model.nextEntryIndex a) = new) ∨
          (model.boundarySite a = new ∧
            model.boundarySite (model.nextEntryIndex a) = old) := by
        rcases hminOrient with h | h
        · exact Or.inl ⟨hminOldRel.symm.trans h.1,
            hminNewRel.symm.trans h.2⟩
        · exact Or.inr ⟨hminOldRel.symm.trans h.1,
            hminNewRel.symm.trans h.2⟩
      have hmaxSite :
          (model.boundarySite b = old ∧
            model.boundarySite (model.nextEntryIndex b) = new) ∨
          (model.boundarySite b = new ∧
            model.boundarySite (model.nextEntryIndex b) = old) := by
        rcases hmaxOrient with h | h
        · exact Or.inl ⟨hmaxOldRel.symm.trans h.1,
            hmaxNewRel.symm.trans h.2⟩
        · exact Or.inr ⟨hmaxOldRel.symm.trans h.1,
            hmaxNewRel.symm.trans h.2⟩
      rcases hminSite with hminSite | hminSite <;>
        rcases hmaxSite with hmaxSite | hmaxSite
      · have hab : a = b := model.boundarySite_injective
          (hminSite.1.trans hmaxSite.1.symm)
        have heq : pmin = pmax := hpointA.symm.trans
          ((congrArg (fun z => boundaryPoint (model.entryTurn z)) hab).trans hpointB)
        exact (hpminNePmax heq).elim
      · exact (model.nextEntryIndex_no_two_cycle11
          (by have h := model.ownerEntrySequence_length_bounds; omega)
          (model.boundarySite_injective
            (hminSite.1.trans hmaxSite.2.symm))
          (model.boundarySite_injective
            (hminSite.2.trans hmaxSite.1.symm))).elim
      · exact (model.nextEntryIndex_no_two_cycle11
          (by have h := model.ownerEntrySequence_length_bounds; omega)
          (model.boundarySite_injective
            (hminSite.1.trans hmaxSite.2.symm))
          (model.boundarySite_injective
            (hminSite.2.trans hmaxSite.1.symm))).elim
      · have hab : a = b := model.boundarySite_injective
          (hminSite.1.trans hmaxSite.1.symm)
        have heq : pmin = pmax := hpointA.symm.trans
          ((congrArg (fun z => boundaryPoint (model.entryTurn z)) hab).trans hpointB)
        exact (hpminNePmax heq).elim
    · exact ⟨f, hfi, hfj⟩
  · exact ⟨f, hfi, hfj⟩

private theorem interior_site_has_geometric_face11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin 11) (hiBoundary : i ∉ unitBoundaryCells centers) :
    ∃ f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers, i ∈ f.val := by
  have hBpos : 0 < (unitBoundaryCells centers).card := by
    exact Nat.zero_lt_of_lt model.boundary_cells_lower
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hBpos
  have hij : i ≠ j := by
    intro heq
    apply hiBoundary
    simpa [heq] using hj
  have hreach : Relation.ReflTransGen
      (Geometry.UnitDiskVoronoi.VoronoiAdjacent centers) i j :=
    Geometry.UnitDiskVoronoi.voronoiDualGraph_reachable centers
      model.centers_in_disk i j
  have hfirst : ∀ {a b : Fin 11},
      Relation.ReflTransGen
        (Geometry.UnitDiskVoronoi.VoronoiAdjacent centers) a b →
      a = b ∨ ∃ k, Geometry.UnitDiskVoronoi.VoronoiAdjacent centers a k := by
    intro a b hab
    induction hab with
    | refl => exact Or.inl rfl
    | tail hpath hedge ih =>
        rcases ih with hEq | ⟨k, hk⟩
        · exact Or.inr ⟨_, by simpa [hEq] using hedge⟩
        · exact Or.inr ⟨k, hk⟩
  obtain ⟨k, hik⟩ := (hfirst hreach).resolve_left hij
  exact (interior_edge_has_geometric_face11 model.general_position hik
    hiBoundary).imp (fun f hf => hf.1)

private theorem boundary_site_has_geometric_face11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {i : Fin 11} (hiBoundary : i ∈ unitBoundaryCells centers) :
    ∃ f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers, i ∈ f.val := by
  obtain ⟨k, hk⟩ := model.entryOwner_surjective_boundary i hiBoundary
  let j : Fin (model.cuts.length - 1) := model.ownerEntrySequence.get k
  have hj : j ∈ model.ownerEntryGaps := by
    apply (model.ownerEntrySequence_mem j).1
    simp [j]
  have hnew : model.gapOwner j = i := by
    simpa [j, BoundaryCycle11.entryOwner] using hk
  obtain ⟨f, _, hfj⟩ := boundary_entry_has_geometric_face11 model j hj
  exact ⟨f, by simpa [hnew] using hfj⟩

private theorem every_site_has_geometric_face11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    ∀ i : Fin 11, ∃ f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers, i ∈ f.val := by
  intro i
  by_cases hiBoundary : i ∈ unitBoundaryCells centers
  · exact boundary_site_has_geometric_face11 model hiBoundary
  · exact interior_site_has_geometric_face11 model i hiBoundary

private noncomputable def BoundaryCycle11.boundarySlot11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) : Fin 11 :=
  ⟨i.val, by
    have h := model.ownerEntrySequence_length_bounds
    omega⟩

private theorem BoundaryCycle11.exists_surjective_site_map11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    ∃ site : Fin 11 → Fin 11,
      Function.Surjective site ∧
      ∀ i : Fin model.ownerEntrySequence.length,
        site (model.boundarySlot11 i) = model.boundarySite i := by
  have hB : model.ownerEntrySequence.length ≤ 11 := by
    have h := model.ownerEntrySequence_length_bounds
    omega
  let padding : Fin (11 - 11) → Fin 11 := fun i => Fin.elim0 i
  obtain ⟨site, hsurj, hboundary⟩ :=
    Geometry.UnitDiskVoronoi.exists_surjective_site_map
      (boundaryCount_le_slots := hB)
      (centerCount_le_slots := by omega)
      (boundaryLabels := model.boundarySite)
      (boundaryLabels_injective := model.boundarySite_injective)
      padding
  refine ⟨site, hsurj, ?_⟩
  intro i
  have h := hboundary i
  apply Fin.ext
  exact congrArg Fin.val h

private theorem siteInv_injective11
    {site : Fin 11 → Fin 11}
    (hsurj : Function.Surjective site) :
    Function.Injective (Function.surjInv hsurj) := by
  intro a b hab
  have h := congrArg site hab
  simpa only [Function.surjInv_eq hsurj] using h

private theorem site_bijective11
    {site : Fin 11 → Fin 11}
    (hsurj : Function.Surjective site) :
    Function.Bijective site := by
  apply (Fintype.bijective_iff_surjective_and_card site).2
  exact ⟨hsurj, by simp⟩

private noncomputable def relabelGeometricFace11
    {centers : Fin 11 → Point}
    (hgp : GeneralPosition11 centers)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site)
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers) :
    DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 (fun i => centers (site i)) := by
  let inv : Fin 11 → Fin 11 := Function.surjInv hsurj
  let vals : Finset (Fin 11) := f.val.image inv
  have hinv : Function.Injective inv := siteInv_injective11 hsurj
  have hcard : vals.card = 3 := by
    dsimp [vals]
    rw [Finset.card_image_of_injective _ hinv]
    exact f.card
  have howners : ∀ i ∈ vals,
      VoronoiCell centers (site i) f.witness := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
    have hs : site i = j := by
      have hsj : site (inv j) = j := Function.surjInv_eq hsurj j
      have hji' : i = inv j := hji.symm
      rw [hji']
      exact hsj
    rw [hs]
    exact f.witness_mem hgp.2.1 j hj
  refine ⟨vals, ?_⟩
  rw [Geometry.UnitDiskVoronoi.mem_voronoiFaces_iff]
  have howners' : ∀ i ∈ vals,
      VoronoiCell (fun i => centers (site i)) i f.witness := by
    intro i hi
    have hcell := howners i hi
    refine ⟨hcell.1, ?_⟩
    intro j
    exact hcell.2 (site j)
  exact ⟨hcard, f.witness, howners'⟩

private theorem relabelGeometricFace11_mem
    {centers : Fin 11 → Point}
    (hgp : GeneralPosition11 centers)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site)
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers) (i : Fin 11)
    (hi : site i ∈ f.val) :
    i ∈ (relabelGeometricFace11 hgp hsurj f).val := by
  let inv : Fin 11 → Fin 11 := Function.surjInv hsurj
  have hinv : inv (site i) = i := by
    apply (site_bijective11 hsurj).injective
    simpa [inv] using Function.surjInv_eq hsurj (site i)
  apply Finset.mem_image.mpr
  exact ⟨site i, hi, hinv⟩

private theorem relabeled_all_sites11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site) :
    ∀ i : Fin 11,
      ∃ f ∈ DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11
          (fun j => centers (site j)),
        i.val ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices f := by
  intro i
  obtain ⟨f, hf⟩ := every_site_has_geometric_face11 model (site i)
  let g := relabelGeometricFace11 model.general_position hsurj f
  have hgi : i ∈ g.val := by
    exact relabelGeometricFace11_mem model.general_position hsurj f i hf
  have hrow : DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g ∈
      DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 (fun j => centers (site j)) := by
    apply (DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff
      (fun j => centers (site j)) _).2
    exact ⟨g, rfl⟩
  refine ⟨DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g, hrow, ?_⟩
  rcases (g.mem_iff_labels i).mp hgi with h | h | h
  · simp [DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11, DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices, h]
  · simp [DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11, DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices, h]
  · simp [DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11, DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices, h]

private noncomputable def BoundaryCycle11.normalizedCenter11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) : Fin 11 → Point := fun i =>
  rotatePoint
    (-(model.entryTurn ⟨0, by
      have h := model.ownerEntrySequence_length_bounds
      omega⟩)) (centers i)

private noncomputable def BoundaryCycle11.normalizedAnchor11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) : Point :=
  boundaryPoint (model.normalizedEntryTurn i)

private theorem BoundaryCycle11.normalizedAnchor11_eq_rotate
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) :
    model.normalizedAnchor11 i =
      rotatePoint
        (-(model.entryTurn ⟨0, by
          have h := model.ownerEntrySequence_length_bounds
          omega⟩))
        (boundaryPoint (model.entryTurn i)) := by
  rw [Geometry.UnitDiskVoronoi.rotatePoint_boundaryPoint]
  simp [BoundaryCycle11.normalizedAnchor11,
    BoundaryCycle11.normalizedEntryTurn]
  ring_nf

private noncomputable def BoundaryCycle11.normalizedFaceWitness11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers) : Point :=
  rotatePoint
    (-(model.entryTurn ⟨0, by
      have h := model.ownerEntrySequence_length_bounds
      omega⟩)) f.witness

private theorem BoundaryCycle11.normalizedFaceWitness11_rod
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers) (i : Fin 11) :
    length (vsub (model.normalizedFaceWitness11 f)
      (model.normalizedCenter11 i)) =
      length (vsub f.witness (centers i)) := by
  exact length_vsub_rotatePoint _ _ _

private theorem BoundaryCycle11.normalizedEntry_rods
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) :
    length (vsub (model.normalizedAnchor11 i)
      (model.normalizedCenter11
        (model.gapOwner
          (model.previousGap (model.ownerEntrySequence.get i))))) ≤ ρ ∧
    length (vsub (model.normalizedAnchor11 i)
      (model.normalizedCenter11 (model.entryOwner i))) ≤ ρ := by
  let entry : Fin (model.cuts.length - 1) :=
    model.ownerEntrySequence.get i
  have hmemSeq : entry ∈ model.ownerEntrySequence := by
    exact List.get_mem _ _
  have hmem : entry ∈ model.ownerEntryGaps :=
    (model.ownerEntrySequence_mem entry).mp hmemSeq
  have hrods := model.ownerEntry_contact_rods entry hmem
  have hanchor : model.normalizedAnchor11 i =
      rotatePoint
        (-(model.entryTurn ⟨0, by
          have h := model.ownerEntrySequence_length_bounds
          omega⟩))
        (boundaryPoint (model.cuts.get ⟨entry.val, by omega⟩)) := by
    rw [model.normalizedAnchor11_eq_rotate]
    simp [entry, BoundaryCycle11.entryTurn]
  constructor
  · rw [hanchor]
    change length (vsub
        (rotatePoint
          (-(model.entryTurn ⟨0, by
            have h := model.ownerEntrySequence_length_bounds
            omega⟩))
          (boundaryPoint (model.cuts.get ⟨entry.val, by omega⟩)))
        (rotatePoint
          (-(model.entryTurn ⟨0, by
            have h := model.ownerEntrySequence_length_bounds
            omega⟩))
          (centers (model.gapOwner (model.previousGap entry))))) ≤ ρ
    rw [length_vsub_rotatePoint]
    simpa [entry, BoundaryCycle11.entryTurn] using hrods.2.1
  · rw [hanchor]
    change length (vsub
        (rotatePoint
          (-(model.entryTurn ⟨0, by
            have h := model.ownerEntrySequence_length_bounds
            omega⟩))
          (boundaryPoint (model.cuts.get ⟨entry.val, by omega⟩)))
        (rotatePoint
          (-(model.entryTurn ⟨0, by
            have h := model.ownerEntrySequence_length_bounds
            omega⟩))
          (centers (model.gapOwner entry)))) ≤ ρ
    rw [length_vsub_rotatePoint]
    simpa [entry, BoundaryCycle11.entryTurn,
      BoundaryCycle11.entryOwner] using hrods.2.2

private theorem BoundaryCycle11.normalized_outer_rods11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11}
    (hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i)
    (i : Fin model.ownerEntrySequence.length) :
    length (vsub (model.normalizedAnchor11 i)
      (model.normalizedCenter11 (site (model.boundarySlot11 i)))) ≤ ρ ∧
    length (vsub (model.normalizedAnchor11 i)
      (model.normalizedCenter11 (site ⟨
        (i.val + 1) % model.ownerEntrySequence.length, by
          have hpos : 0 < model.ownerEntrySequence.length :=
            Nat.lt_of_lt_of_le (by decide)
              model.ownerEntrySequence_length_bounds.1
          have hB10 : model.ownerEntrySequence.length ≤ 10 :=
            model.ownerEntrySequence_length_bounds.2
          exact lt_of_lt_of_le (Nat.mod_lt _ hpos)
            (by omega)⟩))) ≤ ρ := by
  have hrods := model.normalizedEntry_rods i
  have hold := model.entry_old_new i
  constructor
  · rw [hsite i, ← hold.1]
    exact hrods.1
  · let next := model.nextEntryIndex i
    have hslot : model.boundarySlot11 next =
        ⟨(i.val + 1) % model.ownerEntrySequence.length, by
          have hpos : 0 < model.ownerEntrySequence.length :=
            Nat.lt_of_lt_of_le (by decide)
              model.ownerEntrySequence_length_bounds.1
          have hB10 : model.ownerEntrySequence.length ≤ 10 :=
            model.ownerEntrySequence_length_bounds.2
          exact lt_of_lt_of_le (Nat.mod_lt _ hpos)
            (by omega)⟩ := by
      apply Fin.ext
      rfl
    rw [← hslot, hsite next, ← hold.2]
    exact hrods.2

private noncomputable def BoundaryCycle11.normalizedCanonicalFaceWitness11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11}
    (k : Fin (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11
      (fun i => centers (site i))).length) : Point :=
  rotatePoint
    (-(model.entryTurn ⟨0, by
      have h := model.ownerEntrySequence_length_bounds
      omega⟩))
    (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceWitnessAt11
      (fun i => centers (site i)) k)

private theorem completeEdges_rods_of_parts11
    (data : Residual.ResidualGeometry.CaseData) (z : ℕ → Point) (ρ : ℝ)
    (houterLeft : ∀ i, i < data.boundaryCount →
      length (vsub (z i) (z (data.boundaryCount + i))) ≤ ρ)
    (houterRight : ∀ i, i < data.boundaryCount →
      length (vsub (z i)
        (z (data.boundaryCount + (i + 1) % data.boundaryCount))) ≤ ρ)
    (hfaces : ∀ q : DiskCovering.N11.Lower.Classification.WeakCensus11.Face × ℕ,
      q ∈ data.faces.zipIdx →
      length (vsub (z (2 * data.boundaryCount + data.interiorCount + q.2))
        (z (data.boundaryCount + q.1.1))) ≤ ρ ∧
      length (vsub (z (2 * data.boundaryCount + data.interiorCount + q.2))
        (z (data.boundaryCount + q.1.2.1))) ≤ ρ ∧
      length (vsub (z (2 * data.boundaryCount + data.interiorCount + q.2))
        (z (data.boundaryCount + q.1.2.2))) ≤ ρ) :
    ∀ e ∈ Residual.ResidualGeometry.completeEdges data,
      length (vsub (z e.1) (z e.2)) ≤ ρ := by
  intro e he
  change e ∈
    (List.range data.boundaryCount).flatMap (fun i =>
      [(i, data.boundaryCount + i),
       (i, data.boundaryCount + (i + 1) % data.boundaryCount)]) ++
      data.faces.zipIdx.flatMap (fun (f, k) =>
        let p := 2 * data.boundaryCount + data.interiorCount + k
        [(p, data.boundaryCount + f.1),
         (p, data.boundaryCount + f.2.1),
         (p, data.boundaryCount + f.2.2)]) at he
  simp only [List.mem_append] at he
  rcases he with he | he
  · simp only [List.mem_flatMap] at he
    obtain ⟨i, hi, hei⟩ := he
    have hi' : i < data.boundaryCount := List.mem_range.mp hi
    simp only [List.mem_cons] at hei
    rcases hei with hei | hei | hei
    · have heq : e = (i, data.boundaryCount + i) := by simpa using hei
      subst e
      exact houterLeft i hi'
    · have heq : e =
          (i, data.boundaryCount + (i + 1) % data.boundaryCount) := by
        simpa using hei
      subst e
      exact houterRight i hi'
    · simp at hei
  · simp only [List.mem_flatMap] at he
    obtain ⟨q, hq, heq⟩ := he
    obtain ⟨f, k⟩ := q
    have hrod := hfaces (f, k) hq
    change e ∈
      [(2 * data.boundaryCount + data.interiorCount + k,
          data.boundaryCount + f.1),
       (2 * data.boundaryCount + data.interiorCount + k,
          data.boundaryCount + f.2.1),
       (2 * data.boundaryCount + data.interiorCount + k,
          data.boundaryCount + f.2.2)] at heq
    simp only [List.mem_cons] at heq
    rcases heq with heq | heq | heq
    · have hEq : e =
          (2 * data.boundaryCount + data.interiorCount + k,
            data.boundaryCount + f.1) := by simpa using heq
      subst e
      exact hrod.1
    · have hEq : e =
          (2 * data.boundaryCount + data.interiorCount + k,
            data.boundaryCount + f.2.1) := by simpa using heq
      subst e
      exact hrod.2.1
    · have hEq : e =
          (2 * data.boundaryCount + data.interiorCount + k,
            data.boundaryCount + f.2.2) := by simpa using heq
      subst e
      exact hrod.2.2

private theorem relabel_covers11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hcover : covers 11 centers ρ)
    {site : Fin 11 → Fin 11}
    (hsurj : Function.Surjective site) :
    covers 11 (fun i => centers (site i)) ρ := by
  refine ⟨hcover.1, ?_⟩
  intro p hp
  obtain ⟨j, hj⟩ := hcover.2 p hp
  obtain ⟨i, hi⟩ := hsurj j
  refine ⟨i, ?_⟩
  simpa [hi] using hj

private theorem relabel_generalPosition11
    {centers : Fin 11 → Point}
    (hgp : GeneralPosition11 centers)
    {site : Fin 11 → Fin 11}
    (hsite : Function.Bijective site) :
    GeneralPosition11 (fun i => centers (site i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j heq
    apply hsite.injective
    exact hgp.1 (by simpa using heq)
  · intro i j k hij hjk hik
    apply hgp.2.1 (site i) (site j) (site k)
    · intro heq
      exact hij (hsite.injective heq)
    · intro heq
      exact hjk (hsite.injective heq)
    · intro heq
      exact hik (hsite.injective heq)
  · intro i j k l hij hik hil hjk hjl hkl
    apply hgp.2.2.1 (site i) (site j) (site k) (site l)
    all_goals intro heq; first
      | exact hij (hsite.injective heq)
      | exact hik (hsite.injective heq)
      | exact hil (hsite.injective heq)
      | exact hjk (hsite.injective heq)
      | exact hjl (hsite.injective heq)
      | exact hkl (hsite.injective heq)
  · intro i j k hij hjk hik
    apply hgp.2.2.2 (site i) (site j) (site k)
    · intro heq
      exact hij (hsite.injective heq)
    · intro heq
      exact hjk (hsite.injective heq)
    · intro heq
      exact hik (hsite.injective heq)

private theorem relabelGeometricFace11_injective
    {centers : Fin 11 → Point}
    (hgp : GeneralPosition11 centers)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site) :
    Function.Injective (relabelGeometricFace11 hgp hsurj) := by
  intro f g hfg
  let inv : Fin 11 → Fin 11 := Function.surjInv hsurj
  have hinv : Function.Injective inv := siteInv_injective11 hsurj
  have hvals : f.val.image inv = g.val.image inv := by
    have h := congrArg
      (fun q : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11
        (fun i => centers (site i)) => q.val) hfg
    simpa [relabelGeometricFace11, inv] using h
  apply Subtype.ext
  apply Finset.ext
  intro i
  constructor
  · intro hi
    have hmem : inv i ∈ g.val.image inv := by
      rw [← hvals]
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
    have : j = i := hinv hji
    simpa [this] using hj
  · intro hi
    have hmem : inv i ∈ f.val.image inv := by
      rw [hvals]
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
    have : j = i := hinv hji
    simpa [this] using hj

private noncomputable def unRelabelGeometricFace11
    {centers : Fin 11 → Point}
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site)
    (hgp : GeneralPosition11 centers)
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11
      (fun i => centers (site i))) :
    DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers := by
  let vals : Finset (Fin 11) := f.val.image site
  have hsiteInj : Function.Injective site := (site_bijective11 hsurj).1
  have hcard : vals.card = 3 := by
    dsimp [vals]
    rw [Finset.card_image_of_injective _ hsiteInj]
    exact f.card
  have hgp' : GeneralPosition11 (fun i => centers (site i)) :=
    relabel_generalPosition11 hgp (site_bijective11 hsurj)
  have howners : ∀ i ∈ vals,
      VoronoiCell centers i f.witness := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
    have hcell := f.witness_mem hgp'.2.1 j hj
    have hsiteEq : site j = i := hji
    refine ⟨?_, ?_⟩
    · simpa [hsiteEq] using hcell.1
    · intro k
      obtain ⟨l, hl⟩ := hsurj k
      have hle := hcell.2 l
      simpa [hsiteEq, hl] using hle
  refine ⟨vals, ?_⟩
  rw [Geometry.UnitDiskVoronoi.mem_voronoiFaces_iff]
  exact ⟨hcard, f.witness, howners⟩

private theorem unRelabelGeometricFace11_injective
    {centers : Fin 11 → Point}
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site)
    (hgp : GeneralPosition11 centers) :
    Function.Injective (unRelabelGeometricFace11 hsurj hgp) := by
  intro f g hfg
  have hsiteInj : Function.Injective site := (site_bijective11 hsurj).1
  have hvals : f.val.image site = g.val.image site := by
    have h := congrArg (fun q : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers => q.val) hfg
    simpa [unRelabelGeometricFace11] using h
  apply Subtype.ext
  apply Finset.ext
  intro i
  constructor
  · intro hi
    have hmem : site i ∈ g.val.image site := by
      rw [← hvals]
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
    have : j = i := hsiteInj hji
    simpa [this] using hj
  · intro hi
    have hmem : site i ∈ f.val.image site := by
      rw [hvals]
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
    have : j = i := hsiteInj hji
    simpa [this] using hj

private theorem relabeled_voronoi_face_count11
    {centers : Fin 11 → Point}
    (hgp : GeneralPosition11 centers)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site) :
    (Geometry.UnitDiskVoronoi.voronoiFaces centers).card =
      (Geometry.UnitDiskVoronoi.voronoiFaces (fun i => centers (site i))).card := by
  have hforward := Fintype.card_le_of_injective
    (relabelGeometricFace11 hgp hsurj)
      (relabelGeometricFace11_injective hgp hsurj)
  have hbackward := Fintype.card_le_of_injective
    (unRelabelGeometricFace11 hsurj hgp)
      (unRelabelGeometricFace11_injective hsurj hgp)
  have hforward' :
      (Geometry.UnitDiskVoronoi.voronoiFaces centers).card ≤
        (Geometry.UnitDiskVoronoi.voronoiFaces
          (fun i => centers (site i))).card := by
    simpa [Fintype.card_coe] using hforward
  have hbackward' :
      (Geometry.UnitDiskVoronoi.voronoiFaces
          (fun i => centers (site i))).card ≤
        (Geometry.UnitDiskVoronoi.voronoiFaces centers).card := by
    simpa [Fintype.card_coe] using hbackward
  omega

private theorem BoundaryCycle11.relabeled_geometric_face_budget11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site) :
    (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11
      (fun i => centers (site i))).length +
        model.ownerEntrySequence.length + 2 ≤ 22 := by
  have hbudget := model.geometric_face_budget11
  have hcard := relabeled_voronoi_face_count11
    model.general_position hsurj
  simp only [DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11_length] at hbudget ⊢
  rw [← hcard]
  exact hbudget

private theorem BoundaryCycle11.normalizedCanonicalFaceWitness11_rods
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (hcover : covers 11 centers ρ)
    (hgp : GeneralPosition11 centers)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site)
    (k : Fin (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11
      (fun i => centers (site i))).length) :
    sqNorm (model.normalizedCanonicalFaceWitness11 (site := site) k) < 1 ∧
      ∀ i ∈ (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalGeometricFaceAt11
        (fun i => centers (site i)) k).val,
        length (vsub (model.normalizedCanonicalFaceWitness11
          (site := site) k) (model.normalizedCenter11 (site i))) ≤ ρ := by
  let relabeled : Fin 11 → Point := fun i => centers (site i)
  have hcover' : covers 11 relabeled ρ := by
    exact relabel_covers11 hcover hsurj
  have hgp' : GeneralPosition11 relabeled := by
    exact relabel_generalPosition11 hgp (site_bijective11 hsurj)
  have hrod := DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceWitnessAt11_rods hcover' hgp' k
  constructor
  · dsimp [BoundaryCycle11.normalizedCanonicalFaceWitness11]
    rw [Geometry.UnitDiskVoronoi.sqNorm_rotatePoint]
    exact hrod.1
  · intro i hi
    have hrod_i := hrod.2 i hi
    dsimp [BoundaryCycle11.normalizedCanonicalFaceWitness11,
      BoundaryCycle11.normalizedCenter11]
    rw [Geometry.UnitDiskVoronoi.length_vsub_rotatePoint]
    simpa [relabeled] using hrod_i

private theorem relabel_noReturn11
    {centers : Fin 11 → Point}
    (hnoReturn : ∀ i A C, sqNorm A = 1 → sqNorm C = 1 →
      VoronoiCell centers i A → VoronoiCell centers i C →
      ∀ x, CircularCap A C x → VoronoiCell centers i x)
    {site : Fin 11 → Fin 11} :
    Function.Surjective site →
    ∀ i A C, sqNorm A = 1 → sqNorm C = 1 →
      VoronoiCell (fun j => centers (site j)) i A →
      VoronoiCell (fun j => centers (site j)) i C →
      ∀ x, CircularCap A C x →
      VoronoiCell (fun j => centers (site j)) i x := by
  intro hsurj i A C hA hC hAi hCi x hx
  have hAi' : VoronoiCell centers (site i) A := by
    refine ⟨hAi.1, ?_⟩
    intro j
    obtain ⟨k, hk⟩ := hsurj j
    simpa [hk] using hAi.2 k
  have hCi' : VoronoiCell centers (site i) C := by
    refine ⟨hCi.1, ?_⟩
    intro j
    obtain ⟨k, hk⟩ := hsurj j
    simpa [hk] using hCi.2 k
  have hxo := hnoReturn (site i) A C hA hC hAi' hCi' x hx
  refine ⟨hxo.1, ?_⟩
  intro j
  exact hxo.2 (site j)

private theorem canonEdge_eq_or_swap11 {a b c d : ℕ}
    (h : DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge a b =
      DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hab : a ≤ b <;> by_cases hcd : c ≤ d
  all_goals simp [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, hab, hcd] at h ⊢; omega

private theorem canonEdge_comm11 (a b : ℕ) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge a b = DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge b a := by
  by_cases h : a ≤ b
  · by_cases h' : b ≤ a
    · have hab : a = b := le_antisymm h h'
      simp [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, hab]
    · have hba : ¬ b ≤ a := h'
      simp [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, h, hba]
  · have h' : b ≤ a := Nat.le_of_lt (lt_of_not_ge h)
    simp [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, h, h']

private theorem faceRow11_edge_mem_iff11
    {centers : Fin 11 → Point}
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers)
    {i j : Fin 11} (hij : i ≠ j) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val ∈
        DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet (DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 f) ↔
      i ∈ f.val ∧ j ∈ f.val := by
  unfold DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges
    DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11
  dsimp [DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11]
  simp only [List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with h | h | h
    · have hor := canonEdge_eq_or_swap11 h
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨?_, ?_⟩
        · rw [Fin.ext ha]
          exact f.labels_mem 0
        · rw [Fin.ext hb]
          exact f.labels_mem 1
      · refine ⟨?_, ?_⟩
        · rw [Fin.ext ha]
          exact f.labels_mem 1
        · rw [Fin.ext hb]
          exact f.labels_mem 0
    · have hor := canonEdge_eq_or_swap11 h
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨?_, ?_⟩
        · rw [Fin.ext ha]
          exact f.labels_mem 0
        · rw [Fin.ext hb]
          exact f.labels_mem 2
      · refine ⟨?_, ?_⟩
        · rw [Fin.ext ha]
          exact f.labels_mem 2
        · rw [Fin.ext hb]
          exact f.labels_mem 0
    · have hor := canonEdge_eq_or_swap11 h
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨?_, ?_⟩
        · rw [Fin.ext ha]
          exact f.labels_mem 1
        · rw [Fin.ext hb]
          exact f.labels_mem 2
      · refine ⟨?_, ?_⟩
        · rw [Fin.ext ha]
          exact f.labels_mem 2
        · rw [Fin.ext hb]
          exact f.labels_mem 1
  · intro h
    rcases (f.mem_iff_labels i).mp h.1 with hi | hi | hi <;>
      rcases (f.mem_iff_labels j).mp h.2 with hj | hj | hj
    · exact (hij (hi.trans hj.symm)).elim
    · exact Or.inl (by rw [hi, hj])
    · exact Or.inr (Or.inl (by rw [hi, hj]))
    · exact Or.inl (by
        simpa [hi, hj] using
          (canonEdge_comm11 (f.labels 1).val (f.labels 0).val))
    · exact (hij (hi.trans hj.symm)).elim
    · exact Or.inr (Or.inr (by rw [hi, hj]))
    · exact Or.inr (Or.inl (by
        simpa [hi, hj] using
          (canonEdge_comm11 (f.labels 2).val (f.labels 0).val)))
    · exact Or.inr (Or.inr (by
        simpa [hi, hj] using
          (canonEdge_comm11 (f.labels 2).val (f.labels 1).val)))
    · exact (hij (hi.trans hj.symm)).elim

private theorem canonical_incident_count_le_two11
    {centers : Fin 11 → Point}
    (hgp : GeneralPosition11 centers)
    {i j : Fin 11} (hij : i ≠ j) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers).toFinset
        (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val) ≤ 2 := by
  classical
  let rows := DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers
  let edge := DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val
  let S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face := rows.toFinset
  let P := Geometry.UnitDiskVoronoi.voronoiPairFaces centers i j
  let f : {x : DiskCovering.N11.Lower.Classification.WeakCensus11.Face //
      x ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S edge} →
      {s : Finset (Fin 11) // s ∈ P} := fun x =>
    let hxrow : x.1 ∈ rows := by
      have hxmem : x.1 ∈ S ∧ edge ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet x.1 := by
        simpa [DiskCovering.N11.Lower.Classification.WeakCensus11.incident] using x.2
      simpa [S] using hxmem.1
    let hg := Classical.choose
      ((DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff centers x.1).mp hxrow)
    ⟨hg.val, by
      have hrow := Classical.choose_spec
        ((DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff centers x.1).mp hxrow)
      have hxmem : x.1 ∈ S ∧ edge ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet x.1 := by
        simpa [DiskCovering.N11.Lower.Classification.WeakCensus11.incident] using x.2
      have hedge := hxmem.2
      have hedge' : edge ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
          (DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 hg) := by
        rw [hrow]
        exact hedge
      have hpair := (faceRow11_edge_mem_iff11 hg hij).mp hedge'
      simpa [P, Geometry.UnitDiskVoronoi.voronoiPairFaces] using hpair⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have haMem : a.1 ∈ rows := by
      have hamem : a.1 ∈ S ∧ edge ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet a.1 := by
        simpa [DiskCovering.N11.Lower.Classification.WeakCensus11.incident] using a.2
      simpa [S] using hamem.1
    have hbMem : b.1 ∈ rows := by
      have hbmem : b.1 ∈ S ∧ edge ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet b.1 := by
        simpa [DiskCovering.N11.Lower.Classification.WeakCensus11.incident] using b.2
      simpa [S] using hbmem.1
    let ga := Classical.choose
      ((DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff centers a.1).mp haMem)
    let gb := Classical.choose
      ((DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff centers b.1).mp hbMem)
    have haRow : DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 ga = a.1 := by
      simpa [ga] using Classical.choose_spec
        ((DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff centers a.1).mp haMem)
    have hbRow : DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 gb = b.1 := by
      simpa [gb] using Classical.choose_spec
        ((DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff centers b.1).mp hbMem)
    have hgaVal : ga.val = gb.val := by
      simpa [f, ga, gb] using congrArg Subtype.val hab
    have hgaEq : ga = gb := Subtype.ext hgaVal
    calc
      a.1 = DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 ga := haRow.symm
      _ = DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 gb := congrArg DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 hgaEq
      _ = b.1 := by
        exact hbRow
  have hcard := Fintype.card_le_of_injective f hf
  have hPcard : Fintype.card {s : Finset (Fin 11) // s ∈ P} ≤ 2 := by
    rw [Fintype.card_coe]
    simpa [P] using
      (Geometry.UnitDiskVoronoi.voronoiPairFaces_card_le_two centers
        hgp.1 hgp.2.1 hgp.2.2.1 hgp.2.2.2 hij)
  calc
    DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S edge =
        Fintype.card {x : DiskCovering.N11.Lower.Classification.WeakCensus11.Face //
          x ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S edge} := by
      simp [DiskCovering.N11.Lower.Classification.WeakCensus11.countAt]
    _ ≤ Fintype.card {s : Finset (Fin 11) // s ∈ P} := hcard
    _ ≤ 2 := hPcard

private theorem face_pair_boundary_or_second11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (_hcover : covers 11 centers ρ) (hgp : GeneralPosition11 centers)
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers)
    {i j : Fin 11} (hi : i ∈ f.val) (hj : j ∈ f.val) (hij : i ≠ j) :
    (∃ p, sqNorm p = 1 ∧ VoronoiCell centers i p ∧
      VoronoiCell centers j p) ∨
    ∃ g : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers,
      g ≠ f ∧ i ∈ g.val ∧ j ∈ g.val := by
  have hthird : ∃ k, k ∈ f.val ∧ k ≠ i ∧ k ≠ j := by
    by_contra hn
    have hsub : f.val ⊆ {i, j} := by
      intro k hk
      by_contra hnot
      apply hn
      refine ⟨k, hk, ?_, ?_⟩
      · intro hki; exact hnot (by simp [hki])
      · intro hkj; exact hnot (by simp [hkj])
    have hle := Finset.card_le_card hsub
    have hpair : ({i, j} : Finset (Fin 11)).card ≤ 2 := Finset.card_le_two
    have hcard := f.card
    omega
  obtain ⟨k, hk, hki, hkj⟩ := hthird
  have hik : i ≠ k := by intro h; exact hki h.symm
  have hcross0 := tripleCross_ne_of_GP11 hgp i j k hij hkj.symm hik
  let a := centers i
  let b := centers j
  let c := centers k
  let d0 := Frontier.FrontierSupport11.outward a b
  have hfinish : ∀ (d : Point), d ≠ (0, 0) →
      DiskCovering.N11.Lower.Classification.RadialCapCore.dot (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint b a) d = 0 →
      DiskCovering.N11.Lower.Classification.RadialCapCore.dot d (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint c a) < 0 →
      (∃ p, sqNorm p = 1 ∧ VoronoiCell centers i p ∧
        VoronoiCell centers j p) ∨
      ∃ g : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers,
        g ≠ f ∧ i ∈ g.val ∧ j ∈ g.val := by
    intro d hd hperp hthird'
    obtain ⟨q, hqShared, hdot, hqType⟩ :=
      outwardSharedEndpoint11 hij hkj.symm hik hgp f.witness d
        ⟨f.witness_mem hgp.2.1 i hi,
          f.witness_mem hgp.2.1 j hj,
          f.witness_mem hgp.2.1 k hk⟩ hd hperp hthird'
    rcases hqType with hqBoundary | ⟨l, hli, hlj, hlq⟩
    · exact Or.inl ⟨q, hqBoundary, hqShared.1, hqShared.2⟩
    · obtain ⟨g, hrow, hw⟩ :=
        Geometry.UnitDiskVoronoi.triple_voronoi_tie_mem_faces centers
          hgp.2.1 hij (Ne.symm hlj) (Ne.symm hli)
          hqShared.1 hqShared.2 hlq
      have hne : g ≠ f := by
        intro hgf
        have hwEq : f.witness = q := by
          calc
            f.witness = g.witness := congrArg
              (fun x : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers => x.witness)
              hgf.symm
            _ = q := hw
        rw [hwEq] at hdot
        linarith
      exact Or.inr ⟨g, hne, by rw [hrow]; simp, by rw [hrow]; simp⟩
  by_cases hpositive : 0 <
      DiskCovering.N11.Lower.Classification.RadialCapCore.cross (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint b a)
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint c a)
  · have hd : d0 ≠ (0, 0) := by
      intro hz
      have hEq : centers i = centers j := by
        apply Prod.ext <;>
          dsimp [d0, a, b, Frontier.FrontierSupport11.outward] at hz ⊢ <;>
          linarith [congrArg Prod.fst hz, congrArg Prod.snd hz]
      exact hij (hgp.1 hEq)
    have hperp : DiskCovering.N11.Lower.Classification.RadialCapCore.dot
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint b a) d0 = 0 := by
      dsimp [d0, a, b, Frontier.FrontierSupport11.outward,
        DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint, DiskCovering.N11.Lower.Classification.RadialCapCore.dot]
      ring
    have hthird' : DiskCovering.N11.Lower.Classification.RadialCapCore.dot d0
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint c a) < 0 := by
      rw [Frontier.FrontierSupport11.outward_third]
      exact neg_lt_zero.mpr hpositive
    exact hfinish d0 hd hperp hthird'
  · have hnegative :
      DiskCovering.N11.Lower.Classification.RadialCapCore.cross (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint b a)
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint c a) < 0 := by
      have hid :
          DiskCovering.N11.Lower.Classification.RadialCapCore.cross (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint b a)
              (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint c a) =
            -DiskCovering.N11.Lower.Classification.RadialCapCore.cross
              (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers i) (centers j))
              (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers j)) := by
        dsimp [a, b, c, DiskCovering.N11.Lower.Classification.RadialCapCore.cross,
          DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint]
        ring
      have hne : DiskCovering.N11.Lower.Classification.RadialCapCore.cross
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint b a)
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint c a) ≠ 0 := by
        intro hz
        rw [hid] at hz
        apply hcross0
        linarith
      exact lt_of_le_of_ne (le_of_not_gt hpositive) hne
    let d := vsmul (-1 : ℝ) d0
    have hd : d ≠ (0, 0) := by
      intro hz
      dsimp [d, vsmul] at hz
      have hd0 : d0 = (0, 0) := by
        apply Prod.ext <;>
          nlinarith [congrArg Prod.fst hz, congrArg Prod.snd hz]
      have hEq : centers i = centers j := by
        apply Prod.ext <;>
          dsimp [d0, a, b, Frontier.FrontierSupport11.outward] at hd0 ⊢ <;>
          linarith [congrArg Prod.fst hd0, congrArg Prod.snd hd0]
      exact hij (hgp.1 hEq)
    have hperp : DiskCovering.N11.Lower.Classification.RadialCapCore.dot
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint b a) d = 0 := by
      dsimp [d, d0, a, b, Frontier.FrontierSupport11.outward,
        DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint, DiskCovering.N11.Lower.Classification.RadialCapCore.dot, vsmul]
      ring
    have hthird' : DiskCovering.N11.Lower.Classification.RadialCapCore.dot d
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint c a) < 0 := by
      have hdot : DiskCovering.N11.Lower.Classification.RadialCapCore.dot d
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint c a) =
            -DiskCovering.N11.Lower.Classification.RadialCapCore.dot d0
              (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint c a) := by
        dsimp [d, vsmul, DiskCovering.N11.Lower.Classification.RadialCapCore.dot]
        ring
      rw [hdot, Frontier.FrontierSupport11.outward_third]
      linarith
    exact hfinish d hd hperp hthird'

private theorem canonical_count_one_boundary_tie11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hcover : covers 11 centers ρ) (hgp : GeneralPosition11 centers)
    {i j : Fin 11} (hij : i ≠ j)
    (hcount :
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers).toFinset
        (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val) = 1) :
    ∃ p, sqNorm p = 1 ∧ VoronoiCell centers i p ∧
      VoronoiCell centers j p := by
  classical
  let rows := DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers
  let edge := DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val
  let S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face := rows.toFinset
  let I := DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S edge
  have hIcard : I.card = 1 := by
    simpa [I, S, edge, DiskCovering.N11.Lower.Classification.WeakCensus11.countAt] using hcount
  have hIpos : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.card_empty] at hIcard
    omega

  obtain ⟨row, hrowI⟩ := hIpos
  have hrowS : row ∈ rows := by
    have hmem := (Finset.mem_filter.mp hrowI).1
    simpa [I, S, DiskCovering.N11.Lower.Classification.WeakCensus11.incident] using hmem
  obtain ⟨g, hfaceRow⟩ :=
    (DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff centers row).mp hrowS
  have hpair : i ∈ g.val ∧ j ∈ g.val := by
    apply (faceRow11_edge_mem_iff11 g hij).mp
    have hedge := (Finset.mem_filter.mp hrowI).2
    have hedge' : edge ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g) := by
      rw [hfaceRow]
      exact hedge
    exact hedge'
  rcases face_pair_boundary_or_second11 hcover hgp g hpair.1 hpair.2 hij with
    hboundary | ⟨g₂, hg₂ne, h₂i, h₂j⟩
  · exact hboundary
  · have row₂_mem : DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g₂ ∈ rows := by
      exact (DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff centers _).2
        ⟨g₂, rfl⟩
    have row₂_edge : DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g₂ ∈ I := by
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · simpa [S] using row₂_mem
      · simpa [I, edge, DiskCovering.N11.Lower.Classification.WeakCensus11.incident] using
          (faceRow11_edge_mem_iff11 g₂ hij).mpr ⟨h₂i, h₂j⟩
    have row_ne : DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g₂ ≠ row := by
      intro heq
      apply hg₂ne
      apply DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11_injective
      exact heq.trans hfaceRow.symm
    have hsubset : ({DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g₂, row} :
        Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face) ⊆ I := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact row₂_edge
      · exact hrowI
    have hcardge := Finset.card_le_card hsubset
    have htwo : ({DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g₂, row} :
        Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face).card = 2 := by
      simp [row_ne]
    rw [htwo] at hcardge
    omega

/-! Every extracted face incident to a pair is an endpoint of the pair's
shared Voronoi segment.  A strict interior point has exactly two owners, so
the third owner of the face forces an endpoint. -/
private theorem face_witness_is_pair_endpoint11
    {centers : Fin 11 → Point}
    (hgp : GeneralPosition11 centers)
    {i j : Fin 11} (hij : i ≠ j)
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers)
    (hi : i ∈ f.val) (hj : j ∈ f.val) :
    ∃ pmin pmax,
      VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin ∧
      VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax ∧
      (f.witness = pmin ∨ f.witness = pmax) := by
  obtain ⟨pmin, pmax, hminI, hminJ, hmaxI, hmaxJ, hsegment⟩ :=
    Geometry.UnitDiskVoronoi.shared_pair_cell_is_segment centers hgp.1 hij
      ⟨f.witness, f.witness_mem hgp.2.1 i hi,
        f.witness_mem hgp.2.1 j hj⟩
  refine ⟨pmin, pmax, hminI, hminJ, hmaxI, hmaxJ, ?_⟩
  obtain ⟨a, ha0, ha1, hrep⟩ :=
    (hsegment f.witness).1
      ⟨f.witness_mem hgp.2.1 i hi, f.witness_mem hgp.2.1 j hj⟩
  by_cases haZero : a = 0
  · exact Or.inr (by simpa [haZero, blend] using hrep)
  by_cases haOne : a = 1
  · exact Or.inl (by simpa [haOne, blend] using hrep)
  have haPos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm haZero)
  have haLtOne : a < 1 := lt_of_le_of_ne ha1 haOne
  by_cases hsame : pmin = pmax
  · have hcollapse : blend a pmax pmax = pmax := by
      apply Prod.ext <;> dsimp [blend] <;> ring
    exact Or.inr (by rw [hsame] at hrep; exact hrep.trans hcollapse)
  have hmid :=
    Geometry.UnitDiskVoronoi.pair_shared_edge_strict_interior_has_exactly_two_owners
      centers hgp.2.1 hij hsame hminI hminJ hmaxI hmaxJ haPos haLtOne
  have hthird : ∃ k, k ∈ f.val ∧ k ≠ i ∧ k ≠ j := by
    by_contra hn
    have hsub : f.val ⊆ {i, j} := by
      intro k hk
      by_contra hnot
      apply hn
      refine ⟨k, hk, ?_, ?_⟩
      · intro hki
        exact hnot (by simp [hki])
      · intro hkj
        exact hnot (by simp [hkj])
    have hle := Finset.card_le_card hsub
    have hpair : ({i, j} : Finset (Fin 11)).card ≤ 2 := Finset.card_le_two
    have hcard := f.card
    omega
  obtain ⟨k, hk, hki, hkj⟩ := hthird
  have hkcell := f.witness_mem hgp.2.1 k hk
  rw [hrep] at hkcell
  rcases hmid.2.2 k hkcell with hki' | hkj'
  · exact (hki hki').elim
  · exact (hkj hkj').elim

private theorem face_witness_is_given_pair_endpoint11
    {centers : Fin 11 → Point}
    (hgp : GeneralPosition11 centers)
    {i j : Fin 11} (hij : i ≠ j)
    {pmin pmax : Point}
    (hminI : VoronoiCell centers i pmin)
    (hminJ : VoronoiCell centers j pmin)
    (hmaxI : VoronoiCell centers i pmax)
    (hmaxJ : VoronoiCell centers j pmax)
    (hsegment : ∀ q,
      (VoronoiCell centers i q ∧ VoronoiCell centers j q) ↔
        ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ q = blend a pmin pmax)
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers)
    (hi : i ∈ f.val) (hj : j ∈ f.val) :
    f.witness = pmin ∨ f.witness = pmax := by
  obtain ⟨a, ha0, ha1, hrep⟩ :=
    (hsegment f.witness).1
      ⟨f.witness_mem hgp.2.1 i hi, f.witness_mem hgp.2.1 j hj⟩
  by_cases haZero : a = 0
  · exact Or.inr (by simpa [haZero, blend] using hrep)
  by_cases haOne : a = 1
  · exact Or.inl (by simpa [haOne, blend] using hrep)
  have haPos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm haZero)
  have haLtOne : a < 1 := lt_of_le_of_ne ha1 haOne
  by_cases hsame : pmin = pmax
  · have hcollapse : blend a pmax pmax = pmax := by
      apply Prod.ext <;> dsimp [blend] <;> ring
    exact Or.inr (by rw [hsame] at hrep; exact hrep.trans hcollapse)
  have hmid :=
    Geometry.UnitDiskVoronoi.pair_shared_edge_strict_interior_has_exactly_two_owners
      centers hgp.2.1 hij hsame hminI hminJ hmaxI hmaxJ haPos haLtOne
  have hthird : ∃ k, k ∈ f.val ∧ k ≠ i ∧ k ≠ j := by
    by_contra hn
    have hsub : f.val ⊆ {i, j} := by
      intro k hk
      by_contra hnot
      apply hn
      refine ⟨k, hk, ?_, ?_⟩
      · intro hki
        exact hnot (by simp [hki])
      · intro hkj
        exact hnot (by simp [hkj])
    have hle := Finset.card_le_card hsub
    have hpair : ({i, j} : Finset (Fin 11)).card ≤ 2 := Finset.card_le_two
    have hcard := f.card
    omega
  obtain ⟨k, hk, hki, hkj⟩ := hthird
  have hkcell := f.witness_mem hgp.2.1 k hk
  rw [hrep] at hkcell
  rcases hmid.2.2 k hkcell with hki' | hkj'
  · exact (hki hki').elim
  · exact (hkj hkj').elim

private theorem boundary_pair_count_le_one11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hcover : covers 11 centers ρ)
    (hgp : GeneralPosition11 centers)
    {i j : Fin 11} (hij : i ≠ j)
    (htie : ∃ p, sqNorm p = 1 ∧ VoronoiCell centers i p ∧
      VoronoiCell centers j p) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers).toFinset
        (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val) ≤ 1 := by
  obtain ⟨p, hpunit, hpi, hpj⟩ := htie
  obtain ⟨pmin, pmax, hpminI, hpminJ, hpmaxI, hpmaxJ, hsegment⟩ :=
    Geometry.UnitDiskVoronoi.shared_pair_cell_is_segment centers hgp.1 hij
      ⟨p, hpi, hpj⟩
  obtain ⟨a, ha0, ha1, hpeq⟩ :=
    (hsegment p).1 ⟨hpi, hpj⟩
  have hpEndpoint : p = pmin ∨ p = pmax := by
    by_cases haZero : a = 0
    · exact Or.inr (by simpa [haZero, blend] using hpeq)
    by_cases haOne : a = 1
    · exact Or.inl (by simpa [haOne, blend] using hpeq)
    have haPos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm haZero)
    have haLtOne : a < 1 := lt_of_le_of_ne ha1 haOne
    by_cases hsame : pmin = pmax
    · have hcollapse : blend a pmax pmax = pmax := by
        apply Prod.ext <;> dsimp [blend] <;> ring
      exact Or.inr (by rw [hsame] at hpeq; exact hpeq.trans hcollapse)
    have hdistPos : 0 < sqDist pmin pmax := sqDist_pos hsame
    have hstrict : sqNorm (blend a pmin pmax) < 1 := by
      rw [blend_sqNorm]
      have hminDisk := (unitDisk_iff pmin).mp hpminI.1
      have hmaxDisk := (unitDisk_iff pmax).mp hpmaxI.1
      have hpenalty :
          0 < a * (1 - a) * sqDist pmin pmax := by
        positivity
      nlinarith
    rw [hpeq] at hpunit
    exact (not_lt_of_ge (le_of_eq hpunit.symm) hstrict).elim
  by_contra hnot
  have hle := canonical_incident_count_le_two11 hgp hij
  have hcount2 : DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
      (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers).toFinset
      (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val) = 2 := by omega
  let rows := DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers
  let edge := DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val
  let I := DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
    rows.toFinset edge
  have hIcard : I.card = 2 := by
    simpa [I, rows, edge, DiskCovering.N11.Lower.Classification.WeakCensus11.countAt] using hcount2
  obtain ⟨row₁, hrow₁⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  let I₂ := I.erase row₁
  have hI₂card : I₂.card = 1 := by
    simp [I₂, hrow₁, hIcard]
  obtain ⟨row₂, hrow₂⟩ := Finset.card_pos.mp (by
    rw [hI₂card]
    decide)
  have hrow₂I : row₂ ∈ I := (Finset.mem_erase.mp hrow₂).2
  have hrowne : row₂ ≠ row₁ := (Finset.mem_erase.mp hrow₂).1
  have hrow₁rows : row₁ ∈ rows := by
    simpa [rows] using (Finset.mem_filter.mp hrow₁).1
  have hrow₂rows : row₂ ∈ rows := by
    simpa [rows] using (Finset.mem_filter.mp hrow₂I).1
  obtain ⟨g₁, hg₁row⟩ :=
    (DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff centers row₁).mp hrow₁rows
  obtain ⟨g₂, hg₂row⟩ :=
    (DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff centers row₂).mp hrow₂rows
  have hgne : g₁ ≠ g₂ := by
    intro heq
    apply hrowne
    rw [← hg₁row, ← hg₂row, heq]
  have hface₁ : i ∈ g₁.val ∧ j ∈ g₁.val := by
    apply (faceRow11_edge_mem_iff11 g₁ hij).mp
    have hmem := (Finset.mem_filter.mp hrow₁).2
    rw [← hg₁row] at hmem
    exact hmem
  have hface₂ : i ∈ g₂.val ∧ j ∈ g₂.val := by
    apply (faceRow11_edge_mem_iff11 g₂ hij).mp
    have hmem := (Finset.mem_filter.mp hrow₂I).2
    rw [← hg₂row] at hmem
    exact hmem
  have hend₁ := face_witness_is_given_pair_endpoint11 hgp hij
    hpminI hpminJ hpmaxI hpmaxJ hsegment g₁ hface₁.1 hface₁.2
  have hend₂ := face_witness_is_given_pair_endpoint11 hgp hij
    hpminI hpminJ hpmaxI hpmaxJ hsegment g₂ hface₂.1 hface₂.2
  have hnorm₁ := (g₁.witness_rods hcover hgp.2.1
    hgp.2.2.1 hgp.2.2.2).1
  have hnorm₂ := (g₂.witness_rods hcover hgp.2.1
    hgp.2.2.1 hgp.2.2.2).1
  have hwi_ne : g₁.witness ≠ g₂.witness := by
    intro heq
    apply hgne
    exact Geometry.UnitDiskVoronoi.VoronoiFace.witness_injective
      hgp.2.1 hgp.2.2.1 hgp.2.2.2 heq
  have hminInterior : sqNorm pmin < 1 := by
    rcases hend₁ with h | h
    · rw [← h]
      exact hnorm₁
    · rcases hend₂ with h' | h'
      · rw [← h']
        exact hnorm₂
      · exact (hwi_ne (h.trans h'.symm)).elim
  have hmaxInterior : sqNorm pmax < 1 := by
    rcases hend₁ with h | h
    · rcases hend₂ with h' | h'
      · exact (hwi_ne (h.trans h'.symm)).elim
      · rw [← h']
        exact hnorm₂
    · rcases hend₂ with h' | h'
      · rw [← h]
        exact hnorm₁
      · exact (hwi_ne (h.trans h'.symm)).elim
  rcases hpEndpoint with hp | hp
  · rw [hp] at hpunit
    linarith
  · rw [hp] at hpunit
    linarith

private theorem owner_entry_has_boundary_pair11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) :
    ∃ p, sqNorm p = 1 ∧
      VoronoiCell centers (model.boundarySite i) p ∧
      VoronoiCell centers (model.boundarySite (model.nextEntryIndex i)) p := by
  let j : Fin (model.cuts.length - 1) := model.ownerEntrySequence.get i
  have hj : j ∈ model.ownerEntryGaps := by
    apply (model.ownerEntrySequence_mem j).1
    simp [j]
  let p : Point := boundaryPoint
    (model.cuts.get ⟨j.val, by omega⟩)
  have hcells :
      VoronoiCell centers (model.gapOwner (model.previousGap j)) p ∧
        VoronoiCell centers (model.gapOwner j) p := by
    simpa [p] using model.ownerEntry_cells j hj
  have hentry := model.entry_old_new i
  have hleft : model.gapOwner (model.previousGap j) =
      model.boundarySite i := by
    simpa [j] using hentry.1
  have hright : model.gapOwner j =
      model.boundarySite (model.nextEntryIndex i) := by
    simpa [j] using hentry.2
  refine ⟨p, ?_, ?_, ?_⟩
  · dsimp [p]
    exact boundaryTiePoints_unit (model.ownerEntry_is_boundary_tie j hj)
  · rw [← hleft]
    exact hcells.1
  · rw [← hright]
    exact hcells.2

private theorem boundary_pair_has_owner_entry11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) {i j : Fin 11}
    (hij : i ≠ j)
    (htie : ∃ p, sqNorm p = 1 ∧ VoronoiCell centers i p ∧
      VoronoiCell centers j p) :
    ∃ k : Fin model.ownerEntrySequence.length,
      (model.boundarySite k = i ∧
        model.boundarySite (model.nextEntryIndex k) = j) ∨
      (model.boundarySite k = j ∧
        model.boundarySite (model.nextEntryIndex k) = i) := by
  obtain ⟨p, hpunit, hpi, hpj⟩ := htie
  have hptie : p ∈ boundaryTiePoints centers := by
    change p ∈ ⋃ ij : Fin 11 × Fin 11,
      boundaryPairTiePoints centers ij.1 ij.2
    exact Set.mem_iUnion.mpr ⟨(i, j), ⟨hij, hpunit, hpi, hpj⟩⟩
  obtain ⟨q, hq, hpoint⟩ := model.boundary_tie_is_owner_entry hptie
  obtain ⟨k, hk⟩ := (List.exists_mem_iff_get
    (p := fun x : Fin (model.cuts.length - 1) => x = q)).mp
      ⟨q, (model.ownerEntrySequence_mem q).2 hq, rfl⟩
  let p0 : Point := boundaryPoint
    (model.cuts.get ⟨q.val, by omega⟩)
  let old := model.gapOwner (model.previousGap q)
  let new := model.gapOwner q
  have hpi0 : VoronoiCell centers i p0 := by
    change VoronoiCell centers i
      (boundaryPoint (model.cuts.get ⟨q.val, by omega⟩))
    rw [hpoint]
    exact hpi
  have hpj0 : VoronoiCell centers j p0 := by
    change VoronoiCell centers j
      (boundaryPoint (model.cuts.get ⟨q.val, by omega⟩))
    rw [hpoint]
    exact hpj
  have hcells :
      VoronoiCell centers old p0 ∧ VoronoiCell centers new p0 := by
    simpa [old, new, p0] using model.ownerEntry_cells q hq
  have hchange : old ≠ new := by
    simpa [old, new] using (Finset.mem_filter.mp hq).2
  have hptie0 : p0 ∈ boundaryTiePoints centers := by
    change boundaryPoint (model.cuts.get ⟨q.val, by omega⟩) ∈
      boundaryTiePoints centers
    rw [hpoint]
    exact hptie
  obtain ⟨a, b, hab, ha, hb, hall⟩ :=
    boundary_tie_has_exactly_two_owners centers
      model.general_position.2.2.2 hptie0
  have hiab := hall i hpi0
  have hjab := hall j hpj0
  have holdab := hall old hcells.1
  have hnewab := hall new hcells.2
  have hpair :
      (old = i ∧ new = j) ∨ (old = j ∧ new = i) := by
    rcases hiab with hia | hib <;> rcases hjab with hja | hjb
    · exact (hij (hia.trans hja.symm)).elim
    · rcases holdab with hoa | hob <;> rcases hnewab with hna | hnb
      · exact (hchange (hoa.trans hna.symm)).elim
      · exact Or.inl ⟨hoa.trans hia.symm, hnb.trans hjb.symm⟩
      · exact Or.inr ⟨hob.trans hjb.symm, hna.trans hia.symm⟩
      · exact (hchange (hob.trans hnb.symm)).elim
    · rcases holdab with hoa | hob <;> rcases hnewab with hna | hnb
      · exact (hchange (hoa.trans hna.symm)).elim
      · exact Or.inr ⟨hoa.trans hja.symm, hnb.trans hib.symm⟩
      · exact Or.inl ⟨hob.trans hib.symm, hna.trans hja.symm⟩
      · exact (hchange (hob.trans hnb.symm)).elim
    · exact (hij (hib.trans hjb.symm)).elim
  have hentry := model.entry_old_new k
  have holdEq : old = model.boundarySite k := by
    dsimp [old]
    rw [← hk]
    exact hentry.1
  have hnewEq :
      new = model.boundarySite (model.nextEntryIndex k) := by
    dsimp [new]
    rw [← hk]
    exact hentry.2
  rcases hpair with hpair | hpair
  · exact ⟨k, Or.inl (And.intro (holdEq.symm.trans hpair.1)
      (hnewEq.symm.trans hpair.2))⟩
  · exact ⟨k, Or.inr (And.intro (holdEq.symm.trans hpair.1)
      (hnewEq.symm.trans hpair.2))⟩

private theorem canonEdge_boundary_mod_mem11
    {B : ℕ} (_hB : 0 < B) (i : Fin B) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val ((i.val + 1) % B) ∈
      DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B := by
  simp only [DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges, List.mem_toFinset,
    List.mem_map, List.mem_range]
  refine ⟨i.val, i.isLt, ?_⟩
  rfl

private theorem relabeled_boundary_tie_is_boundary_edge11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site)
    (hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i)
    {i j : Fin 11} (hij : i ≠ j)
    (htie : ∃ p, sqNorm p = 1 ∧
      VoronoiCell (fun k => centers (site k)) i p ∧
      VoronoiCell (fun k => centers (site k)) j p) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val ∈
      DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges model.ownerEntrySequence.length := by
  obtain ⟨p, hpunit, hpi, hpj⟩ := htie
  have hpi' : VoronoiCell centers (site i) p := by
    refine ⟨hpi.1, ?_⟩
    intro k
    obtain ⟨l, rfl⟩ := hsurj k
    exact hpi.2 l
  have hpj' : VoronoiCell centers (site j) p := by
    refine ⟨hpj.1, ?_⟩
    intro k
    obtain ⟨l, rfl⟩ := hsurj k
    exact hpj.2 l
  have hij' : site i ≠ site j := by
    intro heq
    apply hij
    exact (site_bijective11 hsurj).1 heq
  obtain ⟨k, hpair⟩ :=
    boundary_pair_has_owner_entry11 model hij'
      ⟨p, hpunit, hpi', hpj'⟩
  let kB : Fin model.ownerEntrySequence.length := k
  have hBpos : 0 < model.ownerEntrySequence.length := by
    have h := model.ownerEntrySequence_length_bounds
    omega
  have hedge := canonEdge_boundary_mod_mem11 hBpos kB
  rcases hpair with hpair | hpair
  · have hslot_i : model.boundarySlot11 k = i := by
      apply (site_bijective11 hsurj).1
      calc
        site (model.boundarySlot11 k) = model.boundarySite k := hsite k
        _ = site i := hpair.1
    have hslot_j :
        model.boundarySlot11 (model.nextEntryIndex k) = j := by
      apply (site_bijective11 hsurj).1
      calc
        site (model.boundarySlot11 (model.nextEntryIndex k)) =
            model.boundarySite (model.nextEntryIndex k) :=
          hsite (model.nextEntryIndex k)
        _ = site j := hpair.2
    have hiVal : i.val = k.val := by
      exact congrArg Fin.val hslot_i.symm
    have hjVal : j.val =
        (k.val + 1) % model.ownerEntrySequence.length := by
      have h := congrArg Fin.val hslot_j.symm
      simpa [BoundaryCycle11.boundarySlot11,
        BoundaryCycle11.nextEntryIndex] using h
    rw [hiVal, hjVal]
    exact hedge
  · have hslot_i :
        model.boundarySlot11 k = j := by
      apply (site_bijective11 hsurj).1
      calc
        site (model.boundarySlot11 k) = model.boundarySite k := hsite k
        _ = site j := hpair.1
    have hslot_j :
        model.boundarySlot11 (model.nextEntryIndex k) = i := by
      apply (site_bijective11 hsurj).1
      calc
        site (model.boundarySlot11 (model.nextEntryIndex k)) =
            model.boundarySite (model.nextEntryIndex k) :=
          hsite (model.nextEntryIndex k)
        _ = site i := hpair.2
    have hiVal : i.val =
        (k.val + 1) % model.ownerEntrySequence.length := by
      have h := congrArg Fin.val hslot_j.symm
      simpa [BoundaryCycle11.boundarySlot11,
        BoundaryCycle11.nextEntryIndex] using h
    have hjVal : j.val = k.val := by
      exact congrArg Fin.val hslot_i.symm
    rw [hiVal, hjVal]
    simpa [canonEdge_comm11] using hedge

private theorem canonical_count_one_is_boundary_edge11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site)
    (hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i)
    {i j : Fin 11} (hij : i ≠ j)
    (hcount :
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11
          (fun k => centers (site k))).toFinset
        (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val) = 1) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val ∈
      DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges model.ownerEntrySequence.length := by
  have hcover' : covers 11 (fun k => centers (site k)) ρ := by
    exact relabel_covers11 model.cover hsurj
  have hgp' : GeneralPosition11 (fun k => centers (site k)) := by
    exact relabel_generalPosition11 model.general_position
      (site_bijective11 hsurj)
  obtain ⟨p, hpunit, hpi, hpj⟩ :=
    canonical_count_one_boundary_tie11 hcover' hgp' hij hcount
  exact relabeled_boundary_tie_is_boundary_edge11 model hsurj hsite hij
    ⟨p, hpunit, hpi, hpj⟩

private theorem canonical_nonboundary_count_zero_or_two11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site)
    (hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i)
    {i j : Fin 11} (hij : i ≠ j)
    (hnot :
      DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val ∉
        DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges model.ownerEntrySequence.length) :
    let relabeled := fun k => centers (site k)
    DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled).toFinset
        (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val) = 0 ∨
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled).toFinset
        (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val) = 2 := by
  let relabeled := fun k => centers (site k)
  have hgp' : GeneralPosition11 relabeled := by
    exact relabel_generalPosition11 model.general_position
      (site_bijective11 hsurj)
  have hle := canonical_incident_count_le_two11 hgp' hij
  by_cases hone :
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled).toFinset
        (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val) = 1
  · exact (hnot (canonical_count_one_is_boundary_edge11 model hsurj hsite
      hij hone)).elim
  · let c : ℕ :=
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled).toFinset
        (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val)
    have hc_le : c ≤ 2 := by simpa [c] using hle
    have hc_ne : c ≠ 1 := by simpa [c] using hone
    have hc : c = 0 ∨ c = 2 := by omega
    simpa [c] using hc

private theorem relabeled_boundary_edge_count_pos11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site)
    (hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i)
    (i : Fin model.ownerEntrySequence.length) :
    0 <
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11
          (fun k => centers (site k))).toFinset
        (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val
          ((i.val + 1) % model.ownerEntrySequence.length)) := by
  let relabeled : Fin 11 → Point := fun k => centers (site k)
  let next : Fin model.ownerEntrySequence.length :=
    ⟨(i.val + 1) % model.ownerEntrySequence.length, by
      exact Nat.mod_lt _ (by
        have h := model.ownerEntrySequence_length_bounds
        omega)⟩
  let gap : Fin (model.cuts.length - 1) :=
    model.ownerEntrySequence.get i
  have hgap : gap ∈ model.ownerEntryGaps := by
    apply (model.ownerEntrySequence_mem gap).1
    simp [gap]
  obtain ⟨f, hfold, hfnew⟩ :=
    boundary_entry_has_geometric_face11 model gap hgap
  have hentry := model.entry_old_new i
  have hsiteOld :
      site (model.boundarySlot11 i) =
        model.gapOwner (model.previousGap gap) := by
    calc
      site (model.boundarySlot11 i) = model.boundarySite i := hsite i
      _ = model.gapOwner (model.previousGap gap) := by
        simpa [gap] using hentry.1.symm
  have hBle : model.ownerEntrySequence.length ≤ 11 := by
    have h := model.ownerEntrySequence_length_bounds
    omega
  have hnextSlot :
      model.boundarySlot11 (model.nextEntryIndex i) =
        ⟨next.val, by omega⟩ := by
    apply Fin.ext
    rfl
  have hsiteNew :
      site ⟨next.val, by omega⟩ = model.gapOwner gap := by
    calc
      site ⟨next.val, by omega⟩ =
          site (model.boundarySlot11 (model.nextEntryIndex i)) := by
            rw [hnextSlot]
      _ = model.boundarySite (model.nextEntryIndex i) :=
        hsite (model.nextEntryIndex i)
      _ = model.gapOwner gap := by
        simpa [gap] using hentry.2.symm
  let g := relabelGeometricFace11 model.general_position hsurj f
  have hmemOld :
      model.boundarySlot11 i ∈ g.val := by
    apply relabelGeometricFace11_mem model.general_position hsurj f
    rw [hsiteOld]
    exact hfold
  have hmemNew :
      (⟨next.val, by omega⟩ : Fin 11) ∈ g.val := by
    apply relabelGeometricFace11_mem model.general_position hsurj f
    rw [hsiteNew]
    exact hfnew
  have hneq : model.boundarySlot11 i ≠
      (⟨next.val, by omega⟩ : Fin 11) := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp [BoundaryCycle11.boundarySlot11, next] at hv
    have hB := model.ownerEntrySequence_length_bounds
    by_cases hlt : i.val + 1 < model.ownerEntrySequence.length
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · have heqB : i.val + 1 = model.ownerEntrySequence.length := by
        omega
      rw [heqB, Nat.mod_self] at hv
      omega
  have hedge :
      DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val next.val ∈
        DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet (DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g) :=
    (faceRow11_edge_mem_iff11 g hneq).2 ⟨hmemOld, hmemNew⟩
  have hrow :
      DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g ∈
        DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled := by
    exact (DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff relabeled _).2
      ⟨g, rfl⟩
  have hinc :
      DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g ∈
        DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
          (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled).toFinset
          (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val next.val) := by
    apply Finset.mem_filter.mpr
    exact ⟨by simpa using hrow, hedge⟩
  have hcard := Finset.card_pos.mpr ⟨DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g, hinc⟩
  simpa [relabeled, next, DiskCovering.N11.Lower.Classification.WeakCensus11.countAt] using hcard

private theorem relabeled_boundary_edge_count_one11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site)
    (hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i)
    (i : Fin model.ownerEntrySequence.length) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11
          (fun k => centers (site k))).toFinset
        (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val
          ((i.val + 1) % model.ownerEntrySequence.length)) = 1 := by
  let relabeled : Fin 11 → Point := fun k => centers (site k)
  let next : Fin model.ownerEntrySequence.length :=
    ⟨(i.val + 1) % model.ownerEntrySequence.length, by
      exact Nat.mod_lt _ (by
        have h := model.ownerEntrySequence_length_bounds
        omega)⟩
  let u : Fin 11 := model.boundarySlot11 i
  let v : Fin 11 := model.boundarySlot11 (model.nextEntryIndex i)
  have huv : u ≠ v := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp [u, v, BoundaryCycle11.boundarySlot11] at hv
    have hv' : i.val =
        (i.val + 1) % model.ownerEntrySequence.length := by
      simpa [BoundaryCycle11.nextEntryIndex] using hv
    have hB := model.ownerEntrySequence_length_bounds
    by_cases hlt : i.val + 1 < model.ownerEntrySequence.length
    · rw [Nat.mod_eq_of_lt hlt] at hv'
      omega
    · have heqB : i.val + 1 = model.ownerEntrySequence.length := by
        omega
      rw [heqB, Nat.mod_self] at hv'
      omega
  obtain ⟨p, hpunit, hpOld, hpNew⟩ :=
    owner_entry_has_boundary_pair11 model i
  have hpOld' : VoronoiCell relabeled u p := by
    refine ⟨hpOld.1, ?_⟩
    intro k
    change sqDist p (centers (site u)) ≤ sqDist p (centers (site k))
    rw [show site u = model.boundarySite i by
      exact hsite i]
    exact hpOld.2 (site k)
  have hpNew' : VoronoiCell relabeled v p := by
    refine ⟨hpNew.1, ?_⟩
    intro k
    change sqDist p (centers (site v)) ≤ sqDist p (centers (site k))
    rw [show site v =
        model.boundarySite (model.nextEntryIndex i) by
      exact hsite (model.nextEntryIndex i)]
    exact hpNew.2 (site k)
  have hcover' : covers 11 relabeled ρ := by
    exact relabel_covers11 model.cover hsurj
  have hgp' : GeneralPosition11 relabeled := by
    exact relabel_generalPosition11 model.general_position
      (site_bijective11 hsurj)
  have hle := boundary_pair_count_le_one11 hcover' hgp' huv
    ⟨p, hpunit, hpOld', hpNew'⟩
  have hpos := relabeled_boundary_edge_count_pos11 model hsurj hsite i
  have hle' :
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled).toFinset
        (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val next.val) ≤ 1 := by
    simpa [u, v, next, relabeled,
      BoundaryCycle11.boundarySlot11, BoundaryCycle11.nextEntryIndex] using hle
  have hpos' :
      0 <
        DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
          (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled).toFinset
          (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val next.val) := by
    simpa [next, relabeled] using hpos
  have hone :
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
          (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled).toFinset
          (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val next.val) = 1 := by
    omega
  simpa [next, relabeled] using hone


private noncomputable def BoundaryCycle11.relabeledCaseData11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (site : Fin 11 → Fin 11) : Residual.ResidualGeometry.CaseData :=
  DiskCovering.N11.Lower.Classification.GeometryFaces11.geometricCaseData11 (fun i => centers (site i))
    model.ownerEntrySequence.length
    (11 - model.ownerEntrySequence.length)

private theorem canonicalGeometricFaceAt11_injective
    (centers : Fin 11 → Point) :
    Function.Injective (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalGeometricFaceAt11 centers) := by
  intro k l hkl
  have hrow :
      (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers).get k =
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers).get l := by
    calc
      (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers).get k =
          DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11
            (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalGeometricFaceAt11 centers k) :=
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalGeometricFaceAt11_row centers k).symm
      _ = DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11
          (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalGeometricFaceAt11 centers l) :=
        congrArg DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 hkl
      _ = (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers).get l :=
        DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalGeometricFaceAt11_row centers l
  exact (List.nodup_iff_injective_get.mp
    (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11_nodup centers)) hrow

private theorem canonicalGeometricFaceAt11_surjective
    (centers : Fin 11 → Point) :
    Function.Surjective (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalGeometricFaceAt11 centers) := by
  intro f
  have hmem : DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 f ∈
      DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers :=
    (DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff centers
      (DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 f)).2 ⟨f, rfl⟩
  obtain ⟨k, hk⟩ :=
    (List.exists_mem_iff_get
      (p := fun x => x = DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 f)).mp
      ⟨DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 f, hmem, rfl⟩
  refine ⟨k, ?_⟩
  apply DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11_injective
  exact (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalGeometricFaceAt11_row centers k).trans hk

private theorem canonicalGeometricFaceAt11_bijective
    (centers : Fin 11 → Point) :
    Function.Bijective (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalGeometricFaceAt11 centers) :=
  ⟨canonicalGeometricFaceAt11_injective centers,
    canonicalGeometricFaceAt11_surjective centers⟩

private theorem BoundaryCycle11.relabeledCaseData11_families
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (site : Fin 11 → Fin 11) :
    let data := model.relabeledCaseData11 site
    (data.boundaryCount = 9 ∧ data.interiorCount = 2) ∨
      (data.boundaryCount = 10 ∧ data.interiorCount = 1) := by
  dsimp [BoundaryCycle11.relabeledCaseData11,
    DiskCovering.N11.Lower.Classification.GeometryFaces11.geometricCaseData11]
  have hB := model.ownerEntrySequence_length_bounds
  omega

private theorem BoundaryCycle11.relabeledCaseData11_face_fields
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site)
    (_hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i) :
    let data := model.relabeledCaseData11 site
    data.faces = DiskCovering.N11.Lower.Classification.WeakCensus11.canonicalFaces data.faces ∧
      data.faces.Nodup ∧
      (∀ f ∈ data.faces,
        f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 11) ∧
      (∀ v : ℕ, v < 11 →
        ∃ f ∈ data.faces, v ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices f) ∧
      data.faces.length + data.boundaryCount + 2 ≤ 22 := by
  let relabeled : Fin 11 → Point := fun i => centers (site i)
  let data := model.relabeledCaseData11 site
  have hcanon := DiskCovering.N11.Lower.Classification.GeometryFaces11.geometricCaseData11_faces_canonical relabeled
    model.ownerEntrySequence.length (11 - model.ownerEntrySequence.length)
  have hnodup := DiskCovering.N11.Lower.Classification.GeometryFaces11.geometricCaseData11_faces_nodup relabeled
    model.ownerEntrySequence.length (11 - model.ownerEntrySequence.length)
  have hvalid := DiskCovering.N11.Lower.Classification.GeometryFaces11.geometricCaseData11_faces_valid relabeled
    model.ownerEntrySequence.length (11 - model.ownerEntrySequence.length)
  have hall := relabeled_all_sites11 model hsurj
  have hbudget := model.relabeled_geometric_face_budget11 hsurj
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [data, BoundaryCycle11.relabeledCaseData11, relabeled] using hcanon
  · simpa [data, BoundaryCycle11.relabeledCaseData11, relabeled] using hnodup
  · simpa [data, BoundaryCycle11.relabeledCaseData11, relabeled] using hvalid
  · intro v hv
    obtain ⟨f, hf, hfv⟩ := hall ⟨v, hv⟩
    exact ⟨f, by simpa [data, BoundaryCycle11.relabeledCaseData11,
      relabeled] using hf, by simpa using hfv⟩
  · simpa [data, BoundaryCycle11.relabeledCaseData11, relabeled] using hbudget

private theorem BoundaryCycle11.relabeledCaseData11_boundary_edge_count
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site)
    (hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i)
    (i : Fin model.ownerEntrySequence.length) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (model.relabeledCaseData11 site).faces.toFinset
        (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val
          ((i.val + 1) % model.ownerEntrySequence.length)) = 1 := by
  simpa [BoundaryCycle11.relabeledCaseData11,
    DiskCovering.N11.Lower.Classification.GeometryFaces11.geometricCaseData11] using
    (relabeled_boundary_edge_count_one11 model hsurj hsite i)

private theorem BoundaryCycle11.relabeledCaseData11_pair_count
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site)
    (hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i)
    {i j : Fin 11} (hij : i ≠ j)
    (hnot : DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val ∉
      DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges model.ownerEntrySequence.length) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (model.relabeledCaseData11 site).faces.toFinset
        (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val) = 0 ∨
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (model.relabeledCaseData11 site).faces.toFinset
        (DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val) = 2 := by
  simpa [BoundaryCycle11.relabeledCaseData11,
    DiskCovering.N11.Lower.Classification.GeometryFaces11.geometricCaseData11] using
    (canonical_nonboundary_count_zero_or_two11 model hsurj hsite hij hnot)

private theorem BoundaryCycle11.relabeledCaseData11_boundary_count
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11}
    (hsurj : Function.Surjective site)
    (hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i)
    {e : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge}
    (he : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges
      model.ownerEntrySequence.length) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (model.relabeledCaseData11 site).faces.toFinset e = 1 := by
  simp only [DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges, List.mem_toFinset,
    List.mem_map, List.mem_range] at he
  obtain ⟨i, hi, rfl⟩ := he
  let ii : Fin model.ownerEntrySequence.length := ⟨i, hi⟩
  simpa [ii] using model.relabeledCaseData11_boundary_edge_count
    hsurj hsite ii

private theorem faceEdgeSet_edge_forms11
    {f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face} {e : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge}
    (he : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f) :
    e = DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge f.1 f.2.1 ∨
      e = DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge f.1 f.2.2 ∨
      e = DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge f.2.1 f.2.2 := by
  have heList : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges f := by
    simpa [DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet] using he
  simpa [DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges] using heList

private theorem faceEdgeSet_edge_order11
    {f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face} {e : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge}
    (he : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f) : e.1 ≤ e.2 := by
  rcases faceEdgeSet_edge_forms11 he with he | he | he
  · rw [he]
    by_cases h : f.1 ≤ f.2.1
    · simp only [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, ite_eq_left h]
      exact h
    · simp only [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, ite_eq_right h]
      exact le_of_not_ge h
  · rw [he]
    by_cases h : f.1 ≤ f.2.2
    · simp only [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, ite_eq_left h]
      exact h
    · simp only [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, ite_eq_right h]
      exact le_of_not_ge h
  · rw [he]
    by_cases h : f.2.1 ≤ f.2.2
    · simp only [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, ite_eq_left h]
      exact h
    · simp only [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, ite_eq_right h]
      exact le_of_not_ge h

private theorem faceEdgeSet_edge_bounds11
    {f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face} {e : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge}
    (hvalid : f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 11)
    (he : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f) :
    e.1 < 11 ∧ e.2 < 11 := by
  rcases faceEdgeSet_edge_forms11 he with he | he | he
  · rw [he]
    by_cases h : f.1 ≤ f.2.1 <;>
      simp [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, h]
    all_goals omega
  · rw [he]
    by_cases h : f.1 ≤ f.2.2 <;>
      simp [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, h]
    all_goals omega
  · rw [he]
    by_cases h : f.2.1 ≤ f.2.2 <;>
      simp [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, h]
    all_goals omega

private theorem faceEdgeSet_edge_nondegenerate11
    {f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face} {e : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge}
    (hvalid : f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 11)
    (he : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f) : e.1 ≠ e.2 := by
  rcases faceEdgeSet_edge_forms11 he with he | he | he
  · rw [he]
    by_cases h : f.1 ≤ f.2.1 <;>
      simp [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, h]
    all_goals omega
  · rw [he]
    by_cases h : f.1 ≤ f.2.2 <;>
      simp [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, h]
    all_goals omega
  · rw [he]
    by_cases h : f.2.1 ≤ f.2.2 <;>
      simp [DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, h]
    all_goals omega

private theorem BoundaryCycle11.relabeledCaseData11_other_edge_count
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11}
    (hsurj : Function.Surjective site)
    (hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i)
    {e : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge}
    (hnot : e ∉ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges
      model.ownerEntrySequence.length) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (model.relabeledCaseData11 site).faces.toFinset e = 0 ∨
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (model.relabeledCaseData11 site).faces.toFinset e = 2 := by
  let data := model.relabeledCaseData11 site
  have hfields := model.relabeledCaseData11_face_fields hsurj hsite
  have hvalid : ∀ f ∈ data.faces,
      f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 11 := by
    simpa [data] using hfields.2.2.1
  have hcount_zero_of : ∀ (hzero : ∀ f ∈ data.faces,
      e ∉ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f),
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        data.faces.toFinset e = 0 := by
    intro hzero
    have hempty : DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        data.faces.toFinset e = ∅ := by
      ext f
      change f ∈ data.faces.toFinset.filter
        (fun g => e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet g) ↔ f ∈ ∅
      rw [Finset.mem_filter]
      have hfempty : ¬ f ∈ (∅ : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face) := by simp
      constructor
      · intro hf
        exact (hzero f (by simpa using hf.1) hf.2).elim
      · intro hf
        exact (hfempty hf).elim
    rw [DiskCovering.N11.Lower.Classification.WeakCensus11.countAt, hempty]
    rfl
  by_cases hle : e.1 ≤ e.2
  · by_cases hfirst : e.1 < 11
    · by_cases hsecond : e.2 < 11
      · let i : Fin 11 := ⟨e.1, hfirst⟩
        let j : Fin 11 := ⟨e.2, hsecond⟩
        by_cases hij : i = j
        · left
          apply hcount_zero_of
          intro f hf hef
          have hne := faceEdgeSet_edge_nondegenerate11 (hvalid f hf) hef
          exact hne (by simpa [i, j] using congrArg Fin.val hij)
        · have hcanon : DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val = e := by
            simp [i, j, DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, hle]
          have hnot' : DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val ∉
              DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges model.ownerEntrySequence.length := by
            simpa [hcanon] using hnot
          simpa [data, hcanon] using
            model.relabeledCaseData11_pair_count hsurj hsite hij hnot'
      · left
        apply hcount_zero_of
        intro f hf hef
        exact False.elim (by
          have hb := faceEdgeSet_edge_bounds11 (hvalid f hf) hef
          omega)
    · left
      apply hcount_zero_of
      intro f hf hef
      exact False.elim (by
        have hb := faceEdgeSet_edge_bounds11 (hvalid f hf) hef
        omega)
  · left
    apply hcount_zero_of
    intro f hf hef
    exact False.elim (by
      have hord := faceEdgeSet_edge_order11 hef
      omega)


private noncomputable def BoundaryCycle11.relabeledNodePoint11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (site : Fin 11 → Fin 11) (n : ℕ) : Point :=
  let B := model.ownerEntrySequence.length
  let I := 11 - B
  let F := (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11
    (fun i => centers (site i))).length
  if hB : n < B then
    model.normalizedAnchor11 ⟨n, hB⟩
  else if hC : n < 2 * B + I then
    model.normalizedCenter11 (site ⟨n - B, by
      have hlen := model.ownerEntrySequence_length_bounds
      dsimp [B, I] at hlen ⊢
      omega⟩)
  else if hF : n < 2 * B + I + F then
    model.normalizedCanonicalFaceWitness11 (site := site)
      ⟨n - (2 * B + I), by
        have hlen := model.ownerEntrySequence_length_bounds
        dsimp [B, I] at hlen ⊢
        omega⟩
  else (0, 0)

private theorem BoundaryCycle11.relabeledNodePoint11_anchor
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (site : Fin 11 → Fin 11)
    (i : Fin model.ownerEntrySequence.length) :
    model.relabeledNodePoint11 site i.val =
      model.normalizedAnchor11 i := by
  simp [BoundaryCycle11.relabeledNodePoint11, i.isLt]

private theorem BoundaryCycle11.relabeledNodePoint11_center
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (site : Fin 11 → Fin 11)
    (q : Fin 11) :
    model.relabeledNodePoint11 site
        (model.ownerEntrySequence.length + q.val) =
      model.normalizedCenter11 (site q) := by
  have hB := model.ownerEntrySequence_length_bounds
  have hq0 := q.isLt
  have hq : q.val < model.ownerEntrySequence.length +
      (11 - model.ownerEntrySequence.length) := by omega
  have hqC : model.ownerEntrySequence.length + q.val <
      2 * model.ownerEntrySequence.length +
        (11 - model.ownerEntrySequence.length) := by omega
  have hqsub : model.ownerEntrySequence.length + q.val -
      model.ownerEntrySequence.length = q.val := by omega
  simp [BoundaryCycle11.relabeledNodePoint11, hqC, hqsub]

private theorem BoundaryCycle11.relabeledNodePoint11_face
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (site : Fin 11 → Fin 11)
    (k : Fin (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11
      (fun i => centers (site i))).length) :
    model.relabeledNodePoint11 site
        (2 * model.ownerEntrySequence.length +
          (11 - model.ownerEntrySequence.length) + k.val) =
      model.normalizedCanonicalFaceWitness11 (site := site) k := by
  have hB := model.ownerEntrySequence_length_bounds
  have hk0 := k.isLt
  have hkCard : k.val <
      (Geometry.UnitDiskVoronoi.voronoiFaces
        (fun i => centers (site i))).card := by
    simpa only [DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11_length] using hk0
  have hnotB : ¬ 2 * model.ownerEntrySequence.length +
      (11 - model.ownerEntrySequence.length) + k.val <
        model.ownerEntrySequence.length := by omega
  have hnotC : ¬ 2 * model.ownerEntrySequence.length +
      (11 - model.ownerEntrySequence.length) + k.val <
        2 * model.ownerEntrySequence.length +
          (11 - model.ownerEntrySequence.length) := by omega
  have hface : 2 * model.ownerEntrySequence.length +
      (11 - model.ownerEntrySequence.length) + k.val <
        2 * model.ownerEntrySequence.length +
          (11 - model.ownerEntrySequence.length) +
            (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11
              (fun i => centers (site i))).length := by
    omega
  simp [BoundaryCycle11.relabeledNodePoint11, hnotB, hnotC,
    hkCard, DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11_length]

private theorem BoundaryCycle11.relabeledNodePoint11_anchor_binding
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (site : Fin 11 → Fin 11)
    {i : Fin 10} (hi : i.val < model.ownerEntrySequence.length) :
    model.relabeledNodePoint11 site i.val =
      (Real.cos (model.normalizedAngles i),
        Real.sin (model.normalizedAngles i)) := by
  let j : Fin model.ownerEntrySequence.length := ⟨i.val, hi⟩
  rw [model.relabeledNodePoint11_anchor site j]
  have hj : j = ⟨i.val, by omega⟩ := by
    apply Fin.ext
    rfl
  rw [hj]
  dsimp [BoundaryCycle11.normalizedAnchor11,
    BoundaryCycle11.normalizedAngles,
    BoundaryCycle11.normalizedEntryTurn]
  simp [hi, Geometry.UnitDiskVoronoi.boundaryPoint]

private theorem BoundaryCycle11.relabeled_completeEdges_rods11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (hcover : covers 11 centers ρ)
    (hgp : GeneralPosition11 centers)
    {site : Fin 11 → Fin 11} (hsurj : Function.Surjective site)
    (hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i) :
    ∀ e ∈ Residual.ResidualGeometry.completeEdges
        (model.relabeledCaseData11 site),
      length (vsub (model.relabeledNodePoint11 site e.1)
        (model.relabeledNodePoint11 site e.2)) ≤ ρ := by
  let data := model.relabeledCaseData11 site
  let z := model.relabeledNodePoint11 site
  apply completeEdges_rods_of_parts11 data z ρ
  · intro i hi
    let ii : Fin model.ownerEntrySequence.length := ⟨i, by
      simpa [data, BoundaryCycle11.relabeledCaseData11] using hi⟩
    have hrod := model.normalized_outer_rods11 hsite ii
    have hanchor := model.relabeledNodePoint11_anchor site ii
    have hcenter := model.relabeledNodePoint11_center site
      (model.boundarySlot11 ii)
    have hcenter' :
        z (model.ownerEntrySequence.length + i) =
          model.normalizedCenter11
            (site (model.boundarySlot11 ii)) := by
      simpa [z, ii, BoundaryCycle11.boundarySlot11] using hcenter
    have hanchor' : z i = model.normalizedAnchor11 ii := by
      simpa [z] using hanchor
    change length (vsub (z i)
      (z (model.ownerEntrySequence.length + i))) ≤ ρ
    rw [hanchor', hcenter']
    exact hrod.1
  · intro i hi
    let ii : Fin model.ownerEntrySequence.length := ⟨i, by
      simpa [data, BoundaryCycle11.relabeledCaseData11] using hi⟩
    let next : Fin model.ownerEntrySequence.length :=
      ⟨(i + 1) % model.ownerEntrySequence.length, by
        exact Nat.mod_lt _ (by
          have h := model.ownerEntrySequence_length_bounds
          omega)⟩
    have hrod := model.normalized_outer_rods11 hsite ii
    have hanchor := model.relabeledNodePoint11_anchor site ii
    have hcenter := model.relabeledNodePoint11_center site
      (model.boundarySlot11 next)
    have hcenter' :
        z (model.ownerEntrySequence.length +
          ((i + 1) % model.ownerEntrySequence.length)) =
          model.normalizedCenter11
            (site (model.boundarySlot11 next)) := by
      simpa [z, next, BoundaryCycle11.boundarySlot11] using hcenter
    have hanchor' : z i = model.normalizedAnchor11 ii := by
      simpa [z] using hanchor
    change length (vsub (z i)
      (z (model.ownerEntrySequence.length +
        ((i + 1) % model.ownerEntrySequence.length)))) ≤ ρ
    rw [hanchor', hcenter']
    exact hrod.2
  · rw [List.forall_mem_zipIdx']
    intro k hk
    let relabeled : Fin 11 → Point := fun i => centers (site i)
    let F := (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled).length
    let fk : Fin F := ⟨k, by
      simpa [data, BoundaryCycle11.relabeledCaseData11, F] using hk⟩
    let g := DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalGeometricFaceAt11 relabeled fk
    have hfaceRod := model.normalizedCanonicalFaceWitness11_rods
      hcover hgp hsurj fk
    have hrow :
        (data.faces.get ⟨k, by
          simpa [data, BoundaryCycle11.relabeledCaseData11] using hk⟩) =
          (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled).get fk := by
      rfl
    let row := data.faces.get ⟨k, by
      simpa [data, BoundaryCycle11.relabeledCaseData11] using hk⟩
    have hvalid := DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11_valid relabeled
    have hrowmem : row ∈ DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled := by
      change data.faces.get ⟨k, by
        simpa [data, BoundaryCycle11.relabeledCaseData11] using hk⟩ ∈
        DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled
      rw [hrow]
      exact List.get_mem _ _
    have hvalidRow := hvalid row (by simpa [row] using hrowmem)
    let a : Fin 11 := ⟨row.1, by
      exact lt_trans hvalidRow.1 (lt_trans hvalidRow.2.1 hvalidRow.2.2)⟩
    let b : Fin 11 := ⟨row.2.1, by
      exact lt_trans hvalidRow.2.1 hvalidRow.2.2⟩
    let c : Fin 11 := ⟨row.2.2, hvalidRow.2.2⟩
    have hrow' : row =
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled).get fk := by
      simpa [row] using hrow
    have haRow : a.val ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices
        ((DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled).get fk) := by
      rw [← hrow']
      simp [a, DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices]
    have hbRow : b.val ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices
        ((DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled).get fk) := by
      rw [← hrow']
      simp [b, DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices]
    have hcRow : c.val ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices
        ((DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled).get fk) := by
      rw [← hrow']
      simp [c, DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices]
    have haGeom :=
      (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRow_mem_iff relabeled fk a).mp haRow
    have hbGeom :=
      (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRow_mem_iff relabeled fk b).mp hbRow
    have hcGeom :=
      (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRow_mem_iff relabeled fk c).mp hcRow
    have hsource := model.relabeledNodePoint11_face site fk
    have hza := model.relabeledNodePoint11_center site a
    have hzb := model.relabeledNodePoint11_center site b
    have hzc := model.relabeledNodePoint11_center site c
    have hra := hfaceRod.2 a haGeom
    have hrb := hfaceRod.2 b hbGeom
    have hrc := hfaceRod.2 c hcGeom
    have hsource' :
        z (2 * data.boundaryCount + data.interiorCount + k) =
          model.normalizedCanonicalFaceWitness11 (site := site) fk := by
      simpa [z, data, BoundaryCycle11.relabeledCaseData11, relabeled, F] using
        hsource
    have hza' : z (data.boundaryCount + row.1) =
        model.normalizedCenter11 (site a) := by
      have h := model.relabeledNodePoint11_center site a
      simpa [z, data, BoundaryCycle11.relabeledCaseData11,
        relabeled, a, row] using h
    have hzb' : z (data.boundaryCount + row.2.1) =
        model.normalizedCenter11 (site b) := by
      have h := model.relabeledNodePoint11_center site b
      simpa [z, data, BoundaryCycle11.relabeledCaseData11,
        relabeled, b, row] using h
    have hzc' : z (data.boundaryCount + row.2.2) =
        model.normalizedCenter11 (site c) := by
      have h := model.relabeledNodePoint11_center site c
      simpa [z, data, BoundaryCycle11.relabeledCaseData11,
        relabeled, c, row] using h
    constructor
    · change length (vsub
        (z (2 * data.boundaryCount + data.interiorCount + k))
        (z (data.boundaryCount + row.1))) ≤ ρ
      rw [hsource', hza']
      exact hra
    constructor
    · change length (vsub
        (z (2 * data.boundaryCount + data.interiorCount + k))
        (z (data.boundaryCount + row.2.1))) ≤ ρ
      rw [hsource', hzb']
      exact hrb
    · change length (vsub
        (z (2 * data.boundaryCount + data.interiorCount + k))
        (z (data.boundaryCount + row.2.2))) ≤ ρ
      rw [hsource', hzc']
      exact hrc

/-! The finite rod transport above is now assembled into the exact
`ResidualGeometry.Realization` record.  The remaining geometry exit still
needs the global height/escape construction and the full face-table adapter;
this lemma only discharges the realization fields already supplied by the
radial boundary cycle. -/
private theorem BoundaryCycle11.relabeledRealization11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11}
    (hsurj : Function.Surjective site)
    (hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i) :
    Residual.ResidualGeometry.Realization
      (model.relabeledCaseData11 site)
      model.normalizedAngles
      (model.relabeledNodePoint11 site) ρ := by
  let data := model.relabeledCaseData11 site
  let z := model.relabeledNodePoint11 site
  refine ⟨model.cover.1, ?_, ?_, ?_⟩
  · exact model.normalizedAngles_orderedDomain data (by
      rfl)
  · intro i hi
    have hi' : i.val < model.ownerEntrySequence.length := by
      simpa [data, BoundaryCycle11.relabeledCaseData11] using hi
    simpa [z] using model.relabeledNodePoint11_anchor_binding site hi'
  · exact model.relabeled_completeEdges_rods11
      model.cover model.general_position
      hsurj hsite

/-! All finite fields of the public weak record are now assembled in one
adapter.  The only inputs left explicit here are the genuinely global face
height and Escape obligations; keeping them as arguments makes the remaining
geometry gap precise instead of hiding it in a record constructor. -/
private noncomputable def BoundaryCycle11.relabeledWeakCensusRodInput11_of_escape
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11}
    (hsurj : Function.Surjective site)
    (hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i)
    (height : DiskCovering.N11.Lower.Classification.WeakCensus11.Face → ℝ)
    (hEscape : DiskCovering.N11.Lower.Classification.WeakCensus11.Escape DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
      (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges model.ownerEntrySequence.length)
      (model.relabeledCaseData11 site).faces.toFinset height) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ := by
  let data := model.relabeledCaseData11 site
  have hfamilies := model.relabeledCaseData11_families site
  have hfields := model.relabeledCaseData11_face_fields hsurj hsite
  have hboundary : ∀ e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges data.boundaryCount,
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        data.faces.toFinset e = 1 := by
    intro e he
    simpa [data, BoundaryCycle11.relabeledCaseData11] using
      model.relabeledCaseData11_boundary_count hsurj hsite he
  have hother : ∀ e, e ∉ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges data.boundaryCount →
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        data.faces.toFinset e = 0 ∨
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        data.faces.toFinset e = 2 := by
    intro e he
    simpa [data, BoundaryCycle11.relabeledCaseData11] using
      model.relabeledCaseData11_other_edge_count hsurj hsite he
  refine {
    data := data
    families := by simpa [data] using hfamilies
    faces_canonical := hfields.1
    faces_nodup := hfields.2.1
    faces_valid := hfields.2.2.1
    all_sites := hfields.2.2.2.1
    face_budget := hfields.2.2.2.2
    boundary_counts := hboundary
    other_counts := hother
    height := height
    upward_exit := by simpa [data, BoundaryCycle11.relabeledCaseData11] using hEscape
    radius_slack := model.radius_below_candidate
    angles := model.normalizedAngles
    nodePoint := model.relabeledNodePoint11 site
    realization := model.relabeledRealization11 hsurj hsite }


/-- Two global support identities reduce the face budget to an injection
from the geometric events into cell/min-or-max slots.  The geometry proof
constructs `slot` using the supported cell extrema; this lemma discharges
only the finite cardinality step. -/
theorem eventSlots11_budget (F B : ℕ)
    (slot : Fin F ⊕ Fin B ⊕ Bool → Fin 11 × Bool)
    (hinj : Function.Injective slot) : F + B + 2 ≤ 22 := by
  have hcard := Fintype.card_le_of_injective slot hinj
  have hcard' : F + (B + 2) ≤ 22 := by simpa using hcard
  omega

/-- Three outward normals at a nondegenerate triple point sum to zero, so a
generic height rises along at least one of the three incident shared-cell
segments. -/
theorem trivalentFace_hasIncreasingNormal11
    (t : ℝ) (a b c : DiskCovering.N11.Lower.Classification.RadialCapCore.Point)
    (hgeneric : H t (Frontier.FrontierSupport11.outward a b) ≠ 0) :
    0 < H t (Frontier.FrontierSupport11.outward a b) ∨
      0 < H t (Frontier.FrontierSupport11.outward b c) ∨
      0 < H t (Frontier.FrontierSupport11.outward c a) :=
  Frontier.FrontierSupport11.some_outward_increases t a b c hgeneric

private theorem common_perp_cross_zero11
    {n d v : Point} (hn : n ≠ (0, 0))
    (hd : DiskCovering.N11.Lower.Classification.RadialCapCore.dot n d = 0)
    (hv : DiskCovering.N11.Lower.Classification.RadialCapCore.dot n v = 0) :
    DiskCovering.N11.Lower.Classification.RadialCapCore.cross d v = 0 := by
  by_cases hnx : n.1 = 0
  · have hny : n.2 ≠ 0 := by
      intro hzero
      exact hn (Prod.ext hnx hzero)
    have hd2 : d.2 = 0 := by
      dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.dot] at hd
      rw [hnx] at hd
      simp only [zero_mul, zero_add] at hd
      exact (mul_eq_zero.mp hd).resolve_left hny
    have hv2 : v.2 = 0 := by
      dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.dot] at hv
      rw [hnx] at hv
      simp only [zero_mul, zero_add] at hv
      exact (mul_eq_zero.mp hv).resolve_left hny
    simp [DiskCovering.N11.Lower.Classification.RadialCapCore.cross, hd2, hv2]
  · have hmul : n.1 * DiskCovering.N11.Lower.Classification.RadialCapCore.cross d v = 0 := by
      dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.cross, DiskCovering.N11.Lower.Classification.RadialCapCore.dot] at hd hv ⊢
      linear_combination v.2 * hd - d.2 * hv
    exact (mul_eq_zero.mp hmul).resolve_left hnx

private theorem height_increases_along_shared_ray11
    {t : ℝ} {a b p q d : Point}
    (hn : DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint b a ≠ (0, 0))
    (hperp : DiskCovering.N11.Lower.Classification.RadialCapCore.dot
      (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint b a) d = 0)
    (hshared : DiskCovering.N11.Lower.Classification.RadialCapCore.dot
      (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint b a)
      (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint q p) = 0)
    (hd : d ≠ (0, 0))
    (hmove : DiskCovering.N11.Lower.Classification.RadialCapCore.dot d p <
      DiskCovering.N11.Lower.Classification.RadialCapCore.dot d q)
    (hheight : 0 < Frontier.FrontierSupport11.H t d) :
    Frontier.FrontierSupport11.H t p < Frontier.FrontierSupport11.H t q := by
  have hcross := common_perp_cross_zero11 hn hperp hshared
  have hsq : 0 < DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm d := sqNorm_pos d hd
  have hdot : 0 < DiskCovering.N11.Lower.Classification.RadialCapCore.dot d
      (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint q p) := by
    dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint, DiskCovering.N11.Lower.Classification.RadialCapCore.dot] at hmove ⊢
    linarith
  have hid : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm d * Frontier.FrontierSupport11.H t
      (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint q p) =
      Frontier.FrontierSupport11.H t d * DiskCovering.N11.Lower.Classification.RadialCapCore.dot d
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint q p) := by
    dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm, Frontier.FrontierSupport11.H,
      DiskCovering.N11.Lower.Classification.RadialCapCore.dot, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint,
      DiskCovering.N11.Lower.Classification.RadialCapCore.cross] at hcross ⊢
    linear_combination -(d.2 - t * d.1) * hcross
  have hdiff : 0 < Frontier.FrontierSupport11.H t
      (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint q p) := by
    nlinarith [hid, hsq, hheight, hdot]
  have hlin : Frontier.FrontierSupport11.H t
      (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint q p) =
      Frontier.FrontierSupport11.H t q - Frontier.FrontierSupport11.H t p := by
    dsimp [Frontier.FrontierSupport11.H, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint]
    ring
  linarith

private theorem geometricFace_boundary_or_higher11
    {centers : Fin 11 → Point} {t : ℝ}
    (hgp : GeneralPosition11 centers)
    (hgeneric : ∀ i j, i ≠ j →
      Frontier.FrontierSupport11.H t
        (Frontier.FrontierSupport11.outward (centers i) (centers j)) ≠ 0)
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers) :
    ∃ i j : Fin 11, i ∈ f.val ∧ j ∈ f.val ∧ i ≠ j ∧
      ((∃ p, sqNorm p = 1 ∧ VoronoiCell centers i p ∧
          VoronoiCell centers j p) ∨
        ∃ g : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers,
          g ≠ f ∧ i ∈ g.val ∧ j ∈ g.val ∧
            Frontier.FrontierSupport11.H t f.witness <
              Frontier.FrontierSupport11.H t g.witness) := by
  let i : Fin 11 := f.labels 0
  let j : Fin 11 := f.labels 1
  let k : Fin 11 := f.labels 2
  have hi : i ∈ f.val := f.labels_mem 0
  have hj : j ∈ f.val := f.labels_mem 1
  have hk : k ∈ f.val := f.labels_mem 2
  have hij : i ≠ j := by
    have hlt : f.labels 0 < f.labels 1 :=
      f.labels.lt_iff_lt.mpr (by decide)
    simp [i, j]
  have hjk : j ≠ k := by
    have hlt : f.labels 1 < f.labels 2 :=
      f.labels.lt_iff_lt.mpr (by decide)
    simp [j, k]
  have hik : i ≠ k := by
    have hlt : f.labels 0 < f.labels 2 :=
      f.labels.lt_iff_lt.mpr (by decide)
    simp [i, k]
  have hface : VoronoiCell centers i f.witness ∧
      VoronoiCell centers j f.witness ∧
      VoronoiCell centers k f.witness := by
    exact ⟨f.witness_mem hgp.2.1 i hi,
      f.witness_mem hgp.2.1 j hj,
      f.witness_mem hgp.2.1 k hk⟩
  have hfinish : ∀ {a b c : Fin 11},
      a ∈ f.val → b ∈ f.val → c ∈ f.val →
      a ≠ b → b ≠ c → a ≠ c →
      0 < DiskCovering.N11.Lower.Classification.RadialCapCore.cross
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers b) (centers a))
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers c) (centers a)) →
      0 < Frontier.FrontierSupport11.H t
        (Frontier.FrontierSupport11.outward (centers a) (centers b)) →
      (∃ p, sqNorm p = 1 ∧ VoronoiCell centers a p ∧
          VoronoiCell centers b p) ∨
        ∃ g : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers,
          g ≠ f ∧ a ∈ g.val ∧ b ∈ g.val ∧
            Frontier.FrontierSupport11.H t f.witness <
              Frontier.FrontierSupport11.H t g.witness := by
    intro a b c ha hb hc hab hbc hac hcross hheight
    let n := DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers b) (centers a)
    let d := Frontier.FrontierSupport11.outward (centers a) (centers b)
    have hn : n ≠ (0, 0) := by
      intro hz
      apply hab
      apply hgp.1
      apply Prod.ext <;>
        dsimp [n, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint] at hz ⊢ <;>
        linarith [congrArg Prod.fst hz, congrArg Prod.snd hz]
    have hd : d ≠ (0, 0) := by
      intro hz
      apply hab
      apply hgp.1
      apply Prod.ext <;>
        dsimp [d, Frontier.FrontierSupport11.outward] at hz ⊢ <;>
        linarith [congrArg Prod.fst hz, congrArg Prod.snd hz]
    have hperp : DiskCovering.N11.Lower.Classification.RadialCapCore.dot n d = 0 := by
      dsimp [n, d, Frontier.FrontierSupport11.outward,
        DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint, DiskCovering.N11.Lower.Classification.RadialCapCore.dot]
      ring
    have hthird : DiskCovering.N11.Lower.Classification.RadialCapCore.dot d
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers c) (centers a)) < 0 := by
      rw [Frontier.FrontierSupport11.outward_third]
      exact neg_lt_zero.mpr hcross
    obtain ⟨q, hqShared, hdot, hqType⟩ :=
      outwardSharedEndpoint11 hab hbc hac hgp f.witness d
        ⟨f.witness_mem hgp.2.1 a ha,
          f.witness_mem hgp.2.1 b hb,
          f.witness_mem hgp.2.1 c hc⟩ hd hperp hthird
    have hpa := f.witness_mem hgp.2.1 a ha
    have hpbCell := f.witness_mem hgp.2.1 b hb
    have hpc := f.witness_mem hgp.2.1 c hc
    have hpEq : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist f.witness (centers a) =
        DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist f.witness (centers b) :=
      le_antisymm (hpa.2 b) (hpbCell.2 a)
    have hqEq : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q (centers a) =
        DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q (centers b) :=
      le_antisymm (hqShared.1.2 b) (hqShared.2.2 a)
    have hpb := (DiskCovering.N11.Lower.Classification.RadialCapCore.equidistance_iff_bisector
      f.witness (centers a) (centers b)).mp hpEq
    have hqb := (DiskCovering.N11.Lower.Classification.RadialCapCore.equidistance_iff_bisector
      q (centers a) (centers b)).mp hqEq
    have hshared : DiskCovering.N11.Lower.Classification.RadialCapCore.dot n
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint q f.witness) = 0 := by
      dsimp [n, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint,
        DiskCovering.N11.Lower.Classification.RadialCapCore.dot] at hpb hqb ⊢
      linarith
    have hheight' := height_increases_along_shared_ray11 hn hperp
      hshared hd hdot hheight
    rcases hqType with hqBoundary | ⟨l, hla, hlb, hlq⟩
    · exact Or.inl ⟨q, hqBoundary, hqShared.1, hqShared.2⟩
    · obtain ⟨g, hrow, hw⟩ :=
        Geometry.UnitDiskVoronoi.triple_voronoi_tie_mem_faces centers
          hgp.2.1 hab (Ne.symm hlb) (Ne.symm hla)
          hqShared.1 hqShared.2 hlq
      have hne : g ≠ f := by
        intro hgf
        have hwEq : f.witness = q := by
          calc
            f.witness = g.witness := congrArg
              (fun x : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers => x.witness)
              hgf.symm
            _ = q := hw
        rw [hwEq] at hheight'
        exact (lt_irrefl _ hheight')
      rw [← hw] at hheight'
      exact Or.inr ⟨g, hne, by rw [hrow]; simp, by rw [hrow]; simp,
        hheight'⟩
  have hcross : DiskCovering.N11.Lower.Classification.RadialCapCore.cross
      (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
      (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers i)) ≠ 0 := by
    intro hz
    have hold := tripleCross_ne_of_GP11 hgp i j k hij hjk hik
    apply hold
    dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.cross, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint] at hz ⊢
    nlinarith
  by_cases hcrossPos : 0 <
      DiskCovering.N11.Lower.Classification.RadialCapCore.cross
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers i))
  · rcases trivalentFace_hasIncreasingNormal11 t (centers i) (centers j)
      (centers k) (hgeneric i j hij) with h0 | h1 | h2
    · exact ⟨i, j, hi, hj, hij,
        hfinish hi hj hk hij hjk hik hcrossPos h0⟩
    · have hcyc : DiskCovering.N11.Lower.Classification.RadialCapCore.cross
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers j))
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers i) (centers j)) =
          DiskCovering.N11.Lower.Classification.RadialCapCore.cross
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers i)) := by
          dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.cross, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint]
          ring
      have hcrossPos' : 0 <
          DiskCovering.N11.Lower.Classification.RadialCapCore.cross
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers j))
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers i) (centers j)) := by
        rw [hcyc]
        exact hcrossPos
      exact ⟨j, k, hj, hk, hjk,
        hfinish hj hk hi hjk hik.symm hij.symm hcrossPos' h1⟩
    · have hcyc : DiskCovering.N11.Lower.Classification.RadialCapCore.cross
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers i) (centers k))
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers k)) =
          DiskCovering.N11.Lower.Classification.RadialCapCore.cross
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers i)) := by
          dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.cross, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint]
          ring
      have hcrossPos' : 0 <
          DiskCovering.N11.Lower.Classification.RadialCapCore.cross
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers i) (centers k))
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers k)) := by
        rw [hcyc]
        exact hcrossPos
      exact ⟨k, i, hk, hi, hik.symm,
        hfinish hk hi hj hik.symm hij hjk.symm hcrossPos' h2⟩
  · have hcrossNeg :
      DiskCovering.N11.Lower.Classification.RadialCapCore.cross
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers i))
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i)) > 0 := by
      have hrel : DiskCovering.N11.Lower.Classification.RadialCapCore.cross
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers i))
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i)) =
          -DiskCovering.N11.Lower.Classification.RadialCapCore.cross
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers i)) := by
        dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.cross, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint]
        ring
      rw [hrel]
      have hneg := lt_of_le_of_ne (le_of_not_gt hcrossPos) hcross
      linarith
    rcases trivalentFace_hasIncreasingNormal11 t (centers i) (centers k)
      (centers j) (hgeneric i k hik) with h0 | h1 | h2
    · exact ⟨i, k, hi, hk, hik,
        hfinish hi hk hj hik hjk.symm hij hcrossNeg h0⟩
    · have hcrossNeg1 : 0 <
          DiskCovering.N11.Lower.Classification.RadialCapCore.cross
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers k))
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers i) (centers k)) := by
        have hrel : DiskCovering.N11.Lower.Classification.RadialCapCore.cross
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers k))
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers i) (centers k)) =
            DiskCovering.N11.Lower.Classification.RadialCapCore.cross
              (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers i))
              (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i)) := by
          dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.cross, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint]
          ring
        rw [hrel]
        exact hcrossNeg
      exact ⟨k, j, hk, hj, hjk.symm,
        hfinish hk hj hi hjk.symm hij.symm hik.symm hcrossNeg1 h1⟩
    · have hcrossNeg2 : 0 <
          DiskCovering.N11.Lower.Classification.RadialCapCore.cross
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers i) (centers j))
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers j)) := by
        have hrel : DiskCovering.N11.Lower.Classification.RadialCapCore.cross
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers i) (centers j))
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers j)) =
            DiskCovering.N11.Lower.Classification.RadialCapCore.cross
              (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers i))
              (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i)) := by
          dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.cross, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint]
          ring
        rw [hrel]
        exact hcrossNeg
      exact ⟨j, i, hj, hi, hij.symm,
        hfinish hj hi hk hij.symm hik hjk hcrossNeg2 h2⟩

/-! ## Geometry exit assembly

The source-level route is now complete:

* `strictCoverRadialPreparation11` keeps all eleven sites and supplies strict
  radial/general-position slack.
* `strictCover_has_boundaryCycle11` constructs the actual circle-owner cycle.
* `exists_surjective_site_map11` supplies the site numbering, and
  `relabeledWeakCensusRodInput11_of_escape` constructs every public field once
  the complete face table has Escape.
* `faceTableEscape11` assigns one generic height to every canonical row and
  discharges the public `Escape` predicate.
* `geometryGoal_of_faceTableEscape11` composes these stages into the original
  public goal, and `geometryGoal` exports the result.

`geometricFace_boundary_or_higher11` supplies the geometric ascent.  The
consumer assigns the same generic height to every canonical row, transports
both incident site labels through `faceRow11_edge_mem_iff11`, and uses
`relabeled_boundary_tie_is_boundary_edge11` for a circle endpoint.  The
canonical row/actual face bijection and this transport are now proved below.
-/

private noncomputable def geometricFaceHeight11
    (centers : Fin 11 → Point) (t : ℝ)
    (row : DiskCovering.N11.Lower.Classification.WeakCensus11.Face) : ℝ :=
  if h : ∃ f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers,
      DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 f = row then
    Frontier.FrontierSupport11.H t (Classical.choose h).witness
  else 0

private theorem geometricFaceHeight11_eq
    {centers : Fin 11 → Point} {t : ℝ}
    {row : DiskCovering.N11.Lower.Classification.WeakCensus11.Face}
    (hrow : row ∈ DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers)
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers)
    (hf : DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 f = row) :
    geometricFaceHeight11 centers t row = Frontier.FrontierSupport11.H t f.witness := by
  have hex : ∃ g : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers,
      DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g = row :=
    (DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff centers row).mp hrow
  have hchoose := Classical.choose_spec hex
  have hfg : Classical.choose hex = f :=
    DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11_injective (hchoose.trans hf.symm)
  simp [geometricFaceHeight11, hex, hfg]

private theorem faceTableEscape11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11}
    (hsurj : Function.Surjective site)
    (hsite : ∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i) :
    ∃ height : DiskCovering.N11.Lower.Classification.WeakCensus11.Face → ℝ,
      DiskCovering.N11.Lower.Classification.WeakCensus11.Escape DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges model.ownerEntrySequence.length)
        (model.relabeledCaseData11 site).faces.toFinset height := by
  classical
  let relabeled : Fin 11 → Point := fun i => centers (site i)
  let B := model.ownerEntrySequence.length
  let anchors : Fin B → Point := fun i => model.normalizedAnchor11 i
  have hgp' : GeneralPosition11 relabeled := by
    exact relabel_generalPosition11 model.general_position
      (site_bijective11 hsurj)
  have hanchors : ∀ b, sqNorm (anchors b) = 1 := by
    intro b
    dsimp [anchors, BoundaryCycle11.normalizedAnchor11]
    exact Geometry.UnitDiskVoronoi.boundaryPoint_sqNorm _
  obtain ⟨t, hcenterGeneric, _⟩ :=
    exists_diagram_height11 hgp' anchors hanchors
  have hgeneric : ∀ i j, i ≠ j →
      Frontier.FrontierSupport11.H t
        (Frontier.FrontierSupport11.outward (relabeled i) (relabeled j)) ≠ 0 := by
    intro i j hij hzero
    apply hcenterGeneric i j hij
    dsimp [Frontier.FrontierSupport11.H, Frontier.FrontierSupport11.outward,
      Frontier.FrontierSupport11.transverse] at hzero ⊢
    linarith
  let height : DiskCovering.N11.Lower.Classification.WeakCensus11.Face → ℝ :=
    geometricFaceHeight11 relabeled t
  refine ⟨height, ?_⟩
  intro row hrowQ
  have hrow : row ∈ DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled := by
    simpa [height, relabeled, BoundaryCycle11.relabeledCaseData11] using hrowQ
  obtain ⟨f, hf⟩ :=
    (DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff relabeled row).mp hrow
  obtain ⟨i, j, hi, hj, hij, hroute⟩ :=
    geometricFace_boundary_or_higher11 hgp' hgeneric f
  have hedge : DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val ∈
      DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet row := by
    rw [← hf]
    exact (faceRow11_edge_mem_iff11 f hij).2 ⟨hi, hj⟩
  refine ⟨DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge i.val j.val, hedge, ?_⟩
  rcases hroute with hboundary | ⟨g, hgf, hiG, hjG, hheight⟩
  · exact Or.inl (relabeled_boundary_tie_is_boundary_edge11
      model hsurj hsite hij hboundary)
  · right
    refine ⟨DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g, ?_, ?_, ?_⟩
    · exact List.mem_toFinset.mpr
        ((DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff relabeled _).mpr
          ⟨g, rfl⟩)
    · exact (faceRow11_edge_mem_iff11 g hij).2 ⟨hiG, hjG⟩
    · have hrowheight := geometricFaceHeight11_eq (t := t) hrow f hf
      have hgmem : DiskCovering.N11.Lower.Classification.GeometryFaces11.faceRow11 g ∈
          DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 relabeled :=
        (DiskCovering.N11.Lower.Classification.GeometryFaces11.mem_canonicalFaceRows11_iff relabeled _).mpr
          ⟨g, rfl⟩
      have gheight := geometricFaceHeight11_eq (t := t) hgmem g rfl
      dsimp [height]
      rw [hrowheight, gheight]
      exact hheight

private def FaceTableEscapeGoal11 : Prop :=
  ∀ {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {site : Fin 11 → Fin 11},
    Function.Surjective site →
    (∀ i : Fin model.ownerEntrySequence.length,
      site (model.boundarySlot11 i) = model.boundarySite i) →
    ∃ height : DiskCovering.N11.Lower.Classification.WeakCensus11.Face → ℝ,
      DiskCovering.N11.Lower.Classification.WeakCensus11.Escape DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
        (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges model.ownerEntrySequence.length)
        (model.relabeledCaseData11 site).faces.toFinset height

private theorem strictCover_has_boundaryCycle11
    {centers : Fin 11 → Point} {r : ℝ}
    (hcover : covers 11 centers r) (hsmall : r < radius) :
    ∃ (ρ : ℝ) (moved : Fin 11 → Point),
      r < ρ ∧ Nonempty (BoundaryCycle11 moved ρ) := by
  obtain ⟨ρ, moved, hrρ, hρradius, hmoved, hwall, hgp⟩ :=
    strictCoverRadialPreparation11 hcover hsmall
  have hρsq : ρ ^ 2 < 1 := by
    nlinarith [hmoved.1, hρradius, radius_lt_half]
  have hnoReturn : ∀ i A C, sqNorm A = 1 → sqNorm C = 1 →
      VoronoiCell moved i A → VoronoiCell moved i C →
      ∀ x, CircularCap A C x → VoronoiCell moved i x := by
    intro i A C hA hC hiA hiC x hx
    exact DiskCovering.N11.Lower.Classification.RadialGPAdapter11.radial_cell_contains_cap hmoved hρsq
      (fun j => (hwall j).le) i hA hC hiA hiC hx
  have hBLower := boundary_cells_card_ge_nine moved hmoved hρradius
  have hBUpper := unitBoundaryCells_card_lt moved hmoved
    (show 2 * ρ < 1 by nlinarith [hρradius, radius_lt_half])
  refine ⟨ρ, moved, hrρ, ?_⟩
  exact boundaryCycle11_exists hmoved hρradius hgp hwall hnoReturn
    hBLower (by omega)

private theorem geometryGoal_of_faceTableEscape11
    (hEscape : FaceTableEscapeGoal11) : DiskCovering.N11.Lower.Classification.WeakCensus11.GeometryGoal := by
  intro centers r hcover hsmall
  obtain ⟨ρ, moved, hrρ, ⟨model⟩⟩ :=
    strictCover_has_boundaryCycle11 hcover hsmall
  obtain ⟨site, hsurj, hsite⟩ := model.exists_surjective_site_map11
  obtain ⟨height, hexit⟩ := hEscape model hsurj hsite
  exact ⟨ρ, hrρ,
    ⟨model.relabeledWeakCensusRodInput11_of_escape hsurj hsite height hexit⟩⟩

theorem geometryGoal : DiskCovering.N11.Lower.Classification.WeakCensus11.GeometryGoal := by
  apply geometryGoal_of_faceTableEscape11
  intro centers ρ model site hsurj hsite
  exact faceTableEscape11 model hsurj hsite

end
end DiskCovering.N11.Lower.Classification.ProofTasks
