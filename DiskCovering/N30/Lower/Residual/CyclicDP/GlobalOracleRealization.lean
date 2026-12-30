module

public import DiskCovering.N30.Lower.Residual.Frontend.RealizationBridge
public import DiskCovering.N30.Lower.Energy.HermitianObstruction
public import DiskCovering.N30.Lower.Energy.SchurRLT
public import DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
import Mathlib.Tactic

@[expose] public section

/-!
Physical K5 realization bridges directly from a prepared radial strict Voronoi
cover `D: RadialStrictVoronoiCover 30 radius` and its canonical physical state
`RealizationBridge.K5PhysicalState.ofCover D` into both K5 obstruction backends
and the full partition-tree discharge:

1. **Dihedral Boundary Transport & Exact Reflection Geometry**:
   Constructs universal `CyclicAngleTransport.Data` witnesses for arbitrary
   cyclic shifts and mirror reflections on `Fin D.B`, proving exact anchor
   polar transport, equal-radius rod bounds, Voronoi half-plane inequalities,
   empty-circle Delaunay cuts, radial caps, and per-face `A0 * D.rho²` area
   bounds.

2. **Combinatorial Triangulation Cancellation & Interior Face Counting**:
   Proves exact signed-area edge cancellation directly from
   `HermitianObstruction.auditPlanarTriangulation = true` for both the outer
   boundary cycle `O` and the shell cycle `S`, and proves the interior face
   bound `|iii| ≤ 2(n - B) - K - 2` directly from `auditPlanarTriangulation`
   and `checkWordMatchesFaces`, discharging `HermitianRealization.area_O_le`
   and `HermitianRealization.area_S_le` with no auxiliary area hypotheses.

3. **Hermitian Obstruction Physical Realization (`k5_physical_hermitian_excluded`)**:
   Transports any `PhysicalK1TriangulationMatch D` through `checkK1FaceIso`
   (handling arbitrary cyclic shift and reflection) to construct a genuine
   `HermitianObstruction.HermitianRealization cert` from
   `K5PhysicalState.ofCover D`, closing both full-cut and ordered-anchor-phase
   (`OHP`) certificates via `HermitianObstruction.hermitian_obstruction_excluded`.

4. **Schur-RLT Physical Realization (`k5_physical_schur_rlt_excluded`)**:
   Constructs a genuine `SchurRLT.SchurRLTRealization cert` directly from
   `K5PhysicalState.ofCover D` for any physical triangulation match (direct or
   via `K1` face isomorphism), closing via `SchurRLT.schur_rlt_excluded`.

5. **Full Partition-Tree Discharge (`partition_tree_with_k5_excluded`)**:
   Combines `Frontend.SkeletonRealization.partition_tree_unified_physical_excluded` with
   `k5_physical_hermitian_excluded` and `k5_physical_schur_rlt_excluded` so
   every active, empty, candidate-triangulation, and K5 leaf of a validated
   partition tree discharges directly on `D`.
-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization

open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface (rho_lt_upperRadius)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_pos face_area_le_A0)
open DiskCovering.N30.Lower.Residual.Frontend.RealizationBridge
  (K5PhysicalState toComplex ofComplex ofComplex_toComplex
   complex_norm_sq_eq complex_dist_sq_eq)
open DiskCovering.N30.Lower.Energy.HermitianObstruction
  (TriFace HermitianCert canonFace edgeCountIn auditPlanarTriangulation
   checkWordMatchesFaces checkK1FaceIso checkHeaderGuard checkHermitianCert
   HermitianRealization hermitian_obstruction_excluded)
open DiskCovering.N30.Lower.Energy.SchurRLT
  (SchurRLTCert checkSchurHeaderGuard checkSchurRLTCert
   SchurRLTRealization schur_rlt_excluded)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (PartitionTree SkelMeta DomainSpec LeafObligation wordInObligation
   validatePartitionTree checkAllEmptyLeaves)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (extractedShellWord PhysicalSkeletonEmbedding PhysicalCandEdgeMatchShifted
   ActiveLeafPhysicalDischarge partition_tree_unified_physical_excluded)
open DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry (next_eq_finRotate)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (cross sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_valid positiveTriangle_positive
   positiveTriangle_vertices directedEdges face_vertices_of_three)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open DiskCovering.Energy.Graph.Exact.ClosedTurnGaps (prefixSum prefix_angle)
open DiskCovering.Energy.Graph.Exact.CyclicAngleTransport
  (anglePrefix Data mask circle reflect sqDist_reflect)
open scoped BigOperators Classical

noncomputable section

/-! ### Section 1: Reflection Geometry, Face Area Bounds & Dihedral Anchor Transport -/

theorem sqNorm_reflect (mirror : Bool) (p : Point) :
    sqNorm (reflect mirror p) = sqNorm p := by
  cases mirror
  · rfl
  · dsimp [reflect, sqNorm]; ring

theorem cross_reflect (mirror : Bool) (p q : Point) :
    cross (reflect mirror p) (reflect mirror q) =
      if mirror then -cross p q else cross p q := by
  cases mirror
  · rfl
  · dsimp [reflect, cross]; ring

theorem orient_eq_sum_cross (a b c : Point) :
    orient a b c = cross a b + cross b c + cross c a := by
  dsimp [orient, cross, vsub]; ring

theorem orient_reflect (mirror : Bool) (a b c : Point) :
    orient (reflect mirror a) (reflect mirror b) (reflect mirror c) =
      if mirror then -orient a b c else orient a b c := by
  cases mirror
  · rfl
  · dsimp [reflect, orient, cross, vsub]; ring

theorem orient_cyclic (a b c : Point) :
    orient b c a = orient a b c := by
  dsimp [orient, cross, vsub]; ring

theorem orient_swap_bc (a b c : Point) :
    orient a c b = -orient a b c := by
  dsimp [orient, cross, vsub]; ring

/-- Every actual Delaunay face of `D` with distinct vertices `a, b, c ∈ f.val`
has unsigned triangle area `|orient (c a) (c b) (c c)| / 2 ≤ A0 * D.rho²`. -/
theorem face_orient_half_le_A0 {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) {a b c : Fin D.m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : a ∈ f.val) (hb : b ∈ f.val) (hc : c ∈ f.val) :
    |orient (D.center a) (D.center b) (D.center c)| / 2 ≤ A0 * D.rho ^ 2 := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid D.normalizedCover f
  have hAB : (t.a, t.b) ≠ (t.b, t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have hAC : (t.a, t.b) ≠ (t.c, t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have hBC : (t.b, t.c) ≠ (t.c, t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  have harea : VoronoiStarArea.area f =
      orient (D.center t.a) (D.center t.b) (D.center t.c) / 2 := by
    change (∑ e ∈ directedEdges t, cross (D.center e.1) (D.center e.2)) / 2 = _
    simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [orient_eq_sum_cross]
    ring
  have hpos : 0 < orient (D.center t.a) (D.center t.b) (D.center t.c) :=
    positiveTriangle_positive D.normalizedCover f
  have hverts : t.vertices = {a, b, c} :=
    (positiveTriangle_vertices f).trans
      (face_vertices_of_three D.normalizedCover f hab hac hbc ha hb hc)
  have hmem (x : Fin D.m) (hx : x ∈ t.vertices) : x = a ∨ x = b ∨ x = c := by
    rw [hverts] at hx; simpa using hx
  have hta := hmem t.a (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have htb := hmem t.b (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have htc := hmem t.c (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have habs_eq : |orient (D.center a) (D.center b) (D.center c)| =
      orient (D.center t.a) (D.center t.b) (D.center t.c) := by
    rcases hta with h1 | h1 | h1 <;> rcases htb with h2 | h2 | h2 <;> rcases htc with h3 | h3 | h3
    all_goals
      try exact absurd (h1.trans h2.symm) ht.1.1
      try exact absurd (h2.trans h3.symm) ht.2.1.1
      try exact absurd (h3.trans h1.symm) ht.2.2.1
    all_goals
      rw [h1, h2, h3] at hpos ⊢
    · exact abs_of_pos hpos
    · have heq : orient (D.center a) (D.center c) (D.center b) =
          -orient (D.center a) (D.center b) (D.center c) := by
        dsimp [orient, cross, vsub]; ring
      rw [heq] at hpos ⊢
      exact abs_of_neg (by linarith)
    · have heq : orient (D.center b) (D.center a) (D.center c) =
          -orient (D.center a) (D.center b) (D.center c) := by
        dsimp [orient, cross, vsub]; ring
      rw [heq] at hpos ⊢
      exact abs_of_neg (by linarith)
    · have heq : orient (D.center b) (D.center c) (D.center a) =
          orient (D.center a) (D.center b) (D.center c) := by
        dsimp [orient, cross, vsub]; ring
      rw [heq] at hpos ⊢
      exact abs_of_pos hpos
    · have heq : orient (D.center c) (D.center a) (D.center b) =
          orient (D.center a) (D.center b) (D.center c) := by
        dsimp [orient, cross, vsub]; ring
      rw [heq] at hpos ⊢
      exact abs_of_pos hpos
    · have heq : orient (D.center c) (D.center b) (D.center a) =
          -orient (D.center a) (D.center b) (D.center c) := by
        dsimp [orient, cross, vsub]; ring
      rw [heq] at hpos ⊢
      exact abs_of_neg (by linarith)
  rw [habs_eq, ← harea]
  exact face_area_le_A0 D.normalizedCover f

/-- Strict positivity `0 < D.rho` directly from the positive boundary arc span
and `arc_le_arcsin_of_le` (avoiding auxiliary lower-bound tables). -/
theorem cover_rho_pos {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : 0 < D.rho := by
  let k0 : Fin D.B := ⟨0, D.boundary.count_pos⟩
  have hpos : 0 < DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D k0 :=
    DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_pos D k0
  have hle : DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D k0 ≤
      Real.arcsin D.rho / Real.pi :=
    DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_le_arcsin_of_le D le_rfl k0
  have hasin : 0 < Real.arcsin D.rho :=
    (div_pos_iff_of_pos_right Real.pi_pos).mp (lt_of_lt_of_le hpos hle)
  by_contra hle0
  push Not at hle0
  have h0 : Real.arcsin D.rho ≤ 0 := by
    simpa [Real.arcsin_zero] using Real.arcsin_le_arcsin hle0
  linarith

/-- Tight `D.rho`-scale radian gap bound for `K5PhysicalState.ofCover D`:
every anchor gap is at most `2 * Real.arcsin D.rho`. -/
theorem gapRad_le_two_arcsin_rho (D : RadialStrictVoronoiCover 30 radius) (k : Fin D.B) :
    (K5PhysicalState.ofCover D).gapRad k ≤ 2 * Real.arcsin D.rho := by
  change 2 * Real.pi * DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D (D.boundary.next k) ≤
    2 * Real.arcsin D.rho
  have harc := DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_le_arcsin_of_le D
    le_rfl (D.boundary.next k)
  have hmul := mul_le_mul_of_nonneg_left harc (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have heq : 2 * Real.pi * (Real.arcsin D.rho / Real.pi) = 2 * Real.arcsin D.rho := by
    field_simp [Real.pi_ne_zero]
  linarith

/-- Boundary-owner index map on `Fin B` for cyclic shift `shift` and reflection `mirror`. -/
def dihedralOwnerIdx (B : Nat) (hB : 0 < B) (shift : Nat) (mirror : Bool) (j : Fin B) : Fin B :=
  if mirror then ⟨(shift % B + B - j.val) % B, Nat.mod_lt _ hB⟩
  else ⟨(j.val + shift) % B, Nat.mod_lt _ hB⟩

/-- Universal `CyclicAngleTransport.Data B` transporting unit boundary anchors
and radian gaps under arbitrary cyclic shift `shift` and reflection `mirror`. -/
def dihedralTransportData (B : Nat) (hB : 0 < B) (shift : Nat) (mirror : Bool) : Data B :=
  if mirror then
    let p0 := (shift % B + B - 1) % B
    { reverse := true
      anchor := fun j => ⟨(p0 + B - j.val) % B, Nat.mod_lt _ hB⟩
      gap := fun j => ⟨(p0 + 2 * B - 1 - j.val) % B, Nat.mod_lt _ hB⟩
      inverseGap := fun k => ⟨(p0 + 2 * B - 1 - k.val) % B, Nat.mod_lt _ hB⟩
      base := ⟨p0, Nat.mod_lt _ hB⟩
      period := fun i => if i.val ≤ p0 then 0 else 1 }
  else
    let s0 := shift % B
    { reverse := false
      anchor := fun j => ⟨(j.val + s0) % B, Nat.mod_lt _ hB⟩
      gap := fun j => ⟨(j.val + s0) % B, Nat.mod_lt _ hB⟩
      inverseGap := fun k => ⟨(k.val + B - s0) % B, Nat.mod_lt _ hB⟩
      base := ⟨s0, Nat.mod_lt _ hB⟩
      period := fun i => if i.val + s0 < B then 0 else 1 }

@[simp] theorem dihedralTransportData_reverse (B : Nat) (hB : 0 < B)
    (shift : Nat) (mirror : Bool) :
    (dihedralTransportData B hB shift mirror).reverse = mirror := by
  cases mirror <;> rfl

theorem mod_add_cancel {B a b c : Nat} (ha : a < B) (hb : b < B)
    (heq : (a + c) % B = (b + c) % B) : a = b := by
  have hB : 0 < B := by omega
  set r := c % B
  have hr : r < B := Nat.mod_lt c hB
  have h1 : (a + r) % B = (b + r) % B := by
    have hL : (a + r) % B = (a + c) % B := by
      dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hR : (b + r) % B = (b + c) % B := by
      dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hL, hR, heq]
  have hred : ∀ x : Nat, x < B → (x + r) % B = if x + r < B then x + r else x + r - B := by
    intro x hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · calc
        (x + r) % B = ((x + r - B) + B) % B := by congr 1; omega
        _ = (x + r - B) % B := Nat.add_mod_right _ _
        _ = x + r - B := Nat.mod_eq_of_lt (by omega)
  rw [hred a ha, hred b hb] at h1
  split_ifs at h1 <;> omega

/-- Every `dihedralTransportData B hB shift mirror` is unconditionally `Valid`. -/
theorem dihedralTransportData_valid (B : Nat) (hB : 0 < B) (shift : Nat) (mirror : Bool) :
    (dihedralTransportData B hB shift mirror).Valid := by
  cases mirror
  · set s0 := shift % B
    have hs0 : s0 < B := Nat.mod_lt shift hB
    refine ⟨fun i => ?_, fun i => ?_, fun i k => ?_⟩
    · apply Fin.ext
      change ((i.val + s0) % B + B - s0) % B = i.val
      by_cases h1 : i.val + s0 < B
      · rw [Nat.mod_eq_of_lt h1, show i.val + s0 + B - s0 = i.val + B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      · have hmod : (i.val + s0) % B = i.val + s0 - B := by
          calc
            (i.val + s0) % B = ((i.val + s0 - B) + B) % B := by congr 1; omega
            _ = (i.val + s0 - B) % B := Nat.add_mod_right _ _
            _ = i.val + s0 - B := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        calc
          (i.val + s0 - B + B - s0) % B = i.val % B := by congr 1; omega
          _ = i.val := Nat.mod_eq_of_lt i.isLt
    · apply Fin.ext
      change ((i.val + B - s0) % B + s0) % B = i.val
      by_cases h1 : s0 ≤ i.val
      · have hmod : (i.val + B - s0) % B = i.val - s0 := by
          calc
            (i.val + B - s0) % B = ((i.val - s0) + B) % B := by congr 1; omega
            _ = (i.val - s0) % B := Nat.add_mod_right _ _
            _ = i.val - s0 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        calc
          (i.val - s0 + s0) % B = i.val % B := by congr 1; omega
          _ = i.val := Nat.mod_eq_of_lt i.isLt
      · have hmod : (i.val + B - s0) % B = i.val + B - s0 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        calc
          (i.val + B - s0 + s0) % B = (i.val + B) % B := by congr 1; omega
          _ = i.val % B := Nat.add_mod_right _ _
          _ = i.val := Nat.mod_eq_of_lt i.isLt
    · dsimp only [dihedralTransportData, Data.sign, mask]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      change (if (k.val + B - s0) % B < i.val then (1 : ℚ) else 0) =
        ((if k.val < (i.val + s0) % B then 1 else 0) - (if k.val < s0 then 1 else 0)) +
          (Int.cast (if i.val + s0 < B then (0 : ℤ) else (1 : ℤ)) : ℚ)
      have hinv : (k.val + B - s0) % B = if s0 ≤ k.val then k.val - s0 else k.val + B - s0 := by
        split_ifs with hk
        · calc
            (k.val + B - s0) % B = ((k.val - s0) + B) % B := by congr 1; omega
            _ = (k.val - s0) % B := Nat.add_mod_right _ _
            _ = k.val - s0 := Nat.mod_eq_of_lt (by omega)
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hinv]
      by_cases hi : i.val + s0 < B
      · have hanc : (i.val + s0) % B = i.val + s0 := Nat.mod_eq_of_lt hi
        rw [hanc]
        simp only [hi, ↓reduceIte, Int.cast_zero, add_zero]
        split_ifs <;> first | omega | norm_num
      · have hanc : (i.val + s0) % B = i.val + s0 - B := by
          calc
            (i.val + s0) % B = ((i.val + s0 - B) + B) % B := by congr 1; omega
            _ = (i.val + s0 - B) % B := Nat.add_mod_right _ _
            _ = i.val + s0 - B := Nat.mod_eq_of_lt (by omega)
        rw [hanc]
        simp only [hi, ↓reduceIte, Int.cast_one]
        split_ifs <;> first | omega | norm_num
  · set p0 := (shift % B + B - 1) % B
    have hp0 : p0 < B := Nat.mod_lt _ hB
    have hinv_eval (x : Fin B) :
        (p0 + 2 * B - 1 - x.val) % B =
          if x.val < p0 then p0 - 1 - x.val else p0 + B - 1 - x.val := by
      split_ifs with hx
      · calc
          (p0 + 2 * B - 1 - x.val) % B = ((p0 - 1 - x.val) + B * 2) % B := by congr 1; omega
          _ = (p0 - 1 - x.val) % B := Nat.add_mul_mod_self_left _ _ _
          _ = p0 - 1 - x.val := Nat.mod_eq_of_lt (by omega)
      · calc
          (p0 + 2 * B - 1 - x.val) % B = ((p0 + B - 1 - x.val) + B) % B := by congr 1; omega
          _ = (p0 + B - 1 - x.val) % B := Nat.add_mod_right _ _
          _ = p0 + B - 1 - x.val := Nat.mod_eq_of_lt (by omega)
    have hinv_invol (x : Fin B) :
        (p0 + 2 * B - 1 - (p0 + 2 * B - 1 - x.val) % B) % B = x.val := by
      rw [hinv_eval x]
      split_ifs with hx
      · calc
          (p0 + 2 * B - 1 - (p0 - 1 - x.val)) % B = (x.val + B * 2) % B := by congr 1; omega
          _ = x.val % B := Nat.add_mul_mod_self_left _ _ _
          _ = x.val := Nat.mod_eq_of_lt x.isLt
      · calc
          (p0 + 2 * B - 1 - (p0 + B - 1 - x.val)) % B = (x.val + B) % B := by congr 1; omega
          _ = x.val % B := Nat.add_mod_right _ _
          _ = x.val := Nat.mod_eq_of_lt x.isLt
    refine ⟨fun i => Fin.ext (hinv_invol i), fun i => Fin.ext (hinv_invol i), fun i k => ?_⟩
    dsimp only [dihedralTransportData, Data.sign, mask]
    simp only [↓reduceIte, neg_one_mul]
    change (if (p0 + 2 * B - 1 - k.val) % B < i.val then (1 : ℚ) else 0) =
      -((if k.val < (p0 + B - i.val) % B then 1 else 0) - (if k.val < p0 then 1 else 0)) +
        (Int.cast (if i.val ≤ p0 then (0 : ℤ) else (1 : ℤ)) : ℚ)
    rw [hinv_eval k]
    by_cases hi : i.val ≤ p0
    · have hanc : (p0 + B - i.val) % B = p0 - i.val := by
        calc
          (p0 + B - i.val) % B = ((p0 - i.val) + B) % B := by congr 1; omega
          _ = (p0 - i.val) % B := Nat.add_mod_right _ _
          _ = p0 - i.val := Nat.mod_eq_of_lt (by omega)
      rw [hanc]
      simp only [hi, ↓reduceIte, Int.cast_zero, add_zero]
      split_ifs <;> first | omega | norm_num
    · have hanc : (p0 + B - i.val) % B = p0 + B - i.val := Nat.mod_eq_of_lt (by omega)
      rw [hanc]
      simp only [hi, ↓reduceIte, Int.cast_one]
      split_ifs <;> first | omega | norm_num

/-- Exact anchor-to-owner incidence under `dihedralTransportData` for `mirror = false`:
anchor `j` is at `ownerIdx j`, and its CCW successor `next (anchor j)` is `ownerIdx ((j + 1) % B)`. -/
theorem dihedral_anchor_incidence_false {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (shift : Nat) (j : Fin D.B) :
    let d := dihedralTransportData D.B D.boundary.count_pos shift false
    d.anchor j = dihedralOwnerIdx D.B D.boundary.count_pos shift false j ∧
    D.boundary.next (d.anchor j) =
      dihedralOwnerIdx D.B D.boundary.count_pos shift false
        ⟨(j.val + 1) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩ := by
  constructor
  · apply Fin.ext
    dsimp [dihedralTransportData, dihedralOwnerIdx]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  · rw [next_eq_finRotate D.boundary]
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    dsimp [dihedralTransportData, dihedralOwnerIdx]
    have h1 : ((j.val + shift % D.B) % D.B + 1) % D.B = (j.val + 1 + shift) % D.B := by
      rw [Nat.mod_add_mod, show j.val + shift % D.B + 1 = j.val + 1 + shift % D.B by omega,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : ((j.val + 1) % D.B + shift) % D.B = (j.val + 1 + shift) % D.B := by
      rw [Nat.mod_add_mod]
    exact h1.trans h2.symm

/-- Exact anchor-to-owner incidence under `dihedralTransportData` for `mirror = true`:
anchor `j` is at `ownerIdx ((j + 1) % B)`, and its CCW successor `next (anchor j)` is `ownerIdx j`. -/
theorem dihedral_anchor_incidence_true {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (shift : Nat) (j : Fin D.B) :
    let d := dihedralTransportData D.B D.boundary.count_pos shift true
    d.anchor j =
      dihedralOwnerIdx D.B D.boundary.count_pos shift true
        ⟨(j.val + 1) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩ ∧
    D.boundary.next (d.anchor j) =
      dihedralOwnerIdx D.B D.boundary.count_pos shift true j := by
  have hB : 0 < D.B := D.boundary.count_pos
  set s0 := shift % D.B
  set p0 := (s0 + D.B - 1) % D.B
  have hs0 : s0 < D.B := Nat.mod_lt shift hB
  have hp0 : p0 < D.B := Nat.mod_lt _ hB
  have hp0_plus1 : (p0 + 1) % D.B = s0 := by
    dsimp [p0]
    rw [Nat.mod_add_mod, show s0 + D.B - 1 + 1 = s0 + D.B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hs0]
  have h2 : D.boundary.next ((dihedralTransportData D.B hB shift true).anchor j) =
      dihedralOwnerIdx D.B hB shift true j := by
    rw [next_eq_finRotate D.boundary]
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    dsimp [dihedralTransportData, dihedralOwnerIdx]
    apply mod_add_cancel (Nat.mod_lt _ hB) (Nat.mod_lt _ hB) (c := j.val)
    have hL : (((p0 + D.B - j.val) % D.B + 1) % D.B + j.val) % D.B = s0 := by
      rw [Nat.mod_add_mod,
        show (p0 + D.B - j.val) % D.B + 1 + j.val = (p0 + D.B - j.val) % D.B + (1 + j.val) by omega,
        Nat.mod_add_mod,
        show p0 + D.B - j.val + (1 + j.val) = (p0 + 1) + D.B by omega,
        Nat.add_mod_right, hp0_plus1]
    have hR : ((s0 + D.B - j.val) % D.B + j.val) % D.B = s0 := by
      rw [Nat.mod_add_mod, show s0 + D.B - j.val + j.val = s0 + D.B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hs0]
    exact hL.trans hR.symm
  refine ⟨?_, h2⟩
  apply Fin.ext
  dsimp [dihedralTransportData, dihedralOwnerIdx]
  apply mod_add_cancel (Nat.mod_lt _ hB) (Nat.mod_lt _ hB) (c := (j.val + 1) % D.B)
  have hL : ((p0 + D.B - j.val) % D.B + (j.val + 1) % D.B) % D.B = s0 := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
      show p0 + D.B - j.val + (j.val + 1) = (p0 + 1) + D.B by omega,
      Nat.add_mod_right, hp0_plus1]
  have hR : ((s0 + D.B - (j.val + 1) % D.B) % D.B + (j.val + 1) % D.B) % D.B = s0 := by
    have hm := Nat.mod_lt (j.val + 1) hB
    rw [Nat.mod_add_mod, show s0 + D.B - (j.val + 1) % D.B + (j.val + 1) % D.B = s0 + D.B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hs0]
  exact hL.trans hR.symm

/-! ### Section 2: Combinatorial Triangulation Edge Cancellation & Interior Face Count -/

/-- The list of all directed triangle edges `[(u, v), (v, w), (w, u)]` across `L`. -/
def triDirectedEdges (L : List TriFace) : List (Nat × Nat) :=
  L.flatMap fun (u, v, w) => [(u, v), (v, w), (w, u)]

private theorem edgeCountIn_foldl_add (L : List TriFace) (u v : Nat) (acc : Nat) :
    L.foldl (fun a f =>
      let (x, y, z) := f
      a + (if x == u && y == v then 1 else 0) +
        (if y == u && z == v then 1 else 0) +
        (if z == u && x == v then 1 else 0)) acc =
    acc + (triDirectedEdges L).count (u, v) := by
  induction L generalizing acc with
  | nil => simp [triDirectedEdges]
  | cons f rest ih =>
    rcases f with ⟨x, y, z⟩
    simp only [List.foldl_cons, triDirectedEdges, List.flatMap_cons, List.count_append,
      List.count_cons, List.count_nil, ih]
    have h1 : (if ((x, y) == (u, v)) = true then 1 else 0) =
        (if (x == u && y == v) = true then 1 else 0) := by
      by_cases hx : x = u <;> by_cases hy : y = v <;> simp [hx, hy]
    have h2 : (if ((y, z) == (u, v)) = true then 1 else 0) =
        (if (y == u && z == v) = true then 1 else 0) := by
      by_cases hy : y = u <;> by_cases hz : z = v <;> simp [hy, hz]
    have h3 : (if ((z, x) == (u, v)) = true then 1 else 0) =
        (if (z == u && x == v) = true then 1 else 0) := by
      by_cases hz : z = u <;> by_cases hx : x = v <;> simp [hz, hx]
    simp only [beq_iff_eq, Prod.mk.injEq] at h1 h2 h3 ⊢
    omega

theorem edgeCountIn_eq_count (L : List TriFace) (u v : Nat) :
    edgeCountIn L u v = (triDirectedEdges L).count (u, v) := by
  unfold edgeCountIn
  simpa using edgeCountIn_foldl_add L u v 0

private theorem list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (f : α → ℝ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1), ih hnd.2]

private theorem triFaces_cross_sum_eq_allEdges (M : List TriFace) (p : Nat → Point) :
    (M.map fun (u, v, w) => cross (p u) (p v) + cross (p v) (p w) + cross (p w) (p u)).sum =
      ((triDirectedEdges M).map fun e => cross (p e.1) (p e.2)).sum := by
  induction M with
  | nil => simp [triDirectedEdges]
  | cons f rest ih =>
    rcases f with ⟨u, v, w⟩
    simp only [triDirectedEdges, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero] at ih ⊢
    linarith

/-- Exact signed-area edge cancellation over any face list `L` whose directed
edges appear once on the boundary list `bnd` (reverse `0` times) and in
opposite pairs (`1` forward, `1` reverse) everywhere else. -/
theorem triFaces_cross_sum_eq_boundary (L : List TriFace) (bnd : List (Nat × Nat))
    (p : Nat → Point) (hBndNodup : bnd.Nodup)
    (hBndIn : ∀ e ∈ bnd, edgeCountIn L e.1 e.2 = 1 ∧ edgeCountIn L e.2 e.1 = 0)
    (hFaceEdge : ∀ f ∈ L, ∀ e ∈ [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)],
      if e ∈ bnd then edgeCountIn L e.1 e.2 = 1 ∧ edgeCountIn L e.2 e.1 = 0
      else edgeCountIn L e.1 e.2 = 1 ∧ edgeCountIn L e.2 e.1 = 1) :
    (L.map fun (u, v, w) => cross (p u) (p v) + cross (p v) (p w) + cross (p w) (p u)).sum =
      (bnd.map fun e => cross (p e.1) (p e.2)).sum := by
  let allE := triDirectedEdges L
  have hCountOne : ∀ e ∈ allE, allE.count e = 1 := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨f, hf, hef⟩
    have hfe := hFaceEdge f hf e hef
    rw [edgeCountIn_eq_count] at hfe
    split_ifs at hfe
    · exact hfe.1
    · exact hfe.1
  have hNodup : allE.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro e
    by_cases he : e ∈ allE
    · exact (hCountOne e he).le
    · rw [List.count_eq_zero.mpr he]; exact Nat.zero_le 1
  rw [triFaces_cross_sum_eq_allEdges L p, list_sum_map_eq_finset_sum allE hNodup,
    list_sum_map_eq_finset_sum bnd hBndNodup]
  let T := allE.toFinset
  let I := T.filter fun e => e.swap ∈ T
  let Bd := T.filter fun e => e.swap ∉ T
  have hSplit : (∑ e ∈ I, cross (p e.1) (p e.2)) + (∑ e ∈ Bd, cross (p e.1) (p e.2)) =
      ∑ e ∈ T, cross (p e.1) (p e.2) :=
    Finset.sum_filter_add_sum_filter_not T (fun e => e.swap ∈ T) (fun e => cross (p e.1) (p e.2))
  have hI0 : (∑ e ∈ I, cross (p e.1) (p e.2)) = 0 := by
    apply Finset.sum_involution (fun e _ => e.swap)
    · intro e _; dsimp [cross]; ring
    · intro e _ hnz hfix
      apply hnz
      have h1 : e.1 = e.2 := congrArg Prod.fst hfix.symm
      dsimp [cross]; rw [h1]; ring
    · intro e _; exact Prod.swap_swap e
    · intro e he
      have hm := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hm.2, by simpa only [Prod.swap_swap] using hm.1⟩
  have hBdEq : Bd = bnd.toFinset := by
    ext e
    simp only [Bd, T, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨heAll, hnswap⟩
      rcases List.mem_flatMap.mp heAll with ⟨f, hf, hef⟩
      have hfe := hFaceEdge f hf e hef
      by_contra hnbnd
      simp only [hnbnd, ↓reduceIte] at hfe
      have hpos : 0 < allE.count e.swap := by
        have h2 := hfe.2
        rw [edgeCountIn_eq_count] at h2
        change allE.count e.swap = 1 at h2
        omega
      exact hnswap (List.count_pos_iff.mp hpos)
    · intro hb
      have hbi := hBndIn e hb
      rw [edgeCountIn_eq_count, edgeCountIn_eq_count] at hbi
      have h1 : allE.count e = 1 := hbi.1
      have h2 : allE.count e.swap = 0 := hbi.2
      refine ⟨List.count_pos_iff.mp (by omega), fun hsw => ?_⟩
      have hc := hCountOne e.swap hsw
      omega
  rw [← hSplit, hI0, zero_add, hBdEq]

/-- Boundary-vertex multiplicity `oCnt ∈ {0, 1, 2, 3}` of a face `(u, v, w)`. -/
private def faceOCnt (B : Nat) (f : TriFace) : Nat :=
  (if f.1 < B then 1 else 0) + (if f.2.1 < B then 1 else 0) + (if f.2.2 < B then 1 else 0)

/-- Unique `(≥ B, ≥ B)` directed edge of a face with `oCnt = 1`. -/
private def ssoIntEdge (B : Nat) (f : TriFace) : Nat × Nat :=
  if f.1 < B then (f.2.1, f.2.2)
  else if f.2.1 < B then (f.2.2, f.1)
  else (f.1, f.2.1)

private theorem mem_tri_edges_ssoIntEdge {B : Nat} {f : TriFace} {u v : Nat}
    (hoc : faceOCnt B f = 1) (hu : B ≤ u) (hv : B ≤ v)
    (he : (u, v) ∈ [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]) :
    ssoIntEdge B f = (u, v) := by
  rcases f with ⟨a, b, c⟩
  unfold faceOCnt at hoc
  unfold ssoIntEdge
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    dsimp only at hoc ⊢ <;>
    split_ifs at hoc ⊢ <;> first | rfl | omega

/-- Exact interior face count bound directly from `auditPlanarTriangulation`
and `checkWordMatchesFaces`: the `III` subcomplex contains at most
`2 * (n - B) - K - 2` faces. -/
theorem audit_iii_length_le {n B K : Nat} {word : Array Nat} {faces : Array TriFace}
    (haudit : auditPlanarTriangulation n B K faces = true)
    (hword : checkWordMatchesFaces B K word faces = true) :
    (faces.toList.filter fun (u, v, w) => B ≤ u && B ≤ v && B ≤ w).length ≤
      2 * (n - B) - K - 2 := by
  set fl := faces.toList
  set iii := fl.filter fun (u, v, w) => B ≤ u && B ≤ v && B ≤ w
  set sso := fl.filter fun f => decide (faceOCnt B f = 1)
  set soo := fl.filter fun f => decide (faceOCnt B f = 2)
  unfold auditPlanarTriangulation at haudit
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at haudit
  rcases haudit with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hB3, hBn⟩, hK3⟩, hKn⟩, hFsz⟩, _⟩, _⟩, hFlEdges⟩, hShBnd⟩, _⟩
  have hFlLen : fl.length = 2 * n - B - 2 := by simpa [fl] using hFsz
  -- 1. Disjointness of `iii`, `sso`, `soo` inside `fl`: `|iii| + |sso| + |soo| ≤ |fl|`
  have hPart : iii.length + sso.length + soo.length ≤ fl.length := by
    suffices ∀ L : List TriFace,
        (L.filter fun f => decide (B ≤ f.1) && decide (B ≤ f.2.1) && decide (B ≤ f.2.2)).length +
        (L.filter fun f => decide (faceOCnt B f = 1)).length +
        (L.filter fun f => decide (faceOCnt B f = 2)).length ≤ L.length by
      simpa [iii, sso, soo] using this fl
    intro L
    induction L with
    | nil => simp
    | cons f rest ih =>
      rcases f with ⟨u, v, w⟩
      have h012 : ¬ ((B ≤ u ∧ B ≤ v ∧ B ≤ w) ∧ faceOCnt B (u, v, w) = 1) ∧
          ¬ ((B ≤ u ∧ B ≤ v ∧ B ≤ w) ∧ faceOCnt B (u, v, w) = 2) ∧
          ¬ (faceOCnt B (u, v, w) = 1 ∧ faceOCnt B (u, v, w) = 2) := by
        unfold faceOCnt
        dsimp only
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨⟨hu, hv, hw⟩, hoc⟩; split_ifs at hoc <;> omega
        · rintro ⟨⟨hu, hv, hw⟩, hoc⟩; split_ifs at hoc <;> omega
        · rintro ⟨h1, h2⟩; omega
      simp only [List.filter_cons, List.length_cons]
      by_cases c0 : (decide (B ≤ u) && decide (B ≤ v) && decide (B ≤ w)) = true
      · have h0P : B ≤ u ∧ B ≤ v ∧ B ≤ w := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c0
          exact ⟨c0.1.1, c0.1.2, c0.2⟩
        have c1 : decide (faceOCnt B (u, v, w) = 1) = false :=
          decide_eq_false fun h => h012.1 ⟨h0P, h⟩
        have c2 : decide (faceOCnt B (u, v, w) = 2) = false :=
          decide_eq_false fun h => h012.2.1 ⟨h0P, h⟩
        rw [ite_eq_left c0, ite_eq_right (by simp [c1]), ite_eq_right (by simp [c2]), List.length_cons]
        omega
      · by_cases c1 : decide (faceOCnt B (u, v, w) = 1) = true
        · have c2 : decide (faceOCnt B (u, v, w) = 2) = false :=
            decide_eq_false fun h => h012.2.2 ⟨of_decide_eq_true c1, h⟩
          rw [ite_eq_right c0, ite_eq_left c1, ite_eq_right (by simp [c2]), List.length_cons]
          omega
        · by_cases c2 : decide (faceOCnt B (u, v, w) = 2) = true
          · rw [ite_eq_right c0, ite_eq_right c1, ite_eq_left c2, List.length_cons]
            omega
          · rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2]
            omega
  -- 2. Prove `K ≤ sso.length` by injecting `i: Fin K ↦ (B + (i + 1) % K, B + i)` into `sso.map (ssoIntEdge B)`
  have hK_le_sso : K ≤ sso.length := by
    let targets : Finset (Nat × Nat) :=
      (Finset.univ : Finset (Fin K)).image fun i => (B + (i.val + 1) % K, B + i.val)
    have hCardT : targets.card = K := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij
        have hsnd : B + i.val = B + j.val := congrArg Prod.snd hij
        exact Fin.ext (by omega)
    have hSub : targets ⊆ (sso.map (ssoIntEdge B)).toFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      rw [List.mem_toFinset, List.mem_map]
      have hsh : edgeCountIn iii (B + i.val) (B + (i.val + 1) % K) = 1 ∧
          edgeCountIn iii (B + (i.val + 1) % K) (B + i.val) = 0 := hShBnd i.val i.isLt
      have hu_in_iii : 0 < (triDirectedEdges iii).count (B + i.val, B + (i.val + 1) % K) := by
        rw [← edgeCountIn_eq_count]; omega
      rcases List.mem_flatMap.mp (List.count_pos_iff.mp hu_in_iii) with ⟨f0, hf0_iii, he0⟩
      have hf0_fl : f0 ∈ fl := (List.mem_filter.mp hf0_iii).1
      have hfl_e := hFlEdges f0 hf0_fl (B + i.val, B + (i.val + 1) % K) he0
      have hnotBnd : ¬ (B + i.val < B ∧ B + (i.val + 1) % K = (B + i.val + 1) % B) := by omega
      simp only [hnotBnd, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hfl_e
      have hrev_cnt : edgeCountIn fl (B + (i.val + 1) % K) (B + i.val) = 1 := hfl_e.2
      have hrev_in_fl : 0 < (triDirectedEdges fl).count (B + (i.val + 1) % K, B + i.val) := by
        rw [← edgeCountIn_eq_count]; omega
      rcases List.mem_flatMap.mp (List.count_pos_iff.mp hrev_in_fl) with ⟨g, hg_fl, hge⟩
      have hg_not_iii : g ∉ iii := by
        intro hgiii
        have hpos : 0 < (triDirectedEdges iii).count (B + (i.val + 1) % K, B + i.val) :=
          List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨g, hgiii, hge⟩)
        rw [← edgeCountIn_eq_count] at hpos
        omega
      have hg_oc : faceOCnt B g = 1 := by
        rcases g with ⟨a, b, c⟩
        have hnotAll : ¬ (B ≤ a ∧ B ≤ b ∧ B ≤ c) := by
          intro h
          exact hg_not_iii (List.mem_filter.mpr ⟨hg_fl, by simp [h.1, h.2.1, h.2.2]⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hge
        unfold faceOCnt
        rcases hge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          dsimp only at hnotAll ⊢ <;> split_ifs <;> omega
      refine ⟨g, List.mem_filter.mpr ⟨hg_fl, decide_eq_true hg_oc⟩, ?_⟩
      exact mem_tri_edges_ssoIntEdge hg_oc (by omega) (by omega) hge
    calc
      K = targets.card := hCardT.symm
      _ ≤ (sso.map (ssoIntEdge B)).toFinset.card := Finset.card_le_card hSub
      _ ≤ (sso.map (ssoIntEdge B)).length := List.toFinset_card_le _
      _ = sso.length := List.length_map _
  -- 3. Prove `B ≤ soo.length` directly from `checkWordMatchesFaces`
  have hB_le_soo : B ≤ soo.length := by
    unfold checkWordMatchesFaces at hword
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hword
    rcases hword with ⟨⟨hWsz, hWsum⟩, hWcnt⟩
    have hfold_eq : ∀ (k : Nat) (L : List TriFace) (acc : Nat),
        L.foldl (fun a (u, v, w) =>
          let oCnt := (if u < B then 1 else 0) + (if v < B then 1 else 0) + (if w < B then 1 else 0)
          if oCnt == 2 && (u == B + k || v == B + k || w == B + k) then a + 1 else a) acc =
        acc + (L.map fun f =>
          if faceOCnt B f == 2 && (f.1 == B + k || f.2.1 == B + k || f.2.2 == B + k) then 1 else 0).sum := by
      intro k L
      induction L with
      | nil => intro acc; simp
      | cons f rest ih =>
        intro acc
        rcases f with ⟨u, v, w⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, faceOCnt]
        split_ifs <;> omega
    have hB_sum : B = ∑ k : Fin K,
        (fl.map fun f =>
          if faceOCnt B f == 2 && (f.1 == B + k.val || f.2.1 == B + k.val || f.2.2 == B + k.val)
          then 1 else 0).sum := by
      have hlist : word.toList.sum = ∑ k : Fin K, word.getD k.val 0 := by
        rw [Fin.sum_univ_def]
        congr 1
        apply List.ext_getElem (by simp [hWsz])
        intro i hi1 hi2
        have hilt : i < word.size := by simpa [hWsz] using hi1
        simp [Array.getD, hilt]
      calc
        B = word.toList.sum := hWsum.symm
        _ = ∑ k : Fin K, word.getD k.val 0 := hlist
        _ = ∑ k : Fin K, (fl.map fun f =>
              if faceOCnt B f == 2 && (f.1 == B + k.val || f.2.1 == B + k.val || f.2.2 == B + k.val)
              then 1 else 0).sum := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk := (hWcnt k.val k.isLt).symm
          rw [hk]
          simpa [fl] using hfold_eq k.val fl 0
    have hSwap : ∀ (L : List TriFace),
        (∑ k : Fin K, (L.map fun f =>
          if faceOCnt B f == 2 && (f.1 == B + k.val || f.2.1 == B + k.val || f.2.2 == B + k.val)
          then 1 else 0).sum) ≤ (L.filter fun f => decide (faceOCnt B f = 2)).length := by
      intro L
      induction L with
      | nil => simp
      | cons f rest ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.filter_cons]
        have hOne : (∑ k : Fin K,
            if faceOCnt B f == 2 && (f.1 == B + k.val || f.2.1 == B + k.val || f.2.2 == B + k.val)
            then 1 else 0) ≤ if decide (faceOCnt B f = 2) = true then 1 else 0 := by
          by_cases h2 : faceOCnt B f = 2
          · simp only [h2, decide_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
            have hAtMost : ∀ k1 k2 : Fin K,
                (f.1 == B + k1.val || f.2.1 == B + k1.val || f.2.2 == B + k1.val) = true →
                (f.1 == B + k2.val || f.2.1 == B + k2.val || f.2.2 == B + k2.val) = true →
                k1 = k2 := by
              intro k1 k2 hm1 hm2
              rcases f with ⟨u, v, w⟩
              unfold faceOCnt at h2
              dsimp only at h2 hm1 hm2
              simp only [Bool.or_eq_true, beq_iff_eq] at hm1 hm2
              apply Fin.ext
              rcases hm1 with (h1 | h1) | h1 <;> rcases hm2 with (h2' | h2') | h2' <;>
                split_ifs at h2 <;> omega
            by_cases hex : ∃ k0 : Fin K,
                (f.1 == B + k0.val || f.2.1 == B + k0.val || f.2.2 == B + k0.val) = true
            · obtain ⟨k0, hk0⟩ := hex
              rw [Finset.sum_eq_single k0]
              · simp [hk0]
              · intro k _ hne
                have hf : (f.1 == B + k.val || f.2.1 == B + k.val || f.2.2 == B + k.val) = false :=
                  Bool.eq_false_iff.mpr fun h => hne (hAtMost k k0 h hk0)
                simp [hf]
              · intro h; exact absurd (Finset.mem_univ k0) h
            · push Not at hex
              have hz : ∀ k : Fin K,
                  (f.1 == B + k.val || f.2.1 == B + k.val || f.2.2 == B + k.val) = false :=
                fun k => Bool.eq_false_iff.mpr (hex k)
              simp [hz]
          · have h2f : (faceOCnt B f == 2) = false := beq_false_of_ne h2
            simp [h2, h2f]
        split_ifs at hOne ⊢
        · simp only [List.length_cons]; omega
        · omega
    rw [hB_sum]
    exact hSwap fl
  omega

/-- Automatic outer-cycle area bound (`HermitianRealization.area_O_le`) from
`auditPlanarTriangulation` and per-face `A0 * r²` area bounds. -/
theorem audit_area_O_le {n B K : Nat} {faces : Array TriFace}
    (haudit : auditPlanarTriangulation n B K faces = true)
    (p : Nat → Point) {r : ℝ}
    (hFaceArea : ∀ f ∈ faces.toList,
      (cross (p f.1) (p f.2.1) + cross (p f.2.1) (p f.2.2) + cross (p f.2.2) (p f.1)) / 2 ≤
        A0 * r ^ 2) :
    (1 / 2 : ℝ) * (∑ j : Fin B, cross (p j.val) (p ((j.val + 1) % B))) ≤
      ((2 * n - B - 2 : Nat) : ℝ) * A0 * r ^ 2 := by
  have haudit' := haudit
  unfold auditPlanarTriangulation at haudit'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at haudit'
  rcases haudit' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hFsz⟩, _⟩, hOuter⟩, hFlEdges⟩, _⟩, _⟩
  let bnd : List (Nat × Nat) := (List.range B).map fun j => (j, (j + 1) % B)
  have hBndNodup : bnd.Nodup := by
    refine List.Nodup.map (fun a b hab => congrArg Prod.fst hab) List.nodup_range
  have hBndMem (e : Nat × Nat) : e ∈ bnd ↔ e.1 < B ∧ e.2 = (e.1 + 1) % B := by
    simp only [bnd, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj, rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨e.1, h1, Prod.ext rfl h2.symm⟩
  have hCancel := triFaces_cross_sum_eq_boundary faces.toList bnd p hBndNodup
    (fun e he => by
      obtain ⟨h1, h2⟩ := (hBndMem e).mp he
      rw [h2]; exact hOuter e.1 h1)
    (fun f hf e he => by
      have hfe := hFlEdges f hf e he
      by_cases hb : e ∈ bnd
      · have hcond : e.1 < B ∧ e.2 = (e.1 + 1) % B := (hBndMem e).mp hb
        rw [ite_eq_left hb]
        rw [ite_eq_left hcond] at hfe
        simpa only [Bool.and_eq_true, beq_iff_eq] using hfe
      · have hcond : ¬ (e.1 < B ∧ e.2 = (e.1 + 1) % B) := fun hc => hb ((hBndMem e).mpr hc)
        rw [ite_eq_right hb]
        rw [ite_eq_right hcond] at hfe
        simpa only [Bool.and_eq_true, beq_iff_eq] using hfe)
  have hBndSum : (bnd.map fun e => cross (p e.1) (p e.2)).sum =
      ∑ j : Fin B, cross (p j.val) (p ((j.val + 1) % B)) := by
    rw [Fin.sum_univ_def]
    dsimp [bnd]
    rw [List.map_map]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  have hSumLe :
      (faces.toList.map fun (u, v, w) =>
        cross (p u) (p v) + cross (p v) (p w) + cross (p w) (p u)).sum ≤
      (faces.toList.length : ℝ) * (2 * A0 * r ^ 2) := by
    have haux : ∀ L : List TriFace,
        (∀ f ∈ L, (cross (p f.1) (p f.2.1) + cross (p f.2.1) (p f.2.2) + cross (p f.2.2) (p f.1)) / 2 ≤
          A0 * r ^ 2) →
        (L.map fun (u, v, w) =>
          cross (p u) (p v) + cross (p v) (p w) + cross (p w) (p u)).sum ≤
        (L.length : ℝ) * (2 * A0 * r ^ 2) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons f rest ih =>
        intro hL
        rcases f with ⟨u, v, w⟩
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hf := hL (u, v, w) (by simp)
        have hrest := ih (fun g hg => hL g (List.mem_cons_of_mem _ hg))
        linarith
    exact haux faces.toList hFaceArea
  rw [← hBndSum, ← hCancel]
  have hlen : (faces.toList.length : ℝ) = ((2 * n - B - 2 : Nat) : ℝ) := by
    exact_mod_cast (by simpa using hFsz : faces.toList.length = 2 * n - B - 2)
  rw [hlen] at hSumLe
  linarith

/-- Automatic shell-cycle area bound (`HermitianRealization.area_S_le`) from
`auditPlanarTriangulation`, `checkWordMatchesFaces`, and per-face `A0 * r²` area bounds. -/
theorem audit_area_S_le {n B K : Nat} {word : Array Nat} {faces : Array TriFace}
    (haudit : auditPlanarTriangulation n B K faces = true)
    (hword : checkWordMatchesFaces B K word faces = true)
    (p : Nat → Point) {r : ℝ}
    (hFaceArea : ∀ f ∈ faces.toList,
      (cross (p f.1) (p f.2.1) + cross (p f.2.1) (p f.2.2) + cross (p f.2.2) (p f.1)) / 2 ≤
        A0 * r ^ 2) :
    (1 / 2 : ℝ) * (∑ i : Fin K, cross (p (B + i.val)) (p (B + (i.val + 1) % K))) ≤
      ((2 * (n - B) - K - 2 : Nat) : ℝ) * A0 * r ^ 2 := by
  have hIII_len := audit_iii_length_le haudit hword
  set iii := faces.toList.filter fun (u, v, w) => B ≤ u && B ≤ v && B ≤ w
  have haudit' := haudit
  unfold auditPlanarTriangulation at haudit'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at haudit'
  rcases haudit' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hShBnd⟩, hShEdges⟩
  let bnd : List (Nat × Nat) := (List.range K).map fun i => (B + i, B + (i + 1) % K)
  have hBndNodup : bnd.Nodup := by
    refine List.Nodup.map (fun a b hab => by have := congrArg Prod.fst hab; omega) List.nodup_range
  have hBndMem (e : Nat × Nat) :
      e ∈ bnd ↔ B ≤ e.1 ∧ e.1 < B + K ∧ e.2 = B + (e.1 - B + 1) % K := by
    simp only [bnd, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by omega, by omega, by simp⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨e.1 - B, by omega, Prod.ext (by omega) h3.symm⟩
  have hCancel := triFaces_cross_sum_eq_boundary iii bnd p hBndNodup
    (fun e he => by
      obtain ⟨h1, h2, h3⟩ := (hBndMem e).mp he
      have := hShBnd (e.1 - B) (by omega)
      rwa [show B + (e.1 - B) = e.1 by omega, ← h3] at this)
    (fun f hf e he => by
      have hfe := hShEdges f hf e he
      by_cases hb : e ∈ bnd
      · obtain ⟨h1, h2, h3⟩ := (hBndMem e).mp hb
        have hcond : (B ≤ e.1 ∧ e.1 < B + K) ∧ e.2 = B + (e.1 - B + 1) % K := ⟨⟨h1, h2⟩, h3⟩
        rw [ite_eq_left hb]
        rw [ite_eq_left hcond] at hfe
        simpa only [Bool.and_eq_true, beq_iff_eq] using hfe
      · have hcond : ¬ ((B ≤ e.1 ∧ e.1 < B + K) ∧ e.2 = B + (e.1 - B + 1) % K) :=
          fun hc => hb ((hBndMem e).mpr ⟨hc.1.1, hc.1.2, hc.2⟩)
        rw [ite_eq_right hb]
        rw [ite_eq_right hcond] at hfe
        simpa only [Bool.and_eq_true, beq_iff_eq] using hfe)
  have hBndSum : (bnd.map fun e => cross (p e.1) (p e.2)).sum =
      ∑ i : Fin K, cross (p (B + i.val)) (p (B + (i.val + 1) % K)) := by
    rw [Fin.sum_univ_def]
    dsimp [bnd]
    rw [List.map_map]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  have hSumLe :
      (iii.map fun (u, v, w) =>
        cross (p u) (p v) + cross (p v) (p w) + cross (p w) (p u)).sum ≤
      (iii.length : ℝ) * (2 * A0 * r ^ 2) := by
    have haux : ∀ L : List TriFace,
        (∀ f ∈ L, (cross (p f.1) (p f.2.1) + cross (p f.2.1) (p f.2.2) + cross (p f.2.2) (p f.1)) / 2 ≤
          A0 * r ^ 2) →
        (L.map fun (u, v, w) =>
          cross (p u) (p v) + cross (p v) (p w) + cross (p w) (p u)).sum ≤
        (L.length : ℝ) * (2 * A0 * r ^ 2) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons f rest ih =>
        intro hL
        rcases f with ⟨u, v, w⟩
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hf := hL (u, v, w) (by simp)
        have hrest := ih (fun g hg => hL g (List.mem_cons_of_mem _ hg))
        linarith
    exact haux iii (fun f hf => hFaceArea f (List.mem_filter.mp hf).1)
  rw [← hBndSum, ← hCancel]
  have hlenLe : (iii.length : ℝ) ≤ ((2 * (n - B) - K - 2 : Nat) : ℝ) := by
    exact_mod_cast hIII_len
  have hA0r : 0 ≤ A0 * r ^ 2 := mul_nonneg A0_pos.le (sq_nonneg r)
  nlinarith

/-! ### Section 3: Physical Triangulation Matches & `K1` Face-Isomorphism Transport -/

/-- Physical oriented triangulation embedding of a certificate face array
`(n, B, faces)` into `D: RadialStrictVoronoiCover 30 radius`, allowing
arbitrary boundary cyclic shift `shift` and reflection `mirror: Bool`. -/
structure PhysicalOrientedTriangulationMatch
    (D : RadialStrictVoronoiCover 30 radius)
    (n B : Nat) (faces : Array TriFace) where
  hB : D.B = B
  shift : Nat
  mirror : Bool
  vMap : Fin n ≃ Fin D.m
  hBound : ∀ (j : Fin B) (hj : j.val < n),
    vMap ⟨j.val, hj⟩ =
      D.boundary.owner
        (dihedralOwnerIdx D.B D.boundary.count_pos shift mirror ⟨j.val, hB.symm ▸ j.isLt⟩)
  hFaceExists : ∀ fi : Fin faces.size,
    let (u, v, w) := faces[fi]
    ∀ (hu : u < n) (hv : v < n) (hw : w < n),
    ∃ f : D.Face,
      vMap ⟨u, hu⟩ ∈ f.val ∧ vMap ⟨v, hv⟩ ∈ f.val ∧ vMap ⟨w, hw⟩ ∈ f.val ∧
      0 ≤ orient (reflect mirror (D.center (vMap ⟨u, hu⟩)))
                 (reflect mirror (D.center (vMap ⟨v, hv⟩)))
                 (reflect mirror (D.center (vMap ⟨w, hw⟩)))

/-- Physical `K1` triangulation embedding matching `D`'s actual positively
oriented Delaunay faces directly to `(n, B, k1Faces)` up to any CCW cyclic
boundary rotation `rot`. -/
structure PhysicalK1TriangulationMatch
    (D : RadialStrictVoronoiCover 30 radius)
    (n B : Nat) (k1Faces : Array TriFace) where
  hB : D.B = B
  rot : Nat
  vK1 : Fin n ≃ Fin D.m
  hBound : ∀ (j : Fin B) (hj : j.val < n),
    vK1 ⟨j.val, hj⟩ =
      D.boundary.owner
        (dihedralOwnerIdx D.B D.boundary.count_pos rot false ⟨j.val, hB.symm ▸ j.isLt⟩)
  hK1Face : ∀ f ∈ k1Faces.toList,
    ∀ (ha : f.1 < n) (hb : f.2.1 < n) (hc : f.2.2 < n),
    ∃ df : D.Face,
      vK1 ⟨f.1, ha⟩ ∈ df.val ∧ vK1 ⟨f.2.1, hb⟩ ∈ df.val ∧ vK1 ⟨f.2.2, hc⟩ ∈ df.val ∧
      0 ≤ orient (D.center (vK1 ⟨f.1, ha⟩))
                 (D.center (vK1 ⟨f.2.1, hb⟩))
                 (D.center (vK1 ⟨f.2.2, hc⟩))

theorem canonFace_false_cyclic (a b c : Nat) :
    canonFace (a, b, c) false = (a, b, c) ∨
    canonFace (a, b, c) false = (b, c, a) ∨
    canonFace (a, b, c) false = (c, a, b) := by
  have hx : canonFace (a, b, c) false =
      if a ≤ b && a ≤ c then (a, b, c)
      else if b ≤ a && b ≤ c then (b, c, a) else (c, a, b) := rfl
  rw [hx]
  split_ifs <;> simp

theorem canonFace_eq_cyclic_or_rev {a b c u v w : Nat} {mirror : Bool}
    (h : canonFace (a, b, c) false = canonFace (u, v, w) mirror) :
    let (u', v', w') := if mirror then (u, w, v) else (u, v, w)
    (u' = a ∧ v' = b ∧ w' = c) ∨
    (u' = b ∧ v' = c ∧ w' = a) ∨
    (u' = c ∧ v' = a ∧ w' = b) := by
  have h1 := canonFace_false_cyclic a b c
  have h2 : canonFace (u, v, w) mirror =
      canonFace (if mirror then (u, w, v) else (u, v, w)) false := by
    cases mirror <;> rfl
  rw [h2] at h
  cases mirror
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rcases h1 with h1 | h1 | h1 <;>
      rcases canonFace_false_cyclic u v w with h3 | h3 | h3
    all_goals
      rw [h1, h3] at h
      rcases Prod.mk.inj h with ⟨hA, hBC⟩
      rcases Prod.mk.inj hBC with ⟨hB, hC⟩
      simp [hA, hB, hC]
  · simp only [↓reduceIte] at h ⊢
    rcases h1 with h1 | h1 | h1 <;>
      rcases canonFace_false_cyclic u w v with h3 | h3 | h3
    all_goals
      rw [h1, h3] at h
      rcases Prod.mk.inj h with ⟨hA, hBC⟩
      rcases Prod.mk.inj hBC with ⟨hB, hC⟩
      simp [hA, hB, hC]

/-- Transport a `PhysicalK1TriangulationMatch` through any certified
`HermitianObstruction.checkK1FaceIso` isomorphism (supporting arbitrary
cyclic shift and mirror reflection) to obtain a `PhysicalOrientedTriangulationMatch`
on `entryFaces`. -/
def PhysicalK1TriangulationMatch.transportViaK1Iso
    {D : RadialStrictVoronoiCover 30 radius} {n B : Nat}
    {k1Faces entryFaces : Array TriFace}
    {isoShift : Nat} {isoMirror : Bool} {isoMap isoInv : Array Nat}
    (hIso : checkK1FaceIso n B k1Faces entryFaces isoShift isoMirror isoMap isoInv = true)
    (m : PhysicalK1TriangulationMatch D n B k1Faces) :
    PhysicalOrientedTriangulationMatch D n B entryFaces := by
  have hIso' := hIso
  unfold checkK1FaceIso at hIso'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hIso'
  rcases hIso' with ⟨⟨⟨⟨⟨⟨⟨hBpos, hBn⟩, hMsz⟩, hIsz⟩, _⟩, hbij⟩, hbnd⟩, ⟨_, hrev⟩⟩
  let e : Fin n ≃ Fin n :=
    { toFun := fun i => ⟨isoMap.getD i.val n, (hbij i.val i.isLt).1.1.1⟩
      invFun := fun i => ⟨isoInv.getD i.val n, (hbij i.val i.isLt).1.1.2⟩
      left_inv := fun i => Fin.ext (hbij i.val i.isLt).1.2
      right_inv := fun i => Fin.ext (hbij i.val i.isLt).2 }
  have hInvBound : ∀ j : Fin B,
      (e.symm ⟨j.val, Nat.lt_of_lt_of_le j.isLt hBn⟩).val =
        if isoMirror then (isoShift % B + B - j.val) % B else (j.val + B - isoShift % B) % B := by
    intro j
    cases hmir : isoMirror
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hs0 : isoShift % B < B := Nat.mod_lt isoShift hBpos
      let k : Fin n := ⟨(j.val + B - isoShift % B) % B,
        Nat.lt_of_lt_of_le (Nat.mod_lt _ hBpos) hBn⟩
      have hek : e k = ⟨j.val, Nat.lt_of_lt_of_le j.isLt hBn⟩ := by
        apply Fin.ext
        have hbk := hbnd k.val (Nat.mod_lt _ hBpos)
        simp only [hmir, Bool.false_eq_true, ↓reduceIte] at hbk
        change isoMap.getD k.val n = j.val
        rw [hbk]
        dsimp [k]
        calc
          (isoShift + (j.val + B - isoShift % B) % B) % B
              = (isoShift + (j.val + B - isoShift % B)) % B := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = ((j.val + B * (isoShift / B)) + B) % B := by
                congr 1
                have hdiv := Nat.div_add_mod isoShift B
                omega
          _ = (j.val + B * (isoShift / B)) % B := Nat.add_mod_right _ _
          _ = j.val % B := Nat.add_mul_mod_self_left _ _ _
          _ = j.val := Nat.mod_eq_of_lt j.isLt
      have := congrArg Fin.val (e.symm_apply_eq.mpr hek.symm)
      simpa [k] using this
    · simp only [↓reduceIte]
      have hs0 : isoShift % B < B := Nat.mod_lt isoShift hBpos
      let k : Fin n := ⟨(isoShift % B + B - j.val) % B,
        Nat.lt_of_lt_of_le (Nat.mod_lt _ hBpos) hBn⟩
      have hek : e k = ⟨j.val, Nat.lt_of_lt_of_le j.isLt hBn⟩ := by
        apply Fin.ext
        have hbk := hbnd k.val (Nat.mod_lt _ hBpos)
        simp only [hmir, ↓reduceIte] at hbk
        change isoMap.getD k.val n = j.val
        rw [hbk]
        dsimp [k]
        rw [Nat.mod_mod]
        apply mod_add_cancel (Nat.mod_lt _ hBpos) j.isLt (c := (isoShift % B + B - j.val) % B)
        have hkm := Nat.mod_lt (isoShift % B + B - j.val) hBpos
        have hL : ((isoShift % B + B - (isoShift % B + B - j.val) % B) % B +
            (isoShift % B + B - j.val) % B) % B = isoShift % B := by
          rw [Nat.mod_add_mod,
            show isoShift % B + B - (isoShift % B + B - j.val) % B +
              (isoShift % B + B - j.val) % B = isoShift % B + B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hs0]
        have hR : (j.val + (isoShift % B + B - j.val) % B) % B = isoShift % B := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j.val + (isoShift % B + B - j.val) = isoShift % B + B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hs0]
        exact hL.trans hR.symm
      have := congrArg Fin.val (e.symm_apply_eq.mpr hek.symm)
      simpa [k] using this
  refine
    { hB := m.hB
      shift := if isoMirror then isoShift + m.rot else B - isoShift % B + m.rot
      mirror := isoMirror
      vMap := e.symm.trans m.vK1
      hBound := fun j hj => ?_
      hFaceExists := fun fi => ?_ }
  · have hinv := hInvBound j
    have hkLt : (e.symm ⟨j.val, hj⟩).val < B := by
      have : e.symm ⟨j.val, hj⟩ = e.symm ⟨j.val, Nat.lt_of_lt_of_le j.isLt hBn⟩ := rfl
      rw [this, hinv]
      split_ifs <;> exact Nat.mod_lt _ hBpos
    have hmk := m.hBound ⟨(e.symm ⟨j.val, hj⟩).val, hkLt⟩ (e.symm ⟨j.val, hj⟩).isLt
    change m.vK1 (e.symm ⟨j.val, hj⟩) = _
    have hfinEq : (⟨(e.symm ⟨j.val, hj⟩).val, (e.symm ⟨j.val, hj⟩).isLt⟩ : Fin n) =
        e.symm ⟨j.val, hj⟩ := rfl
    rw [← hfinEq, hmk]
    congr 1
    apply Fin.ext
    have hB_eq : D.B = B := m.hB
    cases hmir : isoMirror
    · dsimp [dihedralOwnerIdx]
      simp only [hmir, Bool.false_eq_true, ↓reduceIte] at hinv ⊢
      have hs0 : isoShift % B < B := Nat.mod_lt isoShift hBpos
      rw [hinv, hB_eq, Nat.mod_add_mod]
      congr 1
      omega
    · dsimp [dihedralOwnerIdx]
      simp only [hmir, ↓reduceIte] at hinv ⊢
      have hs0 : isoShift % B < B := Nat.mod_lt isoShift hBpos
      rw [hinv, hB_eq]
      apply mod_add_cancel (Nat.mod_lt _ hBpos) (Nat.mod_lt _ hBpos) (c := j.val)
      have hL : (((isoShift % B + B - j.val) % B + m.rot) % B + j.val) % B =
          (isoShift + m.rot) % B := by
        calc
          (((isoShift % B + B - j.val) % B + m.rot) % B + j.val) % B
              = ((isoShift % B + B - j.val) % B + m.rot + j.val) % B := by rw [Nat.mod_add_mod]
          _ = (((isoShift % B + B - j.val) % B + j.val) + m.rot) % B := by congr 1; omega
          _ = (((isoShift % B + B - j.val) % B + j.val) % B + m.rot % B) % B := Nat.add_mod _ _ _
          _ = ((isoShift % B + B - j.val + j.val) % B + m.rot % B) % B := by
                congr 2; exact Nat.mod_add_mod _ _ _
          _ = ((isoShift % B + B) % B + m.rot % B) % B := by congr 3; omega
          _ = (isoShift % B % B + m.rot % B) % B := by rw [Nat.add_mod_right]
          _ = (isoShift % B + m.rot % B) % B := by rw [Nat.mod_mod]
          _ = (isoShift + m.rot) % B := (Nat.add_mod _ _ _).symm
      have hR : (((isoShift + m.rot) % B + B - j.val) % B + j.val) % B =
          (isoShift + m.rot) % B := by
        rw [Nat.mod_add_mod,
          show (isoShift + m.rot) % B + B - j.val + j.val = (isoShift + m.rot) % B + B by omega,
          Nat.add_mod_right, Nat.mod_mod]
      exact hL.trans hR.symm
  · rcases htri : entryFaces[fi] with ⟨u, v, w⟩
    intro hu hv hw
    have hmem2 : canonFace (u, v, w) isoMirror ∈
        entryFaces.toList.map (fun f => canonFace f isoMirror) :=
      List.mem_map.mpr ⟨(u, v, w), htri ▸ Array.getElem_mem_toList fi.isLt, rfl⟩
    have hmem1 : canonFace (u, v, w) isoMirror ∈
        k1Faces.toList.map (fun (a, b, c) =>
          canonFace (isoMap.getD a n, isoMap.getD b n, isoMap.getD c n) false) :=
      List.contains_iff_mem.mp (hrev _ hmem2)
    rcases List.mem_map.mp hmem1 with ⟨⟨a, b, c⟩, habcMem, hcanEq⟩
    have hcyc := canonFace_eq_cyclic_or_rev hcanEq
    have hgetLt : ∀ x : Nat, isoMap.getD x n < n → x < n := by
      intro x hx
      by_contra hge
      have : isoMap.getD x n = n := by simp [Array.getD, show ¬ x < isoMap.size by omega]
      omega
    have haLt : a < n ∧ b < n ∧ c < n := by
      cases hmir : isoMirror <;> simp only [hmir, ↓reduceIte, Bool.false_eq_true] at hcyc
      all_goals
        rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        all_goals exact ⟨hgetLt _ (by omega), hgetLt _ (by omega), hgetLt _ (by omega)⟩
    obtain ⟨df, hda, hdb, hdc, hdor⟩ := m.hK1Face (a, b, c) habcMem haLt.1 haLt.2.1 haLt.2.2
    have hMapInv : ∀ (x y : Nat) (hx : x < n) (hy : y < n),
        y = isoMap.getD x n → e.symm ⟨y, hy⟩ = ⟨x, hx⟩ := by
      intro x y hx hy heq
      apply Fin.ext
      change isoInv.getD y n = x
      rw [heq]
      exact (hbij x hx).1.2
    refine ⟨df, ?_⟩
    cases hmir : isoMirror
    · simp only [hmir, Bool.false_eq_true, ↓reduceIte] at hcyc ⊢
      rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have eu := hMapInv a u haLt.1 hu h1
        have ev := hMapInv b v haLt.2.1 hv h2
        have ew := hMapInv c w haLt.2.2 hw h3
        change m.vK1 (e.symm ⟨u, hu⟩) ∈ df.val ∧ m.vK1 (e.symm ⟨v, hv⟩) ∈ df.val ∧
          m.vK1 (e.symm ⟨w, hw⟩) ∈ df.val ∧
          0 ≤ orient (reflect false (D.center (m.vK1 (e.symm ⟨u, hu⟩))))
            (reflect false (D.center (m.vK1 (e.symm ⟨v, hv⟩))))
            (reflect false (D.center (m.vK1 (e.symm ⟨w, hw⟩))))
        rw [eu, ev, ew]
        exact ⟨hda, hdb, hdc, hdor⟩
      · have eu := hMapInv b u haLt.2.1 hu h1
        have ev := hMapInv c v haLt.2.2 hv h2
        have ew := hMapInv a w haLt.1 hw h3
        change m.vK1 (e.symm ⟨u, hu⟩) ∈ df.val ∧ m.vK1 (e.symm ⟨v, hv⟩) ∈ df.val ∧
          m.vK1 (e.symm ⟨w, hw⟩) ∈ df.val ∧
          0 ≤ orient (reflect false (D.center (m.vK1 (e.symm ⟨u, hu⟩))))
            (reflect false (D.center (m.vK1 (e.symm ⟨v, hv⟩))))
            (reflect false (D.center (m.vK1 (e.symm ⟨w, hw⟩))))
        rw [eu, ev, ew, show reflect false _ = _ from rfl, show reflect false _ = _ from rfl,
          show reflect false _ = _ from rfl, orient_cyclic]
        exact ⟨hdb, hdc, hda, hdor⟩
      · have eu := hMapInv c u haLt.2.2 hu h1
        have ev := hMapInv a v haLt.1 hv h2
        have ew := hMapInv b w haLt.2.1 hw h3
        change m.vK1 (e.symm ⟨u, hu⟩) ∈ df.val ∧ m.vK1 (e.symm ⟨v, hv⟩) ∈ df.val ∧
          m.vK1 (e.symm ⟨w, hw⟩) ∈ df.val ∧
          0 ≤ orient (reflect false (D.center (m.vK1 (e.symm ⟨u, hu⟩))))
            (reflect false (D.center (m.vK1 (e.symm ⟨v, hv⟩))))
            (reflect false (D.center (m.vK1 (e.symm ⟨w, hw⟩))))
        rw [eu, ev, ew, show reflect false _ = _ from rfl, show reflect false _ = _ from rfl,
          show reflect false _ = _ from rfl, ← orient_cyclic]
        exact ⟨hdc, hda, hdb, hdor⟩
    · simp only [hmir, ↓reduceIte] at hcyc ⊢
      rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have eu := hMapInv a u haLt.1 hu h1
        have ew := hMapInv b w haLt.2.1 hw h2
        have ev := hMapInv c v haLt.2.2 hv h3
        change m.vK1 (e.symm ⟨u, hu⟩) ∈ df.val ∧ m.vK1 (e.symm ⟨v, hv⟩) ∈ df.val ∧
          m.vK1 (e.symm ⟨w, hw⟩) ∈ df.val ∧
          0 ≤ orient (reflect true (D.center (m.vK1 (e.symm ⟨u, hu⟩))))
            (reflect true (D.center (m.vK1 (e.symm ⟨v, hv⟩))))
            (reflect true (D.center (m.vK1 (e.symm ⟨w, hw⟩))))
        rw [eu, ev, ew, orient_reflect]
        simp only [↓reduceIte, ← orient_swap_bc]
        exact ⟨hda, hdc, hdb, hdor⟩
      · have eu := hMapInv b u haLt.2.1 hu h1
        have ew := hMapInv c w haLt.2.2 hw h2
        have ev := hMapInv a v haLt.1 hv h3
        change m.vK1 (e.symm ⟨u, hu⟩) ∈ df.val ∧ m.vK1 (e.symm ⟨v, hv⟩) ∈ df.val ∧
          m.vK1 (e.symm ⟨w, hw⟩) ∈ df.val ∧
          0 ≤ orient (reflect true (D.center (m.vK1 (e.symm ⟨u, hu⟩))))
            (reflect true (D.center (m.vK1 (e.symm ⟨v, hv⟩))))
            (reflect true (D.center (m.vK1 (e.symm ⟨w, hw⟩))))
        rw [eu, ev, ew, orient_reflect]
        simp only [↓reduceIte, ← orient_swap_bc, orient_cyclic]
        exact ⟨hdb, hda, hdc, hdor⟩
      · have eu := hMapInv c u haLt.2.2 hu h1
        have ew := hMapInv a w haLt.1 hw h2
        have ev := hMapInv b v haLt.2.1 hv h3
        change m.vK1 (e.symm ⟨u, hu⟩) ∈ df.val ∧ m.vK1 (e.symm ⟨v, hv⟩) ∈ df.val ∧
          m.vK1 (e.symm ⟨w, hw⟩) ∈ df.val ∧
          0 ≤ orient (reflect true (D.center (m.vK1 (e.symm ⟨u, hu⟩))))
            (reflect true (D.center (m.vK1 (e.symm ⟨v, hv⟩))))
            (reflect true (D.center (m.vK1 (e.symm ⟨w, hw⟩))))
        rw [eu, ev, ew, orient_reflect]
        simp only [↓reduceIte, ← orient_swap_bc, ← orient_cyclic]
        exact ⟨hdc, hdb, hda, hdor⟩

/-! ### Section 4: `K5PhysicalState.ofCover` -> `HermitianObstruction` Realization -/

/-- Construct a genuine `HermitianObstruction.HermitianRealization cert`
directly from `RealizationBridge.K5PhysicalState.ofCover D`, a checked
`HermitianCert` (`checkHermitianCert cert = true`), `D.rho ≤ cert.U`, and a
`PhysicalOrientedTriangulationMatch D cert.n cert.B cert.faces`. -/
def hermitianRealizationOfCover
    (D : RadialStrictVoronoiCover 30 radius)
    (cert : HermitianCert)
    (hchk : checkHermitianCert cert = true)
    (hU : D.rho ≤ (cert.U : ℝ))
    (m : PhysicalOrientedTriangulationMatch D cert.n cert.B cert.faces) :
    HermitianRealization cert := by
  have hHdr : checkHeaderGuard cert = true := by
    unfold checkHermitianCert at hchk
    dsimp only at hchk
    split_ifs at hchk with hbad
    simpa [Bool.not_eq_true'] using hbad
  have hHdr' := hHdr
  unfold checkHeaderGuard at hHdr'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hHdr'
  rcases hHdr' with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, haudit⟩, hword⟩, _⟩
  have haudit' := haudit
  unfold auditPlanarTriangulation at haudit'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at haudit'
  rcases haudit' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hB3, hBn⟩, _⟩, _⟩, _⟩, hfacesOk⟩, _⟩, _⟩, _⟩, _⟩
  have hfacesVert : ∀ fi : Fin cert.faces.size,
      (cert.faces[fi]).1 < cert.n ∧ (cert.faces[fi]).2.1 < cert.n ∧ (cert.faces[fi]).2.2 < cert.n ∧
      (cert.faces[fi]).1 ≠ (cert.faces[fi]).2.1 ∧
      (cert.faces[fi]).2.1 ≠ (cert.faces[fi]).2.2 ∧
      (cert.faces[fi]).1 ≠ (cert.faces[fi]).2.2 := by
    intro fi
    have hf := hfacesOk _ (Array.getElem_mem_toList fi.isLt)
    simp only [bne_iff_ne] at hf
    exact ⟨hf.1.1.1.1.1, hf.1.1.1.1.2, hf.1.1.1.2, hf.1.1.2, hf.1.2, hf.2⟩
  let st : K5PhysicalState D := K5PhysicalState.ofCover D
  let d : Data D.B := dihedralTransportData D.B D.boundary.count_pos m.shift m.mirror
  have hd : d.Valid := dihedralTransportData_valid D.B D.boundary.count_pos m.shift m.mirror
  have hdRev : d.reverse = m.mirror := dihedralTransportData_reverse D.B D.boundary.count_pos m.shift m.mirror
  let fOf : Fin cert.faces.size → D.Face := fun fi =>
    let hv := hfacesVert fi
    Classical.choose (m.hFaceExists fi hv.1 hv.2.1 hv.2.2.1)
  have hfSpec : ∀ fi : Fin cert.faces.size,
      m.vMap ⟨(cert.faces[fi]).1, (hfacesVert fi).1⟩ ∈ (fOf fi).val ∧
      m.vMap ⟨(cert.faces[fi]).2.1, (hfacesVert fi).2.1⟩ ∈ (fOf fi).val ∧
      m.vMap ⟨(cert.faces[fi]).2.2, (hfacesVert fi).2.2.1⟩ ∈ (fOf fi).val ∧
      0 ≤ orient (reflect m.mirror (D.center (m.vMap ⟨(cert.faces[fi]).1, (hfacesVert fi).1⟩)))
                 (reflect m.mirror (D.center (m.vMap ⟨(cert.faces[fi]).2.1, (hfacesVert fi).2.1⟩)))
                 (reflect m.mirror (D.center (m.vMap ⟨(cert.faces[fi]).2.2, (hfacesVert fi).2.2.1⟩))) :=
    fun fi => Classical.choose_spec (m.hFaceExists fi (hfacesVert fi).1 (hfacesVert fi).2.1 (hfacesVert fi).2.2.1)
  let zPts : Fin (cert.B + cert.n + cert.faces.size) → Point := fun idx =>
    if h1 : idx.val < cert.B then
      reflect m.mirror (ofComplex (st.anchor (d.anchor ⟨idx.val, m.hB.symm ▸ h1⟩)))
    else if h2 : idx.val < cert.B + cert.n then
      reflect m.mirror (ofComplex (st.z (m.vMap ⟨idx.val - cert.B, by omega⟩)))
    else
      reflect m.mirror (ofComplex (st.wFace (fOf ⟨idx.val - cert.B - cert.n, by omega⟩)))
  have hzAnc : ∀ (j : Fin cert.B) (hj : j.val < cert.B + cert.n + cert.faces.size),
      zPts ⟨j.val, hj⟩ = reflect m.mirror (D.boundary.switch (d.anchor ⟨j.val, m.hB.symm ▸ j.isLt⟩)) := by
    intro j hj
    dsimp [zPts]
    simp only [j.isLt, ↓reduceDIte, st.anchor_eq, ofComplex_toComplex]
  have hzSite : ∀ (u : Fin cert.n) (hu : cert.B + u.val < cert.B + cert.n + cert.faces.size),
      zPts ⟨cert.B + u.val, hu⟩ = reflect m.mirror (D.center (m.vMap u)) := by
    intro u hu
    dsimp [zPts]
    have hnot1 : ¬ cert.B + u.val < cert.B := by omega
    have h2 : cert.B + u.val < cert.B + cert.n := by omega
    simp only [hnot1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, st.z_eq, ofComplex_toComplex]
  have hzFace : ∀ (fi : Fin cert.faces.size) (hf : cert.B + cert.n + fi.val < cert.B + cert.n + cert.faces.size),
      zPts ⟨cert.B + cert.n + fi.val, hf⟩ = reflect m.mirror (D.witness (fOf fi)) := by
    intro fi hf
    dsimp [zPts]
    have hnot1 : ¬ cert.B + cert.n + fi.val < cert.B := by omega
    have hnot2 : ¬ cert.B + cert.n + fi.val < cert.B + cert.n := by omega
    simp only [hnot1, hnot2, ↓reduceDIte, show cert.B + cert.n + fi.val - cert.B - cert.n = fi.val by omega,
      st.wFace_eq, ofComplex_toComplex]
  let gCert : Fin cert.B → ℝ := fun j => st.gapRad (d.gap ⟨j.val, m.hB.symm ▸ j.isLt⟩)
  let ph : ℝ := (d.sign : ℝ) * st.φ d.base
  let sitePt : Nat → Point := fun u =>
    if hu : u < cert.n then reflect m.mirror (D.center (m.vMap ⟨u, hu⟩)) else (0, 0)
  have hSiteArea : ∀ f ∈ cert.faces.toList,
      (cross (sitePt f.1) (sitePt f.2.1) + cross (sitePt f.2.1) (sitePt f.2.2) +
        cross (sitePt f.2.2) (sitePt f.1)) / 2 ≤ A0 * D.rho ^ 2 := by
    intro f hf
    rcases List.mem_iff_getElem.mp hf with ⟨idx, hidx, rfl⟩
    have hfi : idx < cert.faces.size := by simpa using hidx
    let fi : Fin cert.faces.size := ⟨idx, hfi⟩
    have hv := hfacesVert fi
    have hsp := hfSpec fi
    have hget : cert.faces.toList[idx]'hidx = cert.faces[fi] := by simp [fi]
    rw [hget]
    simp only [sitePt, hv.1, hv.2.1, hv.2.2.1, ↓reduceDIte]
    rw [← orient_eq_sum_cross]
    have habs : orient (reflect m.mirror (D.center (m.vMap ⟨(cert.faces[fi]).1, hv.1⟩)))
        (reflect m.mirror (D.center (m.vMap ⟨(cert.faces[fi]).2.1, hv.2.1⟩)))
        (reflect m.mirror (D.center (m.vMap ⟨(cert.faces[fi]).2.2, hv.2.2.1⟩))) =
        |orient (D.center (m.vMap ⟨(cert.faces[fi]).1, hv.1⟩))
                (D.center (m.vMap ⟨(cert.faces[fi]).2.1, hv.2.1⟩))
                (D.center (m.vMap ⟨(cert.faces[fi]).2.2, hv.2.2.1⟩))| := by
      rw [← abs_of_nonneg hsp.2.2.2, orient_reflect]
      cases m.mirror <;> simp
    rw [habs]
    exact face_orient_half_le_A0 D (fOf fi)
      (m.vMap.injective.ne (fun h => hv.2.2.2.1 (congrArg Fin.val h)))
      (m.vMap.injective.ne (fun h => hv.2.2.2.2.1 (congrArg Fin.val h)))
      (m.vMap.injective.ne (fun h => hv.2.2.2.2.2 (congrArg Fin.val h)))
      hsp.1 hsp.2.1 hsp.2.2.1
  have hAncOwnerRods : ∀ (j : Fin cert.B),
      let a := d.anchor ⟨j.val, m.hB.symm ▸ j.isLt⟩
      let o0 := m.vMap ⟨j.val, by omega⟩
      let o1 := m.vMap ⟨(j.val + 1) % cert.B, Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn⟩
      sqDist (D.boundary.switch a) (D.center o0) = sqDist (D.boundary.switch a) (D.center o1) ∧
      sqDist (D.boundary.switch a) (D.center o0) ≤ D.rho ^ 2 ∧
      ∀ x : Fin D.m, sqDist (D.boundary.switch a) (D.center o0) ≤ sqDist (D.boundary.switch a) (D.center x) := by
    intro j
    let jD : Fin D.B := ⟨j.val, m.hB.symm ▸ j.isLt⟩
    have ho0 : m.vMap ⟨j.val, by omega⟩ =
        D.boundary.owner (dihedralOwnerIdx D.B D.boundary.count_pos m.shift m.mirror jD) :=
      m.hBound j (by omega)
    have ho1 : m.vMap ⟨(j.val + 1) % cert.B, Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn⟩ =
        D.boundary.owner (dihedralOwnerIdx D.B D.boundary.count_pos m.shift m.mirror
          ⟨(jD.val + 1) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩) := by
      have h := m.hBound ⟨(j.val + 1) % cert.B, Nat.mod_lt _ (by omega)⟩
        (Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn)
      convert h using 2
      apply Fin.ext
      simp [jD, m.hB]
    rw [ho0, ho1]
    cases hmir : m.mirror
    · have hinc := dihedral_anchor_incidence_false D m.shift jD
      dsimp only [d]
      rw [hmir, ← hinc.1, ← hinc.2]
      exact ⟨D.boundary.switch_equidistant _, (D.anchor_rods _).2,
        fun x => (D.boundary.switch_cells _).1.2 x⟩
    · have hinc := dihedral_anchor_incidence_true D m.shift jD
      dsimp only [d]
      rw [hmir, ← hinc.2, ← hinc.1]
      have heq := D.boundary.switch_equidistant ((dihedralTransportData D.B D.boundary.count_pos m.shift true).anchor jD)
      exact ⟨heq.symm, heq ▸ (D.anchor_rods _).2,
        fun x => heq ▸ (D.boundary.switch_cells _).1.2 x⟩
  refine
    { r := D.rho
      r_pos := cover_rho_pos D
      r_le_U := hU
      z := zPts
      g := gCert
      phase := ph
      gap_nonneg := fun j => (st.gapRad_pos _).le
      gap_le_arcsin := fun j => gapRad_le_two_arcsin_rho D _
      gap_sum := ?_
      anchor_polar := fun j => ?_
      anchor_rod_eq := fun j hj1 hj2 => ?_
      anchor_rod_le := fun j hj1 => ?_
      anchor_voronoi := fun j x hj1 hx => ?_
      face_rod_eq := fun fi => ?_
      face_rod_le := fun fi => ?_
      face_empty_circle := fun fi x => ?_
      face_orient_nonneg := fun fi => ?_
      witness_norm_le := fun fi => ?_
      center_radial_wall := fun i => ?_
      area_O_le := fun _ => ?_
      area_S_le := fun hBKn => ?_ }
  · -- `gap_sum`
    have hreidx : (∑ j : Fin cert.B, gCert j) = ∑ j : Fin D.B, st.gapRad (d.gap j) := by
      rw [← Equiv.sum_comp (finCongr m.hB)]
      refine Finset.sum_congr rfl fun j _ => rfl
    rw [hreidx, d.sum_gap hd, st.gapRad_sum]
  · -- `anchor_polar`
    rw [hzAnc j (by omega), ← hdRev]
    have htr := (st.anchor_cyclic_transport d hd).1 ⟨j.val, m.hB.symm ▸ j.isLt⟩
    rw [htr]
    have hpref : anglePrefix (fun k : Fin D.B => st.gapRad (d.gap k)) ⟨j.val, m.hB.symm ▸ j.isLt⟩ =
        prefixSum gCert j.val := by
      rw [← prefix_angle]
      unfold prefixSum
      rw [← Equiv.sum_comp (finCongr m.hB)]
      refine Finset.sum_congr rfl fun k _ => rfl
    rw [hpref]
    rfl
  · -- `anchor_rod_eq`
    rw [hzAnc j (by omega), hzSite ⟨j.val, by omega⟩ hj1,
      hzSite ⟨(j.val + 1) % cert.B, Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn⟩ hj2,
      sqDist_reflect, sqDist_reflect]
    exact (hAncOwnerRods j).1
  · -- `anchor_rod_le`
    rw [hzAnc j (by omega), hzSite ⟨j.val, by omega⟩ hj1, sqDist_reflect]
    exact (hAncOwnerRods j).2.1
  · -- `anchor_voronoi`
    rw [hzAnc j (by omega), hzSite ⟨j.val, by omega⟩ hj1, hzSite x hx,
      sqDist_reflect, sqDist_reflect]
    exact (hAncOwnerRods j).2.2 (m.vMap x)
  · -- `face_rod_eq`
    have hv := hfacesVert fi
    have hsp := hfSpec fi
    rcases htri : cert.faces[fi] with ⟨u, v, w⟩
    simp only [htri] at hv hsp
    intro hu hv' hw'
    rw [hzFace fi (by omega), hzSite ⟨u, hv.1⟩ hu, hzSite ⟨v, hv.2.1⟩ hv',
      hzSite ⟨w, hv.2.2.1⟩ hw', sqDist_reflect, sqDist_reflect, sqDist_reflect]
    exact ⟨D.witness_equal_distance (fOf fi) hsp.1 hsp.2.1,
           D.witness_equal_distance (fOf fi) hsp.1 hsp.2.2.1⟩
  · -- `face_rod_le`
    have hv := hfacesVert fi
    have hsp := hfSpec fi
    rcases htri : cert.faces[fi] with ⟨u, v, w⟩
    simp only [htri] at hv hsp
    intro hu
    rw [hzFace fi (by omega), hzSite ⟨u, hv.1⟩ hu, sqDist_reflect]
    exact D.witness_rods (fOf fi) hsp.1
  · -- `face_empty_circle`
    have hv := hfacesVert fi
    have hsp := hfSpec fi
    rcases htri : cert.faces[fi] with ⟨u, v, w⟩
    simp only [htri] at hv hsp
    intro hu hx
    rw [hzFace fi (by omega), hzSite ⟨u, hv.1⟩ hu, hzSite x hx, sqDist_reflect, sqDist_reflect]
    exact D.witness_empty_circle (fOf fi) hsp.1 (m.vMap x)
  · -- `face_orient_nonneg`
    have hv := hfacesVert fi
    have hsp := hfSpec fi
    rcases htri : cert.faces[fi] with ⟨u, v, w⟩
    simp only [htri] at hv hsp
    intro hu hv' hw'
    rw [hzSite ⟨u, hv.1⟩ hu, hzSite ⟨v, hv.2.1⟩ hv', hzSite ⟨w, hv.2.2.1⟩ hw',
      ← orient_eq_sum_cross]
    linarith [hsp.2.2.2]
  · -- `witness_norm_le`
    rw [hzFace fi (by omega), sqNorm_reflect]
    have hcap := st.cap_W_bound (fOf fi)
    rw [st.wFace_eq, complex_norm_sq_eq] at hcap
    exact hcap.le
  · -- `center_radial_wall`
    rw [hzSite i (by omega), sqNorm_reflect]
    have hcap := st.cap_c_bound (m.vMap i)
    rw [st.z_eq, complex_norm_sq_eq] at hcap
    linarith
  · -- `area_O_le`
    have hsum : (∑ j : Fin cert.B,
        cross (zPts ⟨cert.B + j.val, by omega⟩)
          (zPts ⟨cert.B + (j.val + 1) % cert.B,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt (j.val + 1)
              (Nat.pos_of_ne_zero (by intro h; have := j.isLt; omega))) cert.B) (by omega)⟩)) =
        ∑ j : Fin cert.B, cross (sitePt j.val) (sitePt ((j.val + 1) % cert.B)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj1 : j.val < cert.n := by omega
      have hj2 : (j.val + 1) % cert.B < cert.n :=
        Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn
      rw [hzSite ⟨j.val, hj1⟩ (by omega), hzSite ⟨(j.val + 1) % cert.B, hj2⟩ (by omega)]
      simp [sitePt, hj1, hj2]
    rw [hsum]
    exact audit_area_O_le haudit sitePt hSiteArea
  · -- `area_S_le`
    have hsum : (∑ i : Fin cert.K,
        cross (zPts ⟨cert.B + cert.B + i.val, by omega⟩)
          (zPts ⟨cert.B + cert.B + (i.val + 1) % cert.K,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt (i.val + 1)
              (Nat.pos_of_ne_zero (by intro h; have := i.isLt; omega))) (cert.B + cert.B)) (by omega)⟩)) =
        ∑ i : Fin cert.K, cross (sitePt (cert.B + i.val)) (sitePt (cert.B + (i.val + 1) % cert.K)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi1 : cert.B + i.val < cert.n := by omega
      have hKpos : 0 < cert.K := Nat.pos_of_ne_zero (fun h => by have := i.isLt; omega)
      have hi2 : cert.B + (i.val + 1) % cert.K < cert.n := by
        have := Nat.mod_lt (i.val + 1) hKpos
        omega
      have h1 : zPts ⟨cert.B + cert.B + i.val, by omega⟩ =
          zPts ⟨cert.B + (cert.B + i.val), by omega⟩ := by
        congr 1; apply Fin.ext; dsimp; omega
      have h2 : zPts ⟨cert.B + cert.B + (i.val + 1) % cert.K,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt (i.val + 1)
              (Nat.pos_of_ne_zero (by intro h; have := i.isLt; omega))) (cert.B + cert.B)) (by omega)⟩ =
          zPts ⟨cert.B + (cert.B + (i.val + 1) % cert.K), by omega⟩ := by
        congr 1; apply Fin.ext; dsimp; omega
      rw [h1, h2, hzSite ⟨cert.B + i.val, hi1⟩ (by omega),
        hzSite ⟨cert.B + (i.val + 1) % cert.K, hi2⟩ (by omega)]
      simp [sitePt, hi1, hi2]
    rw [hsum]
    exact audit_area_S_le haudit hword sitePt hSiteArea

/-- Direct physical exclusion for a checked `HermitianCert` given a direct
oriented triangulation match on `cert.faces`. -/
theorem k5_physical_hermitian_direct_excluded
    (D : RadialStrictVoronoiCover 30 radius)
    (cert : HermitianCert)
    (hchk : checkHermitianCert cert = true)
    (hU : D.rho ≤ (cert.U : ℝ))
    (m : PhysicalOrientedTriangulationMatch D cert.n cert.B cert.faces) :
    False :=
  hermitian_obstruction_excluded cert hchk (hermitianRealizationOfCover D cert hchk hU m)

/-- **Physical K5 Hermitian Obstruction Exclusion (`K1` Face-Isomorphism Bridge)**:
given `D: RadialStrictVoronoiCover 30 radius` matching a certified
`HermitianCert` (`checkHermitianCert cert = true`, covering both full-cut and
ordered-anchor-phase split-tree certificates) via `K1` face isomorphism,
`K5PhysicalState.ofCover D` satisfies every hypothesis of
`HermitianObstruction.hermitian_obstruction_excluded`, yielding `False`. -/
theorem k5_physical_hermitian_excluded
    (D : RadialStrictVoronoiCover 30 radius)
    (cert : HermitianCert)
    (hchk : checkHermitianCert cert = true)
    (hU : D.rho ≤ (cert.U : ℝ))
    (m : PhysicalK1TriangulationMatch D cert.n cert.B cert.k1Faces) :
    False := by
  have hIso : checkK1FaceIso cert.n cert.B cert.k1Faces cert.faces
      cert.isoShift cert.isoMirror cert.isoMap cert.isoInv = true := by
    unfold checkHermitianCert at hchk
    dsimp only at hchk
    split_ifs at hchk with hbad
    have hHdr : checkHeaderGuard cert = true := by simpa [Bool.not_eq_true'] using hbad
    unfold checkHeaderGuard at hHdr
    simp only [Bool.and_eq_true] at hHdr
    exact hHdr.2
  exact k5_physical_hermitian_direct_excluded D cert hchk hU (m.transportViaK1Iso hIso)

/-- Convenience corollary discharging `D.rho ≤ cert.U` automatically whenever
`upperRadius ≤ (cert.U: ℝ)`. -/
theorem k5_physical_hermitian_excluded_of_upperRadius
    (D : RadialStrictVoronoiCover 30 radius)
    (cert : HermitianCert)
    (hchk : checkHermitianCert cert = true)
    (hU : upperRadius ≤ (cert.U : ℝ))
    (m : PhysicalK1TriangulationMatch D cert.n cert.B cert.k1Faces) :
    False :=
  k5_physical_hermitian_excluded D cert hchk ((rho_lt_upperRadius D).le.trans hU) m

/-- Bundle-level Hermitian obstruction exclusion over any checked list of
`HermitianCert` bundles matching `D`. -/
theorem k5_physical_hermitian_bundle_excluded
    (D : RadialStrictVoronoiCover 30 radius)
    (certs : List HermitianCert)
    (hAll : certs.all checkHermitianCert = true)
    (hMatch : ∃ cert ∈ certs,
      D.rho ≤ (cert.U : ℝ) ∧ Nonempty (PhysicalK1TriangulationMatch D cert.n cert.B cert.k1Faces)) :
    False := by
  rcases hMatch with ⟨cert, hmem, hU, ⟨m⟩⟩
  exact k5_physical_hermitian_excluded D cert (List.all_eq_true.mp hAll cert hmem) hU m

/-! ### Section 5: `K5PhysicalState.ofCover` -> `SchurRLT` Realization -/

/-- Physical triangulation embedding of a `SchurRLTCert` into
`D: RadialStrictVoronoiCover 30 radius`, allowing arbitrary boundary cyclic
shift `shift` and reflection `mirror: Bool`. -/
structure PhysicalSchurTriangulationMatch
    (D : RadialStrictVoronoiCover 30 radius) (cert : SchurRLTCert) where
  hB : D.B = cert.B
  hU : D.rho ≤ (cert.U : ℝ)
  shift : Nat
  mirror : Bool
  vMap : Fin cert.n ≃ Fin D.m
  hBound : ∀ (j : Fin cert.B) (hj : j.val < cert.n),
    vMap ⟨j.val, hj⟩ =
      D.boundary.owner
        (dihedralOwnerIdx D.B D.boundary.count_pos shift mirror ⟨j.val, hB.symm ▸ j.isLt⟩)
  hFaceExists : ∀ fi : Fin cert.faces.size,
    let (a, b, c) := cert.faces[fi]
    ∀ (ha : a < cert.n) (hb : b < cert.n) (hc : c < cert.n),
    ∃ f : D.Face,
      vMap ⟨a, ha⟩ ∈ f.val ∧ vMap ⟨b, hb⟩ ∈ f.val ∧ vMap ⟨c, hc⟩ ∈ f.val

/-- Lift any `PhysicalOrientedTriangulationMatch` to a `PhysicalSchurTriangulationMatch`. -/
def PhysicalSchurTriangulationMatch.ofOriented
    {D : RadialStrictVoronoiCover 30 radius} {cert : SchurRLTCert}
    (hU : D.rho ≤ (cert.U : ℝ))
    (m : PhysicalOrientedTriangulationMatch D cert.n cert.B cert.faces) :
    PhysicalSchurTriangulationMatch D cert where
  hB := m.hB
  hU := hU
  shift := m.shift
  mirror := m.mirror
  vMap := m.vMap
  hBound := m.hBound
  hFaceExists := fun fi ha hb hc => by
    obtain ⟨f, h1, h2, h3, _⟩ := m.hFaceExists fi ha hb hc
    exact ⟨f, h1, h2, h3⟩

/-- Lift any `PhysicalK1TriangulationMatch` through a certified `checkK1FaceIso`
into a `PhysicalSchurTriangulationMatch`. -/
def PhysicalSchurTriangulationMatch.ofK1Iso
    {D : RadialStrictVoronoiCover 30 radius} {cert : SchurRLTCert}
    {k1Faces : Array TriFace} {isoShift : Nat} {isoMirror : Bool}
    {isoMap isoInv : Array Nat}
    (hU : D.rho ≤ (cert.U : ℝ))
    (hIso : checkK1FaceIso cert.n cert.B k1Faces cert.faces isoShift isoMirror isoMap isoInv = true)
    (m : PhysicalK1TriangulationMatch D cert.n cert.B k1Faces) :
    PhysicalSchurTriangulationMatch D cert :=
  PhysicalSchurTriangulationMatch.ofOriented hU (m.transportViaK1Iso hIso)

/-- Construct a genuine `SchurRLT.SchurRLTRealization cert` directly from
`RealizationBridge.K5PhysicalState.ofCover D`, a checked `SchurRLTCert`
(`checkSchurRLTCert cert = true`), and a `PhysicalSchurTriangulationMatch D cert`. -/
def schurRLTRealizationOfCover
    (D : RadialStrictVoronoiCover 30 radius)
    (cert : SchurRLTCert)
    (hchk : checkSchurRLTCert cert = true)
    (m : PhysicalSchurTriangulationMatch D cert) :
    SchurRLTRealization cert := by
  have hHdr : checkSchurHeaderGuard cert = true := by
    unfold checkSchurRLTCert at hchk
    dsimp only at hchk
    split_ifs at hchk with hbad
    simpa [Bool.not_eq_true'] using hbad
  unfold checkSchurHeaderGuard at hHdr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hHdr
  rcases hHdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB3, hBn⟩, _⟩, _⟩, _⟩, hfacesOk⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hfacesVert : ∀ fi : Fin cert.faces.size,
      (cert.faces[fi]).1 < cert.n ∧ (cert.faces[fi]).2.1 < cert.n ∧ (cert.faces[fi]).2.2 < cert.n := by
    intro fi
    have hf := hfacesOk _ (Array.getElem_mem_toList fi.isLt)
    exact ⟨hf.1.1, hf.1.2, hf.2⟩
  let st : K5PhysicalState D := K5PhysicalState.ofCover D
  let d : Data D.B := dihedralTransportData D.B D.boundary.count_pos m.shift m.mirror
  have hd : d.Valid := dihedralTransportData_valid D.B D.boundary.count_pos m.shift m.mirror
  have hdRev : d.reverse = m.mirror := dihedralTransportData_reverse D.B D.boundary.count_pos m.shift m.mirror
  let fOf : Fin cert.faces.size → D.Face := fun fi =>
    let hv := hfacesVert fi
    Classical.choose (m.hFaceExists fi hv.1 hv.2.1 hv.2.2)
  have hfSpec : ∀ fi : Fin cert.faces.size,
      m.vMap ⟨(cert.faces[fi]).1, (hfacesVert fi).1⟩ ∈ (fOf fi).val ∧
      m.vMap ⟨(cert.faces[fi]).2.1, (hfacesVert fi).2.1⟩ ∈ (fOf fi).val ∧
      m.vMap ⟨(cert.faces[fi]).2.2, (hfacesVert fi).2.2⟩ ∈ (fOf fi).val :=
    fun fi => Classical.choose_spec (m.hFaceExists fi (hfacesVert fi).1 (hfacesVert fi).2.1 (hfacesVert fi).2.2)
  let zPts : Fin (cert.B + (cert.n + cert.faces.size)) → Point := fun idx =>
    if h1 : idx.val < cert.B then
      reflect m.mirror (ofComplex (st.anchor (d.anchor ⟨idx.val, m.hB.symm ▸ h1⟩)))
    else if h2 : idx.val < cert.B + cert.n then
      reflect m.mirror (ofComplex (st.z (m.vMap ⟨idx.val - cert.B, by omega⟩)))
    else
      reflect m.mirror (ofComplex (st.wFace (fOf ⟨idx.val - cert.B - cert.n, by omega⟩)))
  have hzAnc : ∀ (j : Fin cert.B) (hj : j.val < cert.B + (cert.n + cert.faces.size)),
      zPts ⟨j.val, hj⟩ = reflect m.mirror (D.boundary.switch (d.anchor ⟨j.val, m.hB.symm ▸ j.isLt⟩)) := by
    intro j hj
    dsimp [zPts]
    simp only [j.isLt, ↓reduceDIte, st.anchor_eq, ofComplex_toComplex]
  have hzSite : ∀ (u : Fin cert.n) (hu : cert.B + u.val < cert.B + (cert.n + cert.faces.size)),
      zPts ⟨cert.B + u.val, hu⟩ = reflect m.mirror (D.center (m.vMap u)) := by
    intro u hu
    dsimp [zPts]
    have hnot1 : ¬ cert.B + u.val < cert.B := by omega
    have h2 : cert.B + u.val < cert.B + cert.n := by omega
    simp only [hnot1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, st.z_eq, ofComplex_toComplex]
  have hzFace : ∀ (fi : Fin cert.faces.size)
      (hf : cert.B + cert.n + fi.val < cert.B + (cert.n + cert.faces.size)),
      zPts ⟨cert.B + cert.n + fi.val, hf⟩ = reflect m.mirror (D.witness (fOf fi)) := by
    intro fi hf
    dsimp [zPts]
    have hnot1 : ¬ cert.B + cert.n + fi.val < cert.B := by omega
    have hnot2 : ¬ cert.B + cert.n + fi.val < cert.B + cert.n := by omega
    simp only [hnot1, hnot2, ↓reduceDIte,
      show cert.B + cert.n + fi.val - cert.B - cert.n = fi.val by omega,
      st.wFace_eq, ofComplex_toComplex]
  let uVec : Fin cert.B → ℝ := fun i => st.gapRad (d.gap ⟨i.val, m.hB.symm ▸ i.isLt⟩) / (2 * Real.pi)
  let ph : ℝ := (d.sign : ℝ) * st.φ d.base
  have hAncOwnerRods : ∀ (j : Fin cert.B),
      let a := d.anchor ⟨j.val, m.hB.symm ▸ j.isLt⟩
      let o0 := m.vMap ⟨j.val, by omega⟩
      let o1 := m.vMap ⟨(j.val + 1) % cert.B, Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn⟩
      sqDist (D.boundary.switch a) (D.center o0) = sqDist (D.boundary.switch a) (D.center o1) ∧
      sqDist (D.boundary.switch a) (D.center o0) ≤ D.rho ^ 2 := by
    intro j
    let jD : Fin D.B := ⟨j.val, m.hB.symm ▸ j.isLt⟩
    have ho0 : m.vMap ⟨j.val, by omega⟩ =
        D.boundary.owner (dihedralOwnerIdx D.B D.boundary.count_pos m.shift m.mirror jD) :=
      m.hBound j (by omega)
    have ho1 : m.vMap ⟨(j.val + 1) % cert.B, Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn⟩ =
        D.boundary.owner (dihedralOwnerIdx D.B D.boundary.count_pos m.shift m.mirror
          ⟨(jD.val + 1) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩) := by
      have h := m.hBound ⟨(j.val + 1) % cert.B, Nat.mod_lt _ (by omega)⟩
        (Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn)
      convert h using 2
      apply Fin.ext
      simp [jD, m.hB]
    rw [ho0, ho1]
    cases hmir : m.mirror
    · have hinc := dihedral_anchor_incidence_false D m.shift jD
      dsimp only [d]
      rw [hmir, ← hinc.1, ← hinc.2]
      exact ⟨D.boundary.switch_equidistant _, (D.anchor_rods _).2⟩
    · have hinc := dihedral_anchor_incidence_true D m.shift jD
      dsimp only [d]
      rw [hmir, ← hinc.2, ← hinc.1]
      have heq := D.boundary.switch_equidistant ((dihedralTransportData D.B D.boundary.count_pos m.shift true).anchor jD)
      exact ⟨heq.symm, heq ▸ (D.anchor_rods _).2⟩
  refine
    { r := D.rho
      r_pos := cover_rho_pos D
      r_le_U := m.hU
      z := zPts
      u := uVec
      phase := ph
      u_nonneg := fun i => div_nonneg (st.gapRad_pos _).le (by positivity)
      u_le_arcsin := fun i => ?_
      u_sum := ?_
      anchor_polar := fun j => ?_
      anchor_rod_eq := fun j hj1 hj2 => ?_
      anchor_rod_le := fun j hj1 => ?_
      face_rod_eq := fun fi => ?_
      face_rod_le := fun fi => ?_ }
  · -- `u_le_arcsin`
    have hg := gapRad_le_two_arcsin_rho D (d.gap ⟨i.val, m.hB.symm ▸ i.isLt⟩)
    have hmul : Real.pi * uVec i = st.gapRad (d.gap ⟨i.val, m.hB.symm ▸ i.isLt⟩) / 2 := by
      dsimp [uVec]; field_simp [Real.pi_ne_zero]
    linarith
  · -- `u_sum`
    have hreidx : (∑ i : Fin cert.B, uVec i) =
        (∑ i : Fin D.B, st.gapRad (d.gap i)) / (2 * Real.pi) := by
      rw [Finset.sum_div, ← Equiv.sum_comp (finCongr m.hB)]
      refine Finset.sum_congr rfl fun i _ => rfl
    rw [hreidx, d.sum_gap hd, st.gapRad_sum]
    field_simp [Real.pi_ne_zero]
  · -- `anchor_polar`
    have hcast : Fin.castAdd (cert.n + cert.faces.size) j = ⟨j.val, by omega⟩ := rfl
    rw [hcast, hzAnc j (by omega), ← hdRev]
    have htr := (st.anchor_cyclic_transport d hd).1 ⟨j.val, m.hB.symm ▸ j.isLt⟩
    rw [htr]
    have hpref : anglePrefix (fun k : Fin D.B => st.gapRad (d.gap k)) ⟨j.val, m.hB.symm ▸ j.isLt⟩ =
        2 * Real.pi * ∑ t : Fin cert.B, if t.val < j.val then uVec t else 0 := by
      rw [← prefix_angle]
      unfold prefixSum
      rw [Finset.mul_sum, ← Equiv.sum_comp (finCongr m.hB)]
      refine Finset.sum_congr rfl fun t _ => ?_
      change (if t.val < j.val then st.gapRad (d.gap t) else 0) =
        2 * Real.pi * if t.val < j.val then st.gapRad (d.gap t) / (2 * Real.pi) else 0
      split_ifs
      · field_simp [Real.pi_ne_zero]
      · simp
    rw [hpref]
    rfl
  · -- `anchor_rod_eq`
    rw [hzAnc j (by omega), hzSite ⟨j.val, by omega⟩ hj1,
      hzSite ⟨(j.val + 1) % cert.B, Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn⟩ hj2,
      sqDist_reflect, sqDist_reflect]
    exact (hAncOwnerRods j).1
  · -- `anchor_rod_le`
    rw [hzAnc j (by omega), hzSite ⟨j.val, by omega⟩ hj1, sqDist_reflect]
    exact (hAncOwnerRods j).2
  · -- `face_rod_eq`
    have hv := hfacesVert fi
    have hsp := hfSpec fi
    rcases htri : cert.faces[fi] with ⟨a, b, c⟩
    simp only [htri] at hv hsp
    intro ha hb hc
    rw [hzFace fi (by omega), hzSite ⟨a, hv.1⟩ ha, hzSite ⟨b, hv.2.1⟩ hb,
      hzSite ⟨c, hv.2.2⟩ hc, sqDist_reflect, sqDist_reflect, sqDist_reflect]
    exact ⟨D.witness_equal_distance (fOf fi) hsp.1 hsp.2.1,
           D.witness_equal_distance (fOf fi) hsp.1 hsp.2.2⟩
  · -- `face_rod_le`
    have hv := hfacesVert fi
    have hsp := hfSpec fi
    rcases htri : cert.faces[fi] with ⟨a, b, c⟩
    simp only [htri] at hv hsp
    intro ha
    rw [hzFace fi (by omega), hzSite ⟨a, hv.1⟩ ha, sqDist_reflect]
    exact D.witness_rods (fOf fi) hsp.1

/-- **Physical K5 Schur-RLT Exclusion**:
given `D: RadialStrictVoronoiCover 30 radius` matching a certified
`SchurRLTCert` (`checkSchurRLTCert cert = true`), `K5PhysicalState.ofCover D`
satisfies every hypothesis of `SchurRLT.schur_rlt_excluded`, yielding `False`. -/
theorem k5_physical_schur_rlt_excluded
    (D : RadialStrictVoronoiCover 30 radius)
    (cert : SchurRLTCert)
    (hchk : checkSchurRLTCert cert = true)
    (m : PhysicalSchurTriangulationMatch D cert) :
    False :=
  schur_rlt_excluded cert hchk (schurRLTRealizationOfCover D cert hchk m)

/-- `K1` face-isomorphism wrapper for `k5_physical_schur_rlt_excluded`. -/
theorem k5_physical_schur_rlt_k1_excluded
    (D : RadialStrictVoronoiCover 30 radius)
    (cert : SchurRLTCert)
    (hchk : checkSchurRLTCert cert = true)
    (hU : D.rho ≤ (cert.U : ℝ))
    {k1Faces : Array TriFace} {isoShift : Nat} {isoMirror : Bool}
    {isoMap isoInv : Array Nat}
    (hIso : checkK1FaceIso cert.n cert.B k1Faces cert.faces isoShift isoMirror isoMap isoInv = true)
    (m : PhysicalK1TriangulationMatch D cert.n cert.B k1Faces) :
    False :=
  k5_physical_schur_rlt_excluded D cert hchk
    (PhysicalSchurTriangulationMatch.ofK1Iso hU hIso m)

/-- Bundle-level Schur-RLT exclusion over any checked list of `SchurRLTCert`
certificates matching `D`. -/
theorem k5_physical_schur_rlt_bundle_excluded
    (D : RadialStrictVoronoiCover 30 radius)
    (certs : List SchurRLTCert)
    (hAll : certs.all checkSchurRLTCert = true)
    (hMatch : ∃ cert ∈ certs, Nonempty (PhysicalSchurTriangulationMatch D cert)) :
    False := by
  rcases hMatch with ⟨cert, hmem, ⟨m⟩⟩
  exact k5_physical_schur_rlt_excluded D cert (List.all_eq_true.mp hAll cert hmem) m

/-! ### Section 6: Full Partition-Tree Discharge (Discharging `Frontend.SkeletonRealization`'s `hK5` Hook) -/

/-- Unified K5 leaf physical discharge evidence on `D: RadialStrictVoronoiCover 30 radius`:
closes any K5 partition-tree leaf via a checked `HermitianCert` (full-cut or
ordered-anchor-phase split tree, via `K1` face isomorphism or direct oriented
match) or a checked `SchurRLTCert` (direct or via `K1` face isomorphism). -/
inductive K5LeafPhysicalDischarge (D : RadialStrictVoronoiCover 30 radius) : Prop where
  | ofHermitianK1 (cert : HermitianCert)
      (hchk : checkHermitianCert cert = true)
      (hU : D.rho ≤ (cert.U : ℝ))
      (hMatch : PhysicalK1TriangulationMatch D cert.n cert.B cert.k1Faces)
  | ofHermitianDirect (cert : HermitianCert)
      (hchk : checkHermitianCert cert = true)
      (hU : D.rho ≤ (cert.U : ℝ))
      (hMatch : PhysicalOrientedTriangulationMatch D cert.n cert.B cert.faces)
  | ofSchurRLT (cert : SchurRLTCert)
      (hchk : checkSchurRLTCert cert = true)
      (hMatch : PhysicalSchurTriangulationMatch D cert)
  | ofSchurRLTK1 (cert : SchurRLTCert)
      (hchk : checkSchurRLTCert cert = true)
      (hU : D.rho ≤ (cert.U : ℝ))
      (k1Faces : Array TriFace) (isoShift : Nat) (isoMirror : Bool)
      (isoMap isoInv : Array Nat)
      (hIso : checkK1FaceIso cert.n cert.B k1Faces cert.faces isoShift isoMirror isoMap isoInv = true)
      (hMatch : PhysicalK1TriangulationMatch D cert.n cert.B k1Faces)

theorem K5LeafPhysicalDischarge.excluded {D : RadialStrictVoronoiCover 30 radius}
    (h : K5LeafPhysicalDischarge D) : False := by
  cases h with
  | ofHermitianK1 cert hchk hU m => exact k5_physical_hermitian_excluded D cert hchk hU m
  | ofHermitianDirect cert hchk hU m => exact k5_physical_hermitian_direct_excluded D cert hchk hU m
  | ofSchurRLT cert hchk m => exact k5_physical_schur_rlt_excluded D cert hchk m
  | ofSchurRLTK1 cert hchk hU _ _ _ _ _ hIso m =>
      exact k5_physical_schur_rlt_k1_excluded D cert hchk hU hIso m

/-- **Full Partition-Tree Physical Exclusion with K5 Discharge**:
combines `Frontend.SkeletonRealization.partition_tree_unified_physical_excluded` with
`k5_physical_hermitian_excluded` and `k5_physical_schur_rlt_excluded` so every
leaf of a validated partition tree (`active` via fixed-skeleton cyclic DP or
direct physical-price leaves, `empty` automatically, `cand` via candidate-leaf
graph isomorphism and `Frontend.CandidateExit`, and `k5` via `HermitianObstruction` or
`SchurRLT`) is discharged directly on `D: RadialStrictVoronoiCover 30 radius`,
yielding `False`. -/
theorem partition_tree_with_k5_excluded
    {dom : DomainSpec} {skels : Array SkelMeta} {nLeaves : Nat} {tree : PartitionTree}
    {obs : List LeafObligation}
    (hVal : validatePartitionTree dom nLeaves tree = some obs)
    (hEmptyOk : checkAllEmptyLeaves dom skels obs = true)
    (hSkUniq : ∀ sk1 ∈ skels.toList, ∀ sk2 ∈ skels.toList, sk1.sid = sk2.sid → sk1 = sk2)
    (D : RadialStrictVoronoiCover 30 radius)
    (emb : PhysicalSkeletonEmbedding D dom skels)
    (hActive : ∀ (lid : Nat) (ob : LeafObligation),
      ob ∈ obs → ob.kind = .active lid →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true →
      ActiveLeafPhysicalDischarge D)
    (hCand : ∀ ob ∈ obs, ob.kind = .cand →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true →
      PhysicalCandEdgeMatchShifted D)
    (hK5 : ∀ ob ∈ obs, ob.kind = .k5 →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true →
      K5LeafPhysicalDischarge D) :
    False :=
  partition_tree_unified_physical_excluded hVal hEmptyOk hSkUniq D emb hActive hCand
    (fun ob hob hkind hwin => (hK5 ob hob hkind hwin).excluded)

end
end DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization
