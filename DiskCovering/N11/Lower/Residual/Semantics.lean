module

public import DiskCovering.N11.Lower.Residual.Geometry
public import DiskCovering.Exact.Root.ClosedBox
public import DiskCovering.Exact.Interval.GapAngleBox
public import DiskCovering.Energy.Graph.GraphSchurElimination
public import DiskCovering.Energy.Analytic.RadianCosineEnvelope
public import DiskCovering.N11.Lower.Classification.Targets
public import DiskCovering.N11.Lower.Residual.Certificate

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.Lower.Residual.ResidualSemantics11
open Energy.Graph (weightedEnergy weightedEnergy_le)
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)

open DiskCovering.N11.Lower.Residual.ResidualGeometry
open DiskCovering.N11.Lower.Residual.ResidualCert CertificateData.ResidualCert
open DiskCovering.N11.Lower.Classification.LowerTargets
open scoped BigOperators
noncomputable section

/-! Shared angle semantics for the ordinary residual graphs.  The variables
are the consecutive boundary gaps, so every face and every pair uses the same
coordinates. -/

def gapCoord (c : CaseData) (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle)
    (hB : c.boundaryCount ≤ 10) (i : Fin c.boundaryCount) : ℝ :=
  DiskCovering.N11.Lower.Residual.ResidualGeometry.gap c θ ⟨i.val, lt_of_lt_of_le i.isLt hB⟩

def boundaryAngle (c : CaseData) (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle)
    (n : ℕ) : ℝ :=
  if n < c.boundaryCount then DiskCovering.N11.Lower.Residual.ResidualGeometry.angleAt θ n else 2 * Real.pi

lemma boundaryAngle_gap (c : CaseData) (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle)
    (hB : c.boundaryCount ≤ 10) (i : Fin c.boundaryCount) :
    gapCoord c θ hB i =
      boundaryAngle c θ (i.val + 1) - boundaryAngle c θ i.val := by
  have hi10 : i.val < 10 := lt_of_lt_of_le i.isLt hB
  simp [gapCoord, DiskCovering.N11.Lower.Residual.ResidualGeometry.gap, boundaryAngle,
    DiskCovering.N11.Lower.Residual.ResidualGeometry.angleAt, i.isLt, hi10]

lemma gapCoord_bounds (c : CaseData) (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle)
    (hB : c.boundaryCount ≤ 10)
    (hθ : OrderedDomain c θ) (i : Fin c.boundaryCount) :
    0 ≤ gapCoord c θ hB i ∧
      gapCoord c θ hB i ≤ (Candidate.CandidateInput.gapCap : ℝ) := by
  have hh := hθ.2 ⟨i.val, lt_of_lt_of_le i.isLt hB⟩ i.isLt
  exact hh

lemma gapCoord_sum (c : CaseData) (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle)
    (hB : c.boundaryCount ≤ 10) (hshape : checkShape c = true)
    (hθ : OrderedDomain c θ) :
    ∑ i : Fin c.boundaryCount, gapCoord c θ hB i = 2 * Real.pi := by
  let f : ℕ → ℝ := fun n => boundaryAngle c θ (n + 1) - boundaryAngle c θ n
  have hconvert : (∑ i : Fin c.boundaryCount, gapCoord c θ hB i) =
      ∑ n ∈ Finset.range c.boundaryCount, f n := by
    calc
      _ = ∑ i : Fin c.boundaryCount, f i.val := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [boundaryAngle_gap]
      _ = _ := Fin.sum_univ_eq_sum_range f c.boundaryCount
  have hBpos : 0 < c.boundaryCount := by
    have hs := hshape
    simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq] at hs
    omega
  have hzero : boundaryAngle c θ 0 = 0 := by
    simp [boundaryAngle, DiskCovering.N11.Lower.Residual.ResidualGeometry.angleAt, hBpos, hθ.1]
  have hend : boundaryAngle c θ c.boundaryCount = 2 * Real.pi := by
    simp [boundaryAngle]
  rw [hconvert, Finset.sum_range_sub]
  rw [hend, hzero]
  ring

lemma actual_boundary_le (k : Fin 54) :
    (actualCases k).boundaryCount ≤ 10 := by
  have hshape := actual_cases_shape k
  have hs := hshape
  simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact hs.1.1.2.1

lemma actual_shape (k : Fin 54) : checkShape (actualCases k) = true :=
  actual_cases_shape k

lemma actual_gapCoord_sum (k : Fin 54) (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle)
    (hθ : OrderedDomain (actualCases k) θ) :
    ∑ i : Fin (actualCases k).boundaryCount,
      gapCoord (actualCases k) θ (actual_boundary_le k) i = 2 * Real.pi :=
  gapCoord_sum (actualCases k) θ (actual_boundary_le k)
    (actual_shape k) hθ

def gapVector (c : CaseData) (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle)
    (hB : c.boundaryCount ≤ 10) : Fin c.boundaryCount → ℝ :=
  fun i => gapCoord c θ hB i

def networkCast11Q (W : Network11Q) : Fin 31 → Fin 31 → ℝ :=
  fun i j => (W i j : ℝ)

private def edgeNetwork11Q {m : ℕ} (edges : Fin m → Fin 31 × Fin 31)
    (weights : Fin m → ℝ) : Fin 31 → Fin 31 → ℝ :=
  fun i j => ∑ e, if (edges e).1 ≠ (edges e).2 then
    (if (edges e).1 = i ∧ (edges e).2 = j then weights e else 0) +
    (if (edges e).1 = j ∧ (edges e).2 = i then weights e else 0)
  else 0

private theorem orientEdgeEnergy11Q (z : Fin 31 → Point)
    (a b : Fin 31) (w : ℝ) :
    ∑ i, ∑ j,
      (if a = i ∧ b = j then w else 0) * sqDist (z i) (z j) =
        w * sqDist (z a) (z b) := by
  have hinner (i : Fin 31) :
      ∑ j, (if a = i ∧ b = j then w else 0) * sqDist (z i) (z j) =
        if a = i then w * sqDist (z i) (z b) else 0 := by
    by_cases hi : a = i
    · subst i
      simp [Finset.sum_ite_eq]
    · simp [hi]
  calc
    _ = ∑ i, (if a = i then w * sqDist (z i) (z b) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hinner i
    _ = _ := by simp [Finset.sum_ite_eq]

private theorem edgeNetwork11Q_energy {m : ℕ}
    (edges : Fin m → Fin 31 × Fin 31) (weights : Fin m → ℝ)
    (z : Fin 31 → Point) :
    Energy.Graph.networkEnergy (edgeNetwork11Q edges weights) z =
      Energy.Graph.weightedEnergy edges weights z := by
  classical
  unfold Energy.Graph.networkEnergy Energy.Graph.weightedEnergy edgeNetwork11Q
  simp_rw [Finset.sum_mul]
  let term : Fin m → Fin 31 → Fin 31 → ℝ := fun e i j =>
    (if (edges e).1 ≠ (edges e).2 then
      (if (edges e).1 = i ∧ (edges e).2 = j then weights e else 0) +
      (if (edges e).1 = j ∧ (edges e).2 = i then weights e else 0)
     else 0) * sqDist (z i) (z j)
  have hswap : (∑ i, ∑ j, ∑ e, term e i j) =
      ∑ e, ∑ i, ∑ j, term e i j := by
    calc
      _ = ∑ i, ∑ e, ∑ j, term e i j := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  have hterm (e : Fin m) :
      ∑ i, ∑ j, term e i j =
        2 * weights e * sqDist (z (edges e).1) (z (edges e).2) := by
    by_cases hneq : (edges e).1 ≠ (edges e).2
    · have hsplit :
          ∑ i, ∑ j, term e i j =
            (∑ i, ∑ j,
              (if (edges e).1 = i ∧ (edges e).2 = j then weights e else 0) *
                sqDist (z i) (z j)) +
            (∑ i, ∑ j,
              (if (edges e).1 = j ∧ (edges e).2 = i then weights e else 0) *
                sqDist (z i) (z j)) := by
        simp_rw [term, ite_eq_left hneq, add_mul, Finset.sum_add_distrib]
      have h1 := orientEdgeEnergy11Q z (edges e).1 (edges e).2 (weights e)
      have h2 := orientEdgeEnergy11Q z (edges e).2 (edges e).1 (weights e)
      have h2' :
          ∑ i, ∑ j,
            (if (edges e).1 = j ∧ (edges e).2 = i then weights e else 0) *
              sqDist (z i) (z j) =
            weights e * sqDist (z (edges e).2) (z (edges e).1) := by
        simpa [and_comm] using h2
      rw [hsplit, h1, h2']
      have hdist : sqDist (z (edges e).2) (z (edges e).1) =
          sqDist (z (edges e).1) (z (edges e).2) := by
        simp [sqDist]
        ring
      rw [hdist]
      ring
    · have heq : (edges e).1 = (edges e).2 := by simpa using hneq
      have hzero : sqDist (z (edges e).1) (z (edges e).2) = 0 := by
        rw [heq]
        simp [sqDist]
      simp [term, hneq, hzero]
  simp_rw [hterm]
  have hfactor : (∑ e, 2 * weights e * sqDist (z (edges e).1) (z (edges e).2)) =
      2 * ∑ e, weights e * sqDist (z (edges e).1) (z (edges e).2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    ring
  rw [hfactor]
  ring

def residualEdgeFin31 (c : OrdinaryCertificate11)
    (hbound : ∀ e : Fin (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges
        ⟨c.boundaryCount, c.interiorCount, c.orbit, c.faces.toList⟩).length,
      (edgeAt11 c e).1 < 31 ∧ (edgeAt11 c e).2 < 31) :
    Fin (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges
      ⟨c.boundaryCount, c.interiorCount, c.orbit, c.faces.toList⟩).length →
      Fin 31 × Fin 31 :=
  fun e => (⟨(edgeAt11 c e).1, (hbound e).1⟩, ⟨(edgeAt11 c e).2, (hbound e).2⟩)

def residualWeight11R {m : ℕ} (s : Stress11) (e : Fin m) : ℝ :=
  ((s.weightNumerators[e.val]?.getD 0 : ℕ) : ℝ) / (2^100 : ℝ)

def ordinaryGraphData11 (c : OrdinaryCertificate11) : CaseData :=
  ⟨c.boundaryCount, c.interiorCount, c.orbit, c.faces.toList⟩

theorem ordinaryIdentityCheck_shape (c : OrdinaryCertificate11)
    (hidentity : ordinaryIdentityCheck c = true) :
    checkShape (ordinaryGraphData11 c) = true := by
  unfold ordinaryIdentityCheck at hidentity
  by_cases hi : c.entryIndex < 53
  · simp [hi] at hidentity
    let k : Fin 54 := ⟨c.entryIndex + 1, by omega⟩
    rcases hidentity with ⟨_, _, _, htype, hfaces, _⟩
    have htypes := htype.trans (DiskCovering.N11.Lower.Residual.ResidualGeometry.actual_cases_identity k).symm
    have hBactual : c.boundaryCount = (actualCases k).boundaryCount :=
      congrArg Prod.fst htypes
    have hIactual : c.interiorCount = (actualCases k).interiorCount :=
      congrArg Prod.fst (congrArg Prod.snd htypes)
    have hOactual : c.orbit = (actualCases k).orbit :=
      congrArg Prod.snd (congrArg Prod.snd htypes)
    change checkShape ⟨c.boundaryCount, c.interiorCount, c.orbit, c.faces.toList⟩ = true
    rw [hBactual, hIactual, hOactual, hfaces]
    exact DiskCovering.N11.Lower.Residual.ResidualGeometry.actual_cases_shape k
  · simp [hi] at hidentity

theorem edgeAt11_bounds_of_checkShape (c : OrdinaryCertificate11)
    (hshape : checkShape (ordinaryGraphData11 c) = true)
    (e : Fin (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges (ordinaryGraphData11 c)).length) :
    (edgeAt11 c e).1 < 31 ∧ (edgeAt11 c e).2 < 31 := by
  have hdecoded := hshape
  simp only [ordinaryGraphData11, checkShape, Bool.and_eq_true,
    List.all_eq_true] at hdecoded
  have hnode : nodeCount (ordinaryGraphData11 c) ≤ 31 :=
    (of_decide_eq_true hdecoded.1.1).2.2.2.2.2
  have hmem : edgeAt11 c e ∈ DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges (ordinaryGraphData11 c) := by
    change (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges (ordinaryGraphData11 c)).get e ∈ _
    exact List.get_mem _ e
  have hedge := hdecoded.2 (edgeAt11 c e) hmem
  have hedge' := of_decide_eq_true hedge
  rcases hedge' with ⟨h1, h2⟩
  exact ⟨lt_of_lt_of_le h1 hnode, lt_of_lt_of_le h2 hnode⟩

private theorem edgeEntryCast11 (a b : ℕ) (ha : a < 31) (hb : b < 31)
    (i j : Fin 31) (w : ℚ) :
    (((if a ≠ b then
        (if a = i.val ∧ b = j.val then w else 0) +
        (if a = j.val ∧ b = i.val then w else 0)
      else 0) : ℚ) : ℝ) =
      if (⟨a, ha⟩ : Fin 31) ≠ ⟨b, hb⟩ then
        (if (⟨a, ha⟩ : Fin 31) = i ∧ (⟨b, hb⟩ : Fin 31) = j then (w : ℝ) else 0) +
        (if (⟨a, ha⟩ : Fin 31) = j ∧ (⟨b, hb⟩ : Fin 31) = i then (w : ℝ) else 0)
      else 0 := by
  by_cases hab : a = b
  · have hn : ¬ a ≠ b := by intro h; exact h hab
    have hfinEq : (⟨a, ha⟩ : Fin 31) = ⟨b, hb⟩ := Fin.ext hab
    have hnfin : ¬ ((⟨a, ha⟩ : Fin 31) ≠ ⟨b, hb⟩) := by
      intro h
      exact h hfinEq
    simp only [ite_eq_right hn, ite_eq_right hnfin]
    norm_num
  · have hfin : (⟨a, ha⟩ : Fin 31) ≠ ⟨b, hb⟩ := by
      intro heq
      apply hab
      exact congrArg Fin.val heq
    simp only [ite_eq_left hab, ite_eq_left hfin]
    rw [Rat.cast_add]
    have castIf (p : Prop) [Decidable p] (q : ℚ) :
        ((if p then q else 0 : ℚ) : ℝ) = if p then (q : ℝ) else 0 := by
      by_cases hp : p <;> simp [hp]
    rw [castIf (a = i.val ∧ b = j.val) w]
    rw [castIf (a = j.val ∧ b = i.val) w]
    simp only [Fin.ext_iff]

/-- The exact rational numerator network is the same graph energy as the
stored edge weights on `completeEdges`; the only premise is the finite bound
needed to embed each actual endpoint in the fixed `Fin 31` carrier. -/
theorem initialNetwork11Q_weightedEnergy_eq (c : OrdinaryCertificate11)
    (s : Stress11)
    (hshape : checkShape (ordinaryGraphData11 c) = true)
    (z : Fin 31 → Point) :
    Energy.Graph.networkEnergy (networkCast11Q (initialNetwork11Q c s)) z =
      Energy.Graph.weightedEnergy
        (residualEdgeFin31 c (edgeAt11_bounds_of_checkShape c hshape))
        (residualWeight11R s) z := by
  let hbound := edgeAt11_bounds_of_checkShape c hshape
  change ∀ e : Fin (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges
      ⟨c.boundaryCount, c.interiorCount, c.orbit, c.faces.toList⟩).length,
      (edgeAt11 c e).1 < 31 ∧ (edgeAt11 c e).2 < 31 at hbound
  have hmatrix : networkCast11Q (initialNetwork11Q c s) =
      edgeNetwork11Q (residualEdgeFin31 c hbound) (residualWeight11R s) := by
    funext i j
    simp only [networkCast11Q, initialNetwork11Q, edgeNetwork11Q, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hentry := edgeEntryCast11 (edgeAt11 c e).1 (edgeAt11 c e).2
      (hbound e).1 (hbound e).2 i j
      (((s.weightNumerators[e.val]?.getD 0 : ℕ) : ℚ) / (2^100 : ℚ))
    simpa only [edgeAt11, residualEdgeFin31, residualWeight11R,
      Fin.ext_iff, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
      Rat.cast_ofNat] using hentry
  rw [hmatrix]
  exact edgeNetwork11Q_energy (residualEdgeFin31 c hbound)
    (residualWeight11R s) z

lemma initialNetwork11Q_symmetric (c : OrdinaryCertificate11) (s : Stress11) :
    ∀ i j, initialNetwork11Q c s i j = initialNetwork11Q c s j i := by
  intro i j
  unfold initialNetwork11Q
  apply Finset.sum_congr rfl
  intro e he
  let edge := edgeAt11 c e
  by_cases hloop : edge.1 ≠ edge.2
  · simp [edge, hloop]
    ring
  · simp [edge, hloop]

lemma initialNetwork11Q_zero_diagonal (c : OrdinaryCertificate11) (s : Stress11) :
    ∀ i, initialNetwork11Q c s i i = 0 := by
  intro i
  unfold initialNetwork11Q
  apply Finset.sum_eq_zero
  intro e he
  let edge := edgeAt11 c e
  by_cases hloop : edge.1 ≠ edge.2
  · have hself : ¬ (edge.1 = i.val ∧ edge.2 = i.val) := by
      intro h
      exact hloop (h.1.trans h.2.symm)
    simp [edge, hloop, hself]
  · simp [edge, hloop]

lemma initialNetwork11Q_nonnegative (c : OrdinaryCertificate11) (s : Stress11) :
    ∀ i j, 0 ≤ initialNetwork11Q c s i j := by
  intro i j
  unfold initialNetwork11Q
  apply Finset.sum_nonneg
  intro e he
  let edge := edgeAt11 c e
  let weight := ((s.weightNumerators[e.val]?.getD 0 : ℕ) : ℚ) / (2^100 : ℚ)
  have hweight : 0 ≤ weight := by
    dsimp [weight]
    positivity
  by_cases hloop : edge.1 ≠ edge.2
  · have hfirst : 0 ≤ (if edge.1 = i.val ∧ edge.2 = j.val then weight else 0) := by
      split_ifs <;> positivity
    have hsecond : 0 ≤ (if edge.1 = j.val ∧ edge.2 = i.val then weight else 0) := by
      split_ifs <;> positivity
    simpa [edge, weight, hloop] using add_nonneg hfirst hsecond
  · simp [edge, hloop]

theorem initialNetwork11Q_invariants (c : OrdinaryCertificate11) (s : Stress11) :
    (∀ i j, initialNetwork11Q c s i j = initialNetwork11Q c s j i) ∧
    (∀ i, initialNetwork11Q c s i i = 0) ∧
    (∀ i j, 0 ≤ initialNetwork11Q c s i j) := by
  exact ⟨initialNetwork11Q_symmetric c s,
    initialNetwork11Q_zero_diagonal c s,
    initialNetwork11Q_nonnegative c s⟩

private theorem listGetSum11 (xs : List ℕ) :
    (∑ i : Fin xs.length, xs[i.val]) = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
        Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
        List.sum_cons]
      simp [ih]

private theorem arrayNatFinSum11 (a : Array ℕ) :
    (∑ i : Fin a.size, a[i.val]?.getD 0) = a.sum := by
  calc
    _ = ∑ i : Fin a.size, a[i.val] := by
      apply Finset.sum_congr rfl
      intro i hi
      simp
    _ = ∑ i : Fin a.size, a[i] := by
      apply Finset.sum_congr rfl
      intro i hi
      rfl
    _ = ∑ i : Fin a.size, a.toList[i] := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Array.getElem_fin_eq_getElem_toList
    _ = a.toList.sum := by
      apply listGetSum11
    _ = a.sum := Array.sum_toList

private theorem residualWeight11R_sum_one (c : OrdinaryCertificate11) (s : Stress11)
    (hsize : s.weightNumerators.size = (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges
      ⟨c.boundaryCount, c.interiorCount, c.orbit, c.faces.toList⟩).length)
    (hsum : s.weightNumerators.sum = 2^100) :
    (∑ e : Fin (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges
      ⟨c.boundaryCount, c.interiorCount, c.orbit, c.faces.toList⟩).length,
      residualWeight11R s e) = 1 := by
  rw [← hsize]
  change ∑ e : Fin s.weightNumerators.size,
      ((s.weightNumerators[e.val]?.getD 0 : ℕ) : ℝ) / (2^100 : ℝ) = 1
  rw [← Finset.sum_div]
  have hcast :
      (∑ e : Fin s.weightNumerators.size,
        (s.weightNumerators[e.val]?.getD 0 : ℕ) : ℝ) =
        (s.weightNumerators.sum : ℝ) := by
    exact_mod_cast arrayNatFinSum11 s.weightNumerators
  rw [hcast, hsum]
  norm_num

/-- A normalized positive stress assigns a convex average of the actual
auxiliary squared rod lengths.  This is the radius upper bound used before
the separate Schur/floor lower-bound argument. -/
theorem stressWeightedEnergy_le_rho_sq (c : OrdinaryCertificate11)
    (s : Stress11)
    (hshape : checkShape (ordinaryGraphData11 c) = true)
    (hsize : s.weightNumerators.size =
      (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges (ordinaryGraphData11 c)).length)
    (hsum : s.weightNumerators.sum = 2^100)
    (z : Fin 31 → Point) (ρ : ℝ)
    (hrods : ∀ e : Fin (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges
      (ordinaryGraphData11 c)).length,
      length (vsub (z (residualEdgeFin31 c
        (edgeAt11_bounds_of_checkShape c hshape) e).1)
        (z (residualEdgeFin31 c
        (edgeAt11_bounds_of_checkShape c hshape) e).2)) ≤ ρ) :
    Energy.Graph.weightedEnergy
      (residualEdgeFin31 c (edgeAt11_bounds_of_checkShape c hshape))
      (residualWeight11R s) z ≤ ρ^2 := by
  let edges := residualEdgeFin31 c (edgeAt11_bounds_of_checkShape c hshape)
  have hweights : ∀ e : Fin (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges
      (ordinaryGraphData11 c)).length, 0 ≤ residualWeight11R s e := by
    intro e
    simp only [residualWeight11R]
    positivity
  have hweightSum : ∑ e : Fin (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges
      (ordinaryGraphData11 c)).length, residualWeight11R s e = 1 :=
    residualWeight11R_sum_one c s hsize hsum
  have hsq : ∀ e : Fin (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges
      (ordinaryGraphData11 c)).length,
      sqDist (z (edges e).1) (z (edges e).2) ≤ ρ^2 := by
    intro e
    have hlenSq : length (vsub (z (edges e).1) (z (edges e).2))^2 =
        sqDist (z (edges e).1) (z (edges e).2) := by
      simpa [vsub, sqNorm, sqDist] using
        (length_sq (vsub (z (edges e).1) (z (edges e).2)))
    have hlen := hrods e
    have hlenNonneg := length_nonneg (vsub (z (edges e).1) (z (edges e).2))
    nlinarith
  exact Energy.Graph.weightedEnergy_le edges (residualWeight11R s) z
    (ρ^2) hweights hweightSum hsq

/-- The previous energy bound instantiated by a genuine realization of the
certificate's graph. -/
theorem realizedStressWeightedEnergy_le_rho_sq (c : OrdinaryCertificate11)
    (s : Stress11) (hshape : checkShape (ordinaryGraphData11 c) = true)
    (hsize : s.weightNumerators.size =
      (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges (ordinaryGraphData11 c)).length)
    (hsum : s.weightNumerators.sum = 2^100)
    (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle) (z : ℕ → Point) (ρ : ℝ)
    (hreal : DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization (ordinaryGraphData11 c) θ z ρ) :
    Energy.Graph.weightedEnergy
      (residualEdgeFin31 c (edgeAt11_bounds_of_checkShape c hshape))
      (residualWeight11R s) (fun i => z i.val) ≤ ρ^2 := by
  let hbound := edgeAt11_bounds_of_checkShape c hshape
  have hrods : ∀ e : Fin (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges
      (ordinaryGraphData11 c)).length,
      length (vsub ((fun i : Fin 31 => z i.val)
        (residualEdgeFin31 c hbound e).1)
        ((fun i : Fin 31 => z i.val)
        (residualEdgeFin31 c hbound e).2)) ≤ ρ := by
    intro e
    have hmem : edgeAt11 c e ∈
        DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges (ordinaryGraphData11 c) := by
      change (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges (ordinaryGraphData11 c)).get e ∈ _
      exact List.get_mem _ e
    simpa [residualEdgeFin31, hbound] using hreal.2.2.2
      (edgeAt11 c e) hmem
  exact stressWeightedEnergy_le_rho_sq c s hshape hsize hsum
    (fun i => z i.val) ρ hrods

private def unorderedPairs31 : Finset (Fin 31 × Fin 31) :=
  Finset.univ.filter fun e => e.1 < e.2

private theorem pairTable_mem_iff (B i j : ℕ) :
    (i, j) ∈ pairTable B ↔ i < j ∧ j < B := by
  simp [pairTable, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  omega

/-- A symmetric zero-diagonal conductance matrix stores one undirected edge
twice; with the conventional half factor its energy is the sum over `i < j`.
-/
private theorem networkEnergy_eq_unorderedPairs31
    (W : Fin 31 → Fin 31 → ℝ) (z : Fin 31 → Point)
    (hsym : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0) :
    Energy.Graph.networkEnergy W z =
      ∑ e ∈ unorderedPairs31, W e.1 e.2 * sqDist (z e.1) (z e.2) := by
  classical
  let f : Fin 31 → Fin 31 → ℝ := fun i j =>
    W i j * sqDist (z i) (z j)
  have hdist (i j : Fin 31) :
      sqDist (z i) (z j) = sqDist (z j) (z i) := by
    unfold sqDist
    ring
  have hdecomp :
      (∑ i, ∑ j, f i j) =
        (∑ i, ∑ j, if i < j then f i j else 0) +
          (∑ i, ∑ j, if j < i then f i j else 0) +
          (∑ i, ∑ j, if i = j then f i j else 0) := by
    calc
      _ = ∑ i : Fin 31, ∑ j : Fin 31,
          ((if i < j then f i j else 0) +
          (if j < i then f i j else 0) +
          (if i = j then f i j else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rcases lt_trichotomy i j with hij | heq | hji
        · have hji' : ¬ j < i := by omega
          have hneq : i ≠ j := by omega
          simp [hij, hji', hneq]
        · subst j
          simp
        · have hij' : ¬ i < j := by omega
          have hneq : i ≠ j := by omega
          simp [hji, hij', hneq]
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  have hdiagSum : (∑ i, ∑ j, if i = j then f i j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    by_cases heq : i = j
    · subst j
      simp [f, hdiag]
    · simp [heq]
  have hswap :
      (∑ i, ∑ j, if j < i then f i j else 0) =
        ∑ i, ∑ j, if i < j then f i j else 0 := by
    calc
      _ = ∑ j, ∑ i, if j < i then f i j else 0 := Finset.sum_comm
      _ = ∑ i, ∑ j, if i < j then W j i * sqDist (z j) (z i) else 0 := rfl
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hij : i < j
        · simp [hij, f, hsym j i, hdist j i]
        · simp [hij]
  have hupper :
      (∑ i, ∑ j, if i < j then f i j else 0) =
        ∑ e ∈ unorderedPairs31, W e.1 e.2 * sqDist (z e.1) (z e.2) := by
    calc
      _ = ∑ e : Fin 31 × Fin 31,
          if e.1 < e.2 then W e.1 e.2 * sqDist (z e.1) (z e.2) else 0 := by
        symm
        exact Fintype.sum_prod_type' (fun i j =>
          if i < j then W i j * sqDist (z i) (z j) else 0)
      _ = _ := by simp [unorderedPairs31, Finset.sum_filter]
  unfold Energy.Graph.networkEnergy
  rw [hdecomp, hswap, hdiagSum, hupper]
  ring

/-- Any collection of distinct `i < j` conductance terms is bounded by the
full energy of a symmetric nonnegative network. -/
private theorem unorderedPairSubsetEnergy_le_networkEnergy
    (W : Fin 31 → Fin 31 → ℝ) (z : Fin 31 → Point)
    (pairs : Finset (Fin 31 × Fin 31)) (w : Fin 31 × Fin 31 → ℝ)
    (hsym : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (hWnonneg : ∀ i j, 0 ≤ W i j)
    (hsubset : pairs ⊆ unorderedPairs31)
    (hw : ∀ e ∈ pairs, 0 ≤ w e ∧ w e ≤ W e.1 e.2) :
    (∑ e ∈ pairs, w e * sqDist (z e.1) (z e.2)) ≤
      Energy.Graph.networkEnergy W z := by
  calc
    _ ≤ ∑ e ∈ pairs, W e.1 e.2 * sqDist (z e.1) (z e.2) := by
      apply Finset.sum_le_sum
      intro e he
      exact mul_le_mul_of_nonneg_right (hw e he).2
        (by unfold sqDist; positivity)
    _ ≤ ∑ e ∈ unorderedPairs31,
          W e.1 e.2 * sqDist (z e.1) (z e.2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro e heU heNot
      exact mul_nonneg (hWnonneg e.1 e.2)
        (by unfold sqDist; positivity)
    _ = Energy.Graph.networkEnergy W z :=
      (networkEnergy_eq_unorderedPairs31 W z hsym hdiag).symm

lemma flatGet_flatOfNetwork11Q (W : Network11Q) (i j : Fin 31) :
    flatGet11Q (flatOfNetwork11Q W) i j = W i j := by
  have hidx : i.val * 31 + j.val < 961 := by omega
  have hrow : (i.val * 31 + j.val) / 31 = i.val := by omega
  have hcol : (i.val * 31 + j.val) % 31 = j.val := by omega
  simp [flatGet11Q, flatOfNetwork11Q, flatIndexRow11Q,
    flatIndexCol11Q, hidx, hrow, hcol]

lemma flatNetworkTotal_eq (W : FlatNetwork11Q) (p : Fin 31) :
    flatNetworkTotal11Q W p =
      networkTotal11Q (networkOfFlat11Q W) p := rfl

lemma flatDegree_eq (W : FlatNetwork11Q) (p : Fin 31) :
    flatDegree11Q W p = degree11Q (networkOfFlat11Q W) p := rfl

lemma flatMinimumDegreePivot_eq (W : FlatNetwork11Q) (free : List (Fin 31)) :
    flatMinimumDegreePivot11Q W free =
      minimumDegreePivot11Q (networkOfFlat11Q W) free := by
  cases free with
  | nil => rfl
  | cons p rest =>
      simp [flatMinimumDegreePivot11Q, minimumDegreePivot11Q, flatDegree_eq]

lemma networkOfFlat_flatEliminate11Q (W : FlatNetwork11Q) (p : Fin 31) :
    networkOfFlat11Q (flatEliminate11Q W p) =
      eliminate11Q (networkOfFlat11Q W) p := by
  funext i j
  simp [networkOfFlat11Q, flatEliminate11Q, flatGet_flatOfNetwork11Q,
    flatNetworkTotal_eq, eliminate11Q, networkTotal11Q]

theorem replayFlatMinimumDegree11Q_spec (W : FlatNetwork11Q)
    (free : List (Fin 31)) (fuel : ℕ) :
    (replayFlatMinimumDegree11Q W free fuel).map networkOfFlat11Q =
      replayMinimumDegree11Q (networkOfFlat11Q W) free fuel := by
  induction fuel generalizing W free with
  | zero =>
      simp [replayFlatMinimumDegree11Q, replayMinimumDegree11Q]
  | succ fuel ih =>
      simp only [replayFlatMinimumDegree11Q, replayMinimumDegree11Q,
        flatMinimumDegreePivot_eq]
      cases minimumDegreePivot11Q (networkOfFlat11Q W) free with
      | none => simp
      | some p =>
          by_cases hden : 0 < networkTotal11Q (networkOfFlat11Q W) p
          · simp [hden, flatNetworkTotal_eq,
              networkOfFlat_flatEliminate11Q, ih]
          · simp [hden, flatNetworkTotal_eq]

lemma networkOfFlat_flatInitial11Q (c : OrdinaryCertificate11) (s : Stress11) :
    networkOfFlat11Q (flatInitialNetwork11Q c s) = initialNetwork11Q c s := by
  funext i j
  exact flatGet_flatOfNetwork11Q _ _ _

theorem finalFlatNetwork11Q_spec (c : OrdinaryCertificate11) (s : Stress11) :
    (finalFlatNetwork11Q c s).map networkOfFlat11Q = finalNetwork11Q c s := by
  unfold finalFlatNetwork11Q finalNetwork11Q
  rw [replayFlatMinimumDegree11Q_spec]
  rw [networkOfFlat_flatInitial11Q]

theorem tightenExactFast_spec {n : ℕ} (sumLo sumHi : ℚ) (fuel : ℕ)
    (b : GapBox n) :
    tightenExactFast? sumLo sumHi fuel b =
      Exact.Interval.GapAngleBox.tightenExact? sumLo sumHi fuel b := by
  induction fuel generalizing b with
  | zero => rfl
  | succ fuel ih =>
      cases hstep : Exact.Interval.GapAngleBox.tightenOnce? b sumLo sumHi with
      | none =>
          simp [tightenExactFast?, Exact.Interval.GapAngleBox.tightenExact?, hstep]
      | some b' =>
          by_cases hstable : b' = b
          · subst b'
            have hfixed : ∀ m,
                Exact.Interval.GapAngleBox.tightenExact? sumLo sumHi m b = some b := by
              intro m
              induction m with
              | zero => rfl
              | succ m ihm =>
                  simp [Exact.Interval.GapAngleBox.tightenExact?, hstep, ihm]
            simp [tightenExactFast?, Exact.Interval.GapAngleBox.tightenExact?, hstep]
            rw [hfixed fuel]
          · simp [tightenExactFast?, Exact.Interval.GapAngleBox.tightenExact?,
              hstep, hstable, ih]

theorem downwardFloor11Check_sound (d : ℕ) (scaled : ℚ)
    (h : downwardFloor11Check d scaled = true) :
    (d : ℚ) ≤ scaled ∧ scaled < (d : ℚ) + 1 := by
  have h' := of_decide_eq_true h
  exact ⟨h'.2.1, h'.2.2⟩

theorem downwardPair11Check_sound (c : OrdinaryCertificate11) (s : Stress11)
    (W : FlatNetwork11Q) (pIndex : Fin c.pairs.size)
    (h : downwardPair11Check c s W pIndex = true) :
    let pair := c.pairs[pIndex.val]?.getD (0, 0)
    ∃ hi : pair.1 < 31 ∧ pair.2 < 31,
      pair.1 < pair.2 ∧ pair.2 < c.boundaryCount ∧
        (s.downwardNumerators[pIndex.val]?.getD 0 : ℚ) ≤
          2 * flatGet11Q W ⟨pair.1, hi.1⟩ ⟨pair.2, hi.2⟩ * (2^70 : ℚ) ∧
        2 * flatGet11Q W ⟨pair.1, hi.1⟩ ⟨pair.2, hi.2⟩ * (2^70 : ℚ) <
          (s.downwardNumerators[pIndex.val]?.getD 0 : ℚ) + 1 := by
  let pair := c.pairs[pIndex.val]?.getD (0, 0)
  change (if hi : pair.1 < 31 ∧ pair.2 < 31 then
      let i : Fin 31 := ⟨pair.1, hi.1⟩
      let j : Fin 31 := ⟨pair.2, hi.2⟩
      let d := s.downwardNumerators[pIndex.val]?.getD 0
      let scaled := 2 * flatGet11Q W i j * (2^70 : ℚ)
      decide (pair.1 < pair.2 ∧ pair.2 < c.boundaryCount) &&
        downwardFloor11Check d scaled
    else false) = true at h
  by_cases hi : pair.1 < 31 ∧ pair.2 < 31
  · have hparts :
        (pair.1 < pair.2 ∧ pair.2 < c.boundaryCount) ∧
          downwardFloor11Check (s.downwardNumerators[pIndex.val]?.getD 0)
            (2 * flatGet11Q W ⟨pair.1, hi.1⟩ ⟨pair.2, hi.2⟩ * (2^70 : ℚ)) = true := by
      simpa [hi] using h
    have hfloor := downwardFloor11Check_sound
      (s.downwardNumerators[pIndex.val]?.getD 0)
      (2 * flatGet11Q W ⟨pair.1, hi.1⟩ ⟨pair.2, hi.2⟩ * (2^70 : ℚ)) hparts.2
    exact ⟨hi, hparts.1.1, hparts.1.2, hfloor.1, hfloor.2⟩
  · simp [hi] at h

theorem downwardReplay11Check_sound (c : OrdinaryCertificate11) (s : Stress11)
    (h : downwardReplay11Check c s = true) :
    ∃ W, finalFlatNetwork11Q c s = some W ∧
      ∀ pIndex : Fin c.pairs.size,
        let pair := c.pairs[pIndex.val]?.getD (0, 0)
        ∃ hi : pair.1 < 31 ∧ pair.2 < 31,
          pair.1 < pair.2 ∧ pair.2 < c.boundaryCount ∧
            (s.downwardNumerators[pIndex.val]?.getD 0 : ℚ) ≤
              2 * flatGet11Q W ⟨pair.1, hi.1⟩ ⟨pair.2, hi.2⟩ * (2^70 : ℚ) ∧
            2 * flatGet11Q W ⟨pair.1, hi.1⟩ ⟨pair.2, hi.2⟩ * (2^70 : ℚ) <
              (s.downwardNumerators[pIndex.val]?.getD 0 : ℚ) + 1 := by
  unfold downwardReplay11Check at h
  cases hfinal : finalFlatNetwork11Q c s with
  | none => simp [hfinal] at h
  | some W =>
      refine ⟨W, rfl, ?_⟩
      have hall : (List.finRange c.pairs.size).all
          (downwardPair11Check c s W) = true := by
        simpa only [hfinal] using h
      intro pIndex
      exact downwardPair11Check_sound c s W pIndex
        ((List.all_eq_true.mp hall) pIndex (by simp))

lemma networkTotal11Q_cast (W : Network11Q) (p : Fin 31) :
    (networkTotal11Q W p : ℝ) =
      Energy.Graph.networkTotal (networkCast11Q W) p := by
  simp [networkTotal11Q, Energy.Graph.networkTotal,
    networkCast11Q]

lemma eliminate11Q_cast (W : Network11Q) (p : Fin 31) :
    networkCast11Q (eliminate11Q W p) =
      Energy.Graph.schurEliminate (networkCast11Q W) p := by
  funext i j
  by_cases hzero : i = p ∨ j = p ∨ i = j
  · simp [networkCast11Q, eliminate11Q,
      Energy.Graph.schurEliminate, hzero]
  · simp [networkCast11Q, eliminate11Q,
      Energy.Graph.schurEliminate, hzero,
      networkTotal11Q_cast]

lemma eliminate11Q_invariants (W : Network11Q) (p : Fin 31)
    (hsym : ∀ i j, W i j = W j i)
    (hnonneg : ∀ i j, 0 ≤ W i j)
    (hden : 0 < networkTotal11Q W p) :
    (∀ i j, eliminate11Q W p i j = eliminate11Q W p j i) ∧
    (∀ i, eliminate11Q W p i i = 0) ∧
    (∀ i j, 0 ≤ eliminate11Q W p i j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    by_cases hz : i = p ∨ j = p ∨ i = j
    · have hz' : j = p ∨ i = p ∨ j = i := by
        rcases hz with hip | hjp | hij
        · exact Or.inr (Or.inl hip)
        · exact Or.inl hjp
        · exact Or.inr (Or.inr hij.symm)
      simp [eliminate11Q, hz, hz']
    · have hz' : ¬ (j = p ∨ i = p ∨ j = i) := by
        intro h
        rcases h with hjp | hip | hji
        · exact hz (Or.inr (Or.inl hjp))
        · exact hz (Or.inl hip)
        · exact hz (Or.inr (Or.inr hji.symm))
      simp only [eliminate11Q, ite_eq_right hz, ite_eq_right hz']
      rw [hsym j i, hsym j p, hsym p i]
      ring
  · intro i
    simp [eliminate11Q]
  · intro i j
    by_cases hz : i = p ∨ j = p ∨ i = j
    · simp [eliminate11Q, hz]
    · simp only [eliminate11Q, ite_eq_right hz]
      exact add_nonneg (hnonneg i j)
        (div_nonneg (mul_nonneg (hnonneg i p) (hnonneg p j)) hden.le)

theorem schurCast_energy_le (W : Network11Q) (p : Fin 31)
    (z : Fin 31 → Point)
    (hsym : ∀ i j, W i j = W j i)
    (hdiag : ∀ i, W i i = 0)
    (hnonneg : ∀ i j, 0 ≤ W i j)
    (hden : 0 < networkTotal11Q W p) :
    Energy.Graph.networkEnergy
        (networkCast11Q (eliminate11Q W p)) z ≤
      Energy.Graph.networkEnergy (networkCast11Q W) z := by
  rw [eliminate11Q_cast W p]
  exact Energy.Graph.schurEliminate_energy_le
    (networkCast11Q W) p z
    (by intro i j; change (W i j : ℝ) = (W j i : ℝ); exact_mod_cast hsym i j)
    (by intro i; change (W i i : ℝ) = 0; exact_mod_cast hdiag i)
    (by intro i j; change (0 : ℝ) ≤ (W i j : ℝ); exact_mod_cast hnonneg i j)
    (by
      have hpos : 0 < (networkTotal11Q W p : ℝ) := by exact_mod_cast hden
      rw [← networkTotal11Q_cast]
      exact hpos)

/-- A successful replay records a positive pivot denominator and a successful
recursive replay of the exact Schur update.  This is the first-step
projection used to expose the full accepted pivot chain by induction. -/
theorem replayMinimumDegree11Q_success_step (W : Network11Q)
    (free : List (Fin 31)) (fuel : ℕ) (Wfinal : Network11Q) (p : Fin 31)
    (hreplay : replayMinimumDegree11Q W free (fuel + 1) = some Wfinal)
    (hp : minimumDegreePivot11Q W free = some p) :
    0 < networkTotal11Q W p ∧
      replayMinimumDegree11Q (eliminate11Q W p)
        (free.filter fun q => q ≠ p) fuel = some Wfinal := by
  have hstep := hreplay
  simp only [replayMinimumDegree11Q, hp] at hstep
  by_cases hden : 0 < networkTotal11Q W p
  · constructor
    · exact hden
    · simpa [hden] using hstep
  · simp [hden] at hstep

theorem replayMinimumDegree11Q_energy_le (W : Network11Q)
    (free : List (Fin 31)) (fuel : ℕ) (Wfinal : Network11Q)
    (z : Fin 31 → Point)
    (hsym : ∀ i j, W i j = W j i)
    (hdiag : ∀ i, W i i = 0)
    (hnonneg : ∀ i j, 0 ≤ W i j)
    (hreplay : replayMinimumDegree11Q W free fuel = some Wfinal) :
    Energy.Graph.networkEnergy (networkCast11Q Wfinal) z ≤
      Energy.Graph.networkEnergy (networkCast11Q W) z := by
  induction fuel generalizing W free Wfinal z hsym hdiag hnonneg with
  | zero =>
      simp only [replayMinimumDegree11Q] at hreplay
      split at hreplay
      · cases hreplay
        exact le_rfl
      · contradiction
  | succ fuel ih =>
      cases free with
      | nil =>
          simp [replayMinimumDegree11Q, minimumDegreePivot11Q] at hreplay
          cases hreplay
          exact le_rfl
      | cons head tail =>
          cases hp : minimumDegreePivot11Q W (head :: tail) with
          | none => simp [minimumDegreePivot11Q] at hp
          | some p =>
              by_cases hden : 0 < networkTotal11Q W p
              · have hnext : replayMinimumDegree11Q (eliminate11Q W p)
                    ((head :: tail).filter fun q => q ≠ p) fuel = some Wfinal := by
                  simpa [replayMinimumDegree11Q, hp, hden] using hreplay
                rcases eliminate11Q_invariants W p hsym hnonneg hden with
                  ⟨hsym', hdiag', hnonneg'⟩
                exact (ih (W := eliminate11Q W p)
                  (free := (head :: tail).filter fun q => q ≠ p)
                  (Wfinal := Wfinal) (z := z) hsym' hdiag' hnonneg' hnext).trans
                  (schurCast_energy_le W p z hsym hdiag hnonneg hden)
              · simp [replayMinimumDegree11Q, hp, hden] at hreplay

/-- Successful elimination preserves the matrix invariants required by the
unordered pair energy bound. -/
theorem replayMinimumDegree11Q_invariants (W : Network11Q)
    (free : List (Fin 31)) (fuel : ℕ) (Wfinal : Network11Q)
    (hsym : ∀ i j, W i j = W j i)
    (hdiag : ∀ i, W i i = 0)
    (hnonneg : ∀ i j, 0 ≤ W i j)
    (hreplay : replayMinimumDegree11Q W free fuel = some Wfinal) :
    (∀ i j, Wfinal i j = Wfinal j i) ∧
      (∀ i, Wfinal i i = 0) ∧
      (∀ i j, 0 ≤ Wfinal i j) := by
  induction fuel generalizing W free Wfinal with
  | zero =>
      simp only [replayMinimumDegree11Q] at hreplay
      split at hreplay
      · cases hreplay
        exact ⟨hsym, hdiag, hnonneg⟩
      · contradiction
  | succ fuel ih =>
      cases free with
      | nil =>
          simp [replayMinimumDegree11Q, minimumDegreePivot11Q] at hreplay
          cases hreplay
          exact ⟨hsym, hdiag, hnonneg⟩
      | cons head tail =>
          cases hp : minimumDegreePivot11Q W (head :: tail) with
          | none =>
              simp [minimumDegreePivot11Q] at hp
          | some p =>
              obtain ⟨hden, hnext⟩ := replayMinimumDegree11Q_success_step
                W (head :: tail) fuel Wfinal p hreplay hp
              obtain ⟨hsym', hdiag', hnonneg'⟩ :=
                eliminate11Q_invariants W p hsym hnonneg hden
              exact ih (W := eliminate11Q W p)
                (free := (head :: tail).filter fun q => q ≠ p)
                (Wfinal := Wfinal) hsym' hdiag' hnonneg' hnext

private theorem residual_argument_abs_le_seven (q : ℚ)
    (h0 : 0 ≤ q) (h7 : q ≤ 7) : |q| ≤ (7 : ℚ) := by
  rw [abs_le]
  constructor <;> linarith

private theorem residual_pi_bounds :
    (piLowerQ : ℝ) < Real.pi ∧ Real.pi < (piUpperQ : ℝ) := by
  constructor
  · have h := Real.pi_gt_d20
    norm_num [piLowerQ] at h ⊢
    exact h
  · have h := Real.pi_lt_d20
    norm_num [piUpperQ] at h ⊢
    exact h

private theorem residual_sumLower_lt_twoPi :
    (sumLowerQ : ℝ) < 2 * Real.pi := by
  have h := mul_lt_mul_of_pos_left residual_pi_bounds.1
    (by norm_num : (0 : ℝ) < 2)
  simpa [sumLowerQ] using h

private theorem residual_sin_enclosed (q : ℚ) (h0 : 0 ≤ q) (h7 : q ≤ 7) :
    (Exact.Interval.RationalTrig.sinTaylor q : ℝ) - trigErrorQ ≤ Real.sin q ∧
      Real.sin q ≤ (Exact.Interval.RationalTrig.sinTaylor q : ℝ) + trigErrorQ := by
  have h := Exact.Interval.RationalTrig.sinRadian_enclosed q
    (residual_argument_abs_le_seven q h0 h7)
  simpa [Exact.Interval.RationalTrig.sinRadianBounds,
    Exact.Interval.RationalTrig.radianError, trigErrorQ] using h

private theorem residual_cos_enclosed (q : ℚ) (h0 : 0 ≤ q) (h7 : q ≤ 7) :
    (Exact.Interval.RationalTrig.cosTaylor q : ℝ) - trigErrorQ ≤ Real.cos q ∧
      Real.cos q ≤ (Exact.Interval.RationalTrig.cosTaylor q : ℝ) + trigErrorQ := by
  have h := Exact.Interval.RationalTrig.cosRadian_enclosed q
    (residual_argument_abs_le_seven q h0 h7)
  simpa [Exact.Interval.RationalTrig.cosRadianBounds,
    Exact.Interval.RationalTrig.radianError, trigErrorQ] using h

private theorem residual_curvature_lower (lo hi : ℚ)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 7) (hord : lo ≤ hi)
    (x : ℝ) (hxlo : (lo : ℝ) ≤ x) (hxhi : x ≤ hi) :
    ((min (curvatureQ lo hi) 0 : ℚ) : ℝ) ≤ Real.cos x := by
  by_cases hcross : lo ≤ piUpperQ ∧ piLowerQ ≤ hi
  · simp [curvatureQ, hcross]
    exact Real.neg_one_le_cos x
  · by_cases hovershoot : sumLowerQ < hi
    · simp [curvatureQ, hcross, hovershoot]
      exact Real.neg_one_le_cos x
    · have hhiLower : hi ≤ sumLowerQ := le_of_not_gt hovershoot
      have hhi2pi : (hi : ℝ) < 2 * Real.pi := by
        have hcast : (hi : ℝ) ≤ sumLowerQ := by exact_mod_cast hhiLower
        exact hcast.trans_lt residual_sumLower_lt_twoPi
      by_cases hhiPi : hi < piLowerQ
      · have hhiReal : (hi : ℝ) < Real.pi := by
          have hq : (hi : ℝ) < (piLowerQ : ℝ) := by exact_mod_cast hhiPi
          exact hq.trans residual_pi_bounds.1
        have hloReal : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
        have hx0 : 0 ≤ x := hloReal.trans hxlo
        have hxhi' : x ≤ (hi : ℝ) := hxhi
        have hcos : Real.cos hi ≤ Real.cos x :=
          Real.cos_le_cos_of_nonneg_of_le_pi hx0 hhiReal.le hxhi'
        have hpoly := residual_cos_enclosed hi (by exact_mod_cast (le_trans hlo hord)) hhi
        have hcurv : curvatureQ lo hi =
            Exact.Interval.RationalTrig.cosTaylor hi - trigErrorQ := by
          simp [curvatureQ, hcross, hovershoot, hhiPi]
        rw [hcurv]
        have hmin :
            ((min (Exact.Interval.RationalTrig.cosTaylor hi - trigErrorQ) 0 : ℚ) : ℝ) ≤
              (Exact.Interval.RationalTrig.cosTaylor hi : ℝ) - trigErrorQ := by
          exact_mod_cast (min_le_left _ _ :
            min (Exact.Interval.RationalTrig.cosTaylor hi - trigErrorQ) 0 ≤
              Exact.Interval.RationalTrig.cosTaylor hi - trigErrorQ)
        exact hmin.trans (hpoly.1.trans hcos)
      · have hpiLoQ : piUpperQ < lo := by
          have hpiLo : piLowerQ ≤ hi := le_of_not_gt hhiPi
          exact lt_of_not_ge (fun hloUpper => hcross ⟨hloUpper, hpiLo⟩)
        have hpiLo : Real.pi < (lo : ℝ) :=
          residual_pi_bounds.2.trans (by exact_mod_cast hpiLoQ)
        have hx2pi : x ≤ 2 * Real.pi := le_trans hxhi hhi2pi.le
        have hleft0 : 0 ≤ 2 * Real.pi - x := by linarith
        have hrightPi : 2 * Real.pi - (lo : ℝ) ≤ Real.pi := by linarith
        have horder : 2 * Real.pi - x ≤ 2 * Real.pi - (lo : ℝ) := by linarith
        have hcos : Real.cos lo ≤ Real.cos x := by
          have hm := Real.cos_le_cos_of_nonneg_of_le_pi hleft0 hrightPi horder
          simpa [Real.cos_two_pi_sub] using hm
        have hpoly := residual_cos_enclosed lo hlo (le_trans hord hhi)
        have hcurv : curvatureQ lo hi =
            Exact.Interval.RationalTrig.cosTaylor lo - trigErrorQ := by
          simp [curvatureQ, hcross, hovershoot, hhiPi]
        rw [hcurv]
        have hmin :
            ((min (Exact.Interval.RationalTrig.cosTaylor lo - trigErrorQ) 0 : ℚ) : ℝ) ≤
              (Exact.Interval.RationalTrig.cosTaylor lo : ℝ) - trigErrorQ := by
          exact_mod_cast (min_le_left _ _ :
            min (Exact.Interval.RationalTrig.cosTaylor lo - trigErrorQ) 0 ≤
              Exact.Interval.RationalTrig.cosTaylor lo - trigErrorQ)
        exact hmin.trans (hpoly.1.trans hcos)

theorem lineForInterval_lower (lo hi : ℚ) (x : ℝ)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 7) (hord : lo ≤ hi)
    (hxlo : (lo : ℝ) ≤ x) (hxhi : x ≤ hi) :
    ((lineForInterval lo hi).slope : ℝ) * x +
      (lineForInterval lo hi).intercept ≤ 1 - Real.cos x := by
  let a : ℚ := (lo + hi) / 2
  let h : ℚ := (hi - lo) / 2
  have haLo : lo ≤ a := by dsimp [a]; linarith
  have haHi : a ≤ hi := by dsimp [a]; linarith
  have hh : (0 : ℝ) ≤ h := by
    dsimp [h]
    exact_mod_cast (div_nonneg (sub_nonneg.mpr hord) (by norm_num : (0 : ℚ) ≤ 2))
  have hmidL : (a : ℝ) - h = (lo : ℝ) := by
    dsimp [a, h]
    push_cast
    ring
  have hmidR : (a : ℝ) + h = (hi : ℝ) := by
    dsimp [a, h]
    push_cast
    ring
  have hdist : |x - (a : ℝ)| ≤ h := by
    have hleft : -(h : ℝ) ≤ x - a := by
      have hm := hmidL
      linarith [hxlo]
    have hright : x - a ≤ (h : ℝ) := by
      have hm := hmidR
      linarith [hxhi]
    rw [abs_le]
    exact ⟨hleft, hright⟩
  have ha0 : 0 ≤ a := le_trans (by exact_mod_cast hlo) (by exact_mod_cast haLo)
  have ha7 : a ≤ 7 := le_trans (by exact_mod_cast haHi) (by exact_mod_cast hhi)
  have hcos := residual_cos_enclosed a ha0 ha7
  have hsin := residual_sin_enclosed a ha0 ha7
  have herr : 0 ≤ (trigErrorQ : ℝ) := by
    norm_num [trigErrorQ, Exact.Interval.RationalTrig.radianError]
  have hm : ((min (curvatureQ lo hi) 0 : ℚ) : ℝ) ≤ 0 := by
    exact_mod_cast min_le_right (curvatureQ lo hi) 0
  have hcurv : ∀ y ∈ Set.Icc (lo : ℝ) hi,
      ((min (curvatureQ lo hi) 0 : ℚ) : ℝ) ≤ Real.cos y := by
    intro y hy
    exact residual_curvature_lower lo hi hlo hhi hord y hy.1 hy.2
  have hfl :
      (1 - ((Exact.Interval.RationalTrig.cosTaylor a : ℝ) + trigErrorQ)) ≤
        1 - Real.cos a := by linarith [hcos.2]
  have hslope :
      |Real.sin a - (Exact.Interval.RationalTrig.sinTaylor a : ℝ)| ≤ trigErrorQ := by
    rw [abs_le]
    constructor <;> linarith [hsin.1, hsin.2]
  have hxloR : (lo : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxlo
  have hxhiR : (x : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hxhi
  have hline := Energy.Analytic.RadianCosineEnvelope.affine_lower_bound
    (lo := (lo : ℝ)) (hi := (hi : ℝ)) (a := (a : ℝ)) (x := x)
    (h := (h : ℝ)) (fl := 1 - ((Exact.Interval.RationalTrig.cosTaylor a : ℝ) + trigErrorQ))
    (s0 := (Exact.Interval.RationalTrig.sinTaylor a : ℝ))
    (eps := trigErrorQ) (m := ((min (curvatureQ lo hi) 0 : ℚ) : ℝ))
    (by exact_mod_cast haLo) (by exact_mod_cast haHi) hxloR hxhiR hcurv hh hdist
    hfl hslope herr hm
  have hintercept : (lineForInterval lo hi).intercept =
      1 - (Exact.Interval.RationalTrig.cosTaylor a + trigErrorQ) -
        Exact.Interval.RationalTrig.sinTaylor a * a -
        trigErrorQ * h + min (curvatureQ lo hi) 0 * h^2 / 2 := by
    simp [lineForInterval, a, h]
  simpa [lineForInterval, a, h, hintercept] using hline

lemma gap_segment_telescopes (c : CaseData) (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle)
    (hB : c.boundaryCount ≤ 10) (i j : ℕ)
    (hij : i ≤ j) (hj : j ≤ c.boundaryCount) :
    Exact.Interval.GapAngleBox.segmentSumR
        (gapVector c θ hB) i j = boundaryAngle c θ j - boundaryAngle c θ i := by
  let f : ℕ → ℝ := fun n => boundaryAngle c θ (n + 1) - boundaryAngle c θ n
  have hmask :
      Exact.Interval.GapAngleBox.segmentSumR
          (gapVector c θ hB) i j =
        ∑ n ∈ Finset.Ico i j, f n := by
    change (∑ k : Fin c.boundaryCount,
      if i ≤ k.val ∧ k.val < j then gapCoord c θ hB k else 0) = _
    let g : ℕ → ℝ := fun n => if i ≤ n ∧ n < j then
      if hn : n < c.boundaryCount then gapCoord c θ hB ⟨n, hn⟩ else 0 else 0
    have hfinite : (∑ k : Fin c.boundaryCount,
        if i ≤ k.val ∧ k.val < j then gapCoord c θ hB k else 0) =
        ∑ n ∈ Finset.range c.boundaryCount, g n := by
      simpa [g] using Fin.sum_univ_eq_sum_range g c.boundaryCount
    have hset : (Finset.range c.boundaryCount).filter
        (fun n => i ≤ n ∧ n < j) = Finset.Ico i j := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hfinite, ← Finset.sum_filter]
    rw [hset]
    apply Finset.sum_congr rfl
    intro n hn
    have hnIco : i ≤ n ∧ n < j := (Finset.mem_Ico.mp hn)
    have hnB : n < c.boundaryCount := lt_of_lt_of_le hnIco.2 hj
    simp [f, hnB]
    rw [boundaryAngle_gap c θ hB ⟨n, hnB⟩]
  have htel (a d : ℕ) :
      (∑ n ∈ Finset.range d, f (a+n)) =
        boundaryAngle c θ (a+d) - boundaryAngle c θ a := by
    induction d with
    | zero => simp
    | succ d ih =>
        rw [Finset.sum_range_succ, ih]
        simp [f, Nat.add_assoc]
  rw [hmask, Finset.sum_Ico_eq_sum_range]
  rw [htel i (j-i)]
  have hij' : i + (j - i) = j := Nat.add_sub_of_le hij
  rw [hij']

lemma actual_residual_gap_facts (k : Fin 53)
    (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle) (z : ℕ → Point) (ρ : ℝ)
    (hreal : DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization (actualCases k.succ) θ z ρ) :
    (∀ i : Fin (actualCases k.succ).boundaryCount,
      0 ≤ gapCoord (actualCases k.succ) θ (actual_boundary_le k.succ) i ∧
      gapCoord (actualCases k.succ) θ (actual_boundary_le k.succ) i ≤
        (Candidate.CandidateInput.gapCap : ℝ)) ∧
      ∑ i : Fin (actualCases k.succ).boundaryCount,
        gapCoord (actualCases k.succ) θ (actual_boundary_le k.succ) i =
          2 * Real.pi := by
  rcases hreal with ⟨hρ, hθ, hanchors, hrods⟩
  constructor
  · intro i
    exact gapCoord_bounds (actualCases k.succ) θ (actual_boundary_le k.succ)
      hθ i
  · exact actual_gapCoord_sum k.succ θ hθ

lemma square_distance_circle_points (x y : ℝ) :
    sqDist (Real.cos x, Real.sin x) (Real.cos y, Real.sin y) =
      2 * (1 - Real.cos (y - x)) := by
  unfold sqDist
  dsimp
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]

/-- A pair of realized anchor points is controlled by the sum of the same
shared gap coordinates used by every other pair. -/
lemma realization_pair_distance (c : CaseData) (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle)
    (z : ℕ → Point) (ρ : ℝ) (hB : c.boundaryCount ≤ 10)
    (hreal : DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization c θ z ρ)
    (i j : Fin c.boundaryCount) (hij : i.val < j.val) :
    sqDist (z i.val) (z j.val) =
      2 * (1 - Real.cos
        (Exact.Interval.GapAngleBox.segmentSumR
          (gapVector c θ hB) i.val j.val)) := by
  rcases hreal with ⟨hρ, hθ, hanchors, hrods⟩
  have hi10 : i.val < 10 := lt_of_lt_of_le i.isLt hB
  have hj10 : j.val < 10 := lt_of_lt_of_le j.isLt hB
  let i10 : Fin 10 := ⟨i.val, hi10⟩
  let j10 : Fin 10 := ⟨j.val, hj10⟩
  have hzi : z i.val = (Real.cos (θ i10), Real.sin (θ i10)) :=
    hanchors i10 i.isLt
  have hzj : z j.val = (Real.cos (θ j10), Real.sin (θ j10)) :=
    hanchors j10 j.isLt
  have hanglei : boundaryAngle c θ i.val = θ i10 := by
    simp [boundaryAngle, DiskCovering.N11.Lower.Residual.ResidualGeometry.angleAt, i10, hi10, i.isLt]
  have hanglej : boundaryAngle c θ j.val = θ j10 := by
    simp [boundaryAngle, DiskCovering.N11.Lower.Residual.ResidualGeometry.angleAt, j10, hj10, j.isLt]
  have htel := gap_segment_telescopes c θ hB i.val j.val
    (Nat.le_of_lt hij) (Nat.le_of_lt j.isLt)
  calc
    sqDist (z i.val) (z j.val) =
        sqDist (Real.cos (boundaryAngle c θ i.val),
          Real.sin (boundaryAngle c θ i.val))
          (Real.cos (boundaryAngle c θ j.val),
            Real.sin (boundaryAngle c θ j.val)) := by
      rw [hzi, hzj, ← hanglei, ← hanglej]
    _ = 2 * (1 - Real.cos
        (boundaryAngle c θ j.val - boundaryAngle c θ i.val)) :=
      square_distance_circle_points _ _
    _ = 2 * (1 - Real.cos
        (Exact.Interval.GapAngleBox.segmentSumR
          (gapVector c θ hB) i.val j.val)) := by rw [htel]

lemma residualCase_witness_of_fixed_key (k : Fin 53)
    (centers : Fin 11 → Point) (ρ : ℝ)
    (hcase : DiskCovering.N11.Lower.Residual.ResidualGeometry.residualCase
      (DiskCovering.N11.Lower.Residual.ResidualInput.residualTypes k.succ) centers ρ) :
    ∃ (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle) (z : ℕ → Point),
      DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization (actualCases k.succ) θ z ρ := by
  obtain ⟨j, hj, θ, z, hz⟩ := hcase
  have hkey : j = k.succ := by
    have hinj : DiskCovering.N11.Lower.Residual.ResidualInput.residualTypes.Injective := by
      decide
    exact hinj hj.symm
  subst j
  exact ⟨θ, z, hz⟩

end
end DiskCovering.N11.Lower.Residual.ResidualSemantics11
