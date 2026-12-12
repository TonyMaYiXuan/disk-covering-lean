module

public import DiskCovering.N21.Lower.Candidate.Response

@[expose] public section

/-! Parameterized force and energy identities for harmonic pivots.  The
actual same-root instance is assembled separately. -/

namespace DiskCovering.N21.Lower.Candidate.SchurHarmonic
open Energy.Graph (divergence edgeNetwork scalarDivergence weightedForce)
open Geometry.Basic (dot vsmul vsub)

open scoped BigOperators
open DiskCovering.Energy Energy.Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def scalarNet (W : V → V → ℝ) (x : V → ℝ) (i : V) : ℝ :=
  ∑ j, W i j * (x i - x j)

noncomputable def net (W : V → V → ℝ) (z : V → Point) (i : V) : Point :=
  (scalarNet W (fun j => (z j).1) i, scalarNet W (fun j => (z j).2) i)

omit [DecidableEq V] in
private theorem row_shift (W : V → V → ℝ) (x : V → ℝ) (i p : V) :
    (∑ j, W p j * (x i - x j)) =
      networkTotal W p * (x i - x p) + scalarNet W x p := by
  unfold networkTotal scalarNet
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The exact force update before imposing harmonicity.  A deleted pivot
has zero force; every other force acquires the stated multiple of the old
pivot force.  In particular no symmetry assumption is needed for this step. -/
theorem scalarNet_schur_formula (W : V → V → ℝ) (x : V → ℝ) (p : V)
    (hdiag : W p p = 0) (hden : networkTotal W p ≠ 0) (i : V) :
    scalarNet (schurEliminate W p) x i =
      if i = p then 0 else
        scalarNet W x i + (W i p / networkTotal W p) * scalarNet W x p := by
  by_cases hip : i = p
  · subst i
    simp [scalarNet, schurEliminate]
  · rw [ite_eq_right hip]
    have hterm (j : V) : schurEliminate W p i j * (x i - x j) =
        W i j * (x i - x j) +
          (W i p / networkTotal W p) * (W p j * (x i - x j)) -
          (if j = p then W i p * (x i - x p) else 0) := by
      by_cases hjp : j = p
      · subst j
        simp [schurEliminate, hip, hdiag]
      · by_cases hij : i = j
        · subst j
          simp [schurEliminate, hip]
        · have hzero : ¬ (i = p ∨ j = p ∨ i = j) := by
            exact not_or.mpr ⟨hip, not_or.mpr ⟨hjp, hij⟩⟩
          simp only [schurEliminate, ite_eq_right hzero, ite_eq_right hjp]
          ring
    calc
      scalarNet (schurEliminate W p) x i =
          scalarNet W x i + (W i p / networkTotal W p) *
            (∑ j, W p j * (x i - x j)) - W i p * (x i - x p) := by
        unfold scalarNet
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
      _ = scalarNet W x i +
          (W i p / networkTotal W p) * scalarNet W x p := by
        rw [row_shift]
        field_simp [hden]; ring

theorem scalarNet_schur (W : V → V → ℝ) (x : V → ℝ) (p : V)
    (hdiag : W p p = 0) (hden : networkTotal W p ≠ 0)
    (hp : scalarNet W x p = 0) (i : V) :
    scalarNet (schurEliminate W p) x i = scalarNet W x i := by
  rw [scalarNet_schur_formula W x p hdiag hden]
  by_cases hip : i = p
  · subst i
    simp [hp]
  · simp [hip, hp]

theorem net_schur (W : V → V → ℝ) (z : V → Point) (p : V)
    (hdiag : W p p = 0) (hden : networkTotal W p ≠ 0)
    (hp : net W z p = (0,0)) : net (schurEliminate W p) z = net W z := by
  funext i
  apply Prod.ext
  · have hx : scalarNet W (fun j => (z j).1) p = 0 := by
      simpa only [net, Prod.fst] using congrArg Prod.fst hp
    exact scalarNet_schur W (fun j => (z j).1) p hdiag hden hx i
  · have hy : scalarNet W (fun j => (z j).2) p = 0 := by
      simpa only [net, Prod.snd] using congrArg Prod.snd hp
    exact scalarNet_schur W (fun j => (z j).2) p hdiag hden hy i

/-- Discrete integration by parts for an arbitrary displacement field, without
assuming the displacement is an affine scaling of the realization. -/
theorem network_work {V : Type*} [Fintype V]
    (W : V → V → ℝ) (z velocity : V → Point)
    (hs : ∀ i j, W i j=W j i) :
    (∑ i, ∑ j, W i j * dot (vsub (z i) (z j))
      (vsub (velocity i) (velocity j))) =
      2*∑ i, dot (net W z i) (velocity i) := by
  let A := ∑ i, ∑ j, W i j * dot (vsub (z i) (z j)) (velocity i)
  let B := ∑ i, ∑ j, W i j * dot (vsub (z i) (z j)) (velocity j)
  have hwork : (∑ i, dot (net W z i) (velocity i)) = A := by
    dsimp [A, dot, net, scalarNet, vsub]
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hB : B = -A := by
    dsimp [B, A]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
    dsimp [dot, vsub]
    ring
  have hraw : (∑ i, ∑ j, W i j * dot (vsub (z i) (z j))
      (vsub (velocity i) (velocity j))) = A-B := by
    dsimp [A, B]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [dot, vsub]
    ring
  rw [hraw, hB, hwork]
  ring

omit [DecidableEq V] in
/-- Euler's identity is the work identity with velocity equal to position.
The factor 1/2 belongs to the matrix energy, not to the force definition. -/
theorem energy_eq_work (W : V → V → ℝ) (z : V → Point)
    (hs : ∀ i j, W i j = W j i) :
    networkEnergy W z = ∑ i, dot (net W z i) (z i) := by
  have hraw : (∑ i, ∑ j, W i j * sqDist (z i) (z j)) =
      2 * ∑ i, dot (net W z i) (z i) := by
    simpa only [sqDist, dot, vsub, pow_two] using network_work W z z hs
  rw [networkEnergy, hraw]
  ring

theorem energy_schur {n : ℕ} (W : DiskCovering.N21.Lower.Candidate.Response.RMat n) (z : Fin n → Point) (p : Fin n)
    (hW : DiskCovering.N21.Lower.Candidate.Response.Good W) (hp : 0 < networkTotal W p)
    (hz : net W z p = (0,0)) :
    networkEnergy (schurEliminate W p) z = networkEnergy W z := by
  rw [energy_eq_work _ _ (DiskCovering.N21.Lower.Candidate.Response.schur_good hW p hp).1,
    net_schur W z p (hW.2.1 p) hp.ne' hz, energy_eq_work W z hW.1]

/-- The edge-list and matrix forces refer to exactly the same physical force. -/
theorem scalarNet_edgeNetwork {E : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (x : V → ℝ) (i : V) :
    scalarNet (edgeNetwork edges w) x i =
      scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
        (fun e => w e * (x (edges e).1 - x (edges e).2)) i := by
  classical
  unfold scalarNet edgeNetwork scalarDivergence
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : (edges e).1 = (edges e).2
  · simp [he]
  · simp only [ite_eq_left he]
    by_cases hs : (edges e).1 = i
    · by_cases ht : (edges e).2 = i
      · exact False.elim (he (hs.trans ht.symm))
      · simp [hs, ht]
    · by_cases ht : (edges e).2 = i
      · simp [hs, ht]
        ring
      · simp [hs, ht]

theorem net_edgeNetwork {E : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (z : V → Point) (i : V) :
    net (edgeNetwork edges w) z i =
      divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges w z) i := by
  apply Prod.ext
  · simpa [net, divergence, weightedForce, vsmul, vsub] using
      scalarNet_edgeNetwork edges w (fun j => (z j).1) i
  · simpa [net, divergence, weightedForce, vsmul, vsub] using
      scalarNet_edgeNetwork edges w (fun j => (z j).2) i

/-- Exact equality survives a sequence of positive harmonic pivots. -/
theorem replay_preserves {n : ℕ} (ps : List (Fin n))
    {B : DiskCovering.N21.Lower.Candidate.Response.IMat n} {W : DiskCovering.N21.Lower.Candidate.Response.RMat n} (hW : DiskCovering.N21.Lower.Candidate.Response.Good W)
    (hB : ∀ i j, Exact.Interval.Contains (B i j) (W i j))
    (hc : DiskCovering.N21.Lower.Candidate.Response.pivotsCheck ps B = true) (z : Fin n → Point)
    (hz : ∀ p ∈ ps, net W z p = (0,0)) :
    net (DiskCovering.N21.Lower.Candidate.Response.realReplay ps W) z = net W z ∧
      networkEnergy (DiskCovering.N21.Lower.Candidate.Response.realReplay ps W) z = networkEnergy W z := by
  induction ps generalizing B W with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    have hh : (0 < (DiskCovering.N21.Lower.Candidate.Response.totalBounds B p).lo) ∧
        DiskCovering.N21.Lower.Candidate.Response.pivotsCheck ps (DiskCovering.N21.Lower.Candidate.Response.step B p) = true := by
      simpa only [DiskCovering.N21.Lower.Candidate.Response.pivotsCheck, Bool.and_eq_true, decide_eq_true_eq] using hc
    have hp : 0 < networkTotal W p :=
      (by exact_mod_cast hh.1 : (0 : ℝ) < ((DiskCovering.N21.Lower.Candidate.Response.totalBounds B p).lo : ℝ)).trans_le
        (DiskCovering.N21.Lower.Candidate.Response.total_contains hB p).1
    have hn := net_schur W z p (hW.2.1 p) hp.ne' (hz p (by simp))
    have he := energy_schur W z p hW hp (hz p (by simp))
    have hz' : ∀ q ∈ ps, net (schurEliminate W p) z q = (0,0) := by
      intro q hq
      rw [hn]
      exact hz q (by simp [hq])
    have hi := ih (DiskCovering.N21.Lower.Candidate.Response.schur_good hW p hp) (DiskCovering.N21.Lower.Candidate.Response.step_contains hB p hh.1) hh.2 hz'
    exact ⟨hi.1.trans hn, hi.2.trans he⟩


end DiskCovering.N21.Lower.Candidate.SchurHarmonic
