module

public import DiskCovering.N12.Lower.Candidate.SchurSemantics
public import DiskCovering.N12.Lower.Candidate.AnchorGeometry
meta import DiskCovering.N12.Lower.Candidate.SchurSemantics
meta import DiskCovering.N12.Lower.Candidate.AnchorGeometry

@[expose] public section
/-! Exact binding of the actual KKT stress to the all-nine-gap cosine
energy.  The complete graph below is the real Schur output, not a proposed
or rounded replacement for it. -/

set_option maxHeartbeats 400000
set_option maxRecDepth 100000

namespace DiskCovering.N12.Lower.Candidate
open Root (KKT Params RootBox anchors)
open Energy.Graph (divergence edgeNetwork force_work_identity weightedEnergy weightedForce)
open Geometry.Basic (cross dot vsmul vsub)
open scoped BigOperators
open Energy.Analytic.CosinePolynomial
noncomputable section

def anchorPairEdges (e : Fin 36) : Fin 27 × Fin 27 :=
  (Fin.castAdd 18 (pairIndices e).1,Fin.castAdd 18 (pairIndices e).2)

def pairWeight (x : Params) (e : Fin 36) : ℝ :=
  realKron x (anchorPairEdges e).1 (anchorPairEdges e).2

theorem realKron_regular (x : Params) (hx : RootBox x) :
    RegularNetwork (realKron x) :=
  (edgeNetwork_regular stressEdges (stressWeight x)
    (fun e => (stressWeight_positive x hx e).le)).replay pivots

private theorem pivots_are_free : ∀ p ∈ pivots, 9 ≤ p.val := by native_decide

private theorem every_free_is_pivot : ∀ p : Fin 27, 9 ≤ p.val → p ∈ pivots := by
  native_decide

theorem realKron_free_zero (x : Params) (i : Fin 27) (hi : 9 ≤ i.val)
    (j : Fin 27) : realKron x i j = 0 :=
  replay_zero_row_of_mem _ pivots i (every_free_is_pivot i hi) j

private theorem pairEndpoints_are_anchors (e : Fin 36) :
    (anchorPairEdges e).1.val < 9 ∧ (anchorPairEdges e).2.val < 9 :=
  ⟨(pairIndices e).1.isLt,(pairIndices e).2.isLt⟩

private theorem pairNetwork_free_zero (x : Params) (i : Fin 27)
    (hi : 9 ≤ i.val) (j : Fin 27) :
    Energy.Graph.edgeNetwork anchorPairEdges (pairWeight x) i j = 0 := by
  unfold Energy.Graph.edgeNetwork
  apply Finset.sum_eq_zero
  intro e _
  have h1 : (anchorPairEdges e).1 ≠ i := by
    intro h
    have hh := (pairEndpoints_are_anchors e).1
    rw [h] at hh
    omega
  have h2 : (anchorPairEdges e).2 ≠ i := by
    intro h
    have hh := (pairEndpoints_are_anchors e).2
    rw [h] at hh
    omega
  simp [h1,h2]

private theorem pairIndices_ordered :
    ∀ e : Fin 36, (pairIndices e).1 < (pairIndices e).2 := by native_decide

private theorem pairIndices_complete :
    ∀ i j : Fin 9, i < j → ∃! e : Fin 36, pairIndices e = (i,j) := by
  change ∀ i j : Fin 9, i < j → ∃ e : Fin 36,
    pairIndices e = (i,j) ∧ ∀ k : Fin 36, pairIndices k = (i,j) → k = e
  native_decide

private theorem pairNetwork_anchor (W : Fin 27 → Fin 27 → ℝ)
    (hs : ∀ i j, W i j = W j i) (hd : ∀ i, W i i = 0)
    (i j : Fin 9) :
    Energy.Graph.edgeNetwork anchorPairEdges
      (fun e => W (anchorPairEdges e).1 (anchorPairEdges e).2)
      (Fin.castAdd 18 i) (Fin.castAdd 18 j) =
      W (Fin.castAdd 18 i) (Fin.castAdd 18 j) := by
  let A : Fin 9 → Fin 9 → ℝ := fun a b => W (Fin.castAdd 18 a) (Fin.castAdd 18 b)
  have forward (a b : Fin 9) (hab : a < b) :
      (∑ e, if (pairIndices e).1 = a ∧ (pairIndices e).2 = b then
        A (pairIndices e).1 (pairIndices e).2 else 0) = A a b := by
    obtain ⟨e,he,unique⟩ := pairIndices_complete a b hab
    rw [Finset.sum_eq_single e]
    · simp only [he, and_self, ite_true]
    · intro k _ hke
      have hn : ¬ ((pairIndices k).1 = a ∧ (pairIndices k).2 = b) := by
        rintro ⟨h1,h2⟩
        exact hke (unique k (Prod.ext h1 h2))
      simp only [hn, ite_false]
    · intro hn
      exact (hn (Finset.mem_univ e)).elim
  have absent (a b : Fin 9) (hab : ¬ a < b) :
      (∑ e, if (pairIndices e).1 = a ∧ (pairIndices e).2 = b then
        A (pairIndices e).1 (pairIndices e).2 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    have hn : ¬ ((pairIndices e).1 = a ∧ (pairIndices e).2 = b) := by
      rintro ⟨h1,h2⟩
      exact hab (h1 ▸ h2 ▸ pairIndices_ordered e)
    simp only [hn, ite_false]
  have result : Energy.Graph.edgeNetwork pairIndices
      (fun e => A (pairIndices e).1 (pairIndices e).2) i j = A i j := by
    unfold Energy.Graph.edgeNetwork
    calc
      _ = ∑ e, ((if (pairIndices e).1 = i ∧ (pairIndices e).2 = j then
            A (pairIndices e).1 (pairIndices e).2 else 0) +
          (if (pairIndices e).1 = j ∧ (pairIndices e).2 = i then
            A (pairIndices e).1 (pairIndices e).2 else 0)) := by
        apply Finset.sum_congr rfl
        intro e _
        exact ite_eq_left (ne_of_lt (pairIndices_ordered e))
      _ = (∑ e, if (pairIndices e).1 = i ∧ (pairIndices e).2 = j then
            A (pairIndices e).1 (pairIndices e).2 else 0) +
          (∑ e, if (pairIndices e).1 = j ∧ (pairIndices e).2 = i then
            A (pairIndices e).1 (pairIndices e).2 else 0) := Finset.sum_add_distrib
      _ = A i j := by
        rcases lt_trichotomy i j with hij | hij | hij
        · rw [forward i j hij, absent j i (not_lt_of_ge hij.le), add_zero]
        · subst j
          rw [absent i i (lt_irrefl i), zero_add]
          exact (hd _).symm
        · rw [absent i j (not_lt_of_ge hij.le), forward j i hij, zero_add]
          exact hs _ _
  have hcast (a b : Fin 9) : Fin.castAdd 18 a = Fin.castAdd 18 b ↔ a = b := by
    constructor
    · intro h
      exact Fin.ext (congrArg (fun k : Fin 27 => k.val) h)
    · rintro rfl
      rfl
  simpa only [Energy.Graph.edgeNetwork, anchorPairEdges, ne_eq, hcast, A] using result

/-- Equality of full twenty-seven by twenty-seven networks, including all
eighteen zero rows.  Every surviving unordered anchor pair is listed once. -/
theorem realKron_eq_pairNetwork (x : Params) (hx : RootBox x) :
    realKron x = Energy.Graph.edgeNetwork anchorPairEdges (pairWeight x) := by
  have hK := realKron_regular x hx
  have hP := edgeNetwork_regular anchorPairEdges (pairWeight x)
    (fun e => hK.2.2 _ _)
  funext i j
  by_cases hi : i.val < 9
  · by_cases hj : j.val < 9
    · let a : Fin 9 := ⟨i.val,hi⟩
      let b : Fin 9 := ⟨j.val,hj⟩
      have ha : Fin.castAdd 18 a = i := by apply Fin.ext; rfl
      have hb : Fin.castAdd 18 b = j := by apply Fin.ext; rfl
      rw [← ha,← hb]
      exact (pairNetwork_anchor (realKron x) hK.1 hK.2.1 a b).symm
    · have hj' : 9 ≤ j.val := by omega
      rw [hK.1 i j,hP.1 i j,realKron_free_zero x j hj' i,
        pairNetwork_free_zero x j hj' i]
  · have hi' : 9 ≤ i.val := by omega
    rw [realKron_free_zero x i hi' j,pairNetwork_free_zero x i hi' j]

theorem realKron_force (x : Params) (hk : KKT x) (hx : RootBox x) :
    networkForce (realKron x) (stressPosition x) =
      networkForce (Energy.Graph.edgeNetwork stressEdges (stressWeight x))
        (stressPosition x) := by
  apply replay_force_of_harmonic _ pivots _
    (edgeNetwork_regular stressEdges (stressWeight x)
      (fun e => (stressWeight_positive x hx e).le))
  intro p hp
  rw [networkForce_edgeNetwork]
  apply stress_harmonic x hk p
  have hfree := pivots_are_free p hp
  simpa [stressAnchorSet] using hfree

theorem realKron_candidate_energy (x : Params) (hk : KKT x) (hx : RootBox x) :
    Energy.Graph.networkEnergy (realKron x) (stressPosition x) = (x 0)^2 := by
  have hW := edgeNetwork_regular stressEdges (stressWeight x)
    (fun e => (stressWeight_positive x hx e).le)
  calc
    _ = Energy.Graph.networkEnergy
        (Energy.Graph.edgeNetwork stressEdges (stressWeight x)) (stressPosition x) := by
      rw [networkEnergy_eq_force_work _ _ (realKron_regular x hx).1,
        networkEnergy_eq_force_work _ _ hW.1,realKron_force x hk hx]
    _ = weightedEnergy stressEdges (stressWeight x) (stressPosition x) :=
      Energy.Graph.networkEnergy_edgeNetwork _ _ _
    _ = _ := stress_energy_eq_radius_sq x hk

theorem realKron_anchor_tangent_zero (x : Params) (hk : KKT x)
    (hx : RootBox x) (i : Fin 9) :
    cross (anchors x i) (networkForce (realKron x) (stressPosition x)
      (Fin.castAdd 18 i)) = 0 := by
  rw [realKron_force x hk hx,networkForce_edgeNetwork]
  exact stress_anchor_tangent_zero x hk i

theorem networkEnergy_eq_reducedEnergy (x : Params) (hx : RootBox x)
    (g : Fin 9 → ℝ) (p : Fin 27 → Point)
    (harcs : ∀ e, sqDist (p (Fin.castAdd 18 (pairIndices e).1))
      (p (Fin.castAdd 18 (pairIndices e).2)) =
        2*(1-Real.cos (phase (fun k => (frequency e k : ℝ)) g))) :
    Energy.Graph.networkEnergy (realKron x) p = reducedEnergy x g := by
  rw [realKron_eq_pairNetwork x hx,Energy.Graph.networkEnergy_edgeNetwork]
  unfold weightedEnergy reducedEnergy cosineEnergy
  apply Finset.sum_congr rfl
  intro e _
  change pairWeight x e * sqDist (p (Fin.castAdd 18 (pairIndices e).1))
    (p (Fin.castAdd 18 (pairIndices e).2)) = _
  rw [harcs e]
  unfold pairWeight anchorPairEdges conductance
  ring

theorem reducedEnergy_at_candidate (x : Params) (hk : KKT x) (hx : RootBox x) :
    reducedEnergy x (candidateGaps x) = (x 0)^2 := by
  rw [← networkEnergy_eq_reducedEnergy x hx (candidateGaps x) (stressPosition x)
    (candidate_chords x hk hx),realKron_candidate_energy x hk hx]

theorem reducedEnergy_le_weightedEnergy (x : Params) (hx : RootBox x)
    (g : Fin 9 → ℝ) (p : Fin 27 → Point)
    (harcs : ∀ e, sqDist (p (Fin.castAdd 18 (pairIndices e).1))
      (p (Fin.castAdd 18 (pairIndices e).2)) =
        2*(1-Real.cos (phase (fun k => (frequency e k : ℝ)) g))) :
    reducedEnergy x g ≤ weightedEnergy stressEdges (stressWeight x) p := by
  rw [← networkEnergy_eq_reducedEnergy x hx g p harcs]
  calc
    _ ≤ Energy.Graph.networkEnergy
        (Energy.Graph.edgeNetwork stressEdges (stressWeight x)) p :=
      replay_energy_le _ pivots p
        (edgeNetwork_regular stressEdges (stressWeight x)
          (fun e => (stressWeight_positive x hx e).le))
    _ = _ := Energy.Graph.networkEnergy_edgeNetwork _ _ _

private theorem dot_vsmul_left (w : ℝ) (a b : Point) :
    dot (vsmul w a) b = w*dot a b := by
  unfold dot vsmul
  ring

private theorem candidate_virtual_work_zero (x : Params) (hk : KKT x)
    (hx : RootBox x) (v : Fin 9 → ℝ) :
    (∑ i, dot (networkForce (realKron x) (stressPosition x) i)
      (angularVelocity x v i)) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i.val < 9
  · let j : Fin 9 := ⟨i.val,hi⟩
    have hj : Fin.castAdd 18 j = i := by apply Fin.ext; rfl
    rw [← hj,angularVelocity_anchor]
    calc
      _ = anchorSpeed v j * cross (anchors x j)
          (networkForce (realKron x) (stressPosition x) (Fin.castAdd 18 j)) := by
        unfold dot cross
        ring
      _ = 0 := by rw [realKron_anchor_tangent_zero x hk hx]; ring
  · simp [angularVelocity,hi,dot]

/-- The first derivative vanishes in every one of the nine gap directions.
No restriction to the three-dimensional dihedral subspace is imposed. -/
theorem candidate_first_zero (x : Params) (hk : KKT x) (hx : RootBox x)
    (v : Fin 9 → ℝ) :
    first (fun e k => (frequency e k : ℝ)) (fun e => -conductance x e)
      (candidateGaps x) v = 0 := by
  let F : Fin 36 → Point :=
    weightedForce anchorPairEdges (pairWeight x) (stressPosition x)
  let V : Fin 27 → Point := angularVelocity x v
  have hforce (i : Fin 27) :
      divergence (fun e => (anchorPairEdges e).1) (fun e => (anchorPairEdges e).2)
        F i = networkForce (realKron x) (stressPosition x) i := by
    change divergence (fun e => (anchorPairEdges e).1) (fun e => (anchorPairEdges e).2)
      (weightedForce anchorPairEdges (pairWeight x) (stressPosition x)) i = _
    rw [← networkForce_edgeNetwork,← realKron_eq_pairNetwork x hx]
  have hwork : (∑ e, dot (F e)
      (vsub (V (anchorPairEdges e).1) (V (anchorPairEdges e).2))) = 0 := by
    rw [← force_work_identity]
    simp_rw [hforce]
    exact candidate_virtual_work_zero x hk hx v
  have hterm (e : Fin 36) :
      -(-conductance x e) * Real.sin
        (phase (fun k => (frequency e k : ℝ)) (candidateGaps x)) *
        phase (fun k => (frequency e k : ℝ)) v =
      2*dot (F e) (vsub (V (anchorPairEdges e).1) (V (anchorPairEdges e).2)) := by
    have hcross : cross (anchors x (pairIndices e).1) (anchors x (pairIndices e).2) =
        Real.sin (phase (fun k => (frequency e k : ℝ)) (candidateGaps x)) := by
      simp only [anchors_eq_circle x hk hx,circle_cross,candidate_phase_eq_angles]
    dsimp [F,V]
    simp only [weightedForce,anchorPairEdges,stressPosition_anchor,
      angularVelocity_anchor]
    rw [dot_vsmul_left,pair_velocity_work,hcross,phase_eq_speed_difference v e]
    unfold conductance pairWeight anchorPairEdges
    ring
  calc
    _ = 2 * (∑ e, dot (F e)
        (vsub (V (anchorPairEdges e).1) (V (anchorPairEdges e).2))) := by
      unfold first
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => hterm e)
    _ = 0 := by rw [hwork]; ring

end
end DiskCovering.N12.Lower.Candidate
