module

public import DiskCovering.N12.Lower.Candidate.IntervalReplay

@[expose] public section

/-! The semantic invariant of the actual eighteen-pivot reduction.  A
harmonic pivot preserves every vertex force, hence preserves the energy and
the boundary tangential forces.  The zero-total case is an isolated vertex;
no hidden positive-pivot assumption is needed in these theorems. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N12.Lower.Candidate
open Energy.Graph (divergence edgeNetwork scalarDivergence weightedForce)
open Geometry.Basic (dot)
open scoped BigOperators

noncomputable section

def scalarNetworkForce {n : ℕ} (W : Fin n → Fin n → ℝ)
    (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, W i j * (u i-u j)

def networkForce {n : ℕ} (W : Fin n → Fin n → ℝ)
    (z : Fin n → Point) (i : Fin n) : Point :=
  (scalarNetworkForce W (fun j => (z j).1) i,
   scalarNetworkForce W (fun j => (z j).2) i)

def RegularNetwork {n : ℕ} (W : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, W i j = W j i) ∧ (∀ i, W i i = 0) ∧
    (∀ i j, 0 ≤ W i j)

theorem edgeNetwork_regular {n e : ℕ} (edges : Fin e → Fin n × Fin n)
    (w : Fin e → ℝ) (hw : ∀ k, 0 ≤ w k) :
    RegularNetwork (Energy.Graph.edgeNetwork edges w) := by
  constructor
  · intro i j
    unfold Energy.Graph.edgeNetwork
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  constructor
  · intro i
    unfold Energy.Graph.edgeNetwork
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : (edges k).1 = (edges k).2
    · simp [h]
    · have hn : ¬ ((edges k).1 = i ∧ (edges k).2 = i) := by
        rintro ⟨h1,h2⟩
        exact h (h1.trans h2.symm)
      simp [h,hn]
  · intro i j
    unfold Energy.Graph.edgeNetwork
    apply Finset.sum_nonneg
    intro k _
    split_ifs <;> linarith [hw k]

theorem RegularNetwork.schur {n : ℕ} {W : Fin n → Fin n → ℝ}
    (hW : RegularNetwork W) (p : Fin n) :
    RegularNetwork (Energy.Graph.schurEliminate W p) := by
  rcases hW with ⟨hs,hd,hn⟩
  have ht : 0 ≤ Energy.Graph.networkTotal W p :=
    Finset.sum_nonneg (fun j _ => hn p j)
  constructor
  · intro i j
    by_cases hi : i = p
    · subst i
      simp [Energy.Graph.schurEliminate]
    by_cases hj : j = p
    · subst j
      simp [Energy.Graph.schurEliminate]
    by_cases hij : i = j
    · subst j
      simp [Energy.Graph.schurEliminate]
    simp only [Energy.Graph.schurEliminate,hi,hj,hij,Ne.symm hij,
      false_or,ite_false]
    rw [hs i j,hs i p,hs p j]
    ring
  constructor
  · intro i
    simp [Energy.Graph.schurEliminate]
  · intro i j
    unfold Energy.Graph.schurEliminate
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hn i j)
        (div_nonneg (mul_nonneg (hn i p) (hn p j)) ht)

theorem RegularNetwork.replay {n : ℕ} {W : Fin n → Fin n → ℝ}
    (hW : RegularNetwork W) (ps : List (Fin n)) :
    RegularNetwork (realReplay W ps) := by
  induction ps generalizing W with
  | nil => exact hW
  | cons p ps ih => exact ih (hW.schur p)

private theorem total_zero_row {n : ℕ} {W : Fin n → Fin n → ℝ}
    (hn : ∀ i j, 0 ≤ W i j) (p : Fin n)
    (ht : Energy.Graph.networkTotal W p = 0) (j : Fin n) : W p j = 0 := by
  have hle : W p j ≤ Energy.Graph.networkTotal W p :=
    Finset.single_le_sum (fun k _ => hn p k) (Finset.mem_univ j)
  exact le_antisymm (by simpa only [ht] using hle) (hn p j)

theorem schur_eq_of_total_zero {n : ℕ} {W : Fin n → Fin n → ℝ}
    (hW : RegularNetwork W) (p : Fin n)
    (ht : Energy.Graph.networkTotal W p = 0) : Energy.Graph.schurEliminate W p = W := by
  rcases hW with ⟨hs,hd,hn⟩
  have hr := total_zero_row hn p ht
  funext i j
  have hc : W i p = 0 := by rw [hs i p,hr i]
  by_cases hi : i = p
  · subst i
    simp [Energy.Graph.schurEliminate,hr]
  by_cases hj : j = p
  · subst j
    simp [Energy.Graph.schurEliminate,hc]
  by_cases hij : i = j
  · subst j
    simp [Energy.Graph.schurEliminate,hd]
  simp [Energy.Graph.schurEliminate,hi,hj,hij,hc]

private theorem scalarForce_schur_of_nonzero {n : ℕ}
    (W : Fin n → Fin n → ℝ) (p : Fin n) (u : Fin n → ℝ)
    (hd : W p p = 0) (ht : Energy.Graph.networkTotal W p ≠ 0)
    (hp : scalarNetworkForce W u p = 0) (i : Fin n) :
    scalarNetworkForce (Energy.Graph.schurEliminate W p) u i =
      scalarNetworkForce W u i := by
  by_cases hi : i = p
  · subst i
    simpa [scalarNetworkForce,Energy.Graph.schurEliminate] using hp.symm
  have hterm (j : Fin n) :
      Energy.Graph.schurEliminate W p i j * (u i-u j) =
        W i j*(u i-u j) + (W i p/Energy.Graph.networkTotal W p)*
          (W p j*(u i-u j)) -
        (if j = p then W i p*(u i-u p) else 0) := by
    by_cases hj : j = p
    · subst j
      simp [Energy.Graph.schurEliminate,hd]
    by_cases hij : i = j
    · subst j
      simp [Energy.Graph.schurEliminate,hj]
    simp only [Energy.Graph.schurEliminate,hi,hj,hij,false_or,ite_false]
    ring
  have hrow : (∑ j, W p j*(u i-u j)) =
      Energy.Graph.networkTotal W p*(u i-u p)+scalarNetworkForce W u p := by
    simp only [Energy.Graph.networkTotal,scalarNetworkForce,Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold scalarNetworkForce
  simp_rw [hterm,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [hrow,hp]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,add_zero]
  field_simp [ht]
  ring

theorem schur_force_of_harmonic {n : ℕ}
    (W : Fin n → Fin n → ℝ) (p : Fin n) (z : Fin n → Point)
    (hW : RegularNetwork W) (hp : networkForce W z p = (0,0)) :
    networkForce (Energy.Graph.schurEliminate W p) z = networkForce W z := by
  by_cases ht : Energy.Graph.networkTotal W p = 0
  · rw [schur_eq_of_total_zero hW p ht]
  · funext i
    apply Prod.ext
    · exact scalarForce_schur_of_nonzero W p (fun j => (z j).1)
        (hW.2.1 p) ht (congrArg Prod.fst hp) i
    · exact scalarForce_schur_of_nonzero W p (fun j => (z j).2)
        (hW.2.1 p) ht (congrArg Prod.snd hp) i

theorem replay_force_of_harmonic {n : ℕ}
    (W : Fin n → Fin n → ℝ) (ps : List (Fin n)) (z : Fin n → Point)
    (hW : RegularNetwork W)
    (hp : ∀ p ∈ ps, networkForce W z p = (0,0)) :
    networkForce (realReplay W ps) z = networkForce W z := by
  induction ps generalizing W with
  | nil => rfl
  | cons p ps ih =>
      have hfirst := schur_force_of_harmonic W p z hW (hp p (by simp))
      calc
        _ = networkForce (Energy.Graph.schurEliminate W p) z :=
          ih (Energy.Graph.schurEliminate W p) (hW.schur p)
            (by intro q hq; rw [hfirst]; exact hp q (by simp [hq]))
        _ = _ := hfirst

private theorem scalar_force_work {n : ℕ} (W : Fin n → Fin n → ℝ)
    (u : Fin n → ℝ) (hs : ∀ i j, W i j = W j i) :
    (1/2:ℝ)*(∑ i, ∑ j, W i j*(u i-u j)^2) =
      ∑ i, u i*scalarNetworkForce W u i := by
  have hswap : (∑ i, ∑ j, W i j*u j*(u j-u i)) =
      ∑ i, ∑ j, W i j*u i*(u i-u j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
  have hterm (i j : Fin n) : W i j*(u i-u j)^2 =
      W i j*u i*(u i-u j)+W i j*u j*(u j-u i) := by ring
  simp_rw [hterm,Finset.sum_add_distrib]
  rw [hswap]
  unfold scalarNetworkForce
  simp_rw [Finset.mul_sum]
  have hr : (∑ i, ∑ j, u i*(W i j*(u i-u j))) =
      ∑ i, ∑ j, W i j*u i*(u i-u j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hr]
  ring

theorem networkEnergy_eq_force_work {n : ℕ}
    (W : Fin n → Fin n → ℝ) (z : Fin n → Point)
    (hs : ∀ i j, W i j = W j i) :
    Energy.Graph.networkEnergy W z = ∑ i, dot (z i) (networkForce W z i) := by
  have hx := scalar_force_work W (fun i => (z i).1) hs
  have hy := scalar_force_work W (fun i => (z i).2) hs
  simp only [Energy.Graph.networkEnergy,sqDist,dot,networkForce,mul_add,
    Finset.sum_add_distrib]
  linarith

theorem replay_energy_of_harmonic {n : ℕ}
    (W : Fin n → Fin n → ℝ) (ps : List (Fin n)) (z : Fin n → Point)
    (hW : RegularNetwork W)
    (hp : ∀ p ∈ ps, networkForce W z p = (0,0)) :
    Energy.Graph.networkEnergy (realReplay W ps) z = Energy.Graph.networkEnergy W z := by
  rw [networkEnergy_eq_force_work _ _ (hW.replay ps).1,
    networkEnergy_eq_force_work _ _ hW.1,replay_force_of_harmonic W ps z hW hp]

theorem replay_energy_le {n : ℕ}
    (W : Fin n → Fin n → ℝ) (ps : List (Fin n)) (z : Fin n → Point)
    (hW : RegularNetwork W) :
    Energy.Graph.networkEnergy (realReplay W ps) z ≤ Energy.Graph.networkEnergy W z := by
  induction ps generalizing W with
  | nil => exact le_rfl
  | cons p ps ih =>
      apply (ih (Energy.Graph.schurEliminate W p) (hW.schur p)).trans
      by_cases ht : Energy.Graph.networkTotal W p = 0
      · rw [schur_eq_of_total_zero hW p ht]
      · apply Energy.Graph.schurEliminate_energy_le W p z hW.1 hW.2.1 hW.2.2
        have hn : 0 ≤ Energy.Graph.networkTotal W p :=
          Finset.sum_nonneg (fun j _ => hW.2.2 p j)
        exact lt_of_le_of_ne hn (Ne.symm ht)

theorem schur_zero_row {n : ℕ} (W : Fin n → Fin n → ℝ) (p i : Fin n)
    (hi : ∀ j, W i j = 0) : ∀ j, Energy.Graph.schurEliminate W p i j = 0 := by
  intro j
  simp [Energy.Graph.schurEliminate,hi]

theorem replay_zero_row {n : ℕ} (W : Fin n → Fin n → ℝ)
    (ps : List (Fin n)) (i : Fin n) (hi : ∀ j, W i j = 0) :
    ∀ j, realReplay W ps i j = 0 := by
  induction ps generalizing W with
  | nil => exact hi
  | cons p ps ih => exact ih _ (schur_zero_row W p i hi)

theorem replay_zero_row_of_mem {n : ℕ} (W : Fin n → Fin n → ℝ)
    (ps : List (Fin n)) (i : Fin n) (hi : i ∈ ps) :
    ∀ j, realReplay W ps i j = 0 := by
  induction ps generalizing W with
  | nil => simp at hi
  | cons p ps ih =>
      rcases List.mem_cons.mp hi with h | h
      · subst i
        exact replay_zero_row _ ps p (by intro j; simp [Energy.Graph.schurEliminate])
      · exact ih (Energy.Graph.schurEliminate W p) h

private theorem scalarForce_edgeNetwork {n e : ℕ}
    (edges : Fin e → Fin n × Fin n) (w : Fin e → ℝ)
    (u : Fin n → ℝ) (i : Fin n) :
    scalarNetworkForce (Energy.Graph.edgeNetwork edges w) u i =
      scalarDivergence (fun k => (edges k).1) (fun k => (edges k).2)
        (fun k => w k*(u (edges k).1-u (edges k).2)) i := by
  unfold scalarNetworkForce Energy.Graph.edgeNetwork scalarDivergence
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hloop : (edges k).1 = (edges k).2
  · simp [hloop]
  · simp only [ite_eq_left hloop,add_mul,Finset.sum_add_distrib]
    by_cases hs : (edges k).1 = i
    · by_cases ht : (edges k).2 = i
      · exact (hloop (hs.trans ht.symm)).elim
      · simp [hs,ht]
    · by_cases ht : (edges k).2 = i
      · simp [hs,ht]
        ring
      · simp [hs,ht]

theorem networkForce_edgeNetwork {n e : ℕ}
    (edges : Fin e → Fin n × Fin n) (w : Fin e → ℝ)
    (z : Fin n → Point) (i : Fin n) :
    networkForce (Energy.Graph.edgeNetwork edges w) z i =
      divergence (fun k => (edges k).1) (fun k => (edges k).2)
        (weightedForce edges w z) i := by
  apply Prod.ext
  · exact scalarForce_edgeNetwork edges w (fun j => (z j).1) i
  · exact scalarForce_edgeNetwork edges w (fun j => (z j).2) i

end
end DiskCovering.N12.Lower.Candidate
