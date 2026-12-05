module

public import DiskCovering.Energy.Graph.GraphEnergy

@[expose] public section

namespace DiskCovering.Energy

open DiskCovering
open scoped BigOperators

/-- The ordered-pair energy of a finite weighted graph, with the conventional
factor `1/2`.  Thus each undirected edge contributes its weight times its
squared length when `W` is symmetric and has zero diagonal. -/
noncomputable def networkEnergy {V : Type*} [Fintype V]
    (W : V → V → ℝ) (z : V → Point) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * sqDist (z i) (z j)

private theorem orientedEdgeEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → Point) (a b : V) (w : ℝ) :
    ∑ i, ∑ j,
      (if a = i ∧ b = j then w else 0) * sqDist (z i) (z j) =
        w * sqDist (z a) (z b) := by
  have hinner (i : V) :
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

/-- The ordered-pair energy of the symmetric network encoding of a finite
directed edge list is exactly its weighted rod energy. -/
theorem networkEnergy_edgeNetwork {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (edges : E → V × V) (w : E → ℝ) (z : V → Point) :
    networkEnergy (DiskCovering.edgeNetwork edges w) z =
      DiskCovering.weightedEnergy edges w z := by
  classical
  unfold networkEnergy DiskCovering.edgeNetwork DiskCovering.weightedEnergy
  simp_rw [Finset.sum_mul]
  let term : E → V → V → ℝ := fun e i j =>
    (if (edges e).1 ≠ (edges e).2 then
      (if (edges e).1 = i ∧ (edges e).2 = j then w e else 0) +
      (if (edges e).1 = j ∧ (edges e).2 = i then w e else 0)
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
  have hterm (e : E) :
      ∑ i, ∑ j, term e i j =
        2 * w e * sqDist (z (edges e).1) (z (edges e).2) := by
    by_cases hneq : (edges e).1 ≠ (edges e).2
    · have hsplit :
          ∑ i, ∑ j, term e i j =
            (∑ i, ∑ j,
              (if (edges e).1 = i ∧ (edges e).2 = j then w e else 0) *
                sqDist (z i) (z j)) +
            (∑ i, ∑ j,
              (if (edges e).1 = j ∧ (edges e).2 = i then w e else 0) *
                sqDist (z i) (z j)) := by
        simp_rw [term, ite_eq_left hneq, add_mul, Finset.sum_add_distrib]
      have h1 := orientedEdgeEnergy z (edges e).1 (edges e).2 (w e)
      have h2 := orientedEdgeEnergy z (edges e).2 (edges e).1 (w e)
      have h2' :
          ∑ i, ∑ j,
            (if (edges e).1 = j ∧ (edges e).2 = i then w e else 0) *
              sqDist (z i) (z j) =
            w e * sqDist (z (edges e).2) (z (edges e).1) := by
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
  have hfactor :
      (∑ e, 2 * w e * sqDist (z (edges e).1) (z (edges e).2)) =
        2 * ∑ e, w e * sqDist (z (edges e).1) (z (edges e).2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    ring
  rw [hfactor]
  ring

/-- Total conductance incident to a vertex. -/
noncomputable def networkTotal {V : Type*} [Fintype V]
    (W : V → V → ℝ) (p : V) : ℝ := ∑ u, W p u

/-- One Schur-complement / star-mesh pivot.  The pivot and all diagonal
entries are removed; off-pivot conductances acquire `W i p * W p j / total`. -/
noncomputable def schurEliminate {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (p : V) : V → V → ℝ := fun i j =>
  if i = p ∨ j = p ∨ i = j then 0
  else W i j + W i p * W p j / networkTotal W p

private def rawNetworkEnergy {V : Type*} [Fintype V]
    (W : V → V → ℝ) (z : V → Point) : ℝ :=
  ∑ i, ∑ j, W i j * sqDist (z i) (z j)

private lemma sum_pivot_split {V : Type*} [Fintype V] [DecidableEq V]
    (p : V) (f : V → V → ℝ) :
    (∑ i, ∑ j, f i j) =
      f p p + (∑ j ∈ Finset.univ.erase p, f p j) +
        (∑ i ∈ Finset.univ.erase p, f i p) +
        ∑ i ∈ Finset.univ.erase p, ∑ j ∈ Finset.univ.erase p, f i j := by
  classical
  let s := Finset.univ.erase p
  have huv : insert p s = (Finset.univ : Finset V) :=
    Finset.insert_erase (Finset.mem_univ p)
  have hsum (i : V) : (∑ j, f i j) = f i p + ∑ j ∈ s, f i j := by
    calc
      _ = ∑ j ∈ insert p s, f i j := by rw [huv]
      _ = _ := Finset.sum_insert (by simp [s])
  have houter : (∑ i, ∑ j, f i j) =
      (∑ j, f p j) + ∑ i ∈ s, ∑ j, f i j := by
    calc
      _ = ∑ i ∈ insert p s, ∑ j, f i j := by rw [huv]
      _ = _ := Finset.sum_insert (by simp [s])
  have houter' : (∑ i ∈ s, ∑ j, f i j) =
      (∑ i ∈ s, f i p) + ∑ i ∈ s, ∑ j ∈ s, f i j := by
    calc
      _ = ∑ i ∈ s, (f i p + ∑ j ∈ s, f i j) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hsum i
      _ = _ := Finset.sum_add_distrib
  rw [houter, hsum p, houter']
  ring

private theorem raw_schurEliminate_energy_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (p : V) (z : V → Point)
    (hsym : ∀ i j, W i j = W j i)
    (hdiag : ∀ i, W i i = 0)
    (hden : 0 < networkTotal W p) :
    rawNetworkEnergy (schurEliminate W p) z ≤ rawNetworkEnergy W z := by
  classical
  let s : Finset V := Finset.univ.erase p
  let w : V → ℝ := fun i => W p i
  let c : Point :=
    ((∑ i, w i * (z i).1) / networkTotal W p,
     (∑ i, w i * (z i).2) / networkTotal W p)
  have hsum : ∑ i ∈ s, w i = networkTotal W p := by
    change (∑ i ∈ s, w i) = ∑ i, w i
    calc
      _ = (∑ i ∈ Finset.univ.erase p, w i) + w p := by
        simp [s, w, hdiag]
      _ = ∑ i, w i := Finset.sum_erase_add Finset.univ w (Finset.mem_univ p)
  have hmeanx : ∑ i ∈ s, w i * (z i).1 =
      networkTotal W p * c.1 := by
    have hz : w p * (z p).1 = 0 := by simp [w, hdiag]
    have hfull : ∑ i, w i * (z i).1 = ∑ i ∈ s, w i * (z i).1 := by
      symm
      calc
        _ = (∑ i ∈ Finset.univ.erase p, w i * (z i).1) + w p * (z p).1 := by
          simp [s, hz]
        _ = ∑ i, w i * (z i).1 := Finset.sum_erase_add Finset.univ
          (fun i => w i * (z i).1) (Finset.mem_univ p)
    rw [← hfull]
    simp [c]
    field_simp [ne_of_gt hden]
  have hmeany : ∑ i ∈ s, w i * (z i).2 =
      networkTotal W p * c.2 := by
    have hz : w p * (z p).2 = 0 := by simp [w, hdiag]
    have hfull : ∑ i, w i * (z i).2 = ∑ i ∈ s, w i * (z i).2 := by
      symm
      calc
        _ = (∑ i ∈ Finset.univ.erase p, w i * (z i).2) + w p * (z p).2 := by
          simp [s, hz]
        _ = ∑ i, w i * (z i).2 := Finset.sum_erase_add Finset.univ
          (fun i => w i * (z i).2) (Finset.mem_univ p)
    rw [← hfull]
    simp [c]
    field_simp [ne_of_gt hden]
  have hstar := DiskCovering.star_mesh_elimination_signed
    (s := s) (w := w) (a := z) (p := z p) (c := c)
    (total := networkTotal W p) hden hsum hmeanx hmeany
  let base : V → V → ℝ := fun i j =>
    if i = p ∨ j = p then 0 else W i j
  have hbase : rawNetworkEnergy base z =
      ∑ i ∈ s, ∑ j ∈ s, W i j * sqDist (z i) (z j) := by
    let f : V → V → ℝ := fun i j =>
      (if i = p ∨ j = p then 0 else W i j) * sqDist (z i) (z j)
    change (∑ i, ∑ j, f i j) = _
    rw [sum_pivot_split p]
    have hrow : ∑ j ∈ s, f p j = 0 := by simp [f]
    have hcol : ∑ i ∈ s, f i p = 0 := by simp [f]
    have hinner : ∑ i ∈ s, ∑ j ∈ s, f i j =
        ∑ i ∈ s, ∑ j ∈ s, W i j * sqDist (z i) (z j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hip : i ≠ p := by simpa [s] using hi
      have hjp : j ≠ p := by simpa [s] using hj
      simp [f, hip, hjp]
    have hpp : f p p = 0 := by simp [f]
    rw [hpp, hrow, hcol, hinner]
    simp
  have hOld : rawNetworkEnergy W z = rawNetworkEnergy base z +
      2 * (∑ i ∈ s, W p i * sqDist (z p) (z i)) := by
    change (∑ i, ∑ j, W i j * sqDist (z i) (z j)) = _
    rw [sum_pivot_split p]
    have hleft : ∑ j ∈ s, W p j * sqDist (z p) (z j) =
        ∑ i ∈ s, W p i * sqDist (z p) (z i) := rfl
    have hright : ∑ i ∈ s, W i p * sqDist (z i) (z p) =
        ∑ i ∈ s, W p i * sqDist (z p) (z i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hsym i p]
      unfold sqDist
      ring
    rw [hbase, hleft, hright, hdiag p]
    ring
  let added : V → V → ℝ := fun i j =>
    if i = p ∨ j = p then 0 else
      W i p * W p j / networkTotal W p * sqDist (z i) (z j)
  have hpoint (i j : V) :
      schurEliminate W p i j * sqDist (z i) (z j) =
        base i j * sqDist (z i) (z j) + added i j := by
    by_cases hp : i = p ∨ j = p
    · rcases hp with h | h
      · subst i
        simp [schurEliminate, base, added]
      · subst j
        simp [schurEliminate, base, added]
    · by_cases hij : i = j
      · subst j
        have hip : i ≠ p := by
          intro h
          exact hp (Or.inl h)
        have hdi := hdiag i
        simp [schurEliminate, base, added, hip, hdi, sqDist]
      · simp_rw [schurEliminate, base, added]
        have hcond : ¬ (i = p ∨ j = p ∨ i = j) := by
          intro h
          rcases h with hi | h
          · exact hp (Or.inl hi)
          · rcases h with hj | heq
            · exact hp (Or.inr hj)
            · exact hij heq
        simp only [ite_eq_right hp, ite_eq_right hcond]
        simp_rw [div_eq_mul_inv]
        ring_nf
  have hadd : (∑ i, ∑ j, added i j) =
      (1 / networkTotal W p) *
        ∑ i ∈ s, ∑ j ∈ s, W p i * W p j * sqDist (z i) (z j) := by
    have hsplit : (∑ i, ∑ j, added i j) = ∑ i ∈ s, ∑ j ∈ s, added i j := by
      rw [sum_pivot_split p]
      have hpp : added p p = 0 := by simp [added]
      have hrow : ∑ j ∈ s, added p j = 0 := by simp [added]
      have hcol : ∑ i ∈ s, added i p = 0 := by simp [added]
      have hinner : ∑ i ∈ s, ∑ j ∈ s, added i j =
          ∑ i ∈ s, ∑ j ∈ s, added i j := rfl
      rw [hpp, hrow, hcol, hinner]
      simp
    rw [hsplit]
    simp_rw [added]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hip : i ≠ p := by simpa [s] using hi
    have hjp : j ≠ p := by simpa [s] using hj
    simp [hip, hjp, div_eq_mul_inv]
    rw [hsym i p]
    ring_nf
  have hNew : rawNetworkEnergy (schurEliminate W p) z =
      rawNetworkEnergy base z +
        (1 / networkTotal W p) *
          ∑ i ∈ s, ∑ j ∈ s,
            W p i * W p j * sqDist (z i) (z j) := by
    change (∑ i, ∑ j, schurEliminate W p i j * sqDist (z i) (z j)) = _
    have hsum : (∑ i, ∑ j,
        schurEliminate W p i j * sqDist (z i) (z j)) =
        ∑ i, ∑ j, (base i j * sqDist (z i) (z j) + added i j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hpoint i j
    simp_rw [Finset.sum_add_distrib] at hsum
    rw [hsum, hadd]
    rfl
  rw [hNew, hOld]
  have hfactor : (1 / networkTotal W p) *
      (∑ i ∈ s, ∑ j ∈ s,
        W p i * W p j * sqDist (z i) (z j)) =
      2 * ((1 / (2 * networkTotal W p)) *
        (∑ i ∈ s, ∑ j ∈ s,
          W p i * W p j * sqDist (z i) (z j))) := by
    field_simp [ne_of_gt hden]
  have hscaled := mul_le_mul_of_nonneg_left hstar (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [hfactor, hscaled]

/-- A symmetric signed Schur pivot with positive total conductance cannot
increase the geometric network energy. -/
theorem schurEliminate_signed_energy_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (p : V) (z : V → Point)
    (hsym : ∀ i j, W i j = W j i)
    (hdiag : ∀ i, W i i = 0)
    (hden : 0 < networkTotal W p) :
    networkEnergy (schurEliminate W p) z ≤ networkEnergy W z := by
  change (1 / 2 : ℝ) * rawNetworkEnergy (schurEliminate W p) z ≤
    (1 / 2 : ℝ) * rawNetworkEnergy W z
  exact mul_le_mul_of_nonneg_left
    (raw_schurEliminate_energy_le W p z hsym hdiag hden)
    (by norm_num)

/-- The Schur energy bound for a network of nonnegative conductances. -/
theorem schurEliminate_energy_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (p : V) (z : V → Point)
    (hsym : ∀ i j, W i j = W j i)
    (hdiag : ∀ i, W i i = 0)
    (_hnonneg : ∀ i j, 0 ≤ W i j)
    (hden : 0 < networkTotal W p) :
    networkEnergy (schurEliminate W p) z ≤ networkEnergy W z :=
  schurEliminate_signed_energy_le W p z hsym hdiag hden


end DiskCovering.Energy
