module

public import DiskCovering.N22.Lower.Candidate.JointStress
public import DiskCovering.Energy.Graph.GraphSchurElimination

@[expose] public section

/-!
Exact real Schur response of the actual symbolic 112-rod network.

The constant and first derivative are preserved exactly, before any interval
rounding is introduced.  Zero pivot totals are handled as genuinely isolated
vertices, so no unproved numerical nonsingularity premise is required for
the semantic Schur chain.  Positive interval pivots are needed only when
enclosing the final response by the finite rational input in JointGram.
-/

namespace DiskCovering.N22.Lower.Candidate.Joint.Schur
open Root (anchors)
open Energy.Graph (divergence edgeNetwork scalarDivergence weightedForce)
open Geometry.Basic (dot vsmul vsub)
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def Good (W : V → V → ℝ) : Prop :=
  (∀ i j,W i j=W j i) ∧ (∀ i,W i i=0) ∧ (∀ i j,0 ≤ W i j)

def scalarForce (W : V → V → ℝ) (f : V → ℝ) (i : V) : ℝ :=
  ∑ j,W i j*(f i-f j)

def force (W : V → V → ℝ) (z : V → Point) (i : V) : Point :=
  (scalarForce W (fun v => (z v).1) i,scalarForce W (fun v => (z v).2) i)

omit [DecidableEq V] in
theorem total_nonneg (W : V → V → ℝ) (hW : Good W) (p : V) :
    0 ≤ Energy.Graph.networkTotal W p := Finset.sum_nonneg (fun i _ => hW.2.2 p i)

theorem isolated_schur (W : V → V → ℝ) (hW : Good W) (p : V)
    (hzero : Energy.Graph.networkTotal W p=0) : Energy.Graph.schurEliminate W p=W := by
  have hrow (j : V) : W p j=0 := by
    have hs : W p j ≤ ∑ i,W p i := Finset.single_le_sum
      (fun i _ => hW.2.2 p i) (Finset.mem_univ j)
    change W p j ≤ Energy.Graph.networkTotal W p at hs
    exact le_antisymm (hzero ▸ hs) (hW.2.2 p j)
  have hcol (i : V) : W i p=0 := (hW.1 i p).trans (hrow i)
  funext i j
  by_cases hi : i=p
  · subst i
    simp [Energy.Graph.schurEliminate,hrow]
  · by_cases hj : j=p
    · subst j
      simp [Energy.Graph.schurEliminate,hcol]
    · by_cases hij : i=j
      · subst j
        simp [Energy.Graph.schurEliminate,hW.2.1]
      · simp [Energy.Graph.schurEliminate,hi,hj,hij,hcol]

theorem good_schur (W : V → V → ℝ) (hW : Good W) (p : V) :
    Good (Energy.Graph.schurEliminate W p) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    unfold Energy.Graph.schurEliminate
    by_cases h : i=p ∨ j=p ∨ i=j
    · have h' : j=p ∨ i=p ∨ j=i := by aesop
      simp [h,h']
    · have h' : ¬(j=p ∨ i=p ∨ j=i) := by aesop
      rw [ite_eq_right h,ite_eq_right h',hW.1 i j,hW.1 i p,hW.1 p j]
      ring
  · intro i
    simp [Energy.Graph.schurEliminate]
  · intro i j
    unfold Energy.Graph.schurEliminate
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hW.2.2 i j)
        (div_nonneg (mul_nonneg (hW.2.2 i p) (hW.2.2 p j)) (total_nonneg W hW p))

theorem energy_le (W : V → V → ℝ) (hW : Good W) (p : V) (z : V → Point) :
    Energy.Graph.networkEnergy (Energy.Graph.schurEliminate W p) z ≤ Energy.Graph.networkEnergy W z := by
  rcases eq_or_lt_of_le (total_nonneg W hW p) with hz | hp
  · rw [isolated_schur W hW p hz.symm]
  · exact Energy.Graph.schurEliminate_energy_le W p z hW.1 hW.2.1 hW.2.2 hp

private theorem scalar_force_formula (W : V → V → ℝ) (hW : Good W)
    (f : V → ℝ) (p v : V) (hv : v≠p)
    (hden : Energy.Graph.networkTotal W p≠0) :
    scalarForce (Energy.Graph.schurEliminate W p) f v =
      scalarForce W f v + W v p/Energy.Graph.networkTotal W p*scalarForce W f p := by
  have hpoint (i : V) :
      Energy.Graph.schurEliminate W p v i*(f v-f i) =
        W v i*(f v-f i)+
        (W v p/Energy.Graph.networkTotal W p)*(W p i*(f v-f i))-
        (if i=p then W v p*(f v-f p) else 0) := by
    by_cases hi : i=p
    · subst i
      simp [Energy.Graph.schurEliminate,hW.2.1]
    · by_cases hvi : v=i
      · subst i
        simp [Energy.Graph.schurEliminate,hv]
      · simp [Energy.Graph.schurEliminate,hv,hi,hvi]
        ring
  have hstar : (∑ i,W p i*(f v-f i)) =
      Energy.Graph.networkTotal W p*(f v-f p)+scalarForce W f p := by
    unfold Energy.Graph.networkTotal scalarForce
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold scalarForce at ⊢
  simp_rw [hpoint,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [hstar]
  unfold scalarForce
  field_simp [hden]
  ring

/-- Exact force is unchanged at every node when the pivot is harmonic. -/
theorem force_preserved (W : V → V → ℝ) (hW : Good W) (p : V)
    (z : V → Point) (hp : force W z p=(0,0)) :
    force (Energy.Graph.schurEliminate W p) z=force W z := by
  by_cases hden : Energy.Graph.networkTotal W p=0
  · rw [isolated_schur W hW p hden]
  · funext v
    by_cases hv : v=p
    · subst v
      rw [hp]
      simp [force,scalarForce,Energy.Graph.schurEliminate]
    · have hx : scalarForce W (fun i => (z i).1) p=0 := congrArg Prod.fst hp
      have hy : scalarForce W (fun i => (z i).2) p=0 := congrArg Prod.snd hp
      apply Prod.ext
      · change scalarForce (Energy.Graph.schurEliminate W p) (fun i => (z i).1) v = _
        rw [scalar_force_formula W hW _ p v hv hden,hx]
        simp [force]
      · change scalarForce (Energy.Graph.schurEliminate W p) (fun i => (z i).2) v = _
        rw [scalar_force_formula W hW _ p v hv hden,hy]
        simp [force]

omit [DecidableEq V] in
/-- Discrete work identity for a symmetric conductance network. -/
theorem energy_eq_work (W : V → V → ℝ) (hW : ∀ i j,W i j=W j i)
    (z : V → Point) :
    Energy.Graph.networkEnergy W z=∑ v,dot (force W z v) (z v) := by
  let T : ℝ := ∑ i,∑ j,W i j*dot (vsub (z i) (z j)) (z i)
  let U : ℝ := ∑ i,∑ j,W i j*dot (vsub (z j) (z i)) (z j)
  have hswap : T=U := by
    dsimp [T,U]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hW j i]
  have hpair : T+U=∑ i,∑ j,W i j*sqDist (z i) (z j) := by
    dsimp [T,U]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [dot,vsub,sqDist]
    ring
  have hwork : (∑ v,dot (force W z v) (z v))=T := by
    dsimp [T,force,scalarForce,dot,vsub]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hwork]
  dsimp [Energy.Graph.networkEnergy]
  linarith

theorem energy_preserved (W : V → V → ℝ) (hW : Good W) (p : V)
    (z : V → Point) (hp : force W z p=(0,0)) :
    Energy.Graph.networkEnergy (Energy.Graph.schurEliminate W p) z=Energy.Graph.networkEnergy W z := by
  rw [energy_eq_work _ (good_schur W hW p).1,
    energy_eq_work W hW.1,force_preserved W hW p z hp]

def run (W : V → V → ℝ) : List V → V → V → ℝ
  | [] => W
  | p::ps => run (Energy.Graph.schurEliminate W p) ps

theorem run_good (W : V → V → ℝ) (hW : Good W) (ps : List V) : Good (run W ps) := by
  induction ps generalizing W with
  | nil => exact hW
  | cons p ps ih => exact ih _ (good_schur W hW p)

theorem run_energy_le (W : V → V → ℝ) (hW : Good W) (ps : List V) (z : V → Point) :
    Energy.Graph.networkEnergy (run W ps) z ≤ Energy.Graph.networkEnergy W z := by
  induction ps generalizing W with
  | nil => exact le_rfl
  | cons p ps ih =>
      exact (ih _ (good_schur W hW p)).trans (energy_le W hW p z)

theorem run_force_preserved (W : V → V → ℝ) (hW : Good W)
    (ps : List V) (z : V → Point) (hp : ∀ p∈ps,force W z p=(0,0)) :
    force (run W ps) z=force W z := by
  induction ps generalizing W with
  | nil => rfl
  | cons p ps ih =>
      have hfirst := force_preserved W hW p z (hp p (by simp))
      have hrest : ∀ q∈ps,force (Energy.Graph.schurEliminate W p) z q=(0,0) := by
        intro q hq
        rw [hfirst]
        exact hp q (by simp [hq])
      exact (ih _ (good_schur W hW p) hrest).trans hfirst

theorem run_energy_preserved (W : V → V → ℝ) (hW : Good W)
    (ps : List V) (z : V → Point) (hp : ∀ p∈ps,force W z p=(0,0)) :
    Energy.Graph.networkEnergy (run W ps) z=Energy.Graph.networkEnergy W z := by
  rw [energy_eq_work _ (run_good W hW ps).1,
    energy_eq_work W hW.1,run_force_preserved W hW ps z hp]

private theorem scalarForce_edgeNetwork {E : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (f : V → ℝ) (v : V) :
    scalarForce (edgeNetwork edges w) f v =
      scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
        (fun e => w e*(f (edges e).1-f (edges e).2)) v := by
  unfold scalarForce edgeNetwork
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold scalarDivergence
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hloop : (edges e).1=(edges e).2
  · simp [hloop]
  · by_cases hs : (edges e).1=v
    · have ht : (edges e).2≠v := by intro h; exact hloop (hs.trans h.symm)
      simp [hs,ht,ht.symm,Finset.sum_ite_eq]
    · by_cases ht : (edges e).2=v
      · simp [hs,ht,Finset.sum_ite_eq]
        ring
      · simp [hloop,hs,ht]

theorem force_edgeNetwork {E : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (z : V → Point) (v : V) :
    force (edgeNetwork edges w) z v=Energy.Graph.divergence
      (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges w z) v := by
  apply Prod.ext <;>
    simp [force,scalarForce_edgeNetwork,Energy.Graph.divergence,weightedForce,vsmul,vsub]

def network : Vertex → Vertex → ℝ := edgeNetwork endpoints weight

theorem network_energy (z : Vertex → Point) : Energy.Graph.networkEnergy network z=energy z :=
  Energy.Graph.networkEnergy_edgeNetwork endpoints weight z

theorem network_force (v : Vertex) : force network candidate.realization v=netForce v :=
  force_edgeNetwork endpoints weight candidate.realization v

theorem network_good : Good network := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    unfold network edgeNetwork
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  · intro i
    unfold network edgeNetwork
    apply Finset.sum_eq_zero
    intro e _
    by_cases h : (endpoints e).1=(endpoints e).2
    · simp [h]
    · have hn : ¬((endpoints e).1=i ∧ (endpoints e).2=i) := by aesop
      simp [h,hn]
  · intro i j
    unfold network edgeNetwork
    apply Finset.sum_nonneg
    intro e _
    have hw := (weight_pos e).le
    split_ifs <;> positivity

def pivots : List Vertex :=
  (List.ofFn (fun f : Fin 28 => witnessVertex f))++
    List.ofFn (fun i : Fin 22 => centerVertex i)

def response : Vertex → Vertex → ℝ := run network pivots

theorem pivots_free (p : Vertex) (hp : p∈pivots) :
    force network candidate.realization p=(0,0) := by
  rw [network_force]
  have h : (∃ f : Fin 28,witnessVertex f=p) ∨ (∃ i : Fin 22,centerVertex i=p) := by
    simpa only [pivots,List.mem_append,List.mem_ofFn] using hp
  rcases h with ⟨f,rfl⟩ | ⟨i,rfl⟩
  · exact witness_balance f
  · exact center_balance i

/-- The exact response retains the exact candidate energy, with no interval
replacement of the constant term. -/
theorem response_candidate_energy :
    Energy.Graph.networkEnergy response candidate.realization=14*b := by
  rw [response,run_energy_preserved network network_good pivots candidate.realization pivots_free]
  rw [network_energy]
  exact candidate_energy

theorem response_force (v : Vertex) :
    force response candidate.realization v=radialLoad v := by
  rw [response,run_force_preserved network network_good pivots candidate.realization pivots_free]
  rw [network_force]
  exact DiskCovering.N22.Lower.Candidate.Joint.force_balance v

/-- The exact response is a valid lower energy for every realization, without
any symmetry assumption on those competitor coordinates. -/
theorem response_energy_le (z : Vertex → Point) :
    Energy.Graph.networkEnergy response z ≤ energy z := by
  have h := run_energy_le network network_good pivots z
  rw [network_energy] at h
  exact h

theorem run_row_zero (W : V → V → ℝ) (ps : List V) (p : V)
    (hp : ∀ j,W p j=0) : ∀ j,run W ps p j=0 := by
  induction ps generalizing W with
  | nil => exact hp
  | cons q ps ih =>
      apply ih
      intro j
      unfold Energy.Graph.schurEliminate
      split_ifs <;> simp [hp]

theorem run_row_zero_of_mem (W : V → V → ℝ) (ps : List V) (p : V)
    (hp : p∈ps) : ∀ j,run W ps p j=0 := by
  induction ps generalizing W with
  | nil => simp at hp
  | cons q ps ih =>
      rcases List.mem_cons.mp hp with h | h
      · subst p
        change ∀ j, run (Energy.Graph.schurEliminate W q) ps q j = 0
        apply run_row_zero
        intro j
        simp [Energy.Graph.schurEliminate]
      · exact ih _ h

theorem response_good : Good response := run_good network network_good pivots

@[simp] theorem response_center_left (i : Fin 22) (v : Vertex) :
    response (Sum.inl i) v=0 := by
  apply run_row_zero_of_mem
  apply List.mem_append_right
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

@[simp] theorem response_witness_left (f : Fin 28) (v : Vertex) :
    response (Sum.inr (Sum.inl f)) v=0 := by
  apply run_row_zero_of_mem
  apply List.mem_append_left
  exact List.mem_ofFn.mpr ⟨f,rfl⟩

@[simp] theorem response_center_right (v : Vertex) (i : Fin 22) :
    response v (Sum.inl i)=0 := by rw [response_good.1,response_center_left]

@[simp] theorem response_witness_right (v : Vertex) (f : Fin 28) :
    response v (Sum.inr (Sum.inl f))=0 := by rw [response_good.1,response_witness_left]

/-- The true fourteen-anchor response, with both coordinates of every
physical anchor retained through the same fifty real Schur pivots. -/
def boundary (i j : Fin 14) : ℝ := response (anchorVertex i) (anchorVertex j)

theorem boundary_good : Good boundary := by
  exact ⟨fun i j => response_good.1 _ _,fun i => response_good.2.1 _,
    fun i j => response_good.2.2 _ _⟩

theorem response_boundary_energy (z : Vertex → Point) :
    Energy.Graph.networkEnergy response z=
      Energy.Graph.networkEnergy boundary (fun e => z (anchorVertex e)) := by
  simp [Energy.Graph.networkEnergy,Fintype.sum_sum_type,boundary,anchorVertex]

theorem response_boundary_force (z : Vertex → Point) (e : Fin 14) :
    force response z (anchorVertex e)=force boundary (fun i => z (anchorVertex i)) e := by
  apply Prod.ext <;>
    simp [force,scalarForce,Fintype.sum_sum_type,boundary,anchorVertex]

theorem boundary_candidate_energy : Energy.Graph.networkEnergy boundary anchors=14*b := by
  have h := response_candidate_energy
  rw [response_boundary_energy] at h
  exact h

theorem boundary_candidate_force (e : Fin 14) : force boundary anchors e=vsmul b (anchors e) := by
  have h := response_force (anchorVertex e)
  rw [response_boundary_force] at h
  exact h

theorem boundary_energy_le {r : ℝ} (D : DistanceInterface r) :
    Energy.Graph.networkEnergy boundary D.anchor ≤ energy D.realization := by
  have h := response_energy_le D.realization
  rw [response_boundary_energy] at h
  exact h

end
end DiskCovering.N22.Lower.Candidate.Joint.Schur
