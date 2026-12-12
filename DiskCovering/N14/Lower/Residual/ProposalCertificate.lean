module

public import DiskCovering.Energy.Analytic.DirectResidual

@[expose] public section

namespace DiskCovering.N14.Lower.Residual.Proposal
open Energy.Graph (divergence scalarDivergence weightedEnergy weightedEnergy_le weightedForce)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open scoped BigOperators

/-- Pure data for one retained actual subgraph. The original node labels
are carried separately from the dense computational row numbers. -/
structure Certificate (b n e : ℕ) where
  sourceNode : Fin n → Fin 40
  anchor : Fin b → Fin n
  edges : Fin e → Fin n × Fin n
  weight : Fin e → ℚ
  response : Fin n → Fin b → ℚ
  path : Fin n → List (Fin n)
  maxPath : ℕ

def residual {b n e : ℕ} (c : Certificate b n e) (v : Fin n) (j : Fin b) : ℚ :=
  (∑ k, if (c.edges k).1 = v then
    c.weight k*(c.response (c.edges k).1 j-c.response (c.edges k).2 j) else 0) -
  ∑ k, if (c.edges k).2 = v then
    c.weight k*(c.response (c.edges k).1 j-c.response (c.edges k).2 j) else 0

def rowError {b n e : ℕ} (c : Certificate b n e) (v : Fin n) : ℚ :=
  if ∃ j, c.anchor j = v then 0 else ∑ j, |residual c v j|

def errorBudget : ℚ := 1/10^15

def check {b n e : ℕ} (c : Certificate b n e) : Bool := decide (
  Function.Injective c.sourceNode ∧
  Function.Injective c.anchor ∧
  (∀ k, 0 ≤ c.weight k) ∧ (∑ k, c.weight k = 1) ∧
  (∀ v j, 0 ≤ c.response v j) ∧ (∀ v, ∑ j, c.response v j = 1) ∧
  (∀ j k, c.response (c.anchor j) k = if j=k then 1 else 0) ∧
  (∀ v, (c.path v).head? = some v ∧
    (∃ j, (c.path v).getLast? = some (c.anchor j)) ∧
    (c.path v).length-1 ≤ c.maxPath ∧
    (∀ pair ∈ (c.path v).zip (c.path v).tail,
      ∃ k, c.edges k = pair ∨ c.edges k = (pair.2,pair.1))) ∧
  2*(2+(c.maxPath : ℚ)/3)*(∑ v, rowError c v) < errorBudget)

noncomputable def point {b n e : ℕ} (c : Certificate b n e)
    (q : Fin b → Point) (v : Fin n) : Point :=
  Energy.Analytic.DirectResidual.combination (fun j => (c.response v j : ℝ)) q

noncomputable def anchorSet {b n e : ℕ} (c : Certificate b n e) : Finset (Fin n) :=
  Finset.univ.image c.anchor

theorem mem_anchorSet {b n e : ℕ} (c : Certificate b n e) (v : Fin n) :
    v ∈ anchorSet c ↔ ∃ j, c.anchor j=v := by simp [anchorSet]

theorem residual_cast {b n e : ℕ} (c : Certificate b n e)
    (q : Fin b → Point) (v : Fin n) :
    divergence (fun k => (c.edges k).1) (fun k => (c.edges k).2)
      (weightedForce c.edges (fun k => (c.weight k : ℝ)) (point c q)) v =
      Energy.Analytic.DirectResidual.combination (fun j => (residual c v j : ℝ)) q := by
  change divergence (fun k => (c.edges k).1) (fun k => (c.edges k).2)
      (weightedForce c.edges (fun k => (c.weight k : ℝ))
        (fun v => Energy.Analytic.DirectResidual.combination (fun j => (c.response v j : ℝ)) q)) v = _
  rw [Energy.Analytic.DirectResidual.proposal_residual_identity]
  congr 1
  funext j
  simp [residual, scalarDivergence, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, apply_ite]

/-- Every discrete row, path and weight is checked before this theorem
transports the fixed proposal to the same actual selected rod realization. -/
theorem energy_lower {b n e : ℕ} (c : Certificate b n e) (hc : check c = true)
    (q : Fin b → Point) (actual : Fin n → Point) (rho : ℝ)
    (hrho0 : 0 ≤ rho) (hrho : rho ≤ 1/3)
    (hq : ∀ j, length (q j) ≤ 1)
    (hanchor : ∀ j, actual (c.anchor j)=q j)
    (hrods : ∀ k, length (vsub (actual (c.edges k).1) (actual (c.edges k).2)) ≤ rho) :
    weightedEnergy c.edges (fun k => (c.weight k : ℝ)) (point c q) -
      (errorBudget : ℝ) <
    weightedEnergy c.edges (fun k => (c.weight k : ℝ)) actual := by
  obtain ⟨hsource, hinj, hw, hsum, hz, hzsum, hza, hpaths, hloss⟩ := of_decide_eq_true hc
  have hpointAnchor (j : Fin b) : point c q (c.anchor j)=q j := by
    apply Prod.ext <;> simp [point, Energy.Analytic.DirectResidual.combination, hza, apply_ite]
  have hpointBound (v : Fin n) : length (point c q v) ≤ 1 := by
    apply Energy.Analytic.DirectResidual.combination_unit_bound
    · intro j
      exact_mod_cast hz v j
    · exact_mod_cast hzsum v
    · exact hq
  have hactualBound (v : Fin n) :
      length (actual v) ≤ 1+(c.maxPath : ℝ)/3 := by
    obtain ⟨hfirst, ⟨j, hlast⟩, hlen, hsteps⟩ := hpaths v
    have hpath := Energy.Analytic.DirectResidual.path_distance actual rho (c.path v) v (c.anchor j)
      hfirst hlast (by
        intro pair hpair
        obtain ⟨k,hk|hk⟩ := hsteps pair hpair
        · simpa [hk] using hrods k
        · have hh := hrods k
          rw [hk, length_vsub_swap] at hh
          exact hh)
    have ht := length_vsub_triangle (actual v) (actual (c.anchor j)) (0,0)
    have hunit : length (vsub (actual (c.anchor j)) (0,0)) ≤ 1 := by
      simpa [hanchor j, vsub] using hq j
    have hleft : length (vsub (actual v) (0,0)) = length (actual v) := by simp [vsub]
    rw [hleft] at ht
    have hlenR : ((c.path v).length-1 : ℕ) ≤ (c.maxPath : ℝ) := by exact_mod_cast hlen
    have hmul := mul_le_mul_of_nonneg_right hlenR hrho0
    have hr := mul_le_mul_of_nonneg_left hrho (show (0 : ℝ) ≤ c.maxPath by positivity)
    linarith
  have heps (v : Fin n) : (0 : ℝ) ≤ (rowError c v : ℝ) := by
    apply Rat.cast_nonneg.mpr
    unfold rowError
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hres (v : Fin n) (hv : v ∉ anchorSet c) :
      length (divergence (fun k => (c.edges k).1) (fun k => (c.edges k).2)
        (weightedForce c.edges (fun k => (c.weight k : ℝ)) (point c q)) v) ≤
      (rowError c v : ℝ) := by
    rw [residual_cast]
    have hn : ¬∃ j, c.anchor j=v := by simpa only [mem_anchorSet] using hv
    simpa [rowError, hn, Rat.cast_sum, Rat.cast_abs] using
      Energy.Analytic.DirectResidual.combination_residual_bound (fun j => (residual c v j : ℝ)) q hq
  have hdis (v : Fin n) (_hv : v ∉ anchorSet c) :
      length (vsub (actual v) (point c q v)) ≤ 2+(c.maxPath : ℝ)/3 := by
    apply Energy.Analytic.DirectResidual.displacement_bound
      (rho := (1:ℝ)/3) (L := c.maxPath)
    · simpa only [div_eq_mul_inv, one_mul] using hactualBound v
    · exact hpointBound v
    · positivity
    · exact le_rfl
  have hanchorEq (v : Fin n) (hv : v ∈ anchorSet c) : actual v=point c q v := by
    obtain ⟨j,rfl⟩ := (mem_anchorSet c v).mp hv
    rw [hanchor j, hpointAnchor]
  have hl := Energy.Analytic.DirectResidual.energy_lower c.edges (fun k => (c.weight k : ℝ))
    (point c q) actual (anchorSet c) (fun v => (rowError c v : ℝ))
    (2+(c.maxPath : ℝ)/3) (fun k => by exact_mod_cast hw k) heps (by positivity)
    hanchorEq hres hdis
  have hsum_le : (∑ v ∈ (Finset.univ \ anchorSet c), (rowError c v : ℝ)) ≤
      ∑ v, (rowError c v : ℝ) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
      (fun v _ _ => heps v)
  have hcost := mul_le_mul_of_nonneg_left hsum_le
    (show (0:ℝ) ≤ 2*(2+(c.maxPath : ℝ)/3) by positivity)
  have hlossR : 2*(2+(c.maxPath : ℝ)/3)*(∑ v, (rowError c v : ℝ)) <
      (errorBudget : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hloss
    simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_sum] using h
  linarith

/-- A proposal barrier is consumed by the same retained actual rods and
their checked paths. This theorem does not assume free nodes lie in the
unit disk and does not assume the proposal is exactly harmonic. -/
theorem excludes {b n e : ℕ} (c : Certificate b n e) (hc : check c=true)
    (q : Fin b → Point) (actual : Fin n → Point) (rho : ℝ)
    (hrho0 : 0 ≤ rho) (hrho : rho ≤ 83/250)
    (hq : ∀ j, length (q j) ≤ 1)
    (hanchor : ∀ j, actual (c.anchor j)=q j)
    (hrods : ∀ k, length (vsub (actual (c.edges k).1) (actual (c.edges k).2)) ≤ rho)
    (hbarrier : (83/250 : ℝ)^2+(errorBudget : ℝ) ≤
      weightedEnergy c.edges (fun k => (c.weight k : ℝ)) (point c q)) : False := by
  have hsmall : rho ≤ (1:ℝ)/3 := by linarith
  have hl := energy_lower c hc q actual rho hrho0 hsmall hq hanchor hrods
  obtain ⟨hsource,hinj,hw,hsum,hrest⟩ := of_decide_eq_true hc
  have hu := weightedEnergy_le c.edges (fun k => (c.weight k : ℝ)) actual (rho^2)
    (fun k => by exact_mod_cast hw k) (by exact_mod_cast hsum) (by
      intro k
      have hlen := hrods k
      have hsq := length_sq (vsub (actual (c.edges k).1) (actual (c.edges k).2))
      have hn := length_nonneg (vsub (actual (c.edges k).1) (actual (c.edges k).2))
      change sqNorm (vsub (actual (c.edges k).1) (actual (c.edges k).2)) ≤ rho^2
      nlinarith)
  nlinarith

end DiskCovering.N14.Lower.Residual.Proposal
