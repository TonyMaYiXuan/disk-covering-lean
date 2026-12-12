module

public import DiskCovering.N11.Lower.Residual.Compressed.Schema
public import DiskCovering.Energy.Graph.GraphEnergy

@[expose] public section

/-! Direct Gram identity -> actual auxiliary-rod lower bound.
No elimination, inverse, connectivity, or strict pivot condition is used. -/
namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open DiskCovering.Energy.Graph (weightedEnergy weightedEnergy_le)
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open scoped BigOperators

noncomputable section

def graphSoundAnchorNode {B : ℕ} (hB : B ≤ 31) (i : Fin B) : Node :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt hB⟩

def squaredDistance (z : Node → Point) (a b : Node) : ℝ :=
  ((z a).1-(z b).1)^2+((z a).2-(z b).2)^2

def graphEnergy {B : ℕ} (g : GraphCertificate B) (z : Node → Point) : ℝ :=
  ∑ e, (g.weight e : ℝ)*squaredDistance z (g.edges e).1 (g.edges e).2

def anchorEnergy {B : ℕ} (hB : B ≤ 31) (g : GraphCertificate B)
    (z : Node → Point) : ℝ :=
  ∑ a, ∑ b, ((g.conductance a b : ℝ)/2)*
    squaredDistance z (graphSoundAnchorNode hB a) (graphSoundAnchorNode hB b)

 theorem incidence_sum {B : ℕ} (g : GraphCertificate B)
    (e : Fin g.edgeCount) (x : Node → ℝ) :
    (∑ i, (incidence g e i : ℝ)*x i) = x (g.edges e).1-x (g.edges e).2 := by
  classical
  have hterm (i : Node) :
      (incidence g e i : ℝ)*x i =
        (if i = (g.edges e).1 then x i else 0) -
        (if i = (g.edges e).2 then x i else 0) := by
    unfold incidence
    by_cases h₁ : i = (g.edges e).1
    · subst i
      by_cases h₂ : (g.edges e).1 = (g.edges e).2 <;> simp [h₂]
    · by_cases h₂ : i = (g.edges e).2
      · subst i
        have h21 : (g.edges e).2 ≠ (g.edges e).1 := h₁
        simp [h21]
      · simp [h₁, h₂]
  calc
    _ = ∑ i, ((if i = (g.edges e).1 then x i else 0) -
        (if i = (g.edges e).2 then x i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hterm i
    _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_ite_eq']

theorem anchorIncidence_sum {B : ℕ} (hB : B ≤ 31)
    (a b : Fin B) (x : Node → ℝ) :
    (∑ i, (anchorIncidence a b i : ℝ)*x i) =
      x (graphSoundAnchorNode hB a)-x (graphSoundAnchorNode hB b) := by
  have he (i : Node) (j : Fin B) : (i.val = j.val) ↔ i = graphSoundAnchorNode hB j :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  classical
  have hterm (i : Node) :
      (anchorIncidence a b i : ℝ)*x i =
        (if i = graphSoundAnchorNode hB a then x i else 0) -
        (if i = graphSoundAnchorNode hB b then x i else 0) := by
    unfold anchorIncidence
    by_cases hA : i.val = a.val
    · by_cases hB' : i.val = b.val
      · have hab : a = b := Fin.ext (hA.symm.trans hB')
        subst b
        simp [hA]
      · have hAnode : i = graphSoundAnchorNode hB a := (he i a).1 hA
        have hab : a.val ≠ b.val := fun h => hB' (hA.trans h)
        simp [graphSoundAnchorNode, hAnode, hab]
    · by_cases hB' : i.val = b.val
      · have hBnode : i = graphSoundAnchorNode hB b := (he i b).1 hB'
        have hab : b.val ≠ a.val := fun h => hA (hB'.trans h)
        simp [graphSoundAnchorNode, hBnode, hab]
      · have hAnode : i ≠ graphSoundAnchorNode hB a := fun h => hA ((he i a).2 h)
        have hBnode : i ≠ graphSoundAnchorNode hB b := fun h => hB' ((he i b).2 h)
        simp [hA, hB', hAnode, hBnode]
  calc
    _ = ∑ i, ((if i = graphSoundAnchorNode hB a then x i else 0) -
        (if i = graphSoundAnchorNode hB b then x i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hterm i
    _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_ite_eq']

theorem graphMatrix_quad {B : ℕ} (g : GraphCertificate B) (x : Node → ℝ) :
    DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (graphMatrix g i j : ℝ)) x =
      ∑ e, (g.weight e : ℝ)*(x (g.edges e).1-x (g.edges e).2)^2 := by
  have h := DiskCovering.Energy.Graph.GramDomination.quad_gram_identity
    (fun i j => (graphMatrix g i j : ℝ))
    (fun e i => (incidence g e i : ℝ)) (fun e => (g.weight e : ℝ))
    (by intro i j; simp [graphMatrix]) x
  simpa only [incidence_sum] using h

theorem anchorMatrix_quad {B : ℕ} (hB : B ≤ 31)
    (g : GraphCertificate B) (x : Node → ℝ) :
    DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (anchorMatrix g i j : ℝ)) x =
      ∑ a, ∑ b, ((g.conductance a b : ℝ)/2)*
        (x (graphSoundAnchorNode hB a)-x (graphSoundAnchorNode hB b))^2 := by
  have h := DiskCovering.Energy.Graph.GramDomination.quad_gram_identity
    (fun i j => (anchorMatrix g i j : ℝ))
    (fun ab : Fin B × Fin B => fun i => (anchorIncidence ab.1 ab.2 i : ℝ))
    (fun ab : Fin B × Fin B => (g.conductance ab.1 ab.2 : ℝ)/2)
    (by intro i j; simp [anchorMatrix, Fintype.sum_prod_type]) x
  simpa only [anchorIncidence_sum hB, Fintype.sum_prod_type] using h

theorem checkGraph_parts {B : ℕ} (g : GraphCertificate B)
    (hc : checkGraph g = true) :
    (((∀ e, 0 ≤ g.weight e) ∧ (∑ e, g.weight e = 1)) ∧
      (∀ a b, 0 ≤ g.conductance a b ∧
        (¬ a.val < b.val → g.conductance a b = 0))) ∧
      DiskCovering.Energy.Graph.GramDomination.check (fun i j => graphMatrix g i j-anchorMatrix g i j)
        g.gram = true := by
  have hparts : checkGraphShape g = true ∧ checkGraphMatrix g = true := by
    simpa only [checkGraph, Bool.and_eq_true] using hc
  rcases hparts with ⟨hshape, hmatrix⟩
  have hshape' := hshape
  simp only [checkGraphShape, Bool.and_eq_true, decide_eq_true_eq] at hshape'
  rcases hshape' with ⟨⟨⟨⟨hd, hwN⟩, hwsumN⟩, hcN⟩, hpN⟩
  have hmat' := hmatrix
  simp only [checkGraphMatrix, Bool.and_eq_true, decide_eq_true_eq] at hmat'
  rcases hmat' with ⟨⟨hden, hSupport⟩, hfast⟩
  have hmat := checkScaledMatrixFast_sound g hSupport hfast
  have hmatQ (i j : Node) :
      scaledGraphMatrix g i j - scaledAnchorMatrix g i j = scaledGramMatrix g i j := by
    have hcast : (scaledGraphMatrixInt g i j : ℚ) -
        (scaledAnchorMatrixInt g i j : ℚ) = (scaledGramMatrixInt g i j : ℚ) := by
      exact_mod_cast hmat i j
    rw [← scaledGraphMatrixInt_cast, ← scaledAnchorMatrixInt_cast,
      ← scaledGramMatrixInt_cast]
    exact hcast
  have hD : (0 : ℚ) < (g.integerData.scale : ℚ) := by exact_mod_cast hd
  have hD0 : (g.integerData.scale : ℚ) ≠ 0 := ne_of_gt hD
  have hweights : ∀ e, 0 ≤ g.weight e := by
    intro e
    change 0 ≤ (g.integerData.weightNumerator e : ℚ) / (g.integerData.scale : ℚ)
    have hN : (0 : ℚ) ≤ (g.integerData.weightNumerator e : ℚ) := by exact_mod_cast hwN e
    exact div_nonneg hN (le_of_lt hD)
  have hweightSum : (∑ e, g.weight e) = 1 := by
    have hsumQ : (∑ e, (g.integerData.weightNumerator e : ℚ)) = (g.integerData.scale : ℚ) := by
      exact_mod_cast hwsumN
    calc
      (∑ e, g.weight e) = (∑ e, (g.integerData.weightNumerator e : ℚ) / (g.integerData.scale : ℚ)) := by
        apply Finset.sum_congr rfl
        intro e he
        rfl
      _ = (∑ e, (g.integerData.weightNumerator e : ℚ)) / (g.integerData.scale : ℚ) := by rw [Finset.sum_div]
      _ = 1 := by rw [hsumQ]; field_simp
  have hconductance : ∀ a b, 0 ≤ g.conductance a b ∧
      (¬ a.val < b.val → g.conductance a b = 0) := by
    intro a b
    constructor
    · change 0 ≤ (2 * (g.integerData.anchorNumerator a b : ℚ)) / (g.integerData.scale : ℚ)
      have hN : (0 : ℚ) ≤ (g.integerData.anchorNumerator a b : ℚ) := by
        exact_mod_cast (hcN a b).1
      exact div_nonneg (mul_nonneg (by norm_num) hN) (le_of_lt hD)
    · intro hnot
      change (2 * (g.integerData.anchorNumerator a b : ℚ)) / (g.integerData.scale : ℚ) = 0
      have hz := (hcN a b).2 hnot
      have hzQ : (g.integerData.anchorNumerator a b : ℚ) = 0 := by exact_mod_cast hz
      simp [hzQ]
  have hfactor : ∀ i j, graphMatrix g i j-anchorMatrix g i j =
      ∑ k, g.gram.pivot k * g.gram.factor k i * g.gram.factor k j := by
    intro i j
    have hwi (e : Fin g.edgeCount) :
        g.weight e * (g.integerData.scale : ℚ) = (g.integerData.weightNumerator e : ℚ) := by
      change ((g.integerData.weightNumerator e : ℚ) / (g.integerData.scale : ℚ)) * (g.integerData.scale : ℚ) = _
      field_simp [hD0]
    have hac (a b : Fin B) :
        (g.conductance a b / 2) * (g.integerData.scale : ℚ) =
          (g.integerData.anchorNumerator a b : ℚ) := by
      change (((2 * (g.integerData.anchorNumerator a b : ℚ)) / (g.integerData.scale : ℚ)) / 2) *
        (g.integerData.scale : ℚ) = _
      field_simp [hD0]
    have hci (e : Fin g.edgeCount) (q : Node) :
        (integerIncidence g e q : ℚ) = incidence g e q := by
      simp [integerIncidence, incidence]
    have hca (a b : Fin B) (q : Node) :
        (integerAnchorIncidence a b q : ℚ) = anchorIncidence a b q := by
      simp [integerAnchorIncidence, anchorIncidence]
    have hgraph (i j : Node) :
        graphMatrix g i j * (g.integerData.scale : ℚ) = (scaledGraphMatrix g i j : ℚ) := by
      unfold graphMatrix scaledGraphMatrix
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      calc
        (g.weight e * incidence g e i * incidence g e j) * (g.integerData.scale : ℚ) =
            (g.weight e * (g.integerData.scale : ℚ)) * incidence g e i * incidence g e j := by ring
        _ = (g.integerData.weightNumerator e : ℚ) * incidence g e i * incidence g e j := by rw [hwi]
        _ = (g.integerData.weightNumerator e : ℚ) *
              (integerIncidence g e i : ℚ) * (integerIncidence g e j : ℚ) := by
            rw [← hci e i, ← hci e j]
    have hanchor (i j : Node) :
        anchorMatrix g i j * (g.integerData.scale : ℚ) = (scaledAnchorMatrix g i j : ℚ) := by
      unfold anchorMatrix scaledAnchorMatrix
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hb
      calc
        ((g.conductance a b / 2) * anchorIncidence a b i *
            anchorIncidence a b j) * (g.integerData.scale : ℚ) =
            ((g.conductance a b / 2) * (g.integerData.scale : ℚ)) *
              anchorIncidence a b i * anchorIncidence a b j := by ring
        _ = (g.integerData.anchorNumerator a b : ℚ) * anchorIncidence a b i *
              anchorIncidence a b j := by rw [hac]
        _ = (g.integerData.anchorNumerator a b : ℚ) *
              (integerAnchorIncidence a b i : ℚ) *
              (integerAnchorIncidence a b j : ℚ) := by
            rw [← hca a b i, ← hca a b j]
    have hgramTerm (k : Fin g.rank) (i j : Node) :
        (g.gram.pivot k * g.gram.factor k i * g.gram.factor k j) *
            (g.integerData.scale : ℚ) =
          (g.integerData.pivotNumerator k : ℚ) *
            (g.integerData.factorNumerator k i : ℚ) *
            (g.integerData.factorNumerator k j : ℚ) *
            (g.integerData.gramScale k : ℚ) := by
      rcases hden k with ⟨hfpos, hppos, hscale⟩
      have hscaleQ : (g.integerData.pivotDenominator k : ℚ) *
          (g.integerData.factorDenominator k : ℚ)^2 * (g.integerData.gramScale k : ℚ) =
            (g.integerData.scale : ℚ) := by exact_mod_cast hscale
      have hp0 : (g.integerData.pivotDenominator k : ℚ) ≠ 0 := by positivity
      have hf0 : (g.integerData.factorDenominator k : ℚ) ≠ 0 := by positivity
      change (((g.integerData.pivotNumerator k : ℚ) / (g.integerData.pivotDenominator k : ℚ)) *
        ((g.integerData.factorNumerator k i : ℚ) / (g.integerData.factorDenominator k : ℚ)) *
        ((g.integerData.factorNumerator k j : ℚ) / (g.integerData.factorDenominator k : ℚ))) *
          (g.integerData.scale : ℚ) = _
      rw [← hscaleQ]
      field_simp [hp0, hf0]
    have hgram (i j : Node) :
        (∑ k, g.gram.pivot k * g.gram.factor k i * g.gram.factor k j) *
          (g.integerData.scale : ℚ) = (scaledGramMatrix g i j : ℚ) := by
      rw [Finset.sum_mul]
      change (∑ k, g.gram.pivot k * g.gram.factor k i * g.gram.factor k j *
          (g.integerData.scale : ℚ)) =
        ∑ k, (g.integerData.pivotNumerator k : ℚ) *
          (g.integerData.factorNumerator k i : ℚ) *
          (g.integerData.factorNumerator k j : ℚ) *
          (g.integerData.gramScale k : ℚ)
      apply Finset.sum_congr rfl
      intro k hk
      exact hgramTerm k i j
    have hscaled : (graphMatrix g i j-anchorMatrix g i j) *
        (g.integerData.scale : ℚ) = (∑ k, g.gram.pivot k * g.gram.factor k i *
          g.gram.factor k j) * (g.integerData.scale : ℚ) := by
      calc
        _ = scaledGraphMatrix g i j - scaledAnchorMatrix g i j := by
          rw [sub_mul, hgraph, hanchor]
        _ = scaledGramMatrix g i j := hmatQ i j
        _ = _ := by symm; exact hgram i j
    exact mul_right_cancel₀ hD0 hscaled
  have hpivot : ∀ k, 0 ≤ g.gram.pivot k := by
    intro k
    rcases hden k with ⟨hfpos, hppos, hscale⟩
    change 0 ≤ (g.integerData.pivotNumerator k : ℚ) / (g.integerData.pivotDenominator k : ℚ)
    have hN : (0 : ℚ) ≤ (g.integerData.pivotNumerator k : ℚ) := by exact_mod_cast hpN k
    have hD' : (0 : ℚ) < (g.integerData.pivotDenominator k : ℚ) := by exact_mod_cast hppos
    exact div_nonneg hN (le_of_lt hD')
  have hfactorBool : decide (∀ i j, graphMatrix g i j-anchorMatrix g i j =
      ∑ k, g.gram.pivot k * g.gram.factor k i * g.gram.factor k j) = true := by
    simpa only [decide_eq_true_eq] using hfactor
  have hpivotBool : decide (∀ k, 0 ≤ g.gram.pivot k) = true := by
    simpa only [decide_eq_true_eq] using hpivot
  have hgramCheck : DiskCovering.Energy.Graph.GramDomination.check
      (fun i j => graphMatrix g i j-anchorMatrix g i j) g.gram = true := by
    simp [DiskCovering.Energy.Graph.GramDomination.check, hfactorBool, hpivotBool]
  exact ⟨⟨⟨hweights, hweightSum⟩, hconductance⟩, hgramCheck⟩

theorem checkGraph_gram_sound {B : ℕ} (hB : B ≤ 31)
    (g : GraphCertificate B) (hc : checkGraph g = true) (z : Node → Point) :
    anchorEnergy hB g z ≤ graphEnergy g z := by
  have hp := checkGraph_parts g hc
  have hcoord (x : Node → ℝ) :
      (∑ a, ∑ b, ((g.conductance a b : ℝ)/2)*
        (x (graphSoundAnchorNode hB a)-x (graphSoundAnchorNode hB b))^2) ≤
      ∑ e, (g.weight e : ℝ)*(x (g.edges e).1-x (g.edges e).2)^2 := by
    have h := DiskCovering.Energy.Graph.GramDomination.check_sound _ g.gram hp.2 x
    simp only [Rat.cast_sub] at h
    rw [DiskCovering.Energy.Graph.GramDomination.quad_sub, graphMatrix_quad, anchorMatrix_quad hB] at h
    exact sub_nonneg.mp h
  have hx := hcoord (fun i => (z i).1)
  have hy := hcoord (fun i => (z i).2)
  unfold graphEnergy anchorEnergy squaredDistance
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add hx hy

theorem checkGraph_nonneg {B : ℕ} (g : GraphCertificate B)
    (hc : checkGraph g = true) : ∀ a b, 0 ≤ g.conductance a b := by
  have hp := checkGraph_parts g hc
  exact fun a b => (hp.1.2 a b).1

theorem squaredDistance_eq_length (z : Node → Point) (a b : Node) :
    squaredDistance z a b = length (vsub (z a) (z b))^2 := by
  symm
  simpa [squaredDistance, sqNorm, vsub] using length_sq (vsub (z a) (z b))

theorem graphEnergy_le {B : ℕ} (g : GraphCertificate B)
    (hc : checkGraph g = true) (z : Node → Point) (ρ : ℝ) (_hρ : 0 ≤ ρ)
    (hrods : ∀ e, length (vsub (z (g.edges e).1) (z (g.edges e).2)) ≤ ρ) :
    graphEnergy g z ≤ ρ^2 := by
  have hp := checkGraph_parts g hc
  have hw (e : Fin g.edgeCount) : (0 : ℝ) ≤ g.weight e := by
    exact_mod_cast hp.1.1.1 e
  have hs : (∑ e, (g.weight e : ℝ)) = 1 := by exact_mod_cast hp.1.1.2
  change weightedEnergy g.edges (fun e => (g.weight e : ℝ)) z ≤ ρ^2
  apply weightedEnergy_le _ _ _ _ hw hs
  intro e
  change squaredDistance z (g.edges e).1 (g.edges e).2 ≤ ρ^2
  rw [squaredDistance_eq_length]
  exact pow_le_pow_left₀ (length_nonneg _) (hrods e) 2

/-- Every positive edge is checked against the actual completeEdges list.
The source's natural indices are used literally, with no modulo wrapping. -/
theorem realized_anchorEnergy_le {B : ℕ} (hB : B ≤ 31)
    (c : DiskCovering.N11.Lower.Residual.ResidualGeometry.CaseData) (g : GraphCertificate B)
    (hb : checkBinding c g = true) (hg : checkGraph g = true)
    (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle) (z : ℕ → Point) (ρ : ℝ)
    (hr : DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization c θ z ρ) :
    anchorEnergy hB g (fun i => z i.val) ≤ ρ^2 := by
  have he : (c.boundaryCount = B ∧ DiskCovering.N11.Lower.Residual.ResidualGeometry.nodeCount c = 31) ∧
      (∀ e, ((g.edges e).1.val,(g.edges e).2.val) ∈
        DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges c) := by
    simpa only [checkBinding, Bool.and_eq_true, decide_eq_true_eq] using hb
  exact (checkGraph_gram_sound hB g hg _).trans
    (graphEnergy_le g hg _ ρ hr.1 (fun e => hr.2.2.2 _ (he.2 e)))

end
end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
