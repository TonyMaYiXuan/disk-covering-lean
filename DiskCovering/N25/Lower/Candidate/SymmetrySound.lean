module

public import DiskCovering.N25.Lower.Candidate.SymmetrySchema
public import DiskCovering.Energy.Graph.GramDomination

@[expose] public section

/-! Parameterized D8 congruence and full-index lower bound.
Only coefficient identities are finite. Matrix congruence, arbitrary real
directions, gauge loss, and the implication to every original sixth-order
index are proved once. -/
namespace DiskCovering.N25.Lower.Candidate.Sixth.Dihedral

open scoped BigOperators
open Energy.Simplex.SimplexBernstein
noncomputable section

def regauge (g : Action) (h : Direction) : Direction :=
  fun i => ∑ j : Fin 15, (gauge g i j : ℝ)*h j

private theorem form_eq_quad (A : Matrix (Fin 15) (Fin 15) ℝ) (h : Direction) :
    quadraticForm A h = Energy.Graph.GramDomination.quad A h := by
  simp only [quadraticForm,Energy.Graph.GramDomination.quad,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem gaugeBound_quadratic (g : Action) (h : Direction) :
    quadraticForm ((gaugeBound g).map ((↑) : ℚ → ℝ)) h =
      16*(∑ i : Fin 15, regauge g h i^2) - ∑ i : Fin 15, h i^2 := by
  let A : Matrix (Fin 15) (Fin 15) ℝ :=
    fun i j => 16*(∑ k : Fin 15, (gauge g k i : ℝ)*(gauge g k j : ℝ))
  have hmap : (gaugeBound g).map ((↑) : ℚ → ℝ) =
      A - (1 : ℝ) • (1 : Matrix (Fin 15) (Fin 15) ℝ) := by
    ext i j
    change (gaugeBound g i j : ℝ) =
      A i j - (1 : ℝ) * (1 : Matrix (Fin 15) (Fin 15) ℝ) i j
    by_cases hij : i = j <;>
      simp [gaugeBound,Matrix.one_apply,A,hij]
  have hgram := Energy.Graph.GramDomination.quad_gram_identity A
    (fun k i => (gauge g k i : ℝ)) (fun _ : Fin 15 => (16 : ℝ))
    (by intro i j; simp [A,Finset.mul_sum,mul_assoc]) h
  rw [hmap,quadraticForm_sub_smul_one,form_eq_quad,hgram]
  simp only [one_mul,regauge,Finset.mul_sum]

/-- The factor 16 includes the necessary subtraction of the new zero
anchor. It applies to every real direction, not only coordinate samples. -/
theorem gauge_lower (g : Action) (h : Direction) :
    (∑ i : Fin 15, h i^2) ≤ 16*(∑ i : Fin 15, regauge g h i^2) := by
  have hg := gauge_check
  simp only [checkGauge, checkIndices_eq_true] at hg
  have hp := Exact.Matrix.RationalLDL.check_sound (gaugeBound g) (hg g)
  have hq := hp.posSemidef.dotProduct_mulVec_nonneg h
  change 0 ≤ quadraticForm _ h at hq
  rw [gaugeBound_quadratic] at hq
  linarith

def modeEquiv (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate) (s : Certificate)
    (hs : SymmetryFacts c f s) (g : Action) : Mode ≃ Mode :=
  Equiv.ofBijective (mode s g) (by
    have hleft : Function.LeftInverse (mode s (inverse g)) (mode s g) :=
      fun m => (hs.1 g m).2
    exact ⟨hleft.injective,Finite.surjective_of_injective hleft.injective⟩)

private theorem card_filter_map {α β : Type*} (xs : Multiset α) (u : α → β)
    (p : β → Prop) [DecidablePred p] :
    ((xs.map u).filter p).card = (xs.filter (fun x => p (u x))).card := by
  induction xs using Multiset.induction_on with
  | empty => simp
  | @cons a xs ih =>
    by_cases ha : p (u a) <;> simp [ha,ih]

/-- The complete degree-six coefficient, including its remainder, is
transported exactly. This theorem would be false for the original floor
rounding; its hypotheses are checked for the replacement witness. -/
theorem coefficient_transport (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate)
    (s : Certificate) (hs : SymmetryFacts c f s) (g : Action) (m : Mode) (t : Index) :
    coefficientNumerator c (mode s g m) (indexAction g t) =
      coefficientNumerator c m t := by
  rcases hs with ⟨hinverse,hradius,hfrequency,hphase,hmetadata,htables⟩
  rcases hmetadata g m with ⟨hr,hc,hsi,he,hcq,hmid⟩
  cases hflip : phaseFlip s g m with
  | false =>
    have hsign (i : Anchor) : sign c (mode s g m) (gap g i) = sign c m i := by
      simpa [polarity,hflip] using hphase g m i
    have hp : positiveCount c (mode s g m) (indexAction g t) = positiveCount c m t := by
      unfold positiveCount
      change ((t.1.val.map (gap g)).filter (fun i => sign c (mode s g m) i = 1)).card = _
      rw [card_filter_map]
      simp only [hsign]
    have hn : negativeCount c (mode s g m) (indexAction g t) = negativeCount c m t := by
      unfold negativeCount
      change ((t.1.val.map (gap g)).filter (fun i => sign c (mode s g m) i = -1)).card = _
      rw [card_filter_map]
      simp only [hsign]
    simp [coefficientNumerator,hp,hn,hr,hc,hsi,he,polarity,hflip]
  | true =>
    have hsign (i : Anchor) : sign c (mode s g m) (gap g i) = -sign c m i := by
      simpa [polarity,hflip] using hphase g m i
    have hp : positiveCount c (mode s g m) (indexAction g t) = negativeCount c m t := by
      unfold positiveCount negativeCount
      change ((t.1.val.map (gap g)).filter (fun i => sign c (mode s g m) i = 1)).card = _
      rw [card_filter_map]
      simp only [hsign,neg_eq_iff_eq_neg]
    have hn : negativeCount c (mode s g m) (indexAction g t) = positiveCount c m t := by
      unfold negativeCount positiveCount
      change ((t.1.val.map (gap g)).filter (fun i => sign c (mode s g m) i = -1)).card = _
      rw [card_filter_map]
      simp only [hsign,neg_inj]
    have ht := htables ⟨radiusClass c m,hradius m⟩
      ⟨positiveCount c m t,by have := positiveCount_le c m t; omega⟩
      ⟨negativeCount c m t,by have := negativeCount_le c m t; omega⟩
    dsimp at ht
    simp only [coefficientNumerator,hp,hn,hr,hc,hsi,he,ht.1,ht.2]
    simp [polarity,hflip]

theorem phase_transport (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate)
    (s : Certificate) (hs : SymmetryFacts c f s) (g : Action) (m : Mode) (h : Direction) :
    Energy.Analytic.CosinePolynomial.phase (reducedFrequency f (mode s g m)) h =
      (polarity (frequencyFlip s g m) : ℝ)*
        Energy.Analytic.CosinePolynomial.phase (reducedFrequency f m) (regauge g h) := by
  have hf (i : Fin 15) : (frequency f (mode s g m) i.succ : ℝ) =
      (polarity (frequencyFlip s g m) : ℝ)*
        ∑ j : Fin 15, (frequency f m j.succ : ℝ)*(gauge g j i : ℝ) := by
    exact_mod_cast hs.2.2.1 g m i
  unfold Energy.Analytic.CosinePolynomial.phase reducedFrequency regauge
  calc
    _ = ∑ i : Fin 15, ((polarity (frequencyFlip s g m) : ℝ)*
        ∑ j : Fin 15, (frequency f m j.succ : ℝ)*(gauge g j i : ℝ))*h i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hf]
    _ = (polarity (frequencyFlip s g m) : ℝ)*
        ∑ i : Fin 15, ∑ j : Fin 15, (frequency f m j.succ : ℝ)*(gauge g j i : ℝ)*h i := by
      simp [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      simp [Finset.mul_sum,mul_assoc]

theorem phase_square_transport (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate)
    (s : Certificate) (hs : SymmetryFacts c f s) (g : Action) (m : Mode) (h : Direction) :
    (Energy.Analytic.CosinePolynomial.phase (reducedFrequency f (mode s g m)) h)^2 =
      (Energy.Analytic.CosinePolynomial.phase (reducedFrequency f m) (regauge g h))^2 := by
  rw [phase_transport c f s hs]
  cases hb : frequencyFlip s g m <;> simp [polarity]

/-- Exact rational coefficient-matrix congruence, expressed on arbitrary
real vectors. The sum is reindexed by the checked actual mode bijection. -/
theorem matrix_transport (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate)
    (s : Certificate) (hs : SymmetryFacts c f s) (g : Action) (t : Index) (h : Direction) :
    quadraticForm ((coefficientMatrix c f (indexAction g t)).map ((↑) : ℚ → ℝ)) h =
      quadraticForm ((coefficientMatrix c f t).map ((↑) : ℚ → ℝ)) (regauge g h) := by
  rw [coefficientMatrix_quadratic,coefficientMatrix_quadratic]
  have he := Equiv.sum_comp (modeEquiv c f s hs g)
    (fun m : Mode => ((coefficientNumerator c m (indexAction g t) : ℝ)/(matrixScale : ℝ))*
      (Energy.Analytic.CosinePolynomial.phase (reducedFrequency f m) h)^2)
  rw [← he]
  apply Finset.sum_congr rfl
  intro m _
  change ((coefficientNumerator c (mode s g m) (indexAction g t) : ℝ)/(matrixScale : ℝ))*
      (Energy.Analytic.CosinePolynomial.phase (reducedFrequency f (mode s g m)) h)^2 = _
  rw [coefficient_transport c f s hs,phase_square_transport c f s hs]

theorem margin : 16*(gamma+eta) ≤ delta := by norm_num [gamma,eta,delta]

/-- All 54,264 matrix lower bounds, obtained from 3,504 representative
checks. No LDL completeness theorem or second full matrix sweep is used. -/
theorem representatives_sound (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate)
    (s : Certificate) (hsym : checkSymmetry c f s = true)
    (hcover : checkCover s = true) (hrep : checkRepresentatives c f s = true) :
    MatrixLower c f := by
  intro t h
  let r := representativeOf s t
  let g := witnessAction t
  have ht : indexAction g (representativeIndex s r) = t := cover s hcover t
  have htransport := matrix_transport c f s (symmetry_facts c f s hsym)
    g (representativeIndex s r) h
  rw [ht] at htransport
  have hlower := coefficientMatrix_lower_of_check c f (representativeIndex s r) delta
    (representative_check c f s hrep r) (regauge g h)
  have hnorm : 0 ≤ ∑ i : Fin 15, regauge g h i^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    ((gamma : ℝ)+(eta : ℝ))*(∑ i : Fin 15, h i^2) ≤
        ((gamma : ℝ)+(eta : ℝ))*(16*(∑ i : Fin 15, regauge g h i^2)) :=
      mul_le_mul_of_nonneg_left (gauge_lower g h) (by norm_num [gamma,eta])
    _ = (16*((gamma : ℝ)+(eta : ℝ)))*(∑ i : Fin 15, regauge g h i^2) := by ring
    _ ≤ (delta : ℝ)*(∑ i : Fin 15, regauge g h i^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast margin) hnorm
    _ ≤ _ := hlower
    _ = _ := htransport.symm

end
end DiskCovering.N25.Lower.Candidate.Sixth.Dihedral
