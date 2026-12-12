module

public import DiskCovering.N6.Lower.Classification.Fan.FiniteCertificateSemantics

@[expose] public section

/-! The finite matrices and scalar gates apply to the entire lifted-angle
simplex. Every mode uses the same six deficit coordinates. This is the
continuous bridge from the rational certificate to the actual function. -/

namespace DiskCovering.N6.Lower.Classification.Fan.Convexity
open Root (exactRoot exactRoot_mem radius)
open scoped BigOperators
open DiskCovering.N6.Lower.Classification.Fan.FourierData DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate
noncomputable section

theorem phase_identity (θ : Fin 7 → ℝ) (m : Mode)
    (hcycle : θ 6=θ 0+2*Real.pi) (hzero : θ 0=0) :
    DiskCovering.Energy.Analytic.CosinePolynomial.phase (DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal m) (fun i => θ i.castSucc)=
      center m+∑ j, DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.coordinates (59/50) θ j*vertex m j := by
  have hf : DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal m = fun i => (frequency m i : ℝ) := by
    funext i
    rfl
  rw [hf]
  simpa [center,vertex,cap] using
    DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.phase_of_start_zero θ (frequency m)
      DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.actual_surplus_pos hcycle hzero

theorem direction_identity (h : Anchor → ℝ) (hh0 : h 0=0) (m : Mode) :
    DiskCovering.Energy.Analytic.CosinePolynomial.phase (DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal m) h=
      ∑ j : Direction, (freq m j : ℝ)*h j.succ := by
  simp only [DiskCovering.Energy.Analytic.CosinePolynomial.phase,DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal,freq,Rat.cast_intCast,
    Fin.sum_univ_succ,hh0,mul_zero,zero_add]

/-- Uniform Hessian bound, including the mixed curvature of the product
of the two ear deficits. The direction fixes the common rotation. -/
theorem hessian_lower_of
    (hmat : ∀ t : Tuple, DiskCovering.Energy.Graph.GramDomination.check (matrix t) (certificate t) = true)
    (θ : Fin 7 → ℝ) (h : Anchor → ℝ)
    (hcycle : θ 6=θ 0+2*Real.pi) (hzero : θ 0=0)
    (hgap : ∀ i, DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.gap θ i ≤ 59/50) (hh0 : h 0=0) :
    (1/1000 : ℝ)*(∑ i : Fin 5, (h i.succ)^2) ≤
      DiskCovering.Energy.Analytic.CosinePolynomial.second DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient
        (fun i => θ i.castSucc) h-
        2*(49/1000 : ℝ)*(-h 1)*(h 4-h 5) := by
  let x : Anchor → ℝ := DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.coordinates (59/50) θ
  let d : Direction → ℝ := fun i => h i.succ
  have hx : ∀ j, 0 ≤ x j :=
    DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.coordinates_nonneg DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.actual_surplus_pos hgap
  have hsum : ∑ j, x j=1 :=
    DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.coordinates_sum DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.actual_surplus_pos hcycle
  have hq := DiskCovering.N6.Lower.Energy.QuarticCosine.quadratic_lower
    (fun m j => (freq m j : ℝ)) (fun m => -DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient m)
    center (fun m => (R m : ℝ)) vertex (fun m t => (lower m t : ℝ))
    (-2*(kappa : ℝ)*(-d 0)*(d 3-d 4)) (gamma : ℝ) x d hx hsum
    vertex_abs lower_sound (fun t => finite_matrix_lower_of hmat t d)
  have hid :
      (-2*(kappa : ℝ)*(-d 0)*(d 3-d 4))+
        ∑ m : Mode, (-DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient m)*
          Real.cos (center m+∑ j, x j*vertex m j)*
          (∑ i : Direction, (freq m i : ℝ)*d i)^2 =
      DiskCovering.Energy.Analytic.CosinePolynomial.second DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient
        (fun i => θ i.castSucc) h-
        2*(49/1000 : ℝ)*(-h 1)*(h 4-h 5) := by
    simp only [DiskCovering.Energy.Analytic.CosinePolynomial.second]
    have he (m : Mode) :
        (-DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient m)*Real.cos (center m+∑ j, x j*vertex m j)*
          (∑ i : Direction, (freq m i : ℝ)*d i)^2 =
        -DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient m*
          Real.cos (DiskCovering.Energy.Analytic.CosinePolynomial.phase (DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal m)
            (fun i => θ i.castSucc))*
          (DiskCovering.Energy.Analytic.CosinePolynomial.phase (DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal m) h)^2 := by
      rw [phase_identity θ m hcycle hzero,direction_identity h hh0 m]
    simp_rw [he]
    have h1 : h (Fin.succ (0 : Direction)) = h 1 := rfl
    have h4 : h (Fin.succ (3 : Direction)) = h 4 := rfl
    have h5 : h (Fin.succ (4 : Direction)) = h 5 := rfl
    simp only [d,kappa,Rat.cast_div,Rat.cast_ofNat,h1,h4,h5]
    ring
  rw [hid] at hq
  simpa only [gamma,d,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hq

/-- The same exact harmonic realization has every rod in the range needed
by the target-variance/flow inequality. -/
theorem rod_bound_of
    (hrod : ∀ (t : Tuple) (e : Edge),
      (∑ k : PairMode, rodUpper e k t) ≤ (169/100 : ℚ)*DiskCovering.N6.Lower.Classification.Fan.StressCircuit.b3.lo)
    (θ : Fin 7 → ℝ)
    (hcycle : θ 6=θ 0+2*Real.pi) (hzero : θ 0=0)
    (hgap : ∀ i, DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.gap θ i ≤ 59/50) (e : Edge) :
    sqDist (DiskCovering.N6.Lower.Classification.Fan.Fourier.net (fun i => θ i.castSucc) (edges e).1)
      (DiskCovering.N6.Lower.Classification.Fan.Fourier.net (fun i => θ i.castSucc) (edges e).2) ≤
        (169/100 : ℝ)*radius^2 := by
  let x : Anchor → ℝ := DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.coordinates (59/50) θ
  have hx : ∀ j, 0 ≤ x j :=
    DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.coordinates_nonneg DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.actual_surplus_pos hgap
  have hsum : ∑ j, x j=1 :=
    DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.coordinates_sum DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.actual_surplus_pos hcycle
  have hcoeff (t : Tuple) : 0+(∑ k : PairMode, (rodUpper e k t : ℝ)) ≤
      (169/100 : ℝ)*radius^2 := by
    have ht : (∑ k : PairMode, (rodUpper e k t : ℝ)) ≤
        (169/100 : ℝ)*(DiskCovering.N6.Lower.Classification.Fan.StressCircuit.b3.lo : ℝ) := by
      have ht' : ((∑ k : PairMode, rodUpper e k t : ℚ) : ℝ) ≤
          (((169/100 : ℚ)*DiskCovering.N6.Lower.Classification.Fan.StressCircuit.b3.lo : ℚ) : ℝ) := by
        exact_mod_cast hrod t e
      push_cast at ht'
      exact ht'
    have hr : (DiskCovering.N6.Lower.Classification.Fan.StressCircuit.b3.lo : ℝ) ≤ radius^2 := by
      have hh := (DiskCovering.N6.Lower.Classification.Fan.StressCircuit.range3 exactRoot exactRoot_mem).1
      simpa [DiskCovering.N6.Lower.Classification.Fan.StressCircuit.f3,DiskCovering.N6.Lower.Classification.Fan.StressCircuit.f2,radius,pow_two] using hh
    have hm := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ)≤169/100)
    linarith
  have hu := DiskCovering.N6.Lower.Energy.QuarticCosine.scalar_upper
    (DiskCovering.N6.Lower.Classification.Fan.Fourier.rodCoefficient e) (fun k => center (pairToMode k))
    (fun k => (R (pairToMode k) : ℝ)) (fun k => vertex (pairToMode k))
    (fun k t => (rodUpper e k t : ℝ)) 0 ((169/100 : ℝ)*radius^2) x hx hsum
    (fun k => vertex_abs (pairToMode k)) (fun k => rodUpper_sound e k) hcoeff
  rw [DiskCovering.N6.Lower.Classification.Fan.Fourier.rod_representation]
  have hphase (k : PairMode) :
      DiskCovering.Energy.Analytic.CosinePolynomial.phase (DiskCovering.N6.Lower.Classification.Fan.Fourier.pairFrequencyReal k) (fun i => θ i.castSucc)=
        center (pairToMode k)+∑ j, x j*vertex (pairToMode k) j := by
    have heq : DiskCovering.N6.Lower.Classification.Fan.Fourier.pairFrequencyReal k=DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal (pairToMode k) := by
      funext i
      exact congrArg (fun z : ℤ => (z : ℝ)) (congrFun (pair_to_mode k) i)
    rw [heq]
    exact phase_identity θ (pairToMode k) hcycle hzero
  simpa only [DiskCovering.Energy.Analytic.CosinePolynomial.evaluate,hphase,zero_add] using hu

end
end DiskCovering.N6.Lower.Classification.Fan.Convexity
