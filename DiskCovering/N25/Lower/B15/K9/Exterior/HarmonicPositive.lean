module

public import DiskCovering.Energy.Harmonic.RationalHarmonicCertificate

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
open Energy.Graph (divergence weightedEnergy weightedEnergy_le_of_harmonic weightedForce)

open Energy.Harmonic.RationalHarmonicCertificate
open scoped BigOperators Matrix

/-- Harmonic cancellation uses every original rational coefficient. The
physical placement need only bound the rows carrying strictly positive price. -/
theorem harmonic_positive_rods {a f e k : ℕ} (cert : Certificate a f e k)
    (hcheck : check cert = true) (θ : Fin a → ℝ)
    (z : Fin (a + f) → Point) (t : ℝ)
    (hboundary : ∀ i, z (Fin.castAdd f i) =
      (Real.cos (θ i), Real.sin (θ i)))
    (hrods : ∀ x, 0 < cert.weights x → sqDist (z (cert.edges x).1) (z (cert.edges x).2) ≤ t) :
    weightedEnergy cert.pairs (fun x => (cert.coefficients x : ℝ))
      (fun i => (Real.cos (θ i), Real.sin (θ i))) ≤ t := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcheck
  rcases hcheck with ⟨hw, hsum, hbalance, hgram⟩
  have hbalance' : ∀ i j, (Energy.Harmonic.DirichletResponse.freeLaplacian cert.edges cert.weights *
      cert.response + Energy.Harmonic.DirichletResponse.boundaryBlock cert.edges cert.weights) i j = 0 :=
    fun i j => hbalance (i, j)
  have hgram' : ∀ i j,
      gram cert.edges cert.weights (fullResponse cert.response) i j =
        gram cert.pairs cert.coefficients (1 : Matrix (Fin a) (Fin a) ℚ) i j :=
    fun i j => hgram (i, j)
  let T : Matrix (Fin f) (Fin a) ℝ := fun i j => (cert.response i j : ℝ)
  let hreal : Fin (a + f) → Point := Energy.Harmonic.DirichletResponse.realization T θ
  let anchors : Finset (Fin (a + f)) :=
    Finset.univ.image (Fin.castAdd f)
  have hwR : ∀ x, 0 ≤ (cert.weights x : ℝ) := by
    intro x
    exact_mod_cast hw x
  have hsumR : (∑ x, (cert.weights x : ℝ)) = 1 := by exact_mod_cast hsum
  have hanchors : ∀ v ∈ anchors, hreal v = z v := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (Energy.Harmonic.DirichletResponse.realization_anchor T θ i).trans (hboundary i).symm
  have hfree : ∀ v ∉ anchors, divergence (fun x => (cert.edges x).1)
      (fun x => (cert.edges x).2)
      (weightedForce cert.edges (fun x => (cert.weights x : ℝ)) hreal) v = (0, 0) := by
    intro v
    refine Fin.addCases ?_ ?_ v
    · intro i hi
      exact False.elim (hi (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    · intro i _
      exact Energy.Harmonic.DirichletResponse.response_balance cert.edges
        (fun x => (cert.weights x : ℝ)) T
        (balance_cast cert.edges cert.weights cert.response hbalance') θ i
  have hmin := weightedEnergy_le_of_harmonic cert.edges
    (fun x => (cert.weights x : ℝ)) hreal z anchors hwR hanchors hfree
  have hbound : weightedEnergy cert.edges (fun x => (cert.weights x : ℝ)) z ≤ t := by
    calc
      weightedEnergy cert.edges (fun x => (cert.weights x : ℝ)) z ≤
          ∑ x, (cert.weights x : ℝ) * t := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hp : 0 < cert.weights x
        · exact mul_le_mul_of_nonneg_left (hrods x hp) (hwR x)
        · have hz : cert.weights x = 0 := le_antisymm (le_of_not_gt hp) (hw x)
          simp only [hz,Rat.cast_zero,zero_mul,le_refl]
      _ = t := by rw [← Finset.sum_mul,hsumR,one_mul]
  rw [energy_eq_boundary cert hgram' θ] at hmin
  exact hmin.trans hbound

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
