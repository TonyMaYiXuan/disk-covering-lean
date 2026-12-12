module

public import DiskCovering.Energy.Harmonic.DirichletResponse
public import DiskCovering.Exact.Certificate.FiniteTable
public import Mathlib.Tactic

@[expose] public section

/-!
Finite rational certificates for a harmonic lower bound on a rod system.

The certificate supplies a harmonic response, not an inverse or an external
PASS flag.  Its balance and all coefficients of the boundary quadratic form
are checked over the rationals.  Continuous soundness uses the shared graph
energy minimum and Fourier identities.  There is no repeated symbolic Schur
expansion and no real-valued certificate field.
-/

namespace DiskCovering.Energy.Harmonic.RationalHarmonicCertificate
open DiskCovering.Energy.Graph (divergence weightedEnergy weightedEnergy_le weightedEnergy_le_of_harmonic weightedForce)

open scoped BigOperators Matrix
open DiskCovering

def fullResponse {a f : ℕ} (T : Matrix (Fin f) (Fin a) ℚ) :
    Matrix (Fin (a + f)) (Fin a) ℚ :=
  fun v j => Fin.addCases (fun i => if i = j then 1 else 0) (fun i => T i j) v

def difference {e v a : ℕ} (edges : Fin e → Fin v × Fin v)
    (T : Matrix (Fin v) (Fin a) ℚ) (k : Fin e) (i : Fin a) : ℚ :=
  T (edges k).1 i - T (edges k).2 i

def gram {e v a : ℕ} (edges : Fin e → Fin v × Fin v)
    (w : Fin e → ℚ) (T : Matrix (Fin v) (Fin a) ℚ) :
    Matrix (Fin a) (Fin a) ℚ :=
  fun i j => ∑ k, w k * difference edges T k i * difference edges T k j

structure Certificate (a f e k : ℕ) where
  edges : Fin e → Fin (a + f) × Fin (a + f)
  weights : Fin e → ℚ
  response : Matrix (Fin f) (Fin a) ℚ
  pairs : Fin k → Fin a × Fin a
  coefficients : Fin k → ℚ

def check {a f e k : ℕ} (cert : Certificate a f e k) : Bool :=
  decide (∀ x, 0 ≤ cert.weights x) &&
  decide ((∑ x, cert.weights x) = 1) &&
  decide (∀ p : Fin f × Fin a,
    (DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian cert.edges cert.weights * cert.response +
      DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock cert.edges cert.weights) p.1 p.2 = 0) &&
  decide (∀ p : Fin a × Fin a,
    gram cert.edges cert.weights (fullResponse cert.response) p.1 p.2 =
      gram cert.pairs cert.coefficients (1 : Matrix (Fin a) (Fin a) ℚ) p.1 p.2)

theorem fullResponse_cast {a f : ℕ} (T : Matrix (Fin f) (Fin a) ℚ) :
    (fun v j => (fullResponse T v j : ℝ)) =
      DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse (fun i j => (T i j : ℝ)) := by
  funext v j
  refine Fin.addCases ?_ ?_ v
  · intro i
    simp [fullResponse, DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse, apply_ite]
  · intro i
    simp [fullResponse, DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse]

theorem balance_cast {a f e : ℕ}
    (edges : Fin e → Fin (a + f) × Fin (a + f)) (w : Fin e → ℚ)
    (T : Matrix (Fin f) (Fin a) ℚ)
    (h : ∀ i j, (DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian edges w * T +
      DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock edges w) i j = 0) :
    DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian edges (fun x => (w x : ℝ)) *
        T.map ((↑) : ℚ → ℝ) +
      DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock edges (fun x => (w x : ℝ)) = 0 := by
  ext i j
  have hc := congrArg (fun q : ℚ => (q : ℝ)) (h i j)
  simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
    DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian, DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock,
    DiskCovering.Energy.Harmonic.DirichletResponse.laplacian_ratCast, Matrix.map_apply,
    Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] using hc

/-- Regroup a rational response energy into its checked Fourier Gram matrix. -/
theorem energy_gram {e v a : ℕ} (edges : Fin e → Fin v × Fin v)
    (w : Fin e → ℚ) (T : Matrix (Fin v) (Fin a) ℚ) (θ : Fin a → ℝ) :
    weightedEnergy edges (fun x => (w x : ℝ))
        (DiskCovering.Energy.Harmonic.HarmonicFourier.realization (fun i j => (T i j : ℝ)) θ) =
      ∑ i, ∑ j, (gram edges w T i j : ℝ) * Real.cos (θ i - θ j) := by
  unfold weightedEnergy
  simp_rw [DiskCovering.Energy.Harmonic.HarmonicFourier.rod_quadratic]
  unfold DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [gram, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
    difference, DiskCovering.Energy.Harmonic.HarmonicFourier.difference, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem identity_realization {a : ℕ} (θ : Fin a → ℝ) :
    DiskCovering.Energy.Harmonic.HarmonicFourier.realization
      (fun i j => ((1 : Matrix (Fin a) (Fin a) ℚ) i j : ℝ)) θ =
      fun i => (Real.cos (θ i), Real.sin (θ i)) := by
  funext i
  simp [DiskCovering.Energy.Harmonic.HarmonicFourier.realization, DiskCovering.Energy.Harmonic.HarmonicFourier.point, Matrix.one_apply, apply_ite]

/-- The finite Gram equality identifies the original harmonic energy with
the advertised boundary pair energy, including every constant term. -/
theorem energy_eq_boundary {a f e k : ℕ} (cert : Certificate a f e k)
    (hgram : ∀ i j,
      gram cert.edges cert.weights (fullResponse cert.response) i j =
        gram cert.pairs cert.coefficients (1 : Matrix (Fin a) (Fin a) ℚ) i j)
    (θ : Fin a → ℝ) :
    weightedEnergy cert.edges (fun x => (cert.weights x : ℝ))
        (DiskCovering.Energy.Harmonic.DirichletResponse.realization (fun i j => (cert.response i j : ℝ)) θ) =
      weightedEnergy cert.pairs (fun x => (cert.coefficients x : ℝ))
        (fun i => (Real.cos (θ i), Real.sin (θ i))) := by
  have hreal :
      DiskCovering.Energy.Harmonic.HarmonicFourier.realization
        (fun v j => (fullResponse cert.response v j : ℝ)) θ =
      DiskCovering.Energy.Harmonic.DirichletResponse.realization (fun i j => (cert.response i j : ℝ)) θ := by
    rw [fullResponse_cast]
    rfl
  rw [← hreal, energy_gram, ← identity_realization θ, energy_gram]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hgram i j]

/-- Soundness for the same physical vertices.  Boundary points are fixed by
the angle map; all free vertices remain arbitrary. -/
theorem sound {a f e k : ℕ} (cert : Certificate a f e k)
    (hcheck : check cert = true) (θ : Fin a → ℝ)
    (z : Fin (a + f) → Point) (t : ℝ)
    (hboundary : ∀ i, z (Fin.castAdd f i) =
      (Real.cos (θ i), Real.sin (θ i)))
    (hrods : ∀ x, sqDist (z (cert.edges x).1) (z (cert.edges x).2) ≤ t) :
    weightedEnergy cert.pairs (fun x => (cert.coefficients x : ℝ))
      (fun i => (Real.cos (θ i), Real.sin (θ i))) ≤ t := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcheck
  rcases hcheck with ⟨hw, hsum, hbalance, hgram⟩
  have hbalance' : ∀ i j, (DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian cert.edges cert.weights *
      cert.response + DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock cert.edges cert.weights) i j = 0 :=
    fun i j => hbalance (i, j)
  have hgram' : ∀ i j,
      gram cert.edges cert.weights (fullResponse cert.response) i j =
        gram cert.pairs cert.coefficients (1 : Matrix (Fin a) (Fin a) ℚ) i j :=
    fun i j => hgram (i, j)
  let T : Matrix (Fin f) (Fin a) ℝ := fun i j => (cert.response i j : ℝ)
  let hreal : Fin (a + f) → Point := DiskCovering.Energy.Harmonic.DirichletResponse.realization T θ
  let anchors : Finset (Fin (a + f)) :=
    Finset.univ.image (Fin.castAdd f)
  have hwR : ∀ x, 0 ≤ (cert.weights x : ℝ) := by
    intro x
    exact_mod_cast hw x
  have hsumR : (∑ x, (cert.weights x : ℝ)) = 1 := by exact_mod_cast hsum
  have hanchors : ∀ v ∈ anchors, hreal v = z v := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (DiskCovering.Energy.Harmonic.DirichletResponse.realization_anchor T θ i).trans (hboundary i).symm
  have hfree : ∀ v ∉ anchors, divergence (fun x => (cert.edges x).1)
      (fun x => (cert.edges x).2)
      (weightedForce cert.edges (fun x => (cert.weights x : ℝ)) hreal) v = (0, 0) := by
    intro v
    refine Fin.addCases ?_ ?_ v
    · intro i hi
      exact False.elim (hi (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    · intro i _
      exact DiskCovering.Energy.Harmonic.DirichletResponse.response_balance cert.edges
        (fun x => (cert.weights x : ℝ)) T
        (balance_cast cert.edges cert.weights cert.response hbalance') θ i
  have hmin := weightedEnergy_le_of_harmonic cert.edges
    (fun x => (cert.weights x : ℝ)) hreal z anchors hwR hanchors hfree
  have hbound := weightedEnergy_le cert.edges
    (fun x => (cert.weights x : ℝ)) z t hwR hsumR hrods
  rw [energy_eq_boundary cert hgram' θ] at hmin
  exact hmin.trans hbound

open Exact.Certificate.FiniteTable

@[noinline] def cacheCertificate {a f e k : ℕ} (c : Certificate a f e k) :
    Certificate a f e k :=
  let edges := Vector.ofFn c.edges
  let weights := Vector.ofFn c.weights
  let response := materialize c.response
  let pairs := Vector.ofFn c.pairs
  let coefficients := Vector.ofFn c.coefficients
  ⟨edges.get, weights.get, response.get, pairs.get, coefficients.get⟩

theorem cacheCertificate_eq {a f e k : ℕ} (c : Certificate a f e k) :
    cacheCertificate c = c := by
  cases c with
  | mk edges weights response pairs coefficients =>
    have hr : (materialize response).get = response := materialize_get response
    simp only [cacheCertificate, vector_get_ofFn, hr]

def checkCached {a f e k : ℕ} (cert : Certificate a f e k) : Bool :=
  let c := cacheCertificate cert
  let laplacian : Matrix (Fin f) (Fin f) ℚ :=
    (materialize (DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian c.edges c.weights)).get
  let boundary : Matrix (Fin f) (Fin a) ℚ :=
    (materialize (DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock c.edges c.weights)).get
  let physicalGram := materialize (gram c.edges c.weights (fullResponse c.response))
  let pairGram := materialize (gram c.pairs c.coefficients (1 : Matrix (Fin a) (Fin a) ℚ))
  decide (∀ x, 0 ≤ c.weights x) &&
  decide ((∑ x, c.weights x) = 1) &&
  decide (∀ p : Fin f × Fin a,
    (laplacian * c.response + boundary) p.1 p.2 = 0) &&
  decide (∀ p : Fin a × Fin a, physicalGram.get p.1 p.2 = pairGram.get p.1 p.2)

theorem checkCached_eq {a f e k : ℕ} (cert : Certificate a f e k) :
    checkCached cert = check cert := by
  have hl := materialize_get (DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian cert.edges cert.weights)
  have hb := materialize_get (DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock cert.edges cert.weights)
  have hg := materialize_get (gram cert.edges cert.weights (fullResponse cert.response))
  have hp := materialize_get (gram cert.pairs cert.coefficients (1 : Matrix (Fin a) (Fin a) ℚ))
  apply Bool.eq_iff_iff.mpr
  simp only [checkCached, cacheCertificate_eq, hl, hb, hg, hp, check,
    Bool.and_eq_true, decide_eq_true_eq]

@[csimp] theorem check_eq_cached : @check = @checkCached := by
  funext a f e k cert
  exact (checkCached_eq cert).symm

end DiskCovering.Energy.Harmonic.RationalHarmonicCertificate
