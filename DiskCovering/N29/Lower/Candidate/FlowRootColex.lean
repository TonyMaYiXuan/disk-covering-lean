module

public import DiskCovering.N29.Lower.Candidate.FlowRootRound
public import DiskCovering.Energy.Analytic.CosineComparison
meta import DiskCovering.N29.Lower.Candidate.FlowRootRound
meta import DiskCovering.Energy.Analytic.CosineComparison

@[expose] public section

/-! From the actual grouped physical Hessian to its seven verified coefficient
matrices. The only coefficient premise for the quantitative whole-domain
bound is explicitly restricted to tuples outside this block. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open DiskCovering.N29.Lower.Candidate.FlowVariance Energy.Simplex.SimplexBernstein
open scoped BigOperators Matrix

def projected (m : Active) (i : Fin 16) := freq m i.succ
def addressAt (m : Active) (k : Fin 7) :=
  (6-k.val)*Polar.code (sign m 0)+k.val*Polar.code (sign m 1)
def scalarInt (m : Active) (k : Fin 7) :=
  (parts m).scalar (DiskCovering.N29.Lower.Candidate.FlowBlockData.polarWords.decode.getD #[]) (addressAt m k)
structure ModeColumn where
  f : Array Int
  a : Array Int
  deriving Inhabited
def columns : Array ModeColumn := Array.ofFn fun m : Active =>
  ⟨Array.ofFn (projected m),Array.ofFn (scalarInt m)⟩
def cf (m : Active) (i : Fin 16) := (columns.getD m.val default).f.getD i.val 0
def ca (m : Active) (k : Fin 7) := (columns.getD m.val default).a.getD k.val 0

def MatrixChecks : Prop :=
  (∀ m i,cf m i=projected m i) ∧ (∀ m k,ca m k=scalarInt m k) ∧
  (∑ m : Active, ∑ i : Fin 16, cf m i^2)=39680 ∧
  (∀ (k : Fin 7) (i j : Fin 16), (∑ m : Active, ca m k*cf m i*cf m j) =
    DiskCovering.N29.Lower.Candidate.FlowBlock.stored.getD (136*k.val+DiskCovering.N29.Lower.Candidate.FlowBlock.upperSlot (min i.val j.val) (max i.val j.val)) 0+
      if i=j then 10^24 else 0)
instance : Decidable MatrixChecks := by unfold MatrixChecks; infer_instance
theorem actual_matrix_identity : decide MatrixChecks=true := by native_decide

theorem projected_cache (m : Active) (i : Fin 16) : cf m i=projected m i :=
  (of_decide_eq_true actual_matrix_identity : MatrixChecks).1 m i

noncomputable section
abbrev Direction := Fin 16 → ℝ
def extend (v : Direction) : V := Fin.cons 0 v
def projectedPhase (m : Active) (v : Direction) := ∑ i, (projected m i:ℝ)*v i
def rawForm (m : Active) (t : Fin 6 → Anchor) (v : Direction) : ℝ :=
  (scalarQ m (Polar.address (shape m t)):ℝ)*(projectedPhase m v)^2
def included (t : Fin 6 → Anchor) : Prop := ∀ i,t i=0 ∨ t i=1

private theorem projection_phase (m : Active) (v : Direction) :
    Energy.Analytic.CosinePolynomial.phase (fun i => (freq m i:ℝ)) (extend v) = projectedPhase m v := by
  simp [Energy.Analytic.CosinePolynomial.phase,extend,projectedPhase,projected,Fin.sum_univ_succ]

private theorem shifted_sum_cast {I : Type} [Fintype I] (a b c : I → Int) (r : Int)
    (d : Prop) [Decidable d]
    (h : (∑ i, a i*b i*c i) = r + (if d then 10^24 else 0)) :
    (((r:ℚ)/10^28:ℚ):ℝ) =
      (∑ i, ((((a i:ℚ)/10^28:ℚ):ℝ)*((b i:ℝ)*(c i:ℝ)))) -
        (1/10000:ℝ)*(if d then 1 else 0) := by
  have term (i : I) : (((a i:ℚ)/10^28:ℚ):ℝ)*((b i:ℝ)*(c i:ℝ)) =
      ((a i:ℝ)*(b i:ℝ)*(c i:ℝ))/10^28 := by
    push_cast
    ring
  have hr := congrArg ((↑) : Int → ℝ) h
  push_cast at hr
  simp_rw [term, ← Finset.sum_div]
  rw [hr]
  by_cases hd : d <;> simp [hd, Rat.cast_div]; ring

set_option maxRecDepth 2048 in
private theorem seven_matrix_sum (k : Fin 7) :
    DiskCovering.N29.Lower.Candidate.FlowBlock.shiftedCoefficient k =
      (∑ m : Active, (scalarQ m (addressAt m k):ℝ) •
        Energy.Analytic.BernsteinCosine.rankOne (fun i => (projected m i : ℝ))) - (1/10000:ℝ) • 1 := by
  ext i j
  have h := (of_decide_eq_true actual_matrix_identity : MatrixChecks)
  have hw : (∑ m : Active, scalarInt m k * projected m i * projected m j) =
      DiskCovering.N29.Lower.Candidate.FlowBlock.stored.getD (k.val*136+DiskCovering.N29.Lower.Candidate.FlowBlock.upperSlot (min i.val j.val) (max i.val j.val)) 0 +
        if i=j then 10^24 else 0 := calc
    _ = ∑ m : Active, ca m k * cf m i * cf m j := by
      apply Finset.sum_congr rfl
      intro m _
      rw [h.1 m i, h.1 m j, h.2.1 m k]
    _ = _ := by simpa only [Nat.mul_comm 136 k.val] using h.2.2.2 k i j
  rw [DiskCovering.N29.Lower.Candidate.FlowBlock.shiftedCoefficient, DiskCovering.N29.Lower.Candidate.FlowBlock.matrices_from_rods, Option.getD_some]
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    Energy.Analytic.BernsteinCosine.rankOne, smul_eq_mul, Matrix.one_apply]
  have scalar_cast (m : Active) : (scalarQ m (addressAt m k):ℝ) =
      (((scalarInt m k:ℚ)/10^28:ℚ):ℝ) := rfl
  simp only [DiskCovering.N29.Lower.Candidate.FlowBlock.rationalRow, DiskCovering.N29.Lower.Candidate.FlowBlock.scale, Int.cast_pow, Int.cast_ofNat, scalar_cast]
  exact shifted_sum_cast (fun m => scalarInt m k) (fun m => projected m i)
    (fun m => projected m j) _ (i = j) hw

private def ones (t : Fin 6 → Anchor) : Fin 7 :=
  ⟨(Finset.univ.filter fun i => t i=1).card, by
    have h := Finset.card_le_card (Finset.filter_subset (fun i : Fin 6 => t i=1) Finset.univ)
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.lt_succ_iff] using h⟩

private theorem binary_address (t : Fin 6 → Anchor) (v : Anchor → Nat) (ht : included t) :
    (∑ i, v (t i)) = (6-(ones t).val)*v 0 + (ones t).val*v 1 := by
  have he (i : Fin 6) : v (t i) = if t i=1 then v 1 else v 0 := by
    rcases ht i with h | h
    · simp only [h, ite_eq_right (by decide : (0 : Anchor) ≠ 1)]
    · simp only [h, ite_true]
  have hc := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun i : Fin 6 => t i=1)
  have hn : (Finset.univ.filter (fun i : Fin 6 => ¬ t i=1)).card = 6-(ones t).val := by
    rw [Finset.card_univ, Fintype.card_fin] at hc
    change _ = 6-(Finset.univ.filter fun i => t i=1).card
    omega
  simp_rw [he]
  simp only [Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,hn]
  exact Nat.add_comm _ _

set_option maxRecDepth 4096 in
private theorem address_count (m : Active) (t : Fin 6 → Anchor) (ht : included t) :
    Polar.address (shape m t)=addressAt m (ones t) := by
  simp only [Polar.address, shape, Function.comp_apply, addressAt]
  exact binary_address t (fun i => Polar.code (sign m i)) ht

theorem included_lower (t : Fin 6 → Anchor) (ht : included t) (v : Direction) :
    (1/10000:ℝ)*∑ i,v i^2 ≤ ∑ m, rawForm m t v := by
  have h := (DiskCovering.N29.Lower.Candidate.FlowBlock.shiftedCoefficient_posDef (ones t)).posSemidef.dotProduct_mulVec_nonneg v
  change 0 ≤ quadraticForm (DiskCovering.N29.Lower.Candidate.FlowBlock.shiftedCoefficient (ones t)) v at h
  rw [seven_matrix_sum,quadraticForm_sub_smul_one,Energy.Analytic.BernsteinCosine.quadraticForm_sum_smul] at h
  simpa only [rawForm, address_count _ t ht, projectedPhase] using sub_nonneg.mp h

set_option maxRecDepth 4096 in
theorem active_lower (base : ℝ) (g : V) (hs : ∑ j,g j=1) (hg : ∀ j,g j≤DiskCovering.N29.Lower.Candidate.FlowBlock.cap)
    (v : Direction)
    (other : ∀ t, ¬ included t → (1/10000:ℝ)*∑ i,v i^2 ≤ ∑ m,rawForm m t v) :
    (1/10000-39680*(allowance:ℝ))*∑ i,v i^2 ≤
      Energy.Analytic.CosinePolynomial.second (fun k i => (frequency k i:ℝ)) groupedCoefficient (lifted base g) (extend v) := by
  let x := DiskCovering.N29.Lower.Candidate.FlowBlock.bary g
  let w := fun m : Active => (projectedPhase m v)^2
  let q := fun (m : Active) (t : Fin 6 → Anchor) => (scalarQ m (Polar.address (shape m t)):ℝ)
  let spec := ∑ i, v i^2
  have hx := DiskCovering.N29.Lower.Candidate.FlowBlock.physical_to_simplex hg hs
  have full (t : Fin 6 → Anchor) : (1/10000:ℝ)*spec ≤ ∑ m, rawForm m t v := by
    by_cases h : included t
    · exact included_lower t h v
    · exact other t h
  have hcoef := Energy.Simplex.QuarticSimplex.average_mono x hx.1 _ _ full
  rw [Energy.Simplex.QuarticSimplex.average_const x hx.2,Energy.Simplex.QuarticSimplex.average_sum] at hcoef
  have avg (m : Active) : Energy.Simplex.QuarticSimplex.average x (rawForm m · v) =
      w m*Energy.Simplex.QuarticSimplex.average x (q m) := by
    simp_rw [rawForm,mul_comm (scalarQ m _:ℝ)]
    exact Energy.Simplex.QuarticSimplex.average_smul x (q m) (w m)
  simp_rw [avg] at hcoef
  have each (m : Active) : w m*Energy.Simplex.QuarticSimplex.average x (q m) ≤
      (-groupedCoefficient m.succ*Real.cos (Energy.Analytic.CosinePolynomial.phase (fun i => (freq m i:ℝ)) (lifted base g)))*w m+
      (allowance:ℝ)*w m := by
    have a := mode_scalar_lower m base g hs hg
    rw [Energy.Simplex.QuarticSimplex.average_sub,Energy.Simplex.QuarticSimplex.average_const _ hx.2] at a
    have b := mul_le_mul_of_nonneg_left a (sq_nonneg (projectedPhase m v))
    change w m*(Energy.Simplex.QuarticSimplex.average x (q m)-(allowance:ℝ)) ≤ _ at b
    linarith only [b]
  have ss := Finset.sum_le_sum (fun m (_ : m ∈ Finset.univ) => each m)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at ss
  have norm : (∑ m : Active, ∑ i : Fin 16,(projected m i:ℝ)^2)=39680 := by
    have h := of_decide_eq_true actual_matrix_identity
    have nn := (h : MatrixChecks).2.2.1
    simp_rw [h.1] at nn
    exact_mod_cast nn
  have bound : (∑ m, w m) ≤ 39680*spec := by
    calc
      _ ≤ ∑ m : Active, (∑ i : Fin 16,(projected m i:ℝ)^2)*spec := Finset.sum_le_sum fun m _ =>
        Energy.Analytic.CosineComparison.phase_sq_le _ _ _ le_rfl
      _ = _ := by rw [← Finset.sum_mul,norm]
  have den := mul_le_mul_of_nonneg_left bound (show (0:ℝ) ≤ (allowance:ℝ) by norm_num [allowance])
  let f (k : Group) : ℝ := -groupedCoefficient k *
    Real.cos (Energy.Analytic.CosinePolynomial.phase (fun i => (frequency k i:ℝ)) (lifted base g)) *
    (Energy.Analytic.CosinePolynomial.phase (fun i => (frequency k i:ℝ)) (extend v))^2
  change _ ≤ ∑ k, f k
  have zphase : Energy.Analytic.CosinePolynomial.phase (fun i => (frequency 0 i : ℝ)) (extend v) = 0 := by
    simp [Energy.Analytic.CosinePolynomial.phase,zero_frequency]
  have hz : f 0 = 0 := by simp only [f, zphase, zero_pow (by decide : (2 : Nat) ≠ 0), mul_zero]
  rw [Fin.sum_univ_succ f, hz, zero_add]
  change _ ≤ ∑ m : Active,-groupedCoefficient m.succ*Real.cos
    (Energy.Analytic.CosinePolynomial.phase (fun i => (freq m i:ℝ)) (lifted base g))*
    (Energy.Analytic.CosinePolynomial.phase (fun i => (freq m i:ℝ)) (extend v))^2
  simp_rw [projection_phase]
  change (1/10000-39680*(allowance:ℝ))*spec ≤ _
  linarith only [hcoef,ss,den]

/-- The actual isolated-root harmonic energy has a quantitative positive
second derivative on the full physical domain once only its complementary
colex coefficients are supplied. The seven verified coefficients are consumed
above. Directions fix the physically irrelevant global rotation. -/
theorem physical_colex_lower (base : ℝ) (g : V) (hs : ∑ j,g j=1) (hg : ∀ j,g j≤DiskCovering.N29.Lower.Candidate.FlowBlock.cap)
    (v : Direction)
    (other : ∀ t, ¬ included t → (1/10000:ℝ)*∑ i,v i^2 ≤ ∑ m,rawForm m t v) :
    (1/11000:ℝ)*∑ i,v i^2 ≤ deriv (deriv (fun u => potential mass
      (physicalHarmonic (Energy.Analytic.CosinePolynomial.line (lifted base g) (extend v) u)) radius)) 0 := by
  have h := active_lower base g hs hg v other
  have he := hessian_error_to_block_modes (lifted base g) (extend v) 0
  simp only [Energy.Analytic.CosinePolynomial.line_zero] at he
  have id : (∑ i,(extend v i)^2) = ∑ i,v i^2 := by
    rw [Fin.sum_univ_succ]
    simp [extend]
  rw [id] at he
  have hv : 0 ≤ ∑ i,v i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  norm_num [allowance] at h
  linarith only [h,(abs_le.mp he).1,hv]

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
