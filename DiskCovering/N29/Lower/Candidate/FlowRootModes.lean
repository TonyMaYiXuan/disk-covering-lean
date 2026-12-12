module

public import DiskCovering.N29.Lower.Candidate.FlowRootHessian
public import DiskCovering.N29.Lower.Candidate.FlowBlock
public import DiskCovering.Energy.Analytic.CosineGroupingReal
meta import DiskCovering.N29.Lower.Candidate.FlowRootHessian
meta import DiskCovering.N29.Lower.Candidate.FlowBlock
meta import DiskCovering.Energy.Analytic.CosineGroupingReal

@[expose] public section

/-! Bind the projected Hessian of the true angular potential to exactly the
9,452 nonconstant signed keys in the mixed-difference replay. Each raw Fourier
term is charged once, including the constant class that drops from the Hessian.
No additional Bernstein matrix is constructed. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot

open scoped BigOperators
open DiskCovering.N29.Lower.Candidate.FlowVariance

abbrev Group := Fin 9453
def groupKey (g : Group) := (DiskCovering.N29.Lower.Candidate.FlowBlock.groupedIntegerRows.getD g.val (0,0)).1
def frequencyRows := DiskCovering.N29.Lower.Candidate.FlowBlock.groupedIntegerRows.map fun p => DiskCovering.N29.Lower.Candidate.FlowBlock.groupedVector p.1
def frequency (g : Group) (i : Anchor) := (frequencyRows.getD g.val #[]).getD i.val 0

def indexTable : Std.HashMap Nat Nat := Id.run do
  let mut m : Std.HashMap Nat Nat := ∅
  for i in [:DiskCovering.N29.Lower.Candidate.FlowBlock.groupedIntegerRows.size] do
    let key := (DiskCovering.N29.Lower.Candidate.FlowBlock.groupedIntegerRows.getD i (0,0)).1
    m := m.insert key i
  return m

def keyPower (i : Anchor) : Int := (5:Int)^(16-i.val)
def rawKey : Mode → Nat
  | .inl (i,j) => (keyPower i-keyPower j).natAbs
  | .inr ((i,j),(k,l)) => (keyPower i-keyPower j+keyPower k-keyPower l).natAbs

def group (m : Mode) : Group := ⟨indexTable.getD (rawKey m) 0 % 9453,by omega⟩

def tableBuckets : Array (List Mode) := Id.run do
  let mut b : Array (List Mode) := Array.replicate 9453 []
  let range := List.finRange 17
  for i in range do
    for j in range do
      let p : Mode := .inl (i,j)
      b := b.modify (group p).val (p :: ·)
      for k in range do
        for l in range do
          let q : Mode := .inr ((i,j),(k,l))
          b := b.modify (group q).val (q :: ·)
  return b

def bucket (g : Group) : Finset Mode := (tableBuckets.getD g.val []).toFinset

def bucketTable : Vector (Finset Mode) 9453 := Vector.ofFn bucket

def cachedBucket (g : Group) : Finset Mode := bucketTable.get g

@[csimp] theorem bucket_eq_cached : bucket = cachedBucket := by
  funext g
  unfold cachedBucket bucketTable
  exact congrFun (Exact.Certificate.FiniteTable.vector_get_ofFn bucket).symm g

def numerator : Mode → Int
  | .inl (i,j) => ∑ e : Edge, rodField e 2*(10000-2*rodField e 3)*
      edgeNumerator e i*edgeNumerator e j*(2^64)*DiskCovering.N29.Lower.Candidate.FlowBlockData.squaredRadiusNumerator
  | .inr ((i,j),(k,l)) => ∑ e : Edge, rodField e 2*rodField e 3*
      edgeNumerator e i*edgeNumerator e j*edgeNumerator e k*edgeNumerator e l

def responseProducts : Vector (Vector (Vector Int 106) 17) 17 :=
  Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn fun e =>
    edgeNumerator e i * edgeNumerator e j

def weightedProducts : Vector (Vector (Vector Int 106) 17) 17 :=
  Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn fun e =>
    rodField e 2 * rodField e 3 * ((responseProducts.get i).get j).get e

private theorem responseProducts_get (i j : Anchor) (e : Edge) :
    ((responseProducts.get i).get j).get e = edgeNumerator e i * edgeNumerator e j := by
  simp only [responseProducts, Exact.Certificate.FiniteTable.vector_get_ofFn]

private theorem weightedProducts_get (i j : Anchor) (e : Edge) :
    ((weightedProducts.get i).get j).get e =
      rodField e 2 * rodField e 3 * (edgeNumerator e i * edgeNumerator e j) := by
  simp only [weightedProducts, Exact.Certificate.FiniteTable.vector_get_ofFn, responseProducts_get]

def cachedNumerator : Mode → Int
  | .inl (i,j) => ∑ e : Edge, rodField e 2*(10000-2*rodField e 3)*
      edgeNumerator e i*edgeNumerator e j*(2^64)*DiskCovering.N29.Lower.Candidate.FlowBlockData.squaredRadiusNumerator
  | .inr ((i,j),(k,l)) =>
      let a := (weightedProducts.get i).get j
      let b := (responseProducts.get k).get l
      ∑ e : Edge, a.get e * b.get e

/-- Runtime shares the integer products for every ordered anchor pair.
The logical coefficient remains the sum over the original 106 rods. -/
@[csimp] theorem numerator_eq_cached : numerator = cachedNumerator := by
  funext m
  rcases m with ⟨i,j⟩ | ⟨⟨i,j⟩,k,l⟩
  · rfl
  · simp only [numerator, cachedNumerator, responseProducts_get, weightedProducts_get, mul_assoc]

def denom : Int := 10000*(2^64)^4*DiskCovering.N29.Lower.Candidate.FlowBlockData.squaredRadiusNumerator
def groupedNumerator (g : Group) : Int :=
  if groupKey g = 0 then ∑ m ∈ bucket g, numerator m
  else (DiskCovering.N29.Lower.Candidate.FlowBlock.groupedIntegerRows.getD g.val (0,0)).2

def GroupChecks : Prop :=
  DiskCovering.N29.Lower.Candidate.FlowBlock.groupedIntegerRows.size=9453 ∧ 0 < DiskCovering.N29.Lower.Candidate.FlowBlockData.squaredRadiusNumerator ∧
  (∀ m, m ∈ bucket (group m) ∧
    (Energy.Harmonic.HarmonicFourier.rawFrequency m=frequency (group m) ∨
      Energy.Harmonic.HarmonicFourier.rawFrequency m = -frequency (group m))) ∧
  (∀ g, ∀ m ∈ bucket g, group m=g) ∧
  ∀ g, groupedNumerator g = ∑ m ∈ bucket g, numerator m

instance : Decidable GroupChecks := by
  letI : Decidable (∀ m : Mode, m ∈ bucket (group m) ∧
      (Energy.Harmonic.HarmonicFourier.rawFrequency m = frequency (group m) ∨
        Energy.Harmonic.HarmonicFourier.rawFrequency m = -frequency (group m))) :=
    Fintype.decidableForallFintype
  letI : Decidable (∀ g : Group, ∀ m ∈ bucket g, group m = g) :=
    @Nat.decidableForallFin 9453 _ (fun _ => Finset.decidableDforallFinset)
  letI : Decidable (∀ g : Group, groupedNumerator g = ∑ m ∈ bucket g, numerator m) :=
    Nat.decidableForallFin _
  unfold GroupChecks
  infer_instance
theorem actual_modal_binding : decide GroupChecks = true := by native_decide

private theorem mem_bucket (m : Mode) (g : Group) : m ∈ bucket g ↔ group m=g := by
  have h : GroupChecks := of_decide_eq_true actual_modal_binding
  refine ⟨h.2.2.2.1 g m,?_⟩
  rintro rfl
  exact (h.2.2.1 m).1

noncomputable section
def groupedCoefficient (g : Group) : ℝ := (groupedNumerator g : ℝ)/(denom:ℝ)

theorem rounded_coeff_eq (m : Mode) : roundedCoeff m = (numerator m : ℝ)/(denom:ℝ) := by
  have zpos := (of_decide_eq_true actual_modal_binding : GroupChecks).2.1
  have hn : (DiskCovering.N29.Lower.Candidate.FlowBlockData.squaredRadiusNumerator : ℝ) ≠ 0 := by exact_mod_cast zpos.ne'
  rcases m with ⟨i,j⟩ | ⟨⟨i,j⟩,k,l⟩ <;>
    simp only [roundedCoeff,coefficient,Sum.elim_inl,Sum.elim_inr,quadraticSample,quarticSample,
      Energy.Harmonic.HarmonicTensorBounds.weighted,Energy.Harmonic.HarmonicTensorBounds.quadratic,Energy.Harmonic.HarmonicTensorBounds.quartic,
      Energy.Harmonic.HarmonicTensorBounds.tensor,Pi.smul_apply,smul_eq_mul,numerator,Int.cast_sum,Finset.sum_div]
  all_goals
    apply Finset.sum_congr rfl
    intro e _
    simp only [wbar,roundedWeight,c,roundedRadiusSq,denom,rounded_diff_numerator]
    push_cast
    field_simp [hn]; ring

theorem grouped_second (θ h : V) :
    Energy.Analytic.CosinePolynomial.second (fun g i => (frequency g i : ℝ)) groupedCoefficient θ h =
      Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal roundedCoeff θ h := by
  have checked : GroupChecks := of_decide_eq_true actual_modal_binding
  apply Energy.Analytic.CosinePolynomial.second_grouped_real frequency Energy.Harmonic.HarmonicFourier.rawFrequency group
  · intro g
    have fiber : bucket g = Finset.univ.filter (fun m : Mode => group m=g) := by
      ext m
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_bucket]
    rw [groupedCoefficient,checked.2.2.2.2 g,Int.cast_sum,Finset.sum_div,fiber,Finset.sum_filter]
    simp_rw [rounded_coeff_eq]
  · exact fun m => (checked.2.2.1 m).2

/-- Physical angular Hessian, at any angle and in any direction, compared to
the very same signed modal numerators and frequencies that build colex 0..6. -/
theorem hessian_error_to_block_modes (θ h : V) (t : ℝ) :
    |deriv (deriv (fun u => potential mass (physicalHarmonic (Energy.Analytic.CosinePolynomial.line θ h u)) radius)) t -
      Energy.Analytic.CosinePolynomial.second (fun g i => (frequency g i : ℝ)) groupedCoefficient
        (Energy.Analytic.CosinePolynomial.line θ h t) h| ≤ (16/10^9)*∑ i, h i^2 := by
  rw [grouped_second]
  exact physical_hessian_error θ h t

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
