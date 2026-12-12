module

public import DiskCovering.N25.Lower.Candidate.SixthSchema
meta import DiskCovering.N25.Lower.Candidate.SixthSchema

@[expose] public section

/-! A finite sign identity converts the complete ordered six-index
polarization to the original (positive-count,negative-count) table. The
identity ranges over all 3^6 sign vectors. It has no geometric hypotheses. -/
namespace DiskCovering.N25.Lower.Candidate.Sixth

open scoped BigOperators

/-- Forget order without losing multiplicity. -/
def tupleIndex (t : Fin 6 → Anchor) : Index :=
  ⟨Sym.ofVector ⟨List.ofFn t, List.length_ofFn⟩, by
    rw [Finset.mem_sym_iff]
    exact fun i _ => Finset.mem_univ i⟩

def signValue : Fin 3 → ℤ := ![-1,0,1]
def positiveSigns (s : Fin 6 → Fin 3) : ℕ := (Finset.univ.filter (fun j => s j = 2)).card
def negativeSigns (s : Fin 6 → Fin 3) : ℕ := (Finset.univ.filter (fun j => s j = 0)).card

def signIdentity : Prop := ∀ s : Fin 6 → Fin 3,
  positiveSigns s + negativeSigns s ≤ 6 ∧
  ∀ k : Fin 7,
    (∑ a ∈ (Finset.univ : Finset (Fin 6)).powersetCard k.val,
      ∏ j ∈ a, signValue (s j)) =
        signedCoefficient (positiveSigns s) (negativeSigns s) k.val

instance : Decidable signIdentity := by unfold signIdentity; infer_instance

def checkSignIdentity : Bool := decide signIdentity

theorem signIdentity_check : checkSignIdentity = true := by native_decide

theorem sign_identity : signIdentity := by
  have h := signIdentity_check
  unfold checkSignIdentity at h
  exact of_decide_eq_true (p := signIdentity) h

noncomputable section

def codeOf (x : ℤ) : Fin 3 := if x < 0 then 0 else if x = 0 then 1 else 2

theorem signValue_codeOf {x : ℤ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    signValue (codeOf x) = x := by
  rcases hx with rfl | rfl | rfl <;> decide +kernel

def radius (c : Certificate) (m : Mode) : ℝ :=
  Real.pi*(surplus : ℝ)*(radiusClass c m : ℝ)
def center (c : Certificate) (m : Mode) : ℝ := 2*Real.pi*(midpoint c m : ℝ)
def vertexOffset (c : Certificate) (m : Mode) (i : Anchor) : ℝ :=
  radius c m*(sign c m i : ℝ)

def evenPolynomial (R : ℝ) (p n : ℕ) : ℝ :=
  ∑ k : Fin 7, (evenCoefficient p n k.val : ℝ)*R^k.val

def oddPolynomial (R : ℝ) (p n : ℕ) : ℝ :=
  ∑ k : Fin 7, (oddCoefficient p n k.val : ℝ)*R^k.val

theorem powerExpr_eval (k : ℕ) (R : ℝ) :
    (powerExpr k).eval (fun _ => R) = R^k := by
  induction k with
  | zero => simp [powerExpr]
  | succ k ih => simp [powerExpr,Exact.Certificate.FiniteChecks.Expr.eval,ih,pow_succ,mul_comm]

private theorem polynomialExpr_fold (xs : List (Fin 7)) (a : Fin 7 → ℚ) (R : ℝ) :
    ((xs.map (fun k => Exact.Certificate.FiniteChecks.Expr.mul (.rational (a k)) (powerExpr k.val))).foldr
      Exact.Certificate.FiniteChecks.Expr.add (.rational 0)).eval (fun _ => R) =
        (xs.map (fun k => (a k : ℝ)*R^k.val)).sum := by
  induction xs with
  | nil => simp
  | cons k xs ih => simp [List.map_cons,List.foldr_cons,Exact.Certificate.FiniteChecks.Expr.eval,powerExpr_eval,ih]

theorem polynomialExpr_eval (a : Fin 7 → ℚ) (R : ℝ) :
    (polynomialExpr a).eval (fun _ => R) = ∑ k : Fin 7, (a k : ℝ)*R^k.val := by
  rw [polynomialExpr,polynomialExpr_fold]
  rw [← List.toFinset_finRange,← List.sum_toFinset _ (List.nodup_finRange 7)]

theorem evenExpr_eval (p n : ℕ) (R : ℝ) :
    (evenExpr p n).eval (fun _ => R) = evenPolynomial R p n := polynomialExpr_eval _ _
theorem oddExpr_eval (p n : ℕ) (R : ℝ) :
    (oddExpr p n).eval (fun _ => R) = oddPolynomial R p n := polynomialExpr_eval _ _

private theorem signed_monomial {I : Type*} [Fintype I]
    (z : I → ℝ) (R : ℝ) (t : Fin 6 → I) (s : Fin 6 → Fin 3)
    (hs : ∀ j, z (t j) = R*(signValue (s j) : ℝ)) (a : Finset (Fin 6)) :
    Energy.Simplex.QuarticSimplex.monomial z a t =
      R^a.card*((∏ j ∈ a, signValue (s j) : ℤ) : ℝ) := by
  unfold Energy.Simplex.QuarticSimplex.monomial
  simp_rw [hs]
  rw [Finset.prod_mul_distrib]
  simp [Finset.prod_const,Int.cast_prod]

private theorem signed_elementary {I : Type*} [Fintype I]
    (z : I → ℝ) (R : ℝ) (t : Fin 6 → I) (s : Fin 6 → Fin 3)
    (hs : ∀ j, z (t j) = R*(signValue (s j) : ℝ)) (k : Fin 7) :
    (∑ a ∈ (Finset.univ : Finset (Fin 6)).powersetCard k.val,
      Energy.Simplex.QuarticSimplex.monomial z a t) =
        R^k.val*(signedCoefficient (positiveSigns s) (negativeSigns s) k.val : ℝ) := by
  calc
    _ = ∑ a ∈ (Finset.univ : Finset (Fin 6)).powersetCard k.val,
        R^k.val*((∏ j ∈ a, signValue (s j) : ℤ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [signed_monomial z R t s hs a,(Finset.mem_powersetCard.mp ha).2]
    _ = R^k.val*((∑ a ∈ (Finset.univ : Finset (Fin 6)).powersetCard k.val,
        ∏ j ∈ a, signValue (s j) : ℤ) : ℝ) := by
      rw [Int.cast_sum,Finset.mul_sum]
    _ = _ := by rw [(sign_identity s).2 k]

/-- This is the polarization/table identity, with all multiplicities present. -/
theorem polar_signed {I : Type*} [Fintype I]
    (z : I → ℝ) (R μ : ℝ) (t : Fin 6 → I) (s : Fin 6 → Fin 3)
    (hs : ∀ j, z (t j) = R*(signValue (s j) : ℝ)) :
    Energy.Analytic.TrigonometricSixth.polar z μ t =
      Real.cos μ*evenPolynomial R (positiveSigns s) (negativeSigns s) -
        Real.sin μ*oddPolynomial R (positiveSigns s) (negativeSigns s) := by
  unfold Energy.Analytic.TrigonometricSixth.polar Energy.Simplex.QuarticSimplex.polar
  simp_rw [signed_elementary z R t s hs]
  simp [Fin.sum_univ_succ,Energy.Analytic.TrigonometricSixth.coefficients,evenPolynomial,oddPolynomial,
    evenCoefficient,oddCoefficient,Nat.factorial,Nat.choose]
  ring

theorem phase_signs (c : Certificate) (f : FourierCertificate)
    (hc : checkPhase c f = true) (m : Mode) (i : Anchor) :
    sign c m i = -1 ∨ sign c m i = 0 ∨ sign c m i = 1 := by
  have h := of_decide_eq_true ((Bool.and_eq_true_iff).mp hc).1
  exact (h.2.2.2 m).2.2.2 i

private theorem card_filter_ofFn {α : Type*} {n : ℕ} (t : Fin n → α)
    (p : α → Prop) [DecidablePred p] :
    ((List.ofFn t : Multiset α).filter p).card =
      (Finset.univ.filter (fun j => p (t j))).card := by
  rw [List.ofFn_eq_map, ← Multiset.map_coe, Multiset.filter_map, Multiset.card_map]
  rfl

private theorem counts_tuple (c : Certificate) (f : FourierCertificate)
    (hc : checkPhase c f = true) (m : Mode) (t : Fin 6 → Anchor) :
    let s := fun j => codeOf (sign c m (t j))
    positiveCount c m (tupleIndex t) = positiveSigns s ∧
    negativeCount c m (tupleIndex t) = negativeSigns s := by
  let s := fun j => codeOf (sign c m (t j))
  have hp (j : Fin 6) : (sign c m (t j) = 1) ↔ s j = 2 := by
    rcases phase_signs c f hc m (t j) with h | h | h <;>
      simp [s,codeOf,h]
  have hn (j : Fin 6) : (sign c m (t j) = -1) ↔ s j = 0 := by
    rcases phase_signs c f hc m (t j) with h | h | h <;>
      simp [s,codeOf,h]
  constructor
  · change ((List.ofFn t : Multiset Anchor).filter (fun i => sign c m i = 1)).card =
      (Finset.univ.filter (fun j => s j = 2)).card
    rw [card_filter_ofFn]
    exact congrArg Finset.card (Finset.filter_congr (fun j _ => hp j))
  · change ((List.ofFn t : Multiset Anchor).filter (fun i => sign c m i = -1)).card =
      (Finset.univ.filter (fun j => s j = 0)).card
    rw [card_filter_ofFn]
    exact congrArg Finset.card (Finset.filter_congr (fun j _ => hn j))

theorem counts_tuple_le (c : Certificate) (f : FourierCertificate)
    (hc : checkPhase c f = true) (m : Mode) (t : Fin 6 → Anchor) :
    positiveCount c m (tupleIndex t)+negativeCount c m (tupleIndex t) ≤ 6 := by
  obtain ⟨hp,hn⟩ := counts_tuple c f hc m t
  rw [hp,hn]
  exact (sign_identity _).1

theorem polar_table (c : Certificate) (f : FourierCertificate)
    (hc : checkPhase c f = true) (m : Mode) (t : Fin 6 → Anchor) :
    Energy.Analytic.TrigonometricSixth.polar (vertexOffset c m) (center c m) t =
      Real.cos (center c m)*evenPolynomial (radius c m)
        (positiveCount c m (tupleIndex t)) (negativeCount c m (tupleIndex t)) -
      Real.sin (center c m)*oddPolynomial (radius c m)
        (positiveCount c m (tupleIndex t)) (negativeCount c m (tupleIndex t)) := by
  let s : Fin 6 → Fin 3 := fun j => codeOf (sign c m (t j))
  have hs : ∀ j, vertexOffset c m (t j) = radius c m*(signValue (s j) : ℝ) := by
    intro j
    rw [signValue_codeOf (phase_signs c f hc m (t j))]
    rfl
  have h := polar_signed (vertexOffset c m) (radius c m) (center c m) t s hs
  obtain ⟨hp,hn⟩ := counts_tuple c f hc m t
  simpa only [hp,hn] using h

end
end DiskCovering.N25.Lower.Candidate.Sixth
