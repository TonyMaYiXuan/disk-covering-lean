module

public import DiskCovering.N11.Lower.Energy.CappedPolynomial
public import Std.Data.HashMap.Lemmas

@[expose] public section

/-!
Computable sparse-polynomial arithmetic for the residual SOS checker.

The semantic map to `MvPolynomial` is used only in proofs. Actual data and
coefficient checks use lists and a hash map, avoiding MvPolynomial's
noncomputable generic additive instance.
-/
namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11

abbrev Monomial (B : ℕ) := Fin B → ℕ
abbrev FlatPoly (B : ℕ) := List (Monomial B × ℚ)

def monomialZero {B : ℕ} : Monomial B := fun _ => 0

def monomialVar {B : ℕ} (i : Fin B) : Monomial B := fun j => if j = i then 1 else 0

def monomialAdd {B : ℕ} (m n : Monomial B) : Monomial B := fun i => m i + n i

def monomialKey {B : ℕ} (m : Monomial B) : List ℕ := List.ofFn m

noncomputable def expFinsupp {B : ℕ} (m : Monomial B) : Fin B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm m

theorem expFinsupp_injective {B : ℕ} : Function.Injective (@expFinsupp B) :=
  Finsupp.equivFunOnFinite.symm.injective

theorem expFinsupp_monomialAdd {B : ℕ} (m n : Monomial B) :
    expFinsupp (monomialAdd m n) = expFinsupp m + expFinsupp n := by
  apply Finsupp.equivFunOnFinite.injective
  ext i
  simp [expFinsupp, monomialAdd]

def flatZero {B : ℕ} : FlatPoly B := []

def flatConst {B : ℕ} (q : ℚ) : FlatPoly B := [(monomialZero, q)]

def flatVar {B : ℕ} (i : Fin B) : FlatPoly B := [(monomialVar i, 1)]

def flatAdd {B : ℕ} (p q : FlatPoly B) : FlatPoly B := p ++ q

def flatNeg {B : ℕ} (p : FlatPoly B) : FlatPoly B :=
  p.map fun t => (t.1, -t.2)

def flatSub {B : ℕ} (p q : FlatPoly B) : FlatPoly B := flatAdd p (flatNeg q)

def flatMul {B : ℕ} (p q : FlatPoly B) : FlatPoly B :=
  p.flatMap fun t => q.map fun u => (monomialAdd t.1 u.1, t.2 * u.2)

def flatPow {B : ℕ} (p : FlatPoly B) : ℕ → FlatPoly B
  | 0 => flatConst 1
  | n + 1 => flatMul (flatPow p n) p

def flatScale {B : ℕ} (q : ℚ) (p : FlatPoly B) : FlatPoly B :=
  p.map fun t => (t.1, q * t.2)

def flatSum {B n : ℕ} (f : Fin n → FlatPoly B) : FlatPoly B :=
  (List.ofFn f).flatten

def flatCoeffList {B : ℕ} (p : FlatPoly B) (m : Monomial B) : ℚ :=
  p.foldr (fun t acc => if t.1 = m then t.2 + acc else acc) 0

def flatAggregate {B : ℕ} (p : FlatPoly B) : Std.HashMap (List ℕ) ℚ :=
  p.foldr (fun t acc =>
    let k := monomialKey t.1
    acc.insert k (acc.getD k 0 + t.2)) ∅

theorem monomialKey_injective {B : ℕ} : Function.Injective (@monomialKey B) := by
  intro m n h
  exact List.ofFn_injective h

theorem flatAggregate_getD {B : ℕ} (p : FlatPoly B) (m : Monomial B) :
    (flatAggregate p).getD (monomialKey m) 0 = flatCoeffList p m := by
  induction p with
  | nil => simp [flatAggregate, flatCoeffList, Std.HashMap.getD_empty]
  | cons t ts ih =>
      rcases t with ⟨e, c⟩
      change ((flatAggregate ts).insert (monomialKey e)
          ((flatAggregate ts).getD (monomialKey e) 0 + c)).getD (monomialKey m) 0 =
        if e = m then c + flatCoeffList ts m else flatCoeffList ts m
      rw [Std.HashMap.getD_insert]
      by_cases he : e = m
      · subst m
        simp only [beq_self_eq_true, ite_true]
        rw [ih]
        exact add_comm _ _
      · have hkey : monomialKey e ≠ monomialKey m := fun h => he (monomialKey_injective h)
        have hbeq : (monomialKey e == monomialKey m) = false := by
          simp [hkey]
        simp [hbeq, he, ih]

def flatCheckCoefficients {B : ℕ} (p : FlatPoly B) : Bool :=
  let coeffs := flatAggregate p
  p.all fun t => decide (0 ≤ coeffs.getD (monomialKey t.1) 0)

noncomputable def flatToMv {B : ℕ} (p : FlatPoly B) : MvPolynomial (Fin B) ℚ :=
  p.foldr (fun t acc => MvPolynomial.monomial (expFinsupp t.1) t.2 + acc) 0

theorem flatToMv_append {B : ℕ} (p q : FlatPoly B) :
    flatToMv (p ++ q) = flatToMv p + flatToMv q := by
  induction p with
  | nil => simp [flatToMv]
  | cons t ts ih =>
      rcases t with ⟨m, c⟩
      change MvPolynomial.monomial (expFinsupp m) c + flatToMv (ts ++ q) =
        (MvPolynomial.monomial (expFinsupp m) c + flatToMv ts) + flatToMv q
      rw [ih]
      rw [add_assoc]

theorem flatToMv_mapMul {B : ℕ} (m : Monomial B) (a : ℚ) (q : FlatPoly B) :
    flatToMv (q.map fun t => (monomialAdd m t.1, a * t.2)) =
      MvPolynomial.monomial (expFinsupp m) a * flatToMv q := by
  induction q with
  | nil => simp [flatToMv]
  | cons t ts ih =>
      rcases t with ⟨n, b⟩
      change MvPolynomial.monomial (expFinsupp (monomialAdd m n)) (a * b) +
          flatToMv (ts.map fun u => (monomialAdd m u.1, a * u.2)) =
        MvPolynomial.monomial (expFinsupp m) a *
          (MvPolynomial.monomial (expFinsupp n) b + flatToMv ts)
      rw [expFinsupp_monomialAdd, ← MvPolynomial.monomial_mul_monomial, ih, mul_add]

theorem flatToMv_mul {B : ℕ} (p q : FlatPoly B) :
    flatToMv (flatMul p q) = flatToMv p * flatToMv q := by
  induction p with
  | nil => simp [flatMul, flatToMv]
  | cons t ts ih =>
      rcases t with ⟨m, a⟩
      change flatToMv (q.map (fun u => (monomialAdd m u.1, a * u.2)) ++ flatMul ts q) =
        (MvPolynomial.monomial (expFinsupp m) a + flatToMv ts) * flatToMv q
      rw [flatToMv_append, flatToMv_mapMul, ih, add_mul]

theorem flatToMv_neg {B : ℕ} (p : FlatPoly B) :
    flatToMv (flatNeg p) = -flatToMv p := by
  induction p with
  | nil => simp [flatNeg, flatToMv]
  | cons t ts ih =>
      rcases t with ⟨m, a⟩
      change MvPolynomial.monomial (expFinsupp m) (-a) + flatToMv (flatNeg ts) =
        -(MvPolynomial.monomial (expFinsupp m) a + flatToMv ts)
      have hm : MvPolynomial.monomial (expFinsupp m) (-a) =
          -MvPolynomial.monomial (expFinsupp m) a := by
        simp [MvPolynomial.monomial]
      rw [hm, ih]
      rw [neg_add]

theorem flatToMv_sub {B : ℕ} (p q : FlatPoly B) :
    flatToMv (flatSub p q) = flatToMv p - flatToMv q := by
  change flatToMv (p ++ flatNeg q) = _
  rw [flatToMv_append, flatToMv_neg]
  rw [sub_eq_add_neg]

theorem flatToMv_scale {B : ℕ} (a : ℚ) (p : FlatPoly B) :
    flatToMv (flatScale a p) = MvPolynomial.C a * flatToMv p := by
  induction p with
  | nil => simp [flatScale, flatToMv]
  | cons t ts ih =>
      rcases t with ⟨m, c⟩
      change MvPolynomial.monomial (expFinsupp m) (a * c) + flatToMv (flatScale a ts) =
        MvPolynomial.C a * (MvPolynomial.monomial (expFinsupp m) c + flatToMv ts)
      rw [← MvPolynomial.C_mul_monomial, ih, mul_add]

theorem flatToMv_const {B : ℕ} (a : ℚ) :
    flatToMv (flatConst a : FlatPoly B) = MvPolynomial.C a := by
  have hz : expFinsupp (monomialZero : Monomial B) = 0 := by
    apply Finsupp.equivFunOnFinite.injective
    ext i
    simp [expFinsupp, monomialZero]
  change MvPolynomial.monomial (expFinsupp monomialZero) a + 0 = MvPolynomial.C a
  rw [hz]
  simp

theorem flatToMv_var {B : ℕ} (i : Fin B) :
    flatToMv (flatVar i : FlatPoly B) = MvPolynomial.X i := by
  have hv : expFinsupp (monomialVar i) = Finsupp.single i 1 := by
    apply Finsupp.equivFunOnFinite.injective
    ext j
    simp [expFinsupp, monomialVar, Finsupp.single_apply, eq_comm]
  change MvPolynomial.monomial (expFinsupp (monomialVar i)) 1 + 0 = MvPolynomial.X i
  rw [add_zero, hv]
  rfl

theorem flatToMv_pow {B : ℕ} (p : FlatPoly B) (n : ℕ) :
    flatToMv (flatPow p n) = (flatToMv p) ^ n := by
  induction n with
  | zero => simp [flatPow, flatToMv_const]
  | succ n ih => rw [flatPow, flatToMv_mul, ih, pow_succ]

theorem flatToMv_coeff {B : ℕ} (p : FlatPoly B) (m : Monomial B) :
    (flatToMv p).coeff (expFinsupp m) = flatCoeffList p m := by
  induction p with
  | nil => simp [flatToMv, flatCoeffList]
  | cons t ts ih =>
      rcases t with ⟨e, c⟩
      change (MvPolynomial.monomial (expFinsupp e) c + flatToMv ts).coeff (expFinsupp m) = _
      by_cases he : e = m <;> simp [flatCoeffList, ih, he, expFinsupp_injective.eq_iff]

theorem flatCoeffList_eq_zero_of_no_match {B : ℕ} (p : FlatPoly B) (m : Monomial B)
    (h : ¬ ∃ t ∈ p, t.1 = m) : flatCoeffList p m = 0 := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
      rcases t with ⟨e, c⟩
      have he : e ≠ m := by
        intro he
        exact h ⟨(e, c), by simp, he⟩
      have ht : ¬ ∃ t ∈ ts, t.1 = m := by
        intro ht
        rcases ht with ⟨u, hu, hum⟩
        exact h ⟨u, by simp [hu], hum⟩
      change (if e = m then c + flatCoeffList ts m else flatCoeffList ts m) = 0
      simp [he, ih ht]

theorem flatCheckCoefficients_sound {B : ℕ} (p : FlatPoly B)
    (hcheck : flatCheckCoefficients p = true) :
    ∀ m, 0 ≤ (flatToMv p).coeff (expFinsupp m) := by
  intro m
  rw [flatToMv_coeff]
  have hcoeff : 0 ≤ flatCoeffList p m := by
    by_cases hm : ∃ t ∈ p, t.1 = m
    · rcases hm with ⟨t, ht, htm⟩
      have hall : p.all (fun t =>
          decide (0 ≤ (flatAggregate p).getD (monomialKey t.1) 0)) = true := by
        simpa [flatCheckCoefficients] using hcheck
      have hterm := (List.all_eq_true.mp hall) t ht
      have hterm' : 0 ≤ (flatAggregate p).getD (monomialKey t.1) 0 :=
        of_decide_eq_true hterm
      have hterm'' : 0 ≤ flatCoeffList p m := by
        simpa [htm, flatAggregate_getD] using hterm'
      exact hterm''
    · rw [flatCoeffList_eq_zero_of_no_match p m hm]
  exact hcoeff

end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
