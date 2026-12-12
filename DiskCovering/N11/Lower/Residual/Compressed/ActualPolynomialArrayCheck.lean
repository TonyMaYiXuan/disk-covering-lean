module

public import DiskCovering.N11.Lower.Residual.Compressed.ActualPolynomialFlatCheck

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open Geometry.Basic (cross)

open scoped BigOperators
open MvPolynomial

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The scalar code gives the hash table a compact hash, while the full array
remains the equality key so collisions cannot merge distinct monomials. -/
structure FlatMonomialHashKey where
  code : ℕ
  coordinates : Array ℕ
  deriving BEq, ReflBEq, LawfulBEq

instance : Hashable FlatMonomialHashKey where
  hash key := hash key.code

abbrev FlatArrayCoeffMap := Std.HashMap FlatMonomialHashKey ℚ

def flatArrayMonomialKey {B : ℕ} (m : Monomial B) : FlatMonomialHashKey :=
  let coordinates := (List.ofFn m).toArray
  let code := coordinates.foldl (fun acc exponent => acc * 8 + exponent) 0
  ⟨code, coordinates⟩

private theorem flatArrayMonomialKey_injective {B : ℕ} :
    Function.Injective (@flatArrayMonomialKey B) := by
  intro m n h
  have hcoordinates := congrArg FlatMonomialHashKey.coordinates h
  apply monomialKey_injective
  have hlist := congrArg Array.toList hcoordinates
  simpa [flatArrayMonomialKey, monomialKey] using hlist

def flatArrayCoeffInsert (acc : FlatArrayCoeffMap)
    (term : FlatMonomialHashKey × ℚ) :
    FlatArrayCoeffMap :=
  let key := term.1
  acc.insert key (acc.getD key 0 + term.2)

def flatArrayCoeffAggregateInto {B : ℕ} (acc : FlatArrayCoeffMap) :
    FlatPoly B → FlatArrayCoeffMap
  | [] => acc
  | term :: rest =>
      flatArrayCoeffAggregateInto
        (flatArrayCoeffInsert acc (flatArrayMonomialKey term.1, term.2)) rest

private theorem flatArrayCoeffAggregateInto_getD {B : ℕ}
    (acc : FlatArrayCoeffMap) (p : FlatPoly B) (m : Monomial B) :
    (flatArrayCoeffAggregateInto acc p).getD (flatArrayMonomialKey m) 0 =
      acc.getD (flatArrayMonomialKey m) 0 + flatCoeffList p m := by
  induction p generalizing acc with
  | nil => simp [flatArrayCoeffAggregateInto, flatCoeffList]
  | cons term rest ih =>
      rcases term with ⟨e, c⟩
      simp only [flatArrayCoeffAggregateInto]
      rw [ih]
      by_cases he : e = m
      · subst m
        simp [flatArrayCoeffInsert, flatCoeffList,
          Std.HashMap.getD_insert_self, add_assoc]
      · have hkey : flatArrayMonomialKey e ≠ flatArrayMonomialKey m := by
          intro h
          exact he (flatArrayMonomialKey_injective h)
        have hbeq :
            (flatArrayMonomialKey e == flatArrayMonomialKey m) = false := by
          simp [hkey]
        rw [flatArrayCoeffInsert, Std.HashMap.getD_insert, hbeq]
        simp [flatCoeffList, he]

/-- Aggregate a scaled flat polynomial without first allocating the scaled
list. -/
def flatArrayCoeffAggregateScaledInto {B : ℕ} (acc : FlatArrayCoeffMap)
    (q : ℚ) : FlatPoly B → FlatArrayCoeffMap
  | [] => acc
  | (m, c) :: rest =>
      flatArrayCoeffAggregateScaledInto
        (flatArrayCoeffInsert acc (flatArrayMonomialKey m, q * c)) q rest

private theorem flatArrayCoeffAggregateScaledInto_getD {B : ℕ}
    (acc : FlatArrayCoeffMap) (q : ℚ) (p : FlatPoly B) (m : Monomial B) :
    (flatArrayCoeffAggregateScaledInto acc q p).getD
        (flatArrayMonomialKey m) 0 =
      acc.getD (flatArrayMonomialKey m) 0 + q * flatCoeffList p m := by
  induction p generalizing acc with
  | nil => simp [flatArrayCoeffAggregateScaledInto, flatCoeffList]
  | cons term rest ih =>
      rcases term with ⟨e, c⟩
      simp only [flatArrayCoeffAggregateScaledInto]
      rw [ih (flatArrayCoeffInsert acc (flatArrayMonomialKey e, q * c))]
      by_cases he : e = m
      · subst m
        simp [flatArrayCoeffInsert, flatCoeffList,
          Std.HashMap.getD_insert_self, add_assoc, mul_add]
      · have hkey : flatArrayMonomialKey e ≠ flatArrayMonomialKey m := by
          intro h
          exact he (flatArrayMonomialKey_injective h)
        have hbeq :
            (flatArrayMonomialKey e == flatArrayMonomialKey m) = false := by
          simp [hkey]
        rw [flatArrayCoeffInsert, Std.HashMap.getD_insert, hbeq]
        simp [flatCoeffList, he]

/-- Stream the coefficient contributions of a negative scaled square through
the map, avoiding the large intermediate `flatSquare` list. -/
def flatArrayCoeffAggregateNegativeSquareInto {B : ℕ}
    (acc : FlatArrayCoeffMap) (weight : ℚ) : FlatPoly B → FlatArrayCoeffMap
  | [] => acc
  | (m, c) :: rest =>
      let diagonal :=
        flatArrayCoeffInsert acc
          (flatArrayMonomialKey (monomialAdd m m), -(weight * (c * c)))
      let cross := flatArrayCoeffAggregateScaledInto diagonal
          (-2 * weight) (flatMul [(m, c)] rest)
      flatArrayCoeffAggregateNegativeSquareInto cross weight rest

private theorem flatToMv_negativeSquare_cons {B : ℕ} (weight : ℚ)
    (m : Monomial B) (c : ℚ) (rest : FlatPoly B) :
    flatToMv (flatNeg (flatScale weight
        (flatSquare ((m, c) :: rest)))) =
      flatToMv [(monomialAdd m m, -(weight * (c * c)))] +
        flatToMv (flatScale (-2 * weight) (flatMul [(m, c)] rest)) +
        flatToMv (flatNeg (flatScale weight (flatSquare rest))) := by
  rw [flatSquare, flatToMv_neg, flatToMv_scale, flatToMv_append,
    flatToMv_append, flatToMv_singleton, flatToMv_scale, flatToMv_mul,
    flatToMv_singleton, flatToMv_scale, flatToMv_mul, flatToMv_singleton]
  simp only [flatToMv_singleton, map_neg, map_mul, map_ofNat]
  have hdiag :
      C weight * MvPolynomial.monomial
          (expFinsupp (monomialAdd m m)) (c * c) =
        MvPolynomial.monomial (expFinsupp (monomialAdd m m)) (weight * (c * c)) := by
    calc
      C weight * MvPolynomial.monomial (expFinsupp (monomialAdd m m)) (c * c) =
          C weight * (C c * MvPolynomial.monomial
            (expFinsupp (monomialAdd m m)) c) := by
              rw [← MvPolynomial.C_mul_monomial]
      _ = (C weight * C c) * MvPolynomial.monomial
            (expFinsupp (monomialAdd m m)) c := by ring
      _ = C (weight * c) * MvPolynomial.monomial
            (expFinsupp (monomialAdd m m)) c := by rw [← map_mul]
      _ = MvPolynomial.monomial
            (expFinsupp (monomialAdd m m)) (weight * c * c) := by
              rw [MvPolynomial.C_mul_monomial]
      _ = MvPolynomial.monomial
            (expFinsupp (monomialAdd m m)) (weight * (c * c)) := by
              congr 1
              ring
  rw [mul_add, mul_add, hdiag, flatToMv_neg, flatToMv_scale]
  ring

private theorem flatCoeffList_negativeSquare_cons {B : ℕ} (weight : ℚ)
    (m : Monomial B) (c : ℚ) (rest : FlatPoly B) (target : Monomial B) :
    flatCoeffList (flatNeg (flatScale weight
        (flatSquare ((m, c) :: rest)))) target =
      flatCoeffList [(monomialAdd m m, -(weight * (c * c)))] target +
        flatCoeffList (flatScale (-2 * weight) (flatMul [(m, c)] rest)) target +
        flatCoeffList (flatNeg (flatScale weight (flatSquare rest))) target := by
  have hsem := congrArg
    (fun z : MvPolynomial (Fin B) ℚ =>
      z.coeff (expFinsupp target))
    (flatToMv_negativeSquare_cons weight m c rest)
  simpa only [flatToMv_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using hsem

private theorem flatArrayCoeffAggregateNegativeSquareInto_getD {B : ℕ}
    (acc : FlatArrayCoeffMap) (weight : ℚ) (p : FlatPoly B)
    (target : Monomial B) :
    (flatArrayCoeffAggregateNegativeSquareInto acc weight p).getD
        (flatArrayMonomialKey target) 0 =
      acc.getD (flatArrayMonomialKey target) 0 +
        flatCoeffList (flatNeg (flatScale weight (flatSquare p))) target := by
  induction p generalizing acc with
  | nil =>
      simp [flatArrayCoeffAggregateNegativeSquareInto, flatCoeffList,
        flatSquare, flatScale, flatNeg]
  | cons term rest ih =>
      rcases term with ⟨m, c⟩
      simp only [flatArrayCoeffAggregateNegativeSquareInto]
      let diagonal := flatArrayCoeffInsert acc
        (flatArrayMonomialKey (monomialAdd m m), -(weight * (c * c)))
      let cross := flatArrayCoeffAggregateScaledInto diagonal
        (-2 * weight) (flatMul [(m, c)] rest)
      change (flatArrayCoeffAggregateNegativeSquareInto cross weight rest).getD
          (flatArrayMonomialKey target) 0 = _
      have hdiag : diagonal.getD (flatArrayMonomialKey target) 0 =
          acc.getD (flatArrayMonomialKey target) 0 +
            flatCoeffList [(monomialAdd m m, -(weight * (c * c)))] target := by
        simpa [diagonal, flatArrayCoeffAggregateInto] using
          flatArrayCoeffAggregateInto_getD acc
            [(monomialAdd m m, -(weight * (c * c)))] target
      rw [ih, flatArrayCoeffAggregateScaledInto_getD, hdiag,
        flatCoeffList_negativeSquare_cons]
      rw [flatCoeffList_scale]
      ring

private theorem flatCoeffList_negativeTerm_none {B : ℕ} (a w : ℚ)
    (factor : FlatPoly B) (mon : Monomial B) :
    flatCoeffList
        (flatNegativeTermPolynomial a ⟨w, factor, none⟩) mon =
      flatCoeffList (flatNeg (flatScale w (flatSquare factor))) mon := by
  apply flatCoeffList_eq_of_flatToMv_eq
  simp [flatNegativeTermPolynomial, flatLocalizer, flatToMv_neg,
    flatToMv_scale, flatToMv_mul, flatToMv_const]

def flatArrayCoeffAggregateNegativeTermInto {B : ℕ} (a : ℚ)
    (acc : FlatArrayCoeffMap) (term : PolynomialTerm B) : FlatArrayCoeffMap :=
  match term.cap with
  | none =>
      flatArrayCoeffAggregateNegativeSquareInto acc term.weight term.factor
  | some _ =>
      flatArrayCoeffAggregateInto acc (flatNegativeTermPolynomial a term)

private theorem flatArrayCoeffAggregateNegativeTermInto_getD {B : ℕ}
    (a : ℚ) (acc : FlatArrayCoeffMap) (term : PolynomialTerm B)
    (mon : Monomial B) :
    (flatArrayCoeffAggregateNegativeTermInto a acc term).getD
        (flatArrayMonomialKey mon) 0 =
      acc.getD (flatArrayMonomialKey mon) 0 +
        flatCoeffList (flatNegativeTermPolynomial a term) mon := by
  rcases term with ⟨weight, factor, cap⟩
  cases cap with
  | none =>
      simp only [flatArrayCoeffAggregateNegativeTermInto]
      rw [flatArrayCoeffAggregateNegativeSquareInto_getD,
        flatCoeffList_negativeTerm_none]
  | some ij =>
      simp only [flatArrayCoeffAggregateNegativeTermInto]
      exact flatArrayCoeffAggregateInto_getD acc
        (flatNegativeTermPolynomial a ⟨weight, factor, some ij⟩) mon

def flatArrayCoeffAggregateSOS {B m : ℕ} (a : ℚ)
    (terms : Fin m → PolynomialTerm B) (acc : FlatArrayCoeffMap) :
    FlatArrayCoeffMap :=
  (List.ofFn terms).foldr
    (fun term map => flatArrayCoeffAggregateNegativeTermInto a map term) acc

private theorem flatArrayCoeffAggregateSOS_getD {B m : ℕ} (a : ℚ)
    (terms : Fin m → PolynomialTerm B) (acc : FlatArrayCoeffMap)
    (mon : Monomial B) :
    (flatArrayCoeffAggregateSOS a terms acc).getD
        (flatArrayMonomialKey mon) 0 =
      acc.getD (flatArrayMonomialKey mon) 0 +
        ∑ k, flatCoeffList (flatNegativeTermPolynomial a (terms k)) mon := by
  induction m generalizing acc with
  | zero => simp [flatArrayCoeffAggregateSOS]
  | succ m ih =>
      unfold flatArrayCoeffAggregateSOS
      rw [List.ofFn_succ, List.foldr_cons,
        flatArrayCoeffAggregateNegativeTermInto_getD]
      change (flatArrayCoeffAggregateSOS a
          (fun i : Fin m => terms i.succ) acc).getD
          (flatArrayMonomialKey mon) 0 +
          flatCoeffList (flatNegativeTermPolynomial a (terms 0)) mon = _
      rw [ih, Fin.sum_univ_succ]
      ring

def flatArrayCoeffAggregateRemainder {B degree : ℕ} (a τ : ℚ)
    (g : GraphCertificate B) (t : ScalarTable B degree)
    (p : PolynomialCertificate B) : FlatArrayCoeffMap :=
  let base := flatArrayCoeffAggregateInto (∅ : FlatArrayCoeffMap)
    (flatLowerPolynomial g t)
  let sos := flatArrayCoeffAggregateSOS a p.terms base
  flatArrayCoeffAggregateInto sos
    (flatNeg (flatScale τ (flatPow (flatVariableSum B) degree)))

theorem flatArrayCoeffAggregateRemainder_getD {B degree : ℕ} (a τ : ℚ)
    (g : GraphCertificate B) (t : ScalarTable B degree)
    (p : PolynomialCertificate B) (m : Monomial B) :
    (flatArrayCoeffAggregateRemainder a τ g t p).getD
        (flatArrayMonomialKey m) 0 =
      flatCoeffList (flatPolynomialRemainder a τ g t p) m := by
  unfold flatArrayCoeffAggregateRemainder
  rw [flatArrayCoeffAggregateInto_getD,
    flatArrayCoeffAggregateSOS_getD,
    flatArrayCoeffAggregateInto_getD]
  simp only [Std.HashMap.getD_empty, zero_add]
  have hterms :
      (∑ k, flatCoeffList (flatNegativeTermPolynomial a (p.terms k)) m) =
        flatCoeffList (flatNeg (flatNonnegativePart a p.terms)) m := by
    calc
      (∑ k, flatCoeffList (flatNegativeTermPolynomial a (p.terms k)) m) =
          ∑ k, -(flatCoeffList
            (flatScale (p.terms k).weight
              (flatMul (flatPow (p.terms k).factor 2)
                (flatLocalizer a (p.terms k).cap))) m) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [flatNegativeTermPolynomial, flatCoeffList_neg]
            exact congrArg Neg.neg
              (flatCoeffList_squareTerm (p.terms k).weight
                (p.terms k).factor
                (flatLocalizer a (p.terms k).cap) m)
      _ = -(∑ k, flatCoeffList
            (flatScale (p.terms k).weight
              (flatMul (flatSquare (p.terms k).factor)
                (flatLocalizer a (p.terms k).cap))) m) := by
            have hsum :
                (∑ k, flatCoeffList
                  (flatScale (p.terms k).weight
                    (flatMul (flatPow (p.terms k).factor 2)
                      (flatLocalizer a (p.terms k).cap))) m) =
                (∑ k, flatCoeffList
                  (flatScale (p.terms k).weight
                    (flatMul (flatSquare (p.terms k).factor)
                      (flatLocalizer a (p.terms k).cap))) m) := by
              apply Finset.sum_congr rfl
              intro k hk
              exact (flatCoeffList_squareTerm (p.terms k).weight
                (p.terms k).factor
                (flatLocalizer a (p.terms k).cap) m).symm
            rw [← hsum, Finset.sum_neg_distrib]
      _ = flatCoeffList (flatNeg (flatNonnegativePart a p.terms)) m := by
            rw [flatCoeffList_neg]
            unfold flatNonnegativePart
            rw [flatCoeffList_flatSum]
  rw [hterms]
  unfold flatPolynomialRemainder
  rw [flatCoeffList_sub, flatCoeffList_sub]
  simp only [flatCoeffList_neg, flatCoeffList_scale]
  ring

def flatArrayCoeffMapNonnegative (coefficients : FlatArrayCoeffMap) : Bool :=
  coefficients.all (fun _ q => decide (0 ≤ q))

private theorem flatArrayCoeffMapNonnegative_getD
    (coefficients : FlatArrayCoeffMap)
    (hcheck : flatArrayCoeffMapNonnegative coefficients = true) {B : ℕ}
    (m : Monomial B) :
    0 ≤ coefficients.getD (flatArrayMonomialKey m) 0 := by
  by_cases hm : flatArrayMonomialKey m ∈ coefficients
  · have hpoint :=
      (Std.HashMap.all_eq_true_iff_forall_mem_getElem.mp hcheck)
        (flatArrayMonomialKey m) hm
    have hvalue : 0 ≤ coefficients[flatArrayMonomialKey m]'hm := by
      simpa only [flatArrayCoeffMapNonnegative, decide_eq_true_eq] using hpoint
    have hget : coefficients[flatArrayMonomialKey m]'hm =
        coefficients.getD (flatArrayMonomialKey m) 0 :=
      Std.HashMap.getElem_eq_getD
    rw [hget] at hvalue
    exact hvalue
  · have hget := Std.HashMap.getD_eq_fallback
      (m := coefficients) (a := flatArrayMonomialKey m) (fallback := 0) hm
    rw [hget]

def flatCheckPolynomialArrayAggregate {B degree : ℕ}
    (g : GraphCertificate B) (t : ScalarTable B degree)
    (p : PolynomialCertificate B) : Bool :=
  decide (∀ k, 0 ≤ (p.terms k).weight) &&
    flatArrayCoeffMapNonnegative
      (flatArrayCoeffAggregateRemainder (coordinateCap B) threshold g t p)

theorem checkPolynomial_true_of_arrayAggregateCheck {B degree : ℕ}
    (g : GraphCertificate B) (t : ScalarTable B degree)
    (p : PolynomialCertificate B)
    (hagg : flatCheckPolynomialArrayAggregate g t p = true) :
    checkPolynomial g t p = true := by
  have hparts : (∀ k, 0 ≤ (p.terms k).weight) ∧
      flatArrayCoeffMapNonnegative
        (flatArrayCoeffAggregateRemainder (coordinateCap B) threshold g t p) = true := by
    simpa only [flatCheckPolynomialArrayAggregate, Bool.and_eq_true,
      decide_eq_true_eq] using hagg
  have hcoeffFlat : ∀ m,
      0 ≤ flatCoeffList
        (flatPolynomialRemainder (coordinateCap B) threshold g t p) m := by
    intro m
    have h := flatArrayCoeffMapNonnegative_getD
      (flatArrayCoeffAggregateRemainder (coordinateCap B) threshold g t p)
      hparts.2 m
    simpa only [flatArrayCoeffAggregateRemainder_getD] using h
  have hcoeffMv : ∀ d, 0 ≤ (flatToMv (flatPolynomialRemainder (coordinateCap B) threshold g t p)).coeff d := by
    intro d
    let m : Monomial B := Finsupp.equivFunOnFinite d
    have hm : expFinsupp m = d := by simp [m, expFinsupp]
    have hcoeff := flatToMv_coeff
      (flatPolynomialRemainder (coordinateCap B) threshold g t p) m
    rw [hm] at hcoeff
    rw [hcoeff]
    exact hcoeffFlat m
  have hsemantic := flatToMv_flatPolynomialRemainder
    (coordinateCap B) threshold g t p
  have hcoeffOriginal : ∀ d, 0 ≤ (lowerPolynomial g t -
        DiskCovering.N11.Lower.Energy.CappedPolynomial.nonnegativePart (coordinateCap B)
          (fun k => semanticPolynomialTerm (p.terms k)) -
        C threshold * DiskCovering.N11.Lower.Energy.CappedPolynomial.variableSum B ^ degree).coeff d := by
    intro d
    rw [← hsemantic]
    exact hcoeffMv d
  have hcheckCoeffs :=
    checkCoefficients_true_of_all_coeff_nonneg _ hcoeffOriginal
  unfold checkPolynomial DiskCovering.N11.Lower.Energy.CappedPolynomial.check
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hparts.1, hcheckCoeffs⟩

end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
