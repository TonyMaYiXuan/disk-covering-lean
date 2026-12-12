module

public import DiskCovering.N11.Lower.Residual.Compressed.Schema

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11

open scoped BigOperators
open MvPolynomial

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A computable product in the flat polynomial representation. -/
def flatProduct {B n : ℕ} (f : Fin n → FlatPoly B) : FlatPoly B :=
  (List.ofFn f).foldr flatMul (flatConst 1)

/-- Symmetry-aware square: one diagonal and one doubled off-diagonal term per
unordered pair, instead of materializing both orders of every product. -/
def flatSquare {B : ℕ} : FlatPoly B → FlatPoly B
  | [] => []
  | (m, c) :: rest =>
      [(monomialAdd m m, c * c)] ++
        (flatScale 2 (flatMul [(m, c)] rest) ++ flatSquare rest)

@[simp] theorem flatToMv_singleton {B : ℕ} (m : Monomial B) (c : ℚ) :
    flatToMv [(m, c)] = MvPolynomial.monomial (expFinsupp m) c := by
  simp [flatToMv]

theorem flatToMv_flatSquare {B : ℕ} (p : FlatPoly B) :
    flatToMv (flatSquare p) = (flatToMv p) ^ 2 := by
  induction p with
  | nil => simp [flatSquare, flatToMv]
  | cons term rest ih =>
      rcases term with ⟨m, c⟩
      have hdiag :
          flatToMv [(monomialAdd m m, c * c)] =
            MvPolynomial.monomial (expFinsupp m) c *
              MvPolynomial.monomial (expFinsupp m) c := by
        rw [flatToMv_singleton, expFinsupp_monomialAdd,
          ← MvPolynomial.monomial_mul_monomial]
      have hdiag' :
          MvPolynomial.monomial (expFinsupp (monomialAdd m m)) (c * c) =
            MvPolynomial.monomial (expFinsupp m) c *
              MvPolynomial.monomial (expFinsupp m) c := by
        simpa only [flatToMv_singleton] using hdiag
      rw [flatSquare, flatToMv_append, flatToMv_append,
        flatToMv_scale, flatToMv_mul, ih]
      have hcons : flatToMv ((m, c) :: rest) =
          MvPolynomial.monomial (expFinsupp m) c + flatToMv rest := by
        rw [show (m, c) :: rest = [(m, c)] ++ rest by rfl,
          flatToMv_append, flatToMv_singleton]
      simp only [flatToMv_singleton]
      rw [hdiag', hcons]
      have htwo : (C (2 : ℚ) : MvPolynomial (Fin B) ℚ) = 2 := by
        exact map_ofNat (MvPolynomial.C) 2
      rw [htwo]
      ring

private theorem listOfFnFoldrSum {α : Type*} [AddCommMonoid α] (n : ℕ) :
    ∀ f : Fin n → α,
      (List.ofFn f).foldr (fun x acc => x + acc) 0 = ∑ i, f i := by
  induction n with
  | zero => intro f; simp
  | succ n ih =>
      intro f
      rw [List.ofFn_succ, List.foldr_cons, Fin.sum_univ_succ]
      exact congrArg (fun x => f 0 + x) (ih (fun i => f i.succ))

private theorem listOfFnFoldrSumAdd {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : Fin n → α) (init : α) :
    (List.ofFn f).foldr (fun x acc => x + acc) init = (∑ i, f i) + init := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.foldr_cons, Fin.sum_univ_succ, ih]
      simp [add_assoc]

private theorem listOfFnFoldrMapSumAdd {α β : Type*} [AddCommMonoid β]
    (n : ℕ) (f : Fin n → α) (g : α → β) (init : β) :
    (List.ofFn f).foldr (fun x acc => g x + acc) init =
      (∑ i, g (f i)) + init := by
  calc
    (List.ofFn f).foldr (fun x acc => g x + acc) init =
        ((List.ofFn f).map g).foldr (fun x acc => x + acc) init :=
          (List.foldr_map).symm
    _ = (List.ofFn (fun i => g (f i))).foldr (fun x acc => x + acc) init := by
          rw [← List.ofFn_comp' f g]
    _ = (∑ i, g (f i)) + init := listOfFnFoldrSumAdd n (fun i => g (f i)) init

private theorem flatToMv_flatten {B : ℕ} (ps : List (FlatPoly B)) :
    flatToMv ps.flatten = ps.foldr (fun p acc => flatToMv p + acc) 0 := by
  induction ps with
  | nil => simp [flatToMv]
  | cons p ps ih =>
      simp only [List.flatten_cons, flatToMv_append, ih, List.foldr_cons]

theorem flatToMv_flatSum {B n : ℕ} (f : Fin n → FlatPoly B) :
    flatToMv (flatSum f) = ∑ i, flatToMv (f i) := by
  unfold flatSum
  rw [flatToMv_flatten]
  calc
    (List.ofFn f).foldr (fun p acc => flatToMv p + acc) 0 =
        (List.ofFn (fun i => flatToMv (f i))).foldr (fun x acc => x + acc) 0 := by
          rw [List.ofFn_comp' f flatToMv, List.foldr_map]
    _ = ∑ i, flatToMv (f i) := listOfFnFoldrSum n (fun i => flatToMv (f i))

theorem flatToMv_flatMap {α : Type*} {B : ℕ} (xs : List α)
    (f : α → FlatPoly B) :
    flatToMv (xs.flatMap f) = xs.foldr (fun x acc => flatToMv (f x) + acc) 0 := by
  change flatToMv ((xs.map f).flatten) = _
  rw [flatToMv_flatten, List.foldr_map]

theorem flatToMv_flatProduct {B n : ℕ} (f : Fin n → FlatPoly B) :
    flatToMv (flatProduct f) = ∏ i, flatToMv (f i) := by
  induction n with
  | zero =>
      simp [flatProduct, flatToMv_const]
  | succ n ih =>
      rw [flatProduct, List.ofFn_succ, List.foldr_cons, flatToMv_mul]
      change flatToMv (f 0) * flatToMv (flatProduct (fun i : Fin n => f i.succ)) = _
      rw [ih (fun i => f i.succ), Fin.prod_univ_succ]

def flatVariableSum (B : ℕ) : FlatPoly B :=
  flatSum (fun i : Fin B => flatVar i)

theorem flatToMv_flatVariableSum (B : ℕ) :
    flatToMv (flatVariableSum B) = DiskCovering.N11.Lower.Energy.CappedPolynomial.variableSum B := by
  rw [flatVariableSum, flatToMv_flatSum]
  simp [DiskCovering.N11.Lower.Energy.CappedPolynomial.variableSum, flatToMv_var]

def flatLocalizer {B : ℕ} (a : ℚ) : Option (Fin B × Fin B) → FlatPoly B
  | none => flatConst 1
  | some (i, j) =>
      flatMul (flatVar i)
        (flatSub (flatScale a (flatVariableSum B)) (flatVar j))

theorem flatToMv_flatLocalizer {B : ℕ} (a : ℚ)
    (choice : Option (Fin B × Fin B)) :
    flatToMv (flatLocalizer a choice) = DiskCovering.N11.Lower.Energy.CappedPolynomial.localizer a choice := by
  cases choice with
  | none =>
      simp [flatLocalizer, DiskCovering.N11.Lower.Energy.CappedPolynomial.localizer, flatToMv_const]
  | some ij =>
      rcases ij with ⟨i, j⟩
      simp [flatLocalizer, DiskCovering.N11.Lower.Energy.CappedPolynomial.localizer, flatToMv_mul,
        flatToMv_var, flatToMv_sub, flatToMv_scale, flatToMv_flatVariableSum]

def tupleList (B : ℕ) : (degree : ℕ) → List (Fin degree → Fin B)
  | 0 => [Fin.elim0]
  | degree + 1 =>
      (List.ofFn (fun i : Fin B => i)).flatMap fun head =>
        (tupleList B degree).map (Fin.cons head)

private theorem tupleListFoldrAdd {B degree : ℕ}
    (f : (Fin degree → Fin B) → DiskCovering.N11.Lower.Energy.CappedPolynomial.Poly B)
    (init : DiskCovering.N11.Lower.Energy.CappedPolynomial.Poly B) :
    (tupleList B degree).foldr (fun β acc => f β + acc) init =
      (∑ β, f β) + init := by
  induction degree generalizing init with
  | zero =>
      have hzero : (Fin.elim0 : Fin 0 → Fin B) = default := Subsingleton.elim _ _
      simp [tupleList, hzero]
  | succ degree ih =>
      rw [tupleList, List.foldr_flatMap]
      simp_rw [List.foldr_map]
      simp_rw [ih]
      rw [listOfFnFoldrMapSumAdd B (fun i : Fin B => i)
        (fun head => ∑ tail : Fin degree → Fin B, f (Fin.cons head tail)) init]
      have hprod :
          (∑ z : Fin B × (Fin degree → Fin B), f (Fin.cons z.1 z.2)) =
            ∑ head : Fin B, ∑ tail : Fin degree → Fin B, f (Fin.cons head tail) := by
        simpa using (Finset.sum_product
          (s := (Finset.univ : Finset (Fin B)))
          (t := (Finset.univ : Finset (Fin degree → Fin B)))
          (f := fun z : Fin B × (Fin degree → Fin B) => f (Fin.cons z.1 z.2)))
      have hEquiv :
          (∑ z : Fin B × (Fin degree → Fin B), f (Fin.cons z.1 z.2)) =
            ∑ β : Fin (degree + 1) → Fin B, f β := by
        simpa [Fin.consEquiv] using
          (Equiv.sum_comp
            (Fin.consEquiv (fun _ : Fin (degree + 1) => Fin B)) f)
      rw [← hprod, hEquiv]

private theorem tupleListFoldr {B degree : ℕ}
    (f : (Fin degree → Fin B) → DiskCovering.N11.Lower.Energy.CappedPolynomial.Poly B) :
    (tupleList B degree).foldr (fun β acc => f β + acc) 0 = ∑ β, f β := by
  simpa using tupleListFoldrAdd (B := B) (degree := degree) f 0

def flatLowerPolynomial {B degree : ℕ} (g : GraphCertificate B)
    (t : ScalarTable B degree) : FlatPoly B :=
  (tupleList B degree).flatMap fun β =>
    flatScale (tupleCoefficient g t β)
      (flatProduct (fun k : Fin degree => flatVar (β k)))

theorem flatToMv_flatLowerPolynomial {B degree : ℕ} (g : GraphCertificate B)
    (t : ScalarTable B degree) :
    flatToMv (flatLowerPolynomial g t) = lowerPolynomial g t := by
  unfold flatLowerPolynomial lowerPolynomial
  rw [flatToMv_flatMap]
  simp only [flatToMv_scale, flatToMv_flatProduct, flatToMv_var]
  exact tupleListFoldr (B := B) (degree := degree)
    (fun β => C (tupleCoefficient g t β) * ∏ k, X (β k))

def flatNonnegativePart {B m : ℕ} (a : ℚ)
    (terms : Fin m → PolynomialTerm B) : FlatPoly B :=
  flatSum (fun k =>
    flatScale (terms k).weight
      (flatMul (flatSquare (terms k).factor)
        (flatLocalizer a (terms k).cap)))

theorem flatToMv_flatNonnegativePart {B m : ℕ} (a : ℚ)
    (terms : Fin m → PolynomialTerm B) :
    flatToMv (flatNonnegativePart a terms) =
      DiskCovering.N11.Lower.Energy.CappedPolynomial.nonnegativePart a
        (fun k => semanticPolynomialTerm (terms k)) := by
  rw [flatNonnegativePart, flatToMv_flatSum]
  unfold DiskCovering.N11.Lower.Energy.CappedPolynomial.nonnegativePart
  apply Finset.sum_congr rfl
  intro k hk
  simp [flatToMv_scale, flatToMv_mul, flatToMv_flatSquare,
    flatToMv_flatLocalizer, semanticPolynomialTerm, mul_assoc]

def flatPolynomialRemainder {B degree : ℕ} (a τ : ℚ)
    (g : GraphCertificate B) (t : ScalarTable B degree)
    (p : PolynomialCertificate B) : FlatPoly B :=
  flatSub
    (flatSub (flatLowerPolynomial g t) (flatNonnegativePart a p.terms))
    (flatScale τ (flatPow (flatVariableSum B) degree))

abbrev FlatCoeffMap := Std.HashMap (List ℕ) ℚ

def flatCoeffInsert (acc : FlatCoeffMap) (term : List ℕ × ℚ) : FlatCoeffMap :=
  let key := term.1
  acc.insert key (acc.getD key 0 + term.2)

def flatCoeffAggregateInto {B : ℕ} (acc : FlatCoeffMap) : FlatPoly B → FlatCoeffMap
  | [] => acc
  | term :: rest =>
      flatCoeffAggregateInto (flatCoeffInsert acc (monomialKey term.1, term.2)) rest

private theorem flatCoeffAggregateInto_getD {B : ℕ} (acc : FlatCoeffMap)
    (p : FlatPoly B) (m : Monomial B) :
    (flatCoeffAggregateInto acc p).getD (monomialKey m) 0 =
      acc.getD (monomialKey m) 0 + flatCoeffList p m := by
  induction p generalizing acc with
  | nil => simp [flatCoeffAggregateInto, flatCoeffList]
  | cons term rest ih =>
      rcases term with ⟨e, c⟩
      simp only [flatCoeffAggregateInto]
      rw [ih]
      by_cases he : e = m
      · subst m
        simp [flatCoeffInsert, flatCoeffList, Std.HashMap.getD_insert_self, add_assoc]
      · have hkey : monomialKey e ≠ monomialKey m := by
          intro h
          exact he (monomialKey_injective h)
        have hbeq : (monomialKey e == monomialKey m) = false := by simp [hkey]
        rw [flatCoeffInsert, Std.HashMap.getD_insert, hbeq]
        simp [flatCoeffList, he]

private theorem flatCoeffList_append {B : ℕ} (p q : FlatPoly B) (m : Monomial B) :
    flatCoeffList (p ++ q) m = flatCoeffList p m + flatCoeffList q m := by
  unfold flatCoeffList
  rw [List.foldr_append]
  induction p generalizing q with
  | nil => simp
  | cons term rest ih =>
      rcases term with ⟨e, c⟩
      simp only [List.foldr_cons]
      by_cases he : e = m
      · simp only [ite_eq_left he]
        rw [ih]
        simp [add_assoc]
      · simp only [ite_eq_right he]
        rw [ih]

theorem flatCoeffList_neg {B : ℕ} (p : FlatPoly B) (m : Monomial B) :
    flatCoeffList (flatNeg p) m = -flatCoeffList p m := by
  unfold flatCoeffList flatNeg
  rw [List.foldr_map]
  induction p with
  | nil => simp
  | cons term rest ih =>
      rcases term with ⟨e, c⟩
      by_cases he : e = m <;> simp [he, ih]
      ring

theorem flatCoeffList_scale {B : ℕ} (q : ℚ) (p : FlatPoly B)
    (m : Monomial B) :
    flatCoeffList (flatScale q p) m = q * flatCoeffList p m := by
  unfold flatCoeffList flatScale
  rw [List.foldr_map]
  induction p with
  | nil => simp
  | cons term rest ih =>
      rcases term with ⟨e, c⟩
      by_cases he : e = m <;> simp [he, ih, mul_add]

private theorem flatCoeffList_flatten {B : ℕ} (ps : List (FlatPoly B))
    (m : Monomial B) :
    flatCoeffList ps.flatten m = ps.foldr (fun p acc => flatCoeffList p m + acc) 0 := by
  induction ps with
  | nil => simp [flatCoeffList]
  | cons p ps ih =>
      simp only [List.flatten_cons]
      rw [flatCoeffList_append, ih]
      simp only [List.foldr_cons]

theorem flatCoeffList_flatSum {B n : ℕ} (f : Fin n → FlatPoly B)
    (m : Monomial B) :
    flatCoeffList (flatSum f) m = ∑ i, flatCoeffList (f i) m := by
  unfold flatSum
  rw [flatCoeffList_flatten]
  calc
    (List.ofFn f).foldr (fun p acc => flatCoeffList p m + acc) 0 =
        (List.ofFn (fun i => flatCoeffList (f i) m)).foldr (fun x acc => x + acc) 0 := by
          rw [List.ofFn_comp' f (fun p => flatCoeffList p m), List.foldr_map]
    _ = ∑ i, flatCoeffList (f i) m :=
      listOfFnFoldrSum n (fun i => flatCoeffList (f i) m)

theorem flatCoeffList_eq_of_flatToMv_eq {B : ℕ}
    {p q : FlatPoly B} (m : Monomial B) (h : flatToMv p = flatToMv q) :
    flatCoeffList p m = flatCoeffList q m := by
  have hc := congrArg
    (fun z : MvPolynomial (Fin B) ℚ => z.coeff (expFinsupp m)) h
  simpa only [flatToMv_coeff] using hc

theorem flatCoeffList_squareTerm {B : ℕ} (w : ℚ)
    (p q : FlatPoly B) (m : Monomial B) :
    flatCoeffList (flatScale w (flatMul (flatSquare p) q)) m =
      flatCoeffList (flatScale w (flatMul (flatPow p 2) q)) m := by
  apply flatCoeffList_eq_of_flatToMv_eq
  simp only [flatToMv_scale, flatToMv_mul, flatToMv_flatSquare,
    flatToMv_pow]

theorem flatCoeffList_sub {B : ℕ} (p q : FlatPoly B) (m : Monomial B) :
    flatCoeffList (flatSub p q) m = flatCoeffList p m - flatCoeffList q m := by
  change flatCoeffList (p ++ flatNeg q) m = _
  rw [flatCoeffList_append, flatCoeffList_neg]
  simp [sub_eq_add_neg]

def flatNegativeTermPolynomial {B : ℕ} (a : ℚ) (term : PolynomialTerm B) : FlatPoly B :=
  flatNeg (flatScale term.weight
    (flatMul (flatSquare term.factor) (flatLocalizer a term.cap)))

def flatCoeffAggregateSOS {B m : ℕ} (a : ℚ)
    (terms : Fin m → PolynomialTerm B) (acc : FlatCoeffMap) : FlatCoeffMap :=
  (List.ofFn terms).foldr
    (fun term map => flatCoeffAggregateInto map (flatNegativeTermPolynomial a term)) acc

private theorem flatCoeffAggregateSOS_getD {B m : ℕ} (a : ℚ)
    (terms : Fin m → PolynomialTerm B) (acc : FlatCoeffMap) (mon : Monomial B) :
    (flatCoeffAggregateSOS a terms acc).getD (monomialKey mon) 0 =
      acc.getD (monomialKey mon) 0 +
        ∑ k, flatCoeffList (flatNegativeTermPolynomial a (terms k)) mon := by
  induction m generalizing acc with
  | zero => simp [flatCoeffAggregateSOS]
  | succ m ih =>
      unfold flatCoeffAggregateSOS
      rw [List.ofFn_succ, List.foldr_cons, flatCoeffAggregateInto_getD]
      change (flatCoeffAggregateSOS a (fun i : Fin m => terms i.succ) acc).getD
          (monomialKey mon) 0 +
          flatCoeffList (flatNegativeTermPolynomial a (terms 0)) mon = _
      rw [ih, Fin.sum_univ_succ]
      ring

def flatCoeffAggregateRemainder {B degree : ℕ} (a τ : ℚ)
    (g : GraphCertificate B) (t : ScalarTable B degree)
    (p : PolynomialCertificate B) : FlatCoeffMap :=
  let base := flatCoeffAggregateInto (∅ : FlatCoeffMap) (flatLowerPolynomial g t)
  let sos := flatCoeffAggregateSOS a p.terms base
  flatCoeffAggregateInto sos
    (flatNeg (flatScale τ (flatPow (flatVariableSum B) degree)))

theorem flatCoeffAggregateRemainder_getD {B degree : ℕ} (a τ : ℚ)
    (g : GraphCertificate B) (t : ScalarTable B degree)
    (p : PolynomialCertificate B) (m : Monomial B) :
    (flatCoeffAggregateRemainder a τ g t p).getD (monomialKey m) 0 =
      flatCoeffList (flatPolynomialRemainder a τ g t p) m := by
  unfold flatCoeffAggregateRemainder
  rw [flatCoeffAggregateInto_getD, flatCoeffAggregateSOS_getD,
    flatCoeffAggregateInto_getD]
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

def flatCoeffMapNonnegative (coefficients : FlatCoeffMap) : Bool :=
  coefficients.all (fun _ q => decide (0 ≤ q))

private theorem flatCoeffMapNonnegative_getD (coefficients : FlatCoeffMap)
    (hcheck : flatCoeffMapNonnegative coefficients = true) {B : ℕ}
    (m : Monomial B) : 0 ≤ coefficients.getD (monomialKey m) 0 := by
  by_cases hm : monomialKey m ∈ coefficients
  · have hpoint :=
      (Std.HashMap.all_eq_true_iff_forall_mem_getElem.mp hcheck) (monomialKey m) hm
    have hvalue : 0 ≤ coefficients[monomialKey m]'hm := by
      simpa only [flatCoeffMapNonnegative, decide_eq_true_eq] using hpoint
    have hget : coefficients[monomialKey m]'hm =
        coefficients.getD (monomialKey m) 0 := Std.HashMap.getElem_eq_getD
    rw [hget] at hvalue
    exact hvalue
  · have hget := Std.HashMap.getD_eq_fallback
      (m := coefficients) (a := monomialKey m) (fallback := 0) hm
    rw [hget]

def flatCheckPolynomialAggregate {B degree : ℕ} (g : GraphCertificate B)
    (t : ScalarTable B degree) (p : PolynomialCertificate B) : Bool :=
  decide (∀ k, 0 ≤ (p.terms k).weight) &&
    flatCoeffMapNonnegative
      (flatCoeffAggregateRemainder (coordinateCap B) threshold g t p)


theorem flatToMv_flatPolynomialRemainder {B degree : ℕ} (a τ : ℚ)
    (g : GraphCertificate B) (t : ScalarTable B degree)
    (p : PolynomialCertificate B) :
    flatToMv (flatPolynomialRemainder a τ g t p) =
      lowerPolynomial g t -
        DiskCovering.N11.Lower.Energy.CappedPolynomial.nonnegativePart a
          (fun k => semanticPolynomialTerm (p.terms k)) -
        C τ * DiskCovering.N11.Lower.Energy.CappedPolynomial.variableSum B ^ degree := by
  rw [flatPolynomialRemainder, flatToMv_sub, flatToMv_sub,
    flatToMv_flatLowerPolynomial, flatToMv_flatNonnegativePart,
    flatToMv_scale, flatToMv_pow, flatToMv_flatVariableSum]

/-- The pure finite checker used to evaluate one actual polynomial pattern. -/
def flatCheckPolynomial {B degree : ℕ} (g : GraphCertificate B)
    (t : ScalarTable B degree) (p : PolynomialCertificate B) : Bool :=
  decide (∀ k, 0 ≤ (p.terms k).weight) &&
    flatCheckCoefficients
      (flatPolynomialRemainder (coordinateCap B) threshold g t p)

theorem checkCoefficients_true_of_all_coeff_nonneg {B : ℕ}
    (p : DiskCovering.N11.Lower.Energy.CappedPolynomial.Poly B)
    (hcoeff : ∀ d, 0 ≤ p.coeff d) :
    DiskCovering.N11.Lower.Energy.CappedPolynomial.checkCoefficients p = true := by
  classical
  unfold DiskCovering.N11.Lower.Energy.CappedPolynomial.checkCoefficients
  have fold_true (s : Finset (Fin B →₀ ℕ))
      (hs : ∀ d ∈ s, 0 ≤ p.coeff d) :
      Finset.fold Bool.and true (fun d => decide (0 ≤ p.coeff d)) s = true := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.fold_insert (op := Bool.and) (b := true)
          (f := fun d => decide (0 ≤ p.coeff d)) ha]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hs a (Finset.mem_insert_self a s),
          ih (fun d hd => hs d (Finset.mem_insert_of_mem hd))⟩
  exact fold_true p.support (fun d hd => hcoeff d)

theorem checkPolynomial_true_of_aggregateCheck {B degree : ℕ}
    (g : GraphCertificate B) (t : ScalarTable B degree)
    (p : PolynomialCertificate B)
    (hagg : flatCheckPolynomialAggregate g t p = true) :
    checkPolynomial g t p = true := by
  have hparts : (∀ k, 0 ≤ (p.terms k).weight) ∧
      flatCoeffMapNonnegative
        (flatCoeffAggregateRemainder (coordinateCap B) threshold g t p) = true := by
    simpa only [flatCheckPolynomialAggregate, Bool.and_eq_true,
      decide_eq_true_eq] using hagg
  have hcoeffFlat : ∀ m,
      0 ≤ flatCoeffList (flatPolynomialRemainder (coordinateCap B) threshold g t p) m := by
    intro m
    have h := flatCoeffMapNonnegative_getD
      (flatCoeffAggregateRemainder (coordinateCap B) threshold g t p) hparts.2 m
    simpa only [flatCoeffAggregateRemainder_getD] using h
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
  have hcheckCoeffs := checkCoefficients_true_of_all_coeff_nonneg _ hcoeffOriginal
  unfold checkPolynomial DiskCovering.N11.Lower.Energy.CappedPolynomial.check
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hparts.1, hcheckCoeffs⟩

theorem checkPolynomial_true_of_flatCheck {B degree : ℕ}
    (g : GraphCertificate B) (t : ScalarTable B degree)
    (p : PolynomialCertificate B)
    (hflat : flatCheckPolynomial g t p = true) :
    checkPolynomial g t p = true := by
  have hparts :
      (∀ k, 0 ≤ (p.terms k).weight) ∧
        flatCheckCoefficients
          (flatPolynomialRemainder (coordinateCap B) threshold g t p) = true := by
    simpa only [flatCheckPolynomial, Bool.and_eq_true, decide_eq_true_eq] using hflat
  have hflatCoeffs := flatCheckCoefficients_sound
    (flatPolynomialRemainder (coordinateCap B) threshold g t p) hparts.2
  have hcoeff : ∀ d,
      0 ≤ (flatToMv (flatPolynomialRemainder (coordinateCap B) threshold g t p)).coeff d := by
    intro d
    let m : Monomial B := Finsupp.equivFunOnFinite d
    have hm : expFinsupp m = d := by simp [m, expFinsupp]
    have hd := hflatCoeffs m
    simpa only [hm] using hd
  have hsemantic := flatToMv_flatPolynomialRemainder
    (coordinateCap B) threshold g t p
  have hcoeffOriginal : ∀ d, 0 ≤ (lowerPolynomial g t -
        DiskCovering.N11.Lower.Energy.CappedPolynomial.nonnegativePart (coordinateCap B)
          (fun k => semanticPolynomialTerm (p.terms k)) -
        C threshold * DiskCovering.N11.Lower.Energy.CappedPolynomial.variableSum B ^ degree).coeff d := by
    intro d
    rw [← hsemantic]
    exact hcoeff d
  have hcheckCoeffs := checkCoefficients_true_of_all_coeff_nonneg _ hcoeffOriginal
  unfold checkPolynomial DiskCovering.N11.Lower.Energy.CappedPolynomial.check
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hparts.1, hcheckCoeffs⟩

end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
