module

public import DiskCovering.N23.Lower.Candidate.ModalScalar
public import DiskCovering.N23.Lower.Candidate.ModalMatrices
meta import DiskCovering.N23.Lower.Candidate.ModalScalar
meta import DiskCovering.N23.Lower.Candidate.ModalMatrices

@[expose] public section

/-! The 28 scalar table slots are the elementary symmetric polynomials
of six entries from {-1,0,1}. The only auxiliary enumeration here is the
729 possible six-entry sign strings, independently of geometric graphs. -/
namespace DiskCovering.N23.Lower.Candidate.PolarCounts
open scoped BigOperators
open DiskCovering.N23.Lower.Candidate.ModalScalar

def sign (s : Fin 3) : ℤ := if s = 0 then -1 else if s = 1 then 0 else 1
def encode (s : ℤ) : Fin 3 := if s = -1 then 0 else if s = 0 then 1 else 2

theorem sign_encode (s : ℤ) (hs : s = -1 ∨ s = 0 ∨ s = 1) : sign (encode s) = s := by
  rcases hs with rfl | rfl | rfl <;> norm_num [encode,sign]

def positive (q : Fin 6 → Fin 3) : ℕ :=
  (((List.ofFn (fun i => sign (q i)) : List ℤ) : Multiset ℤ).filter (fun s => s = 1)).card
def negative (q : Fin 6 → Fin 3) : ℕ :=
  (((List.ofFn (fun i => sign (q i)) : List ℤ) : Multiset ℤ).filter (fun s => s = -1)).card

def basis (q : Fin 6 → Fin 3) (k : Fin 7) : ℚ :=
  (∑ s ∈ (Finset.univ : Finset (Fin 6)).powersetCard k.val,
    ∏ j ∈ s, (sign (q j) : ℚ))/(Nat.choose 6 k.val : ℚ)

theorem basis_check : ∀ q : Fin 6 → Fin 3, ∀ k : Fin 7,
    basis q k = elementary (positive q) (negative q) k := by native_decide

theorem counts_check : ∀ q : Fin 6 → Fin 3, positive q+negative q ≤ 6 := by native_decide

private theorem card_filter_map {α β : Type*} (s : Multiset α) (f : α → β)
    (p : β → Prop) [DecidablePred p] [DecidablePred (fun a => p (f a))] :
    ((s.map f).filter p).card = (s.filter (fun a => p (f a))).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases hp : p (f a) <;> simp [hp,ih]

def pos {I : Type*} [Fintype I] [DecidableEq I]
    (code : I → ℤ) (t : Fin 6 → I) : ℕ :=
  ((Energy.Simplex.SimplexBernstein.tupleSimplexIndex t).1.val.filter (fun i => code i = 1)).card
def neg {I : Type*} [Fintype I] [DecidableEq I]
    (code : I → ℤ) (t : Fin 6 → I) : ℕ :=
  ((Energy.Simplex.SimplexBernstein.tupleSimplexIndex t).1.val.filter (fun i => code i = -1)).card

private theorem counts_encode {I : Type*} [Fintype I] [DecidableEq I]
    (code : I → ℤ) (hcode : ∀ i, code i = -1 ∨ code i = 0 ∨ code i = 1)
    (t : Fin 6 → I) :
    positive (fun j => encode (code (t j))) = pos code t ∧
    negative (fun j => encode (code (t j))) = neg code t := by
  have he : (fun j : Fin 6 => sign (encode (code (t j)))) = fun j => code (t j) := by
    funext j
    exact sign_encode _ (hcode _)
  have hm : ((List.ofFn (fun j : Fin 6 => code (t j)) : List ℤ) : Multiset ℤ) =
      (((List.ofFn t : List I) : Multiset I).map code) := by
    simp
  constructor
  · unfold positive pos
    rw [he,hm,card_filter_map]
    rfl
  · unfold negative neg
    rw [he,hm,card_filter_map]
    rfl

theorem counts_bound {I : Type*} [Fintype I] [DecidableEq I]
    (code : I → ℤ) (hcode : ∀ i, code i = -1 ∨ code i = 0 ∨ code i = 1)
    (t : Fin 6 → I) : pos code t+neg code t ≤ 6 := by
  have h := counts_check (fun j => encode (code (t j)))
  rw [(counts_encode code hcode t).1,(counts_encode code hcode t).2] at h
  exact h

/-- The integer count table is bound to the actual six-fold polarization,
including repeated vertices and zero vertex codes. -/
theorem polar_eq {I : Type*} [Fintype I] [DecidableEq I]
    (code : I → ℤ) (hcode : ∀ i, code i = -1 ∨ code i = 0 ∨ code i = 1)
    (a : Fin 7 → ℝ) (t : Fin 6 → I) :
    Energy.Simplex.QuarticSimplex.polar (fun i => (code i : ℝ)) a t =
      ∑ k, a k*(elementary (pos code t) (neg code t) k : ℝ) := by
  let q : Fin 6 → Fin 3 := fun j => encode (code (t j))
  have hcounts := counts_encode code hcode t
  have he (j : Fin 6) : sign (q j) = code (t j) := sign_encode _ (hcode _)
  have hb (k : Fin 7) :
      (∑ s ∈ (Finset.univ : Finset (Fin 6)).powersetCard k.val,
        ∏ j ∈ s, (code (t j) : ℝ))/(Nat.choose 6 k.val : ℝ) =
          (elementary (pos code t) (neg code t) k : ℝ) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (basis_check q k)
    simp only [basis, Rat.cast_div, Rat.cast_sum, Rat.cast_prod,
      Rat.cast_intCast, Rat.cast_natCast, he] at h
    simpa only [q,hcounts.1,hcounts.2] using h
  unfold Energy.Simplex.QuarticSimplex.polar
  apply Finset.sum_congr rfl
  intro k _
  rw [show a k/(Nat.choose 6 k.val : ℝ)*
      (∑ s ∈ (Finset.univ : Finset (Fin 6)).powersetCard k.val,
        Energy.Simplex.QuarticSimplex.monomial (fun i => (code i : ℝ)) s t) =
      a k*((∑ s ∈ (Finset.univ : Finset (Fin 6)).powersetCard k.val,
        ∏ j ∈ s, (code (t j) : ℝ))/(Nat.choose 6 k.val : ℝ)) by
      unfold Energy.Simplex.QuarticSimplex.monomial
      ring, hb]

theorem chebyshev_polar_eq {I : Type*} [Fintype I] [DecidableEq I]
    (code : I → ℤ) (hcode : ∀ i, code i = -1 ∨ code i = 0 ∨ code i = 1)
    (c R : ℝ) (t : Fin 6 → I) :
    DiskCovering.N23.Lower.Candidate.Chebyshev.polar (fun i => (code i : ℝ)) c R t =
      Real.cos c*(∑ k, DiskCovering.N23.Lower.Candidate.Chebyshev.cosPower R k*
        (elementary (pos code t) (neg code t) k : ℝ))-
      Real.sin c*(∑ k, DiskCovering.N23.Lower.Candidate.Chebyshev.sinPower R k*
        (elementary (pos code t) (neg code t) k : ℝ)) := by
  rw [DiskCovering.N23.Lower.Candidate.Chebyshev.polar,polar_eq code hcode]
  simp only [DiskCovering.N23.Lower.Candidate.Chebyshev.coefficient, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring

end DiskCovering.N23.Lower.Candidate.PolarCounts
