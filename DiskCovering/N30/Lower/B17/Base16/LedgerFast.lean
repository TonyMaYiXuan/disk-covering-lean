module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Base16.LedgerFast
open scoped BigOperators

/-- Flat slot count for `Fin nR ⊕ ((Fin nR × Fin nV) ⊕ (Fin nV × Fin nV))`. -/
def slotSize (nR nV : Nat) : Nat := nR + nR * nV + nV * nV

/-- Injective encoding of the ledger basis into `Fin (slotSize nR nV)`. -/
def encA {nR nV : Nat} : Fin nR ⊕ ((Fin nR × Fin nV) ⊕ (Fin nV × Fin nV)) → Fin (slotSize nR nV)
  | .inl i => ⟨i.val, by have := i.isLt; simp [slotSize]; omega⟩
  | .inr (.inl (i, x)) => ⟨nR + i.val * nV + x.val, by
      have hi := i.isLt; have hx := x.isLt
      have h1 : i.val * nV + x.val < nR * nV := by
        calc i.val * nV + x.val < i.val * nV + nV := by omega
          _ = (i.val + 1) * nV := by ring
          _ ≤ nR * nV := Nat.mul_le_mul_right nV hi
      simp [slotSize]; omega⟩
  | .inr (.inr (x, y)) => ⟨nR + nR * nV + x.val * nV + y.val, by
      have hx := x.isLt; have hy := y.isLt
      have h1 : x.val * nV + y.val < nV * nV := by
        calc x.val * nV + y.val < x.val * nV + nV := by omega
          _ = (x.val + 1) * nV := by ring
          _ ≤ nV * nV := Nat.mul_le_mul_right nV hx
      simp [slotSize]; omega⟩

private theorem pair_enc_inj {nV : Nat} {a₁ a₂ b₁ b₂ : Nat}
    (hb₁ : b₁ < nV) (hb₂ : b₂ < nV) (h : a₁ * nV + b₁ = a₂ * nV + b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hq : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (a₁ + 1) * nV ≤ a₂ * nV := Nat.mul_le_mul_right nV hlt
      have : a₁ * nV + b₁ < (a₁ + 1) * nV := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    · have : (a₂ + 1) * nV ≤ a₁ * nV := Nat.mul_le_mul_right nV hgt
      have : a₂ * nV + b₂ < (a₂ + 1) * nV := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
  subst hq
  exact ⟨rfl, by omega⟩

theorem encA_injective {nR nV : Nat} :
    Function.Injective (@encA nR nV) := by
  intro u v h
  have hv := congrArg Fin.val h
  cases u with
  | inl i =>
    cases v with
    | inl j => exact congrArg Sum.inl (Fin.ext hv)
    | inr w =>
      cases w with
      | inl p => dsimp only [encA] at hv; omega
      | inr p => dsimp only [encA] at hv; omega
  | inr w₁ =>
    cases v with
    | inl j =>
      cases w₁ with
      | inl p => dsimp only [encA] at hv; omega
      | inr p => dsimp only [encA] at hv; omega
    | inr w₂ =>
      cases w₁ with
      | inl p₁ =>
        cases w₂ with
        | inl p₂ =>
          dsimp only [encA] at hv
          have ⟨h1, h2⟩ := pair_enc_inj (a₁ := p₁.1.val) (a₂ := p₂.1.val) p₁.2.isLt p₂.2.isLt (by omega)
          exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext h1) (Fin.ext h2))
        | inr p₂ =>
          dsimp only [encA] at hv
          have hlt : p₁.1.val * nV + p₁.2.val < nR * nV := by
            calc p₁.1.val * nV + p₁.2.val < p₁.1.val * nV + nV := by omega
              _ = (p₁.1.val + 1) * nV := by ring
              _ ≤ nR * nV := Nat.mul_le_mul_right nV p₁.1.isLt
          omega
      | inr p₁ =>
        cases w₂ with
        | inl p₂ =>
          dsimp only [encA] at hv
          have hlt : p₂.1.val * nV + p₂.2.val < nR * nV := by
            calc p₂.1.val * nV + p₂.2.val < p₂.1.val * nV + nV := by omega
              _ = (p₂.1.val + 1) * nV := by ring
              _ ≤ nR * nV := Nat.mul_le_mul_right nV p₂.1.isLt
          omega
        | inr p₂ =>
          dsimp only [encA] at hv
          have ⟨h1, h2⟩ := pair_enc_inj (a₁ := p₁.1.val) (a₂ := p₂.1.val) p₁.2.isLt p₂.2.isLt (by omega)
          exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- Accumulate sparse integer basis weights into a flat array in one O(|terms|) pass. -/
def accum {α : Type*} (N : Nat) (enc : α → Fin N) (terms : List (α × Int)) : Array Int :=
  terms.foldl (fun arr p => arr.modify (enc p.1).val (· + p.2)) (Array.replicate N 0)

def accumNonneg {α : Type*} (N : Nat) (enc : α → Fin N) (terms : List (α × Int)) : Bool :=
  (accum N enc terms).all (fun v => decide (0 ≤ v))

private theorem accum_aux {α : Type*} [DecidableEq α] (N : Nat) (enc : α → Fin N)
    (hinj : Function.Injective enc) (terms : List (α × Int)) (init : Array Int) (hsz : init.size = N) :
    (terms.foldl (fun arr p => arr.modify (enc p.1).val (· + p.2)) init).size = N ∧
    ∀ u : α, (terms.foldl (fun arr p => arr.modify (enc p.1).val (· + p.2)) init).getD (enc u).val 0 =
      init.getD (enc u).val 0 + (terms.map fun p => if u = p.1 then p.2 else 0).sum := by
  induction terms generalizing init with
  | nil =>
    refine ⟨hsz, fun u => by simp⟩
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hsz' : (init.modify (enc p.1).val (· + p.2)).size = N := by simp [hsz]
    obtain ⟨h1, h2⟩ := ih (init.modify (enc p.1).val (· + p.2)) hsz'
    refine ⟨h1, fun u => ?_⟩
    rw [h2 u]
    have hu_lt : (enc u).val < init.size := by omega
    have hmod_lt : (enc u).val < (init.modify (enc p.1).val (· + p.2)).size := by simp [hu_lt]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hmod_lt, Option.getD_some,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu_lt, Option.getD_some, Array.getElem_modify]
    by_cases hup : u = p.1
    · subst hup
      simp only [ite_true]
      omega
    · have hne : (enc p.1).val ≠ (enc u).val := fun h => hup (hinj (Fin.ext h.symm))
      simp only [hne, hup, ite_false]
      omega

/-- Sparse term evaluation as a rational function on `α`. -/
def evalTerms {α : Type*} [DecidableEq α] (terms : List (α × Int)) (u : α) : ℚ :=
  (terms.map fun p => if u = p.1 then (p.2 : ℚ) else 0).sum

theorem evalTerms_nil {α : Type*} [DecidableEq α] (u : α) : evalTerms ([] : List (α × Int)) u = 0 := rfl

theorem evalTerms_cons {α : Type*} [DecidableEq α] (p : α × Int) (ps : List (α × Int)) (u : α) :
    evalTerms (p :: ps) u = (if u = p.1 then (p.2 : ℚ) else 0) + evalTerms ps u := by
  simp [evalTerms]

theorem evalTerms_append {α : Type*} [DecidableEq α] (l₁ l₂ : List (α × Int)) (u : α) :
    evalTerms (l₁ ++ l₂) u = evalTerms l₁ u + evalTerms l₂ u := by
  simp [evalTerms, List.map_append, List.sum_append]

theorem evalTerms_flatMap {α β : Type*} [DecidableEq α] (l : List β) (f : β → List (α × Int)) (u : α) :
    evalTerms (l.flatMap f) u = (l.map fun x => evalTerms (f x) u).sum := by
  induction l with
  | nil => simp [evalTerms]
  | cons x xs ih => simp [List.flatMap_cons, evalTerms_append, ih]

def ind {α : Type*} [DecidableEq α] (u a : α) : ℚ := if u = a then 1 else 0

theorem evalTerms_cons_ind {α : Type*} [DecidableEq α] (p : α × Int) (ps : List (α × Int)) (u : α) :
    evalTerms (p :: ps) u = (p.2 : ℚ) * ind u p.1 + evalTerms ps u := by
  simp only [evalTerms_cons, ind]
  split_ifs <;> ring

theorem evalTerms_finRange {α : Type*} [DecidableEq α] {n : Nat} (f : Fin n → List (α × Int)) (u : α) :
    evalTerms ((List.finRange n).flatMap f) u = ∑ i : Fin n, evalTerms (f i) u := by
  rw [evalTerms_flatMap]
  have h1 : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
  simp [Finset.sum, h1]

theorem evalTerms_map_finRange_ind {α : Type*} [DecidableEq α] {n : Nat} (f : Fin n → α × Int) (u : α) :
    evalTerms ((List.finRange n).map f) u = ∑ i : Fin n, ((f i).2 : ℚ) * ind u (f i).1 := by
  unfold evalTerms
  rw [List.map_map]
  have h1 : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
  simp only [Finset.sum, h1, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [ind]; split_ifs <;> ring

theorem evalTerms_nonneg_of_accum {α : Type*} [DecidableEq α] (N : Nat) (enc : α → Fin N)
    (hinj : Function.Injective enc) (terms : List (α × Int))
    (h : accumNonneg N enc terms = true) (u : α) :
    0 ≤ evalTerms terms u := by
  have ⟨hsz, hget⟩ := accum_aux N enc hinj terms (Array.replicate N 0) (by simp)
  have hu_lt : (enc u).val < (accum N enc terms).size := by unfold accum; rw [hsz]; exact (enc u).isLt
  have hall : ∀ (i : Nat) (hi : i < (accum N enc terms).size), decide (0 ≤ (accum N enc terms)[i]) = true := by
    have := Array.all_eq_true.mp h
    exact this
  have hge0 : (0 : Int) ≤ (accum N enc terms)[(enc u).val]'hu_lt := of_decide_eq_true (hall _ hu_lt)
  have hval : (accum N enc terms).getD (enc u).val 0 = (terms.map fun p => if u = p.1 then p.2 else 0).sum := by
    have h0 : (Array.replicate N (0 : Int)).getD (enc u).val 0 = 0 := by
      have hlt : (enc u).val < (Array.replicate N (0 : Int)).size := by simp [(enc u).isLt]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some, Array.getElem_replicate]
    simpa [accum, h0] using hget u
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu_lt, Option.getD_some] at hval
  have hint : (0 : Int) ≤ (terms.map fun p => if u = p.1 then p.2 else 0).sum := hval ▸ hge0
  have hcast : ∀ ts : List (α × Int), (((ts.map fun p => if u = p.1 then p.2 else 0).sum : Int) : ℚ) = evalTerms ts u := by
    intro ts
    unfold evalTerms
    induction ts with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
      split_ifs <;> simp
  rw [← hcast terms]
  exact_mod_cast hint

end DiskCovering.N30.Lower.B17.Base16.LedgerFast
