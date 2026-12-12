module

public import DiskCovering.N29.Lower.B17.Unit22
public import DiskCovering.Energy.Schur.HermitianSchur

@[expose] public section

/-! Exact rod prices and the two physical cycle areas as one Hermitian form. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.PriceTerms
open Geometry.Basic (cross length length_sq sqNorm vsub)

open Energy.Schur.Exact.HermitianSchur
open scoped BigOperators

def node (j : Nat) : Fin 85 := ⟨84-j, by omega⟩
def coord (p : Nat → Point) (i : Fin 85) := p (84-i.val)
theorem at_node (p : Nat → Point) {j : Nat} (h : j<85) : coord p (node j)=p j := by
  change p (84 - (84 - j)) = p j
  congr 1
  omega

def feeTerms (es : List Price) : Terms 85 :=
  es.map fun e => ((2*e.weight : ℚ), Atom.rod (node e.start) (node e.stop))
def loopTerms (s : Nat) (a : ℚ) : Terms 85 :=
  List.ofFn fun i : Fin 17 =>
    (a, Atom.cross (node (s+i.val)) (node (s+(i.val+1)%17)))
def diagonalTerms (ds : List Int) : Terms 85 :=
  List.ofFn fun i : Fin 17 => ((2*(ds.getD i.val 0) : ℚ), Atom.norm (node i.val))

/-- Eliminate the witness stars before the two retained physical cycles. -/
def terms (es : List Price) (scale owner : Nat) (ds : List Int) : Terms 85 :=
  feeTerms es ++ loopTerms 0 (-(scale:ℚ)) ++ loopTerms 17 (owner:ℚ) ++ diagonalTerms ds

theorem eval_append (z : Fin 85 → Point) (xs ys : Terms 85) :
    eval z (xs++ys) = eval z xs + eval z ys := by
  induction xs with
  | nil => simp [eval]
  | cons x xs ih => rcases x with ⟨a,v⟩; simp [eval,ih,add_assoc]

theorem eval_list (z : Fin 85 → Point) (xs : Terms 85) :
    eval z xs = (xs.map (fun u => (u.1:ℝ)*u.2.eval z)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨a,v⟩; simp only [eval,List.map_cons,List.sum_cons,ih]

private theorem eval_fees (p : Nat → Point) (es : List Price)
    (valid : ∀ e∈es, e.start<85 ∧ e.stop<85) :
    eval (coord p) (feeTerms es)=2*energy p es := by
  induction es with
  | nil => simp [feeTerms,eval,energy]
  | cons e es ih =>
    obtain ⟨hu,hv⟩ := valid e (by simp)
    have tail := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    change ((2*e.weight:ℚ):ℝ)*sqDist (coord p (node e.start)) (coord p (node e.stop)) +
      eval (coord p) (feeTerms es) = _
    rw [at_node p hu,at_node p hv,tail]
    change _ = 2*((e.weight:ℝ)*length (vsub (p e.start) (p e.stop))^2+energy p es)
    rw [length_sq]
    push_cast
    simp only [sqDist,sqNorm,vsub]
    ring

private theorem eval_loop (p : Nat → Point) (s : Nat) (hs : s≤17) (a : ℚ) :
    eval (coord p) (loopTerms s a) = 2*(a:ℝ)*cycleArea p s := by
  rw [eval_list]
  simp only [loopTerms,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Energy.Schur.Exact.HermitianSchur.Atom.eval,
    cycleArea,Energy.Analytic.CircleAnchorArea.area]
  rw [show 2*(a:ℝ)*((1/2)*∑ i : Fin 17, cross (p (s+i.val)) (p (s+(i.val+1)%17))) =
      ∑ i : Fin 17, (a:ℝ)*cross (p (s+i.val)) (p (s+(i.val+1)%17)) by
    rw [←Finset.mul_sum]; ring]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  rw [at_node p (by omega : s+i.val<85),at_node p (by omega : s+(i.val+1)%17<85)]

private theorem eval_diag (p : Nat → Point) (u : ∀ i : Fin 17,sqNorm (p i.val)=1)
    (ds : List Int) (total : (∑ i : Fin 17, ds.getD i.val 0)=ds.sum) :
    eval (coord p) (diagonalTerms ds) = 2*(ds.sum:ℝ) := by
  rw [eval_list]
  simp only [diagonalTerms,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Energy.Schur.Exact.HermitianSchur.Atom.eval]
  calc
    _ = ∑ i : Fin 17, 2*((ds.getD i.val 0):ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [at_node p (by have hi := i.isLt; omega : i.val<85),u i,mul_one]
      push_cast; rfl
    _ = 2*(ds.sum:ℝ) := by rw [←Finset.mul_sum,←total]; push_cast; rfl

theorem eval_terms (es : List Price) (scale owner : Nat) (ds : List Int)
    (valid : ∀ e∈es, e.start<85 ∧ e.stop<85)
    (total : (∑ i : Fin 17, ds.getD i.val 0)=ds.sum)
    (p : Nat → Point) (u : ∀ i : Fin 17, sqNorm (p i.val)=1) :
    eval (coord p) (terms es scale owner ds) =
      2*energy p es - 2*(scale:ℝ)*cycleArea p 0 +
        2*(owner:ℝ)*cycleArea p 17 + 2*(ds.sum:ℝ) := by
  simp only [terms, eval_append, eval_fees p es valid, eval_loop p 0 (by decide : 0≤17),
    eval_loop p 17 (le_refl 17), eval_diag p u ds total]
  push_cast
  ring

theorem lower {es : List Price} {scale owner : Nat} {ds : List Int}
    (valid : ∀ e∈es, e.start<85 ∧ e.stop<85)
    (total : (∑ i : Fin 17, ds.getD i.val 0)=ds.sum)
    (ck : check (terms es scale owner ds)=true)
    (p : Nat → Point) (u : ∀ i : Fin 17, sqNorm (p i.val)=1) :
    (scale:ℝ)*cycleArea p 0 ≤ energy p es + (owner:ℝ)*cycleArea p 17 + (ds.sum:ℝ) := by
  have pos := check_sound _ ck (coord p)
  rw [eval_terms es scale owner ds valid total p u] at pos
  linarith only [pos]

end DiskCovering.N29.Lower.B17.B17Unit22.PriceTerms
