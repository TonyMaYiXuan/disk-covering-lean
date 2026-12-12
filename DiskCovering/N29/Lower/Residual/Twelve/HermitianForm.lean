module

public import DiskCovering.N29.Lower.Residual.Twelve.AreaForm
public import DiskCovering.Energy.Schur.HermitianSchur
meta import DiskCovering.Energy.Schur.HermitianSchur

public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Geometry.Basic (cross dot sqNorm)

open DiskCovering.Exact

def hermitianTerm {n : ℕ} (item : ℚ × Atom n) : Energy.Schur.Exact.HermitianSchur.Terms n :=
  let (q, a) := item
  match a with
  | .sq i j => [(q, .rod i j)]
  | .scalar i j => [(q/2, .norm i), (q/2, .norm j), (-q/2, .rod i j)]
  | .determinant i j => [(q, .cross i j)]

def hermitianTerms {n : ℕ} (L : Terms n) : Energy.Schur.Exact.HermitianSchur.Terms n :=
  L.flatMap hermitianTerm

def checkHermitian {n : ℕ} (L : Terms n) : Bool :=
  Energy.Schur.Exact.HermitianSchur.check (hermitianTerms L)

def checkReindexed {n : ℕ} (e : Equiv.Perm (Fin n)) (L : Terms n) : Bool :=
  checkHermitian (lift e L)

/-- Eliminate one three-legged witness in closed form. -/
def starTerms {n : ℕ} (site : Fin 3 → Fin n) (fee : Fin 3 → ℚ) : Terms n :=
  let total := fee 0 + fee 1 + fee 2
  [(fee 0 * fee 1 / total, .sq (site 0) (site 1)),
   (fee 0 * fee 2 / total, .sq (site 0) (site 2)),
   (fee 1 * fee 2 / total, .sq (site 1) (site 2))]

noncomputable section

private theorem weightedStar (a b c : ℝ) (x y z w : Point)
    (positive : 0 < a+b+c) :
    a*b/(a+b+c)*sqDist x y + a*c/(a+b+c)*sqDist x z +
      b*c/(a+b+c)*sqDist y z ≤ a*sqDist x w + b*sqDist y w + c*sqDist z w := by
  let u := a*(x.1-w.1)+b*(y.1-w.1)+c*(z.1-w.1)
  let v := a*(x.2-w.2)+b*(y.2-w.2)+c*(z.2-w.2)
  have identity :
      (a+b+c)*(a*sqDist x w+b*sqDist y w+c*sqDist z w) -
        (a*b*sqDist x y+a*c*sqDist x z+b*c*sqDist y z) = u^2+v^2 := by
    simp only [sqDist,u,v]
    ring
  have nonzero := ne_of_gt positive
  apply (mul_le_mul_iff_right₀ positive).mp
  have scale :
      (a+b+c)*(a*b/(a+b+c)*sqDist x y + a*c/(a+b+c)*sqDist x z +
        b*c/(a+b+c)*sqDist y z) =
          a*b*sqDist x y+a*c*sqDist x z+b*c*sqDist y z := by
    field_simp
  rw [scale]
  linarith only [identity, sq_nonneg u, sq_nonneg v]

theorem starTerms_le {n : ℕ} (site : Fin 3 → Fin n) (fee : Fin 3 → ℚ)
    (positive : 0 < fee 0 + fee 1 + fee 2) (z : Fin n → Point) (w : Point) :
    value z (starTerms site fee) ≤ ∑ i, (fee i:ℝ)*sqDist (z (site i)) w := by
  have hp : 0 < (fee 0:ℝ) + (fee 1:ℝ) + (fee 2:ℝ) := by exact_mod_cast positive
  simpa only [starTerms, value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.cast_div, Rat.cast_mul, Rat.cast_add, Atom.value, Fin.sum_univ_three, add_zero, add_assoc]
    using weightedStar _ _ _ (z (site 0)) (z (site 1)) (z (site 2)) w hp

private theorem hermitianEval_append {n : ℕ} (z : Fin n → Point)
    (a b : Energy.Schur.Exact.HermitianSchur.Terms n) :
    Energy.Schur.Exact.HermitianSchur.eval z (a++b) = Energy.Schur.Exact.HermitianSchur.eval z a + Energy.Schur.Exact.HermitianSchur.eval z b := by
  induction a with
  | nil => simp [Energy.Schur.Exact.HermitianSchur.eval]
  | cons x xs ih => rcases x with ⟨q,t⟩; simp only [List.cons_append, Energy.Schur.Exact.HermitianSchur.eval, ih, add_assoc]

theorem hermitianTerms_value {n : ℕ} (z : Fin n → Point) (L : Terms n) :
    Energy.Schur.Exact.HermitianSchur.eval z (hermitianTerms L) = value z L := by
  induction L with
  | nil => rfl
  | cons item rest ih =>
    rw [hermitianTerms, List.flatMap_cons, hermitianEval_append]
    change Energy.Schur.Exact.HermitianSchur.eval z (hermitianTerm item) + Energy.Schur.Exact.HermitianSchur.eval z (hermitianTerms rest) =
      (item.1 : ℝ) * item.2.value z + value z rest
    rw [ih]
    congr 1
    rcases item with ⟨q,a⟩
    cases a with
    | sq i j => simp [hermitianTerm, Energy.Schur.Exact.HermitianSchur.eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, Atom.value]
    | determinant i j => simp [hermitianTerm, Energy.Schur.Exact.HermitianSchur.eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, Atom.value]
    | scalar i j =>
      simp [hermitianTerm, Energy.Schur.Exact.HermitianSchur.eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, Atom.value, sqNorm, sqDist, dot]
      ring

theorem checkHermitian_sound {n : ℕ} {L : Terms n} (ok : checkHermitian L = true)
    (z : Fin n → Point) : 0 ≤ value z L := by
  rw [← hermitianTerms_value]
  exact Energy.Schur.Exact.HermitianSchur.check_sound _ ok z

theorem checkReindexed_sound {n : ℕ} {e : Equiv.Perm (Fin n)} {L : Terms n}
    (ok : checkReindexed e L = true) (z : Fin n → Point) : 0 ≤ value z L := by
  have valueAfter := checkHermitian_sound (L := lift e L) ok (z ∘ e.symm)
  simpa only [eval_lift, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using valueAfter

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
