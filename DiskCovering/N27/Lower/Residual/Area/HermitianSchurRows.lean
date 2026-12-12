module

public import DiskCovering.N27.Lower.Residual.Area.HermitianBlock
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.Area.HermitianSchurRows
open Geometry.Basic (cross sqNorm)

open DiskCovering.Exact
open DiskCovering.Exact.Certificate
open DiskCovering.N27.Lower.Residual.Area.Hermitian

abbrev Parser (α : Type) := StateT CompactStream.Cursor Option α

def liftOption {α : Type} (a : Option α) : Parser α := fun c => do return (← a, c)
def require (p : Bool) : Parser Unit := liftOption (if p then some () else none)
def site (i : Nat) : Option (Fin 80) := if h : i < 80 then some ⟨i, h⟩ else none
def readNat : Parser Nat := CompactStream.readNat
def readInt : Parser Int := CompactStream.readInt

def readMany {α : Type} (r : Parser α) : Nat → Parser (List α)
  | 0 => pure []
  | n + 1 => do
    let a ← r
    let rest ← readMany r n
    return a :: rest

def incidence : Parser (Incidence 80) := do
  let id ← readNat
  let w ← readNat
  let u ← liftOption (site (← readNat))
  let v ← liftOption (site (← readNat))
  let sgn ← readNat
  require (decide (0 < w ∧ u ≠ v ∧ sgn ≤ 1))
  let nodes := if sgn == 0 then [(u, (1 : Int)), (v, (-1 : Int))] else [(u, (-1 : Int)), (v, (1 : Int))]
  return ⟨id, nodes, w⟩

def atom : Parser (Atom 80) := do
  let i ← liftOption (site (← readNat))
  let j ← liftOption (site (← readNat))
  let re ← readInt
  let im ← readInt
  require (decide (i ≤ j ∧ (i ≠ j ∨ im = 0)))
  return ⟨i, j, re, im⟩

def row : Parser (Nat × System 80) := do
  let key ← readNat
  let nInc ← readNat
  let lengths ← readMany incidence nInc
  let nAtom ← readNat
  let atoms ← readMany atom nAtom
  return (key, ⟨lengths, atoms⟩)

def decode (p : CompactStream.Payload) : Option (List (Nat × System 80)) :=
  CompactStream.parse p ((do
    let n ← readNat
    require (decide (1 ≤ n ∧ n ≤ 600))
    readMany row n : Parser (List (Nat × System 80))))

def incidenceTerms (e : Incidence 80) : Energy.Schur.Exact.HermitianSchur.Terms 80 :=
  match e.nodes with
  | [(u, _), (v, _)] => [((e.weight : ℚ), .rod u v)]
  | _ => []

def atomTerms (a : Atom 80) : Energy.Schur.Exact.HermitianSchur.Terms 80 :=
  if a.i = a.j then [((a.re : ℚ), .norm a.i)]
  else
    [((a.re : ℚ), .norm a.i),
     ((a.re : ℚ), .norm a.j),
     (-(a.re : ℚ), .rod a.i a.j),
     (-(2 * a.im : ℚ), .cross a.i a.j)]

def toTerms (s : System 80) : Energy.Schur.Exact.HermitianSchur.Terms 80 :=
  s.lengths.flatMap incidenceTerms ++ s.atoms.flatMap atomTerms

def edgeGood (e : Incidence 80) : Bool :=
  match e.nodes with
  | [(_, cu), (_, cv)] => (cu == 1 && cv == -1) || (cu == -1 && cv == 1)
  | _ => false

def rowCheck (s : System 80) : Bool :=
  s.lengths.all edgeGood && Energy.Schur.Exact.HermitianSchur.check (toTerms s)

def accepts (p : CompactStream.Payload) (keys : List Nat) : Bool :=
  match decode p with
  | none => false
  | some rows => decide (rows.map Prod.fst = keys) && rows.all (fun r => rowCheck r.2)

def geometry (p : CompactStream.Payload) : List (Nat × System 80) :=
  (decode p).getD []

noncomputable section

private theorem eval_append {n : Nat} (z : Fin n → Point) (a b : Energy.Schur.Exact.HermitianSchur.Terms n) :
    Energy.Schur.Exact.HermitianSchur.eval z (a ++ b) = Energy.Schur.Exact.HermitianSchur.eval z a + Energy.Schur.Exact.HermitianSchur.eval z b := by
  induction a with
  | nil => simp [Energy.Schur.Exact.HermitianSchur.eval]
  | cons x xs ih =>
    rcases x with ⟨q, k⟩
    simp only [List.cons_append, Energy.Schur.Exact.HermitianSchur.eval, ih]
    ring

private theorem incidence_value_eq (e : Incidence 80) (he : edgeGood e = true) (z : Fin 80 → Point) :
    Energy.Schur.Exact.HermitianSchur.eval z (incidenceTerms e) = (e.weight : ℝ) * e.cost z := by
  rcases e with ⟨id, nodes, w⟩
  rcases nodes with _ | ⟨⟨u, cu⟩, rest⟩
  · simp [edgeGood] at he
  rcases rest with _ | ⟨⟨v, cv⟩, rest2⟩
  · simp [edgeGood] at he
  rcases rest2 with _ | ⟨_, _⟩
  swap
  · simp [edgeGood] at he
  have hsgn : (cu = 1 ∧ cv = -1) ∨ (cu = -1 ∧ cv = 1) := by
    simpa [edgeGood] using he
  rcases hsgn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [incidenceTerms, Energy.Schur.Exact.HermitianSchur.eval, Energy.Schur.Exact.HermitianSchur.Atom.eval,
      List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      Rat.cast_natCast, Int.cast_one, Int.cast_neg,
      Hermitian.Incidence.cost, sqDist, Energy.Graph.IntegerGram.linear]
    ring
  · simp only [incidenceTerms, Energy.Schur.Exact.HermitianSchur.eval, Energy.Schur.Exact.HermitianSchur.Atom.eval,
      List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      Rat.cast_natCast, Int.cast_one, Int.cast_neg,
      Hermitian.Incidence.cost, sqDist, Energy.Graph.IntegerGram.linear]
    ring

private theorem atom_value_eq (a : Atom 80) (z : Fin 80 → Point) :
    Energy.Schur.Exact.HermitianSchur.eval z (atomTerms a) = a.energy z := by
  unfold atomTerms
  split
  · next heq =>
    simp [Energy.Schur.Exact.HermitianSchur.eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, Hermitian.Atom.energy, sqNorm, heq]
  · next hne =>
    simp [Energy.Schur.Exact.HermitianSchur.eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, Hermitian.Atom.energy, sqNorm, sqDist, cross, hne]
    ring

private theorem eval_lengths (ls : List (Incidence 80)) (hl : ls.all edgeGood = true)
    (z : Fin 80 → Point) :
    Energy.Schur.Exact.HermitianSchur.eval z (ls.flatMap incidenceTerms) =
      (ls.map fun e => (e.weight : ℝ) * e.cost z).sum := by
  induction ls with
  | nil => simp [Energy.Schur.Exact.HermitianSchur.eval]
  | cons e rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    rw [List.flatMap_cons, eval_append, incidence_value_eq e hl.1 z, ih hl.2]
    simp

private theorem eval_atoms (as : List (Atom 80)) (z : Fin 80 → Point) :
    Energy.Schur.Exact.HermitianSchur.eval z (as.flatMap atomTerms) = (as.map fun a => a.energy z).sum := by
  induction as with
  | nil => simp [Energy.Schur.Exact.HermitianSchur.eval]
  | cons a rest ih =>
    rw [List.flatMap_cons, eval_append, atom_value_eq a z, ih]
    simp

private theorem lengths_sum_le (ls : List (Incidence 80)) (z : Fin 80 → Point) (pay : Nat → ℝ)
    (hpay : ∀ e ∈ ls, e.cost z ≤ pay e.id) :
    (ls.map fun e => (e.weight : ℝ) * e.cost z).sum ≤
      (ls.map fun e => (e.weight : ℝ) * pay e.id).sum := by
  induction ls with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (hpay e List.mem_cons_self) (Nat.cast_nonneg _))
      (ih (fun a ha => hpay a (List.mem_cons_of_mem e ha)))

theorem budgetSchur (s : System 80) (h : rowCheck s = true) : DiskCovering.N27.Lower.Residual.Area.HermitianRows.Valid s := by
  obtain ⟨hl, hs⟩ := Bool.and_eq_true_iff.mp h
  intro z pay hpay
  have hnn := Energy.Schur.Exact.HermitianSchur.check_sound (toTerms s) hs z
  unfold toTerms at hnn
  rw [eval_append, eval_lengths s.lengths hl z, eval_atoms s.atoms z] at hnn
  have hb := lengths_sum_le s.lengths z pay hpay
  linarith

end

theorem accepted_row (p : CompactStream.Payload) (keys : List Nat) (h : accepts p keys = true)
    (e : Nat × System 80) (hm : e ∈ geometry p) : DiskCovering.N27.Lower.Residual.Area.HermitianRows.Valid e.2 := by
  cases hr : decode p with
  | none => simp [geometry, hr] at hm
  | some rs =>
    rw [accepts, hr] at h
    have checked := (Bool.and_eq_true_iff.mp h).2
    simp only [geometry, hr, Option.getD_some] at hm
    exact budgetSchur e.2 (List.all_eq_true.mp checked e hm)

def checked (p : CompactStream.Payload) (keys : List Nat) (h : accepts p keys = true) :
    DiskCovering.N27.Lower.Residual.Area.HermitianRows.Block :=
  ⟨geometry p, accepted_row p keys h⟩

theorem accepted_keys (p : CompactStream.Payload) (keys : List Nat) (h : accepts p keys = true) :
    (checked p keys h).val.map Prod.fst = keys := by
  change (geometry p).map Prod.fst = keys
  cases hr : decode p with
  | none => simp [accepts, hr] at h
  | some rs =>
    rw [accepts, hr] at h
    have ok : rs.map Prod.fst = keys := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    simpa [geometry, hr] using ok

end DiskCovering.N27.Lower.Residual.Area.HermitianSchurRows
