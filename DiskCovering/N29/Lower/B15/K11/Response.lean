module

public import DiskCovering.N29.Lower.B15.K11.WalletData
public import DiskCovering.N29.Lower.B15.Bridge.JointPrice
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B15.K11.WalletData
meta import DiskCovering.N29.Lower.B15.Bridge.JointPrice
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
open Geometry.Basic (dot sqNorm)
open DiskCovering.Exact.Certificate.CompactStream Bridge.Classification.FifteenBridgeTrace.RunBook
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Classical

structure Row where
  kind : Nat
  ring : Nat
  position : Nat
  sourceDegree : Nat
  degree : Nat
  paid : Form
  terminal : Array Int

def readRowWith (p : Wallet.Plan) : Reader Row := fun c =>
  match readNat c with
  | none => none
  | some (kind, c1) => match readNat c1 with
    | none => none
    | some (ring, c2) => match readNat c2 with
      | none => none
      | some (j, c3) => match readNat c3 with
        | none => none
        | some (src, c4) => match readNat c4 with
          | none => none
          | some (degree, c5) =>
            if kind < 7 ∧ ring < 426 ∧ p.ring.val = ring ∧ p.kind = kind ∧ p.position = j then
              match readMany readInt 210 c5 with
              | none => none
              | some (pairs, c6) => some (⟨kind, ring, j, src, degree, Wallet.paidOf p, pairs.toArray⟩, c6)
            else none

theorem readRowWith_eq {p : Wallet.Plan} {c c' : Cursor} {r : Row}
    (h : readRowWith p c = some (r, c')) :
    p.ring.val = r.ring ∧ p.kind = r.kind ∧ p.position = r.position ∧ r.paid = Wallet.paidOf p := by
  unfold readRowWith at h
  rcases h1 : readNat c with _ | ⟨kind, c1⟩ <;> simp only [h1] at h <;> try contradiction
  rcases h2 : readNat c1 with _ | ⟨ring, c2⟩ <;> simp only [h2] at h <;> try contradiction
  rcases h3 : readNat c2 with _ | ⟨j, c3⟩ <;> simp only [h3] at h <;> try contradiction
  rcases h4 : readNat c3 with _ | ⟨src, c4⟩ <;> simp only [h4] at h <;> try contradiction
  rcases h5 : readNat c4 with _ | ⟨degree, c5⟩ <;> simp only [h5] at h <;> try contradiction
  by_cases hcond : kind < 7 ∧ ring < 426 ∧ p.ring.val = ring ∧ p.kind = kind ∧ p.position = j
  · simp only [ite_eq_left hcond] at h
    rcases h6 : readMany readInt 210 c5 with _ | ⟨pairs, c6⟩ <;> simp only [h6] at h <;> try contradiction
    cases h
    exact ⟨hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, rfl⟩
  · simp only [ite_eq_right hcond] at h
    contradiction

def readWithPlans : List Wallet.Plan → Reader (List Row)
  | [] => fun c => some ([], c)
  | p :: ps => fun c => do
    let (r, c1) ← readRowWith p c
    let (rs, c2) ← readWithPlans ps c1
    return (r :: rs, c2)

theorem readWithPlans_compatible : ∀ (ps : List Wallet.Plan) (c c' : Cursor) (rs : List Row),
    readWithPlans ps c = some (rs, c') →
    ∀ (j : Nat) (p : Wallet.Plan) (row : Row), ps[j]? = some p → rs[j]? = some row →
      p.ring.val = row.ring ∧ p.kind = row.kind ∧ p.position = row.position ∧ row.paid = Wallet.paidOf p := by
  intro ps
  induction ps with
  | nil =>
    intro c c' rs _ j p row hp _
    simp at hp
  | cons p ps ih =>
    intro c c' rs h j p' row hp hr
    dsimp [readWithPlans] at h
    cases h1 : readRowWith p c with
    | none => simp [h1] at h
    | some rc1 =>
      obtain ⟨r1, c1⟩ := rc1
      simp only [h1, Option.bind_some] at h
      cases h2 : readWithPlans ps c1 with
      | none => simp [h2] at h
      | some rsc2 =>
        obtain ⟨rs2, c2⟩ := rsc2
        simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hr
          subst hp hr
          exact readRowWith_eq h1
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hp hr
          exact ih c1 c2 rs2 h2 j' p' row hp hr

def readPage (p : Payload) (b : Page) : Option (List Row) := do
  let ps ← Wallet.ledger b
  parse p (readWithPlans ps)

theorem readPage_compatible {pkt : Payload} {b : Page} {ps : List Wallet.Plan} {rs : List Row}
    (hps : Wallet.ledger b = some ps) (hrs : readPage pkt b = some rs)
    {j : Nat} {p : Wallet.Plan} {row : Row} (hp : ps[j]? = some p) (hr : rs[j]? = some row) :
    p.ring.val = row.ring ∧ p.kind = row.kind ∧ p.position = row.position ∧ row.paid = Wallet.paidOf p := by
  dsimp [readPage, parse] at hrs
  rw [hps] at hrs
  simp only [Option.bind_some] at hrs
  cases hdec : pkt.decode with
  | none => simp [hdec] at hrs
  | some data =>
    simp only [hdec, Option.bind_some] at hrs
    cases hrd : readWithPlans ps ⟨data, 0⟩ with
    | none => simp [hrd] at hrs
    | some rsc =>
      obtain ⟨rs', c'⟩ := rsc
      simp only [hrd, Option.bind_some] at hrs
      cases hsz : (c'.offset == data.size)
      · simp only [hsz, Bool.false_eq_true, ite_false] at hrs
        cases hrs
      · simp only [hsz, ite_true, Option.some.injEq] at hrs
        subst hrs
        exact readWithPlans_compatible ps ⟨data, 0⟩ c' rs' hrd j p row hp hr

def price (row : Row) (p : Pair) : ℚ × ℚ :=
  if p.1 < p.2 then
    let i := p.1.val
    let j := 2 * (i * (29 - i) / 2 + (p.2.val - i - 1))
    ((row.terminal.getD j 0 : ℚ) / 10 ^ 12, (row.terminal.getD (j + 1) 0 : ℚ) / 10 ^ 12)
  else (0, 0)

def mode (r : Row) : Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.Kind := if r.degree = 2 then .gram else if r.degree = 3 then .cubic else .quartic
def boundary (w : Pair → ℚ × ℚ) : Terms 85 := all fun i : Hand => all fun j : Hand =>
  weight ((w (i, j)).1 / 2) (atom (.sq (anchor i) (anchor j))) ++
    weight (w (i, j)).2 (atom (.determinant (anchor i) (anchor j)))
def pins : Terms 85 := all fun j : Hand => atom (.scalar (anchor j) (anchor j))
def form (r : Row) : Form := r.paid ++ DiskCovering.N29.Lower.B15.Classification.OriginalHermitian.hermitian
  (weight (-1) (boundary (price r)) ++ weight Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.epsilon pins)

def check (r : Row) := DiskCovering.Energy.Schur.Exact.HermitianSchur.check (form r) && decide
  ((r.degree = 2 ∨ r.degree = 3 ∨ r.degree = 4) ∧ ∀ t, Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.threshold ≤ Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.coefficient (mode r) (price r) t)

def blockPage (p : Payload) (b : Page) : Bool :=
  match readPage p b with
  | none => false
  | some rows => rows.all check

noncomputable section

private theorem eval_plus (z : Node → Point) (x y : Form) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (x++y)=DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z x+DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z y := by
  induction x with
  | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
  | cons h xs ih => obtain ⟨q,a⟩:=h; simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval,ih,add_assoc]

theorem excludes {c : Row} (ok : check c=true) {r : ℝ} (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (z : Node→Point) (a : Hand→ℝ) (ord : Ordered (z∘anchor) a) :
    ¬DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z c.paid≤r^2 := by
  intro bill
  obtain ⟨pd,phase⟩:=Bool.and_eq_true_iff.mp ok
  have below := Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.price (mode c) (price c) Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.threshold
    (fun p bad=>by simp only [price,ite_eq_right bad]) (of_decide_eq_true phase).2 ord
  have each (i : Hand) : dot (z (anchor i)) (z (anchor i))=1 := by
    have h:=ord.unit_length i
    dsimp [Function.comp_def,sqNorm] at h
    dsimp [dot]; nlinarith only [h]
  have n : value z pins = 15 := by simp [pins,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,each]
  have eq : value z (boundary (price c))=Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.terminalValue (price c) (z∘anchor) := by
    simp only [boundary,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_div,Rat.cast_ofNat,
      Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.terminalValue,Fintype.sum_prod_type,Function.comp_apply]
  have h:=DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ pd z
  simp only [form,eval_plus,DiskCovering.N29.Lower.B15.Classification.OriginalHermitian.hermitian_sound,value_append,value_weight,eq,n,
    Rat.cast_neg,Rat.cast_one] at h
  have rr:=pow_le_pow_left₀ hr cap 2
  have gap : 0<(Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.margin:ℝ) := by norm_num [Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.margin]
  simp only [Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.threshold,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] at below
  linarith only [below,h,rr,gap,bill]

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
