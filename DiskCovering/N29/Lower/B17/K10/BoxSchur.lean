module

public import DiskCovering.N29.Lower.B17.K10.BoxPrice
public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open Geometry.Basic (length sqNorm)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22
open DiskCovering.Energy.Schur.Exact.HermitianSchur DiskCovering.Exact.Certificate
open scoped BigOperators

export B17Unit22.PriceTerms (node coord at_node eval_append eval_list)

/-- The rectangular and original word receipts price the same physical terms. -/
def terms (f : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.PriceForm) : Terms 85 :=
  B17Unit22.PriceTerms.terms f.priced f.coefficient f.ownerCoefficient f.diagonal

theorem eval_no_cycles (es : List Price) (ds : List Int) (shape : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.Shape ⟨es,0,0,ds,true⟩)
    (p : Nat → Point) (u : ∀ i : Fin 17, sqNorm (p i.val)=1) :
    eval (coord p) (terms ⟨es,0,0,ds,true⟩)=2*energy p es+2*(ds.sum:ℝ) := by
  have h := B17Unit22.PriceTerms.eval_terms es 0 0 ds shape.1 shape.2 p u
  simpa only [terms, Nat.cast_zero, mul_zero, zero_mul, sub_zero, zero_add, add_zero] using h

/-- A certified reserve in the 85-site form also strengthens the physical area comparison. -/
theorem lower_with_reserve (f : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.PriceForm) (shape : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.Shape f)
    (p : Nat → Point) (u : ∀ i : Fin 17,sqNorm (p i.val)=1) (reserve : ℝ)
    (h : reserve≤eval (coord p) (terms f)) :
    (f.coefficient:ℝ)*cycleArea p 0 + reserve/2 ≤ energy p f.priced+
      (f.ownerCoefficient:ℝ)*cycleArea p 17+(f.diagonal.sum:ℝ) := by
  change reserve ≤ eval (coord p) (B17Unit22.PriceTerms.terms f.priced f.coefficient f.ownerCoefficient f.diagonal) at h
  rw [B17Unit22.PriceTerms.eval_terms _ _ _ _ shape.1 shape.2 p u] at h
  linarith only [h]

theorem lower_of_eval (f : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.PriceForm) (shape : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.Shape f)
    (p : Nat → Point) (u : ∀ i : Fin 17,sqNorm (p i.val)=1) (h : 0≤eval (coord p) (terms f)) :
    (f.coefficient:ℝ)*cycleArea p 0 ≤ energy p f.priced+
      (f.ownerCoefficient:ℝ)*cycleArea p 17+(f.diagonal.sum:ℝ) := by
  simpa only [zero_div, add_zero] using lower_with_reserve f shape p u 0 h

theorem lower (f : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.PriceForm) (shape : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.Shape f) (ck : DiskCovering.Energy.Schur.Exact.HermitianSchur.check (terms f)=true)
    (p : Nat → Point) (u : ∀ i : Fin 17,sqNorm (p i.val)=1) :
    (f.coefficient:ℝ)*cycleArea p 0 ≤ energy p f.priced+
      (f.ownerCoefficient:ℝ)*cycleArea p 17+(f.diagonal.sum:ℝ) :=
  lower_of_eval f shape p u (DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ ck _)

structure Record where
  key : Fin 471
  earIndex : Central.Classification.SeventeenCentral.Annular.ShellSlot
  data : Row
  deriving Inhabited

def checked (c : Record) : Bool :=
  let f := form c.key c.earIndex c.data
  decide (c.data.weights.length = (legs c.key c.earIndex c.data.box).length ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.Shape f) &&
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.budget f && DiskCovering.Energy.Schur.Exact.HermitianSchur.check (terms f)

noncomputable section
variable {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim} {D : PhysicalDiagram d mark r}
variable {src : Central.Classification.SeventeenCentral.Catalog.Root} {T : Placed D src}
theorem exclude (P : Drawn T) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (c : Record) (ck : checked c=true) (key : T.pattern=c.key) (slot : ear src=c.earIndex)
    (insideBox : inside c.data.box T.word) : False := by
  obtain ⟨both,mat⟩ := Bool.and_eq_true_iff.mp ck
  obtain ⟨shape,budget⟩ := Bool.and_eq_true_iff.mp both
  let f := form c.key c.earIndex c.data
  have energyFloor := lower f (of_decide_eq_true shape).2 mat P.points P.winds.unit_length
  have cost := bill P L.covering.1 c.data insideBox
  rw [key,slot] at cost
  exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.exclude_from_lower P.as_general L cap f energyFloor budget cost
end

def readRecordStream : CompactStream.Reader Record := fun c => do
  let (k,c) ← CompactStream.readNat c
  let (e,c) ← CompactStream.readNat c
  let (lo,c) ← CompactStream.readMany CompactStream.readInt 10 c
  let (hi,c) ← CompactStream.readMany CompactStream.readInt 10 c
  let (den,c) ← CompactStream.readNat c
  let (ow,c) ← CompactStream.readNat c
  let (ds,c) ← CompactStream.readMany CompactStream.readInt 17 c
  let (ws,c) ← CompactStream.readList CompactStream.readNat c
  if hk : k<471 then
    if he : e<10 then
      let wrap := fun (v : List Int) => Vector.ofFn (fun j : Fin 11 =>
        if j.val=10 then v.getD 0 0+17 else v.getD j.val 0)
      return (⟨⟨k,hk⟩,⟨e,he⟩,⟨⟨wrap lo,wrap hi⟩,ws,den,ow,ds,true⟩⟩,c)
    else none
  else none

def rowsStream (p : CompactStream.Payload) := CompactStream.parse p (CompactStream.readList readRecordStream)
def completeBlockStream (p : CompactStream.Payload) (expected : Nat) :=
  match rowsStream p with
  | none => false
  | some cs => decide (cs.length=expected) && cs.all checked

theorem member_checked_stream {p : CompactStream.Payload} {n : Nat} (h : completeBlockStream p n=true)
    {cs : List Record} (read : rowsStream p=some cs) {c : Record} (mem : c∈cs) : checked c=true := by
  rw [completeBlockStream,read] at h
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 c mem
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur
