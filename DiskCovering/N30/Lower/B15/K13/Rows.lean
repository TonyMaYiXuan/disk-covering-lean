module

public import DiskCovering.N30.Lower.B15.PositiveCells.ReceiverExit
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B15.K13.Thirteen
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B15.Annulus DiskCovering.N30.Lower.B15.PositiveCells PositiveCells.OriginalRows PositiveCells.HighLabels PositiveCells.BandOccurrence

/-- Each checked record carries its own original-band labels, edge cancellation,
face count, and price using the untaxed whole-disk area allowance. -/
def shape (r : Row) : Bool :=
  decide (r.faces=[] ∧ r.word.length=13 ∧ certified r=true ∧ PositiveCells.LooseRows.affordable r=true ∧
    cancels (outerCycle++(cutCycle r.word).map Prod.swap) (band r.word)=true ∧
    (band r.word).length+PositiveCells.LooseRows.remaining r.word=43 ∧
    (∀ j : Fin (band r.word).length,∀ x∈rowTag ((band r.word).get j),centerSlot r x=true) ∧
    Function.Injective (fun j : Fin (band r.word).length=>rowTag ((band r.word).get j)) ∧
    (∀ j : Fin (band r.word).length,let t:=(band r.word).get j
      t.2.2≠t.1 ∧ t.2.2≠t.2.1))

def checkRow (r : Row) : Bool := DiskCovering.N30.Lower.B15.Annulus.checkRow r && shape r

def accepts (p : Exact.Certificate.CompactStream.Payload) (ws : List (List ℕ)) : Bool :=
  match DiskCovering.N30.Lower.B15.Annulus.decode p with
  | none => false
  | some rs => decide (rs.map Annulus.Row.word=ws) && rs.all checkRow

abbrev Checked := {rs : List Row // rs.all checkRow=true}

def checked (p : Exact.Certificate.CompactStream.Payload) (ws : List (List ℕ)) (h : accepts p ws=true) : Checked := by
  refine ⟨(DiskCovering.N30.Lower.B15.Annulus.decode p).getD [],?_⟩
  cases hr : DiskCovering.N30.Lower.B15.Annulus.decode p with
  | none => simp [accepts,hr] at h
  | some rs => rw [accepts,hr] at h;exact (Bool.and_eq_true_iff.mp h).2

theorem checked_words (p : Exact.Certificate.CompactStream.Payload) (ws : List (List ℕ)) (h : accepts p ws=true) :
    (checked p ws h).val.map Annulus.Row.word=ws := by
  cases hr : DiskCovering.N30.Lower.B15.Annulus.decode p with
  | none => simp [accepts,hr] at h
  | some rs =>
    have ha:=h
    rw [accepts,hr] at ha
    simpa [checked,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1 : rs.map Annulus.Row.word=ws)

end DiskCovering.N30.Lower.B15.K13.Thirteen
