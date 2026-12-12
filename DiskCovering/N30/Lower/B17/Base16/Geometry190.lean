module

public import DiskCovering.N30.Lower.B17.Base16.Geometry189
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Pairs

def checkRow (r : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row) :=if r.shape=32 then Eight.TwoSite.checkFor Chain.bills r else DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.checkRow r
def accepts (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) : Bool:=
  match DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>false
  | some rows=>decide (rows.map Double.Row.word=ws) && rows.all checkRow
abbrev Checked:={rows : List DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row//rows.all checkRow=true}
def checked (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) (h : accepts p ws=true) : Checked:=by
  refine ⟨(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p).getD [],?_⟩
  cases hr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>simp [accepts,hr] at h
  | some rows=>rw [accepts,hr] at h;exact (Bool.and_eq_true_iff.mp h).2
theorem checked_words (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) (h : accepts p ws=true) :
    (checked p ws h).val.map Double.Row.word=ws:=by
  cases hr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>simp [accepts,hr] at h
  | some rows=>
    have ok:=h
    rw [accepts,hr] at ok
    simpa [checked,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1 : rows.map Double.Row.word=ws)

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Pairs
end
