module

public import DiskCovering.N30.Lower.B17.Base16.Geometry183
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside
open DiskCovering.Geometry.Basic (length)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double

def atomsAt (j : ℕ) (shared : Bool) : List (ℕ×Tri) :=
  if shared then [(72,(32,36,35))] else [(72,(35,32,70)),(73,(32,36,j))]
abbrev atoms := atomsAt 71
def mirrorLeft (y : ℕ) : Vec :=[(node y,1),(node 33,1),(node 32,-1),(node 35,-1)]
def mirrorRight (z : ℕ) : Vec :=[(node z,1),(node 34,1),(node 32,-1),(node 36,-1)]
def freshAt (j : ℕ) (same : Bool) : List Vec:=if same then faceRods 72 (32,36,35)++[mirrorLeft 36,mirrorRight 35]
  else (faceRods 72 (35,32,70)++[mirrorLeft 70])++(faceRods 73 (32,36,j)++[mirrorRight j])
abbrev fresh := freshAt 71
def coreCut (k : ℕ) (eq : Bool) : Charge:=
  ⟨DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellForm k++neg ((atoms eq).flatMap (fun p=>triangle p.2)),0,
    (26-(k:ℚ)-((atoms eq).length:ℚ))*triCap,false⟩
def inherited (w : List ℕ) := ((pinRods.map Prod.snd++seedRods)++DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.runRods w).map chargeRod++
  (List.range 16).map chargePin++standard
def bills (w : List ℕ) (eq : Bool) := (((pinRods.map Prod.snd++seedRods)++DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.runRods w++fresh eq).map chargeRod++
  (List.range 16).map chargePin++standard)++[coreCut w.length eq]
def publicForm (q : QForm) : Bool:=q.all (fun e=>decide (e.1.1.val%96<70 ∧ e.1.2.val%96<70))
def checkRow (r : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row) :=let w:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord (r.shape%16) r.shift
  let same:=decide (16≤r.shape)
  (inherited w).all (fun c=>publicForm c.form) && Eight.TwoSite.checkFor (bills w same) r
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

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside
end
