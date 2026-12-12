module

public import DiskCovering.N30.Lower.B17.Base16.Geometry201
public import DiskCovering.N30.Lower.B17.Base16.Geometry202
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Basic (length)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double

def other (w : List ℕ) (b : Bool) := ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.triangles w).findSome? (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.third (if b then 36 else 16) (if b then 19 else 35))).getD 0
def actual (w : List ℕ) (b : Bool) := let i:=other w b
  (decide (i<70) && DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.memberSite w.length i) && (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.triangles w).any
    (fun t=>decide (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.third (if b then 36 else 16) (if b then 19 else 35) t=some i))
def mirrors (w : List ℕ) := [false,true].map (fun b=>DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.mirror b (other w b))
def tip (mode : ℕ) := if mode=0 then 70 else 71
def earMode (mode : ℕ) := decide (mode=1)
def rebate (mode : ℕ) : ℚ := if mode=1 ∨ mode=2 then 27/100 else 0
def cut (k mode : ℕ) : Charge := let faces:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.atomsAt (tip mode) (earMode mode)
  ⟨DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellForm k++neg (faces.flatMap (fun p=>triangle p.2)),0,
    (26-(k:ℚ)-(faces.length:ℚ))*triCap-rebate mode,false⟩
def left (mode : ℕ) := decide (mode=3 ∨ mode=5)
def tax (mode : ℕ) : ℚ := if mode≤4 then 119/100 else 27/100
def singleTri (mode : ℕ) : Tri := if left mode then (32,36,71) else (35,32,70)
def sideCharge (k mode : ℕ) : Charge:= ⟨DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellForm k++neg (triangle (singleTri mode)),0,
  (25-(k:ℚ))*triCap-tax mode,false⟩
def pairCharge (k : ℕ) : Charge := ⟨DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellForm k,0,(26-(k:ℚ))*triCap-54/100,false⟩
def cuts (k mode : ℕ) := [cut k mode]++(if mode=7 then [pairCharge k] else if 3≤mode then [sideCharge k mode] else [])
def bills (w : List ℕ) (mode : ℕ) := (((pinRods.map Prod.snd++seedRods)++DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.runRods w++
    (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.freshAt (tip mode) (earMode mode)++mirrors w)).map chargeRod++(List.range 16).map chargePin++standard)++cuts w.length mode
def checkRow (r : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row) := let w:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord 11 r.shift
  ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.inherited w).all (fun c=>DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.publicForm c.form) && (actual w false && actual w true)) &&
    Eight.TwoSite.checkFor (bills w r.shape) r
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

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep
end
