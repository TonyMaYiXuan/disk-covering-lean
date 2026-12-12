module

public import DiskCovering.N30.Lower.B17.Base16.Geometry172
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows
open DiskCovering.Geometry.Basic (length)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
structure Window where
  word : List ℕ
  mark : ℕ
  closed : Bool
  deriving DecidableEq

def decodeWindow (shape code : ℕ) : Window:=⟨DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord (shape%16) code,shape/16%16,decide (256≤shape)⟩
def shel (w : Window) (i : ℕ):=if i=w.mark then 32 else if i+1=w.mark then 35 else if i=w.mark+1 then 36 else 40+i
def num (w : Window) (i : ℕ):=(16+(w.word.take i).sum-(w.word.take w.mark).sum)%16
def endAt (w : Window) (i : ℕ):=(num w i+w.word[i]!)%16
def fronts (w : Window) (i : ℕ) :=if i=w.mark then 0 else w.word[i]!
def visible (w : Window) (i : ℕ) :=decide (i+1<w.word.length ∧ i+1≠w.mark ∧ i≠w.mark)
def soo (w : Window) (i j : ℕ) : Tri:=(16+(num w i+j)%16,16+(num w i+j+1)%16,shel w i)
def sso (w : Window) (i : ℕ) : Tri:=(shel w i,16+endAt w i,shel w (i+1))
def affine (w : Window) (i j : ℕ) : Vec:=[(pin (num w i+j+1),1),(node (shel w i),1),(own (num w i+j),-1),(own (num w i+j+1),-1)]
def selected (w : Window) :=baseFaces++(List.range w.word.length).flatMap fun i=>
  (List.range (fronts w i)).map (soo w i)++(if visible w i then [sso w i] else [])
def ordinary (w : Window) := (List.range w.word.length).flatMap fun i=>
  (List.range (fronts w i)).map (affine w i)++(if visible w i then faceRods (52+i) (sso w i) else [])
def third (a b : ℕ) (t : Tri) : Option ℕ:=
  if t.1=a ∧ t.2.1=b then some t.2.2 else if t.2.1=a ∧ t.2.2=b then some t.1 else if t.2.2=a ∧ t.1=b then some t.2.1 else none
def across (w : Window) (b : Bool) := if w.closed then (selected w).findSome? (third (if b then 36 else 16) (if b then 19 else 35)) else none
def mirror (b : Bool) (y : ℕ) : Vec:=[(node y,1),(node (if b then 34 else 33),1),(node (if b then 36 else 16),-1),(node (if b then 19 else 35),-1)]
def extra (w : Window) := [false,true].flatMap (fun b=>(across w b).toList.map (mirror b))
def bills (w : Window) := ((pinRods.map Prod.snd++seedRods)++ordinary w++extra w).map chargeRod++
  (List.range 16).map chargePin++standard++[cut (selected w)]
def checkRow (r : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row) :=Eight.TwoSite.checkFor (bills (decodeWindow r.shape r.shift)) r
def accepts (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) : Bool:=
  match DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>false
  | some rows=>decide (rows.map Double.Row.word=ws) && rows.all checkRow
def acceptsScaled (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) : Bool:=
  match DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decodeScaled p with
  | none=>false
  | some rows=>decide (rows.map Double.Row.word=ws) && rows.all checkRow
abbrev Checked:={rows : List DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row//rows.all checkRow=true}
def checked (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) (h : accepts p ws=true) : Checked:=by
  refine ⟨(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p).getD [],?_⟩
  cases hr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>simp [accepts,hr] at h
  | some rows=>rw [accepts,hr] at h;exact (Bool.and_eq_true_iff.mp h).2
def checkedScaled (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) (h : acceptsScaled p ws=true) : Checked:=by
  refine ⟨(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decodeScaled p).getD [],?_⟩
  cases hr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decodeScaled p with
  | none=>simp [acceptsScaled,hr] at h
  | some rows=>rw [acceptsScaled,hr] at h;exact (Bool.and_eq_true_iff.mp h).2
theorem checked_words (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) (h : accepts p ws=true) :
    (checked p ws h).val.map Double.Row.word=ws:=by
  cases hr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>simp [accepts,hr] at h
  | some rows=>
    have ok:=h
    rw [accepts,hr] at ok
    simpa [checked,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1 : rows.map Double.Row.word=ws)
theorem checkedScaled_words (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) (h : acceptsScaled p ws=true) :
    (checkedScaled p ws h).val.map Double.Row.word=ws:=by
  cases hr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decodeScaled p with
  | none=>simp [acceptsScaled,hr] at h
  | some rows=>
    have ok:=h
    rw [acceptsScaled,hr] at ok
    simpa [checkedScaled,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1 : rows.map Double.Row.word=ws)

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price
open scoped Classical Fin.NatCast Fin.CommRing
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)
local notation "raw" => DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord M P T.full Z
local notation "d" => width M P T.full Z.root-1
local instance : NeZero P.size:=⟨by have:=P.size_ge_three;omega⟩

theorem readLength (rev : Bool) : (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord rev raw).length=P.size-1 := by
  have len:=(DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.totals M P T.full Z).1
  cases rev <;> simpa only [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord,Bool.false_eq_true,ite_false,ite_true,List.length_reverse] using len

theorem segmentPayment (hb : M.diagram.B=16) (hg : (((original M).val).B)=16) (few : ears M.diagram≤1)
    (R : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Paid M P T.full Z hg) {branch : Bool} (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z branch)
    (j : ℕ) (small : j<(DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord gauge.reflected raw).length) :
    Payment M (originalChart M P T Z hg gauge.reflected) (segment d (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord gauge.reflected raw) j) := by
  let rev:=gauge.reflected
  let w:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord rev raw
  let z:=originalChart M P T Z hg rev
  let o:=beginAt M P T Z rev j
  let digit:=(w[j]?).getD 0
  have len : w.length=P.size-1:=readLength M P T Z rev
  have size:=T.sizes
  have lim : j<w.length:=small
  have dim : w.length+1=P.size:=by omega
  let i : Fin (P.size-1):=⟨j,by omega⟩
  let c:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev (j+1)
  have count : digit=width M P T.full c:=by
    have val:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.width_at M P T.full Z rev i
    change w[j]?=some (width M P T.full c) at val
    simp only [digit,val,Option.getD_some]
  let fan:=(List.range digit).map (fun t=>soo (shell P.size (j+1)) (o+t))
  let edge:=if j+1<w.length then sso (39+(P.size-3)+j)
    (shell P.size (j+1),DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.wrapOwner (o+digit),shell P.size (j+2)) else ⟨[],[]⟩
  have fanPaid : Payment M z ⟨fan.flatMap Terms.legs,fan.flatMap Terms.faces⟩:=by
    apply flatten M
    intro p hp
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hp
    let h : Fin (width M P T.full c):=⟨t,count ▸ List.mem_range.mp ht⟩
    exact sooPayment M (actualPort M P T Z hb hg few R gauge i h)
  have edgePaid : Payment M z edge:=by
    by_cases cont : j+1<w.length
    · let n : Fin P.size:=⟨j+1,by omega⟩
      have next : (nextSlot P n).val=j+2 := by
        change ((j+1)+1%P.size)%P.size=j+2
        rw [show 1%P.size=1 from Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      have phase:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.sourceOwner M P T.full Z hb few rev gauge.leftEmpty (j+1) (by omega)
      have offset : 2+d+(w.take (j+1)).sum=o+digit := by
        dsimp only [o,beginAt,digit]
        rw [List.take_succ_eq_append_getElem lim,List.sum_append,List.sum_cons,List.sum_nil,
          add_zero,List.getElem?_eq_getElem lim,Option.getD_some]
        dsimp only [w]
        omega
      change DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.signedOwner M P T.full Z hb rev (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev (j+1+1))=
        ((2+d+(w.take (j+1)).sum:ℕ):Fin 16) at phase
      rw [offset] at phase
      have bill:=rimAt M P T Z hb hg R rev n (o+digit) phase.symm
      have wit : witnessSlot P.size n.val=39+(P.size-3)+j:=by
        change witnessSlot P.size (j+1)=_
        simp [witnessSlot,show j+1+1≠P.size by omega]
      simpa only [edge,ite_eq_left cont,wit,next] using ssoPayment M bill
    · simpa only [edge,ite_eq_right cont] using empty M z
  simpa only [segment,dim,concat,z,rev,w,o,beginAt,digit,fan,edge] using append M fanPaid edgePaid

theorem assemble (hb : M.diagram.B=16) (hg : (((original M).val).B)=16) (few : ears M.diagram≤1) (R : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Paid M P T.full Z hg)
    {branch : Bool} (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z branch) (base : Terms)
    (paid : Payment M (originalChart M P T Z hg gauge.reflected) base) :
    Payment M (originalChart M P T Z hg gauge.reflected) (sourceFrom base d (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord gauge.reflected raw)) := by
  apply append M (growPayment M P T Z hb hg few R gauge base paid)
  apply flatten M
  intro p hp
  obtain ⟨j,small,rfl⟩:=List.mem_map.mp hp
  exact segmentPayment M P T Z hb hg few R gauge j (List.mem_range.mp small)

theorem sourcePayment {w : Leg ((original M).val)→ℝ} (hb : M.diagram.B=16) (hg : (((original M).val).B)=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (fixed : originalRuns M w=∅) (few : ears M.diagram≤1) (R : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Paid M P T.full Z hg)
    {branch : Bool} (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z branch) :
    Payment M (originalChart M P T Z hg gauge.reflected) (source d (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord gauge.reflected raw)) := by
  exact assemble M P T Z hb hg few R gauge start (startPayment M P T Z hg gauge.reflected
    (rootRows M P T Z hg S A fixed few gauge.reflected))

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
end
