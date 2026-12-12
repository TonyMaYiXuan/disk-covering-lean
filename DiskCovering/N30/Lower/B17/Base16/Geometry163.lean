module

public import DiskCovering.N30.Lower.B17.Base16.Geometry162
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole
open DiskCovering.Geometry.Basic (length)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double

def decodeWord (k code : ℕ) := (List.range k).map (fun j=>code/4^j%4)
def shellNode (j : ℕ) := if j=4 then 32 else if j=3 then 35 else if j=5 then 36 else 40+j
def startAt (w : List ℕ) (i : ℕ) := (16+(w.take i).sum-(w.take 4).sum)%16
def finishAt (w : List ℕ) (i : ℕ) := (startAt w i+w[i]!)%16
def soo (w : List ℕ) (i j : ℕ) : Tri:=(16+(startAt w i+j)%16,16+(startAt w i+j+1)%16,shellNode i)
def sso (w : List ℕ) (i : ℕ) : Tri:=(shellNode i,16+finishAt w i,shellNode ((i+1)%w.length))
def reflected (w : List ℕ) (i j : ℕ) : Vec:=
  [(pin (startAt w i+j+1),1),(node (shellNode i),1),(own (startAt w i+j),-1),(own (startAt w i+j+1),-1)]
def runRods (w : List ℕ) := (List.range w.length).flatMap fun i=>
  ((List.range (if i=4 then 0 else w[i]!)).map (reflected w i))++
    (if i=3 ∨ i=4 then [] else faceRods (52+i) (sso w i))
def shellForm (k : ℕ) := (List.range k).flatMap fun i=>side (node (shellNode i)) (node (shellNode ((i+1)%k)))
def areaRow (k : ℕ) : Charge:=⟨shellForm k,0,(26-(k:ℚ))*triCap,false⟩
def bills (w : List ℕ) := ((pinRods.map Prod.snd++seedRods)++runRods w).map chargeRod++
  (List.range 16).map chargePin++standard++[areaRow w.length]
def checkRow (r : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row) :=Eight.TwoSite.checkFor (bills (decodeWord r.shape r.shift)) r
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

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress B15.PositiveCells
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple LongCells.Double LongCells.Double.Source Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price
open Energy.Graph.IntegerGram
open scoped Classical Fin.NatCast Fin.CommRing
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)

def beginAt (rev : Bool) (j : ℕ) :=
  2+(width M P T.full Z.root-1)+((DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord rev (DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord M P T.full Z)).take j).sum

structure SooBill (z : Site→Point) (sh k : ℕ) (f : (((original M).val).Face)) : Prop where
  mirrored : sqDist (z (node sh)) (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.inward z k)≤(optimalRadius M.count)^2
  area : 4*LongCells.Double.LocalLedger.turn z (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.wrapOwner k,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.wrapOwner (k+1),sh)=
    8*B15.PositiveCells.OriginalRows.originalArea M f
  positive : 0<LongCells.Double.LocalLedger.turn z (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.wrapOwner k,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.wrapOwner (k+1),sh)

theorem front (hb : M.diagram.B=16) (hg : (((original M).val).B)=16) (rev : Bool) (i : Fin P.size) (j : Fin (width M P T.full i))
    (paid : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Ordinary M P T.full ⟨i,j⟩) (k sh : ℕ) (t : Fin M.diagram.B) (label : left M P T.full i j=t)
    (x : originalChart M P T Z hg rev (node sh)=placed M rev (originalSite M (P.vertex i)))
    (lo : (k:Fin 16)=axis M P T Z hb rev (if rev then N M.diagram t else t))
    (hi : ((k+1:ℕ):Fin 16)=axis M P T Z hb rev (if rev then t else N M.diagram t))
    (p : ((k+1:ℕ):Fin 16)=(if rev then axis M P T Z hb rev t else axis M P T Z hb rev t+1)) :
    SooBill M (originalChart M P T Z hg rev) sh k (originalFace M (atom M P T.full i j)) := by
  let z:=originalChart M P T Z hg rev
  obtain ⟨_,signed,mirror⟩:=paid
  rw [label] at signed mirror
  have hG:=signed rev
  have R:=mirror rev
  have a:=ownerNamed M P T Z hb hg rev _ k lo
  have b:=ownerNamed M P T Z hb hg rev _ (k+1) hi
  have c:=pinNamed M P T Z hb hg rev t (k+1) p
  have turn : LongCells.Double.LocalLedger.turn z (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.wrapOwner k,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.wrapOwner (k+1),sh)=
      orient (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.ownerPoint M rev (if rev then N M.diagram t else t))
        (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.ownerPoint M rev (if rev then t else N M.diagram t)) (placed M rev (originalSite M (P.vertex i))) := by
    change orient (originalChart M P T Z hg rev (own k)) (originalChart M P T Z hg rev (own (k+1))) (originalChart M P T Z hg rev (node sh))=_
    rw [x,a,b]
  refine ⟨?_,?_,?_⟩
  · change sqDist (originalChart M P T Z hg rev (node sh)) ((originalChart M P T Z hg rev (own k)).1+(originalChart M P T Z hg rev (own (k+1))).1-(originalChart M P T Z hg rev (pin (k+1))).1,
      (originalChart M P T Z hg rev (own k)).2+(originalChart M P T Z hg rev (own (k+1))).2-(originalChart M P T Z hg rev (pin (k+1))).2)≤_
    rw [x,a,b,c]
    cases rev
    · exact R
    · simpa only [↓reduceIte,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.Mirror,add_comm] using R
  · rw [turn]
    cases rev <;> simp only [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.ownerPoint,Bool.false_eq_true,↓reduceIte] at hG ⊢ <;> linarith only [hG.2.1]
  · rw [turn]
    cases rev <;> exact hG.1

theorem actualPort (hb : M.diagram.B=16) (hg : (((original M).val).B)=16) (few : ears M.diagram≤1) (R : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Paid M P T.full Z hg)
    {branch : Bool} (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z branch) (j : Fin (P.size-1))
    (h : Fin (width M P T.full (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z gauge.reflected (j.val+1)))) :
    let rev:=gauge.reflected
    let i:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev (j.val+1)
    let col:=if rev then h.rev else h
    SooBill M (originalChart M P T Z hg rev) (shell P.size (j.val+1)) (beginAt M P T Z rev j.val+h.val)
      (originalFace M (atom M P T.full i col)) := by
  let rev:=gauge.reflected
  let i:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev (j.val+1)
  let col : Fin (width M P T.full i):=if rev then h.rev else h
  let t:=left M P T.full i col
  let base:=beginAt M P T Z rev j.val
  have off : i≠Z.root := DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.offRoot M P T.full Z rev j
  have normal:=R.normal ⟨i,col⟩ (fun same=>off (congrArg Sigma.fst same))
  have receiver : originalChart M P T Z hg rev (node (shell P.size (j.val+1)))=
      placed M rev (originalSite M (P.vertex i)) :=
    shellAt M P T Z hg rev ⟨j.val+1,by have:=j.isLt;omega⟩
  have address : t=path M.diagram (first M P i) col.val := by
    have e:=serial_at M P T.full few i col.val col.isLt.le
    rw [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.local_offset M P T.full Z i col.val col.isLt.le,ite_eq_right (fun yes=>off yes.1),add_zero] at e
    exact e
  have lt : t.cast hb=(first M P i).cast hb+(col.val:Fin 16):=by rw [address,LongCells.SixRing.Bank.owner_phase]
  have rt : (N M.diagram t).cast hb=t.cast hb+1 := by
    have phase:=LongCells.SixRing.Bank.owner_phase hb t 1
    rw [show path M.diagram t 1=N M.diagram t from path_step M.diagram t 0,Nat.cast_one] at phase
    exact phase
  have original : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.signedOwner M P T.full Z hb rev i=(base:Fin 16) :=
    DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.sourceOwner M P T.full Z hb few rev gauge.leftEmpty j.val j.isLt.le
  have endp:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.span M P T.full hb few i
  rw [Z.widths i,ite_eq_right off,add_zero] at endp
  have len : width M P T.full i=h.rev.val+1+h.val := by
    have bound : h.val < width M P T.full i := h.isLt
    change _=width M P T.full i-(h.val+1)+1+h.val;omega
  apply front M P T Z hb hg rev i col normal (base+h.val) _ t rfl receiver
  all_goals
    cases eq : rev <;> simp only [eq,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.signedOwner,axis,col,Bool.false_eq_true,ite_true,ite_false] at original lt ⊢
    all_goals first
      | rw [Nat.cast_add,←original,lt];abel
      | simp only [Nat.cast_add,Nat.cast_one,←original,rt,lt,endp,len];ring

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
end
