module

public import DiskCovering.N30.Lower.B17.Base16.Geometry152
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price Energy.Graph.IntegerGram

def fixedOwner (j : ℕ) :=16+j%16
def faces (k : ℕ) : List Tri:=(List.range 3).map (fun i=>(fixedOwner (k+i),fixedOwner (k+i+1),40))++
  [(fixedOwner k,40,41),(40,fixedOwner (k+3),42)]
def aff (j : ℕ) : Vec:=[(pin (j+1),1),(node 40,1),(own j,-1),(own (j+1),-1)]
def lips (k : ℕ) := faceRods 43 (fixedOwner k,40,41)++faceRods 44 (40,fixedOwner (k+3),42)
def more (k : ℕ) := (List.range 3).map (fun i=>aff (k+i))++lips k
def bills (k : ℕ) := ((pinRods.map Prod.snd++seedRods)++more k).map chargeRod++
  (List.range 16).map chargePin++standard++[cut (baseFaces++faces k)]
def checkRow (r : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row) := Eight.TwoSite.checkFor (bills r.shape) r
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

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel B15.PositiveCells
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "r" => optimalRadius M.count
variable (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)
local notation "s" => DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z

structure RootRows (z : Site→Point) : Prop where
  amounts : CoreAmounts M z (originalFace M (face D s)) (originalFace M (atom M P full Z.root Z.seam))
  root : ∀ j∈corners (16,18,33),sqDist (z (node 32)) (z (node j))≤r^2
  first : Mirror M (z (own 2)) (z (own 0)) (z (own 1)) (z (pin 1))
  second : Mirror M (z (own 0)) (z (own 1)) (z (own 2)) (z (pin 2))

theorem root_paid {w : Leg (original M).val→ℝ} (hb : (((original M).val).B)=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (empty : originalRuns M w=∅) (few : Classification.B17Profile.Outer.SeventeenProfile.ears D≤1)
    (i : Fin P.size) (rev : Bool) : RootRows M P full Z (chart M P full Z hb i rev) := by
  let z:=chart M P full Z hb i rev
  let t:=N D s
  let u:=N D t
  let o:=ownerPoint M rev
  let p:=pinPoint M rev
  let inner:=placed M rev (originalSite M (P.vertex Z.root))
  let e:=originalFace M (face D s)
  let f:=originalFace M (atom M P full Z.root Z.seam)
  let W:=witness M rev f
  have one : path D s 1=t := path_step D s 0
  have two : path D s 2=u := by rw [path_step D s 1,one]
  have zero : path D s 0=s:=rfl
  have aa : z (own 0)=o (if rev then u else s) := by
    have h:=headOwner M P full Z hb i rev 0
    cases rev <;> simpa only [z,o,Bool.false_eq_true,ite_false,ite_true,Fin.val_zero,Nat.sub_zero,zero,two] using h
  have bb : z (own 1)=o t := by
    have h:=headOwner M P full Z hb i rev 1
    cases rev <;> simpa only [z,o,Bool.false_eq_true,ite_false,ite_true,Fin.val_one,show 2-1=1 from rfl,one] using h
  have cc : z (own 2)=o (if rev then s else u) := by
    have h:=headOwner M P full Z hb i rev 2
    cases rev <;> simpa only [z,o,Bool.false_eq_true,ite_false,ite_true,Fin.val_two,Nat.sub_self,zero,two] using h
  have p1 : z (pin 1)=p (if rev then t else s) := by
    have h:=headPin M P full Z hb i rev 0
    cases rev <;> simpa only [z,p,Bool.false_eq_true,ite_true,ite_false,Fin.val_zero,Nat.zero_add,Nat.sub_zero,zero,one] using h
  have p2 : z (pin 2)=p (if rev then s else t) := by
    have h:=headPin M P full Z hb i rev 1
    cases rev <;> simpa only [z,p,Bool.false_eq_true,ite_true,ite_false,Fin.val_one,show (1:ℕ)+1=2 from rfl,Nat.sub_self,zero,one] using h
  have shell : z (node 33)=inner := rfl
  have center : z (node 32)=W := rfl
  have marks:=root_marks M P full Z few
  have ear:=measured M marks.1 rev
  have root:=measured M marks.2 rev
  have mirrors:=root_rods M P full Z hb S A empty rev
  have rotate (a b c : Point) : orient c b a=orient b a c := by dsimp [orient,cross,vsub];ring
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · change 4*orient (z (own 0)) (z (own 1)) (z (own 2))=8*B15.PositiveCells.OriginalRows.originalArea M e
    rw [aa,bb,cc]
    cases rev
    · have h : orient (o s) (o t) (o u)/2=B15.PositiveCells.OriginalRows.originalArea M e:=ear.2.1
      change 4*orient (o s) (o t) (o u)=_
      linarith only [h]
    · have h : orient (o t) (o s) (o u)/2=B15.PositiveCells.OriginalRows.originalArea M e:=ear.2.1
      change 4*orient (o u) (o t) (o s)=_
      rw [rotate];linarith only [h]
  · change 4*orient (z (own 0)) (z (own 2)) (z (node 33))=8*B15.PositiveCells.OriginalRows.originalArea M f
    rw [aa,cc,shell]
    cases rev
    · have h : orient (o s) (o u) inner/2=B15.PositiveCells.OriginalRows.originalArea M f:=root.2.1
      change 4*orient (o s) (o u) inner=_;linarith only [h]
    · have h : orient (o u) (o s) inner/2=B15.PositiveCells.OriginalRows.originalArea M f:=root.2.1
      change 4*orient (o u) (o s) inner=_;linarith only [h]
  · intro j hj
    change j∈[16,18,33] at hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    change sqDist (z (node 32)) (z (node j))≤_
    rw [center]
    rcases hj with rfl|rfl|rfl
    · change sqDist W (z (own 0))≤_
      rw [aa];cases rev <;> exact root.2.2.1
    · change sqDist W (z (own 2))≤_
      rw [cc];cases rev <;> exact root.2.2.2.1
    · rw [shell];exact root.2.2.2.2
  · change Mirror M (z (own 2)) (z (own 0)) (z (own 1)) (z (pin 1))
    rw [aa,bb,cc,p1]
    cases rev
    · exact mirrors.1
    · simpa only [Mirror,ite_true,o,p,t,u,add_comm] using mirrors.2
  · change Mirror M (z (own 0)) (z (own 1)) (z (own 2)) (z (pin 2))
    rw [aa,bb,cc,p2]
    cases rev
    · exact mirrors.2
    · simpa only [Mirror,ite_true,o,p,t,u,add_comm] using mirrors.1

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple
end
