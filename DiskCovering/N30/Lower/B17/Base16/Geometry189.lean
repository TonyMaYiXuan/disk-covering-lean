module

public import DiskCovering.N30.Lower.B17.Base16.Geometry188
meta import DiskCovering.N30.Lower.B17.Base16.Geometry188
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Pairs.Chain
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double

def strands : List Tri := [(36,19,46),(46,19,47),(19,20,47),(20,21,47),(21,22,47),(47,22,48)]
def outside :=baseFaces++strands
def core : List Tri:=[(32,36,70),(36,46,71),(46,47,72)]
def rods : List Vec:=faceRods 57 (36,19,46)++faceRods 58 (46,19,47)++
  (List.range 3).map (fun j=>[(pin (4+j),1),(node 47,1),(own (3+j),-1),(own (4+j),-1)])++
  faceRods 59 (47,22,48)
def newRods : List Vec:=[DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.mirrorRight 70]++faceRods 73 (32,36,70)++faceRods 74 (36,46,71)++faceRods 75 (46,47,72)
def bills :=(((pinRods.map Prod.snd++seedRods)++rods++newRods).map chargeRod++(List.range 16).map chargePin++standard)++[cut (outside++core)]
def ready (w : List ℕ) :=
  (rods.all (fun u=>decide (u∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.runRods w)) && DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.isPatch w outside) &&
  decide (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.finishAt w 4=3 ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.finishAt w 5=3 ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.finishAt w 6=3)
def preceding :=((pinRods.map Prod.snd++seedRods)++rods).map chargeRod++(List.range 16).map chargePin++standard
theorem known : preceding.all (fun c=>DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.publicForm c.form)=true:=by native_decide
theorem face_limit : outside.all (fun t=>DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.publicForm (triangle t))=true:=by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Pairs.Chain
end
