module

public import DiskCovering.N24.Lower.B13.DualShapeData
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace DiskCovering.N24.Lower.B13.DualShapes

def source (i : Fin 14) := (DiskCovering.N24.Lower.B13.DualShapeData.sources.getD i.val 0).toNat
def fan (i : Fin 14) (s : Fin 9) := (DiskCovering.N24.Lower.B13.DualShapeData.fans.getD (9*i.val+s.val) 0).toNat
def fullFace (i : Fin 14) (f : Fin 33) : Finset (Fin 24) :=
  Finset.univ.filter (fun v=>(DiskCovering.N24.Lower.B13.DualShapeData.faces.getD (33*i.val+f.val) 0).toNat.testBit v.val)
def tag (i : Fin 14) (f : Fin 33) : Finset (Fin 11) :=
  Finset.univ.filter (fun v=>Fin.natAdd 13 v∈fullFace i f)
def central (i : Fin 14) : Finset (Finset (Fin 11)) :=
  (Finset.univ.image (tag i)).filter (fun X=>X.card=3)

end DiskCovering.N24.Lower.B13.DualShapes
