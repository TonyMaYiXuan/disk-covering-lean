module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas
public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxRows

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.BoxCheck
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxRows
open scoped Fin.NatCast

def core (m : Fin 1976) := DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.triangles 13 (ten m)
def coreArr : Array (List DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.Triangle) := Array.ofFn core
def certified (b : Box) := decide (b.model < 1976) && check 10 (core (b.model : Fin 1976)) b
def certifiedFast (b : Box) := decide (b.model < 1976) && check 10 (coreArr.getD b.model []) b

theorem certifiedFast_eq (b : Box) : certifiedFast b = certified b := by
  unfold certifiedFast certified
  by_cases h : b.model < 1976
  · have hlt : b.model < coreArr.size := by simpa [coreArr] using h
    have heq : coreArr.getD b.model [] = core (b.model : Fin 1976) := by
      simp only [coreArr, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, h, ↓reduceDIte, Option.getD_some]
      congr 1
      apply Fin.ext
      simp [Nat.mod_eq_of_lt h]
    simp [h, heq]
  · simp [h]

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.BoxCheck
