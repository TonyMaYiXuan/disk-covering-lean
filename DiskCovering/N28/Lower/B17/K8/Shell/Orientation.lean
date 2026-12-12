module

public import DiskCovering.N28.Lower.B17.K8.Shell
public import DiskCovering.N28.Lower.Classification.AnnularCensus
public import DiskCovering.N28.Lower.Energy.BandWords
meta import DiskCovering.N28.Lower.B17.K8.Shell
meta import DiskCovering.N28.Lower.Classification.AnnularCensus

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.Shell.EightShell.Orientation
open DiskCovering.N28.Lower.B17.K8.EightShell (keyGroups)
open Geometry.Basic (length)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.BandWords

def digits : List Nat := [1,2,3]
private def allowed (w : List Nat) := decide (w.count 1=1 ∨ w.count 1=2)
private def domain := (words digits 8 17).filter allowed
private def good (w : List Nat) :=
  let m:=Classification.AnnularCensus.selectMove w
  decide (m.turn<w.length ∧ appendDigits "" (m.word w) ∈ DiskCovering.N28.Lower.B17.K8.EightShell.keyGroups.flatten)
private theorem checked : domain.all good=true := by native_decide
theorem route (w : List Nat) (hn : w.length=8) (hs : w.sum=17)
    (hd : ∀ d ∈ w,d ∈ digits) (ha : w.count 1=1 ∨ w.count 1=2) : ∃ r : Move,r.turn<w.length ∧
    appendDigits "" (r.word w) ∈ DiskCovering.N28.Lower.B17.K8.EightShell.keyGroups.flatten := by
  have hw:=complete digits w hd
  rw [hn,hs] at hw
  have hm : w∈domain := List.mem_filter.mpr ⟨hw,decide_eq_true ha⟩
  exact ⟨_,of_decide_eq_true (List.all_eq_true.mp checked w hm)⟩
end DiskCovering.N28.Lower.B17.K8.Shell.EightShell.Orientation
