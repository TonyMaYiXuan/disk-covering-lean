module

public import DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.Data.Part00
meta import DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.Data.Part00
public import DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.Source
meta import DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.Source

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path000
open Data.B16FirstLinks.Path000 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows part07Rows part08Rows part09Rows part10Rows)
open DiskCovering.N27.Lower.B16.PhaseClosure
def allRows := part00Rows ++ part01Rows ++ part02Rows ++ part03Rows ++ part04Rows ++ part05Rows ++ part06Rows ++ part07Rows ++ part08Rows ++ part09Rows ++ part10Rows
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path000
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path001
open Data.B16FirstLinks.Path001 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows part07Rows part08Rows part09Rows part10Rows)
open DiskCovering.N27.Lower.B16.PhaseClosure
def allRows := part00Rows ++ part01Rows ++ part02Rows ++ part03Rows ++ part04Rows ++ part05Rows ++ part06Rows ++ part07Rows ++ part08Rows ++ part09Rows ++ part10Rows
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path001
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path002
open Data.B16FirstLinks.Path002 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows part07Rows part08Rows part09Rows part10Rows)
open DiskCovering.N27.Lower.B16.PhaseClosure
def allRows := part00Rows ++ part01Rows ++ part02Rows ++ part03Rows ++ part04Rows ++ part05Rows ++ part06Rows ++ part07Rows ++ part08Rows ++ part09Rows ++ part10Rows
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path002
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path003
open Data.B16FirstLinks.Path003 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows part07Rows part08Rows part09Rows part10Rows)
open DiskCovering.N27.Lower.B16.PhaseClosure
def allRows := part00Rows ++ part01Rows ++ part02Rows ++ part03Rows ++ part04Rows ++ part05Rows ++ part06Rows ++ part07Rows ++ part08Rows ++ part09Rows ++ part10Rows
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path003
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix000
open Data.B16FirstLinks.Prefix000 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows part07Rows part08Rows part09Rows)
open DiskCovering.N27.Lower.B16.PhaseClosure
def allRows := part00Rows ++ part01Rows ++ part02Rows ++ part03Rows ++ part04Rows ++ part05Rows ++ part06Rows ++ part07Rows ++ part08Rows ++ part09Rows
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix000
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix001
open Data.B16FirstLinks.Prefix001 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows part07Rows part08Rows part09Rows)
open DiskCovering.N27.Lower.B16.PhaseClosure
def allRows := part00Rows ++ part01Rows ++ part02Rows ++ part03Rows ++ part04Rows ++ part05Rows ++ part06Rows ++ part07Rows ++ part08Rows ++ part09Rows
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix001
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks
open DiskCovering.N27.Lower.B16.PhaseClosure
theorem part00Checked : ((Path000.allRows.toList.all (DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.pathCheck) && (Path001.allRows.toList.all (DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.pathCheck) && Path002.allRows.toList.all (DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.pathCheck))) && (Path003.allRows.toList.all (DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.pathCheck) && (Prefix000.allRows.toList.all (DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.mapCheck Residual.PhaseClosure.CompactSources.firstData Residual.PhaseClosure.CompactSources.firstAuxiliary dArms aArms) && Prefix001.allRows.toList.all (DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.mapCheck Residual.PhaseClosure.CompactSources.firstData Residual.PhaseClosure.CompactSources.firstAuxiliary dArms aArms)))) = true := by
  native_decide
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path000
open Residual.Posterior (Entry)
open DiskCovering.N27.Lower.B16.PhaseClosure
def bank : Array (Residual.PhaseClosure.FiniteExitBank.Entry 15) :=
  DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.paths allRows (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.part00Checked).1).1
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path000
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path001
open Residual.Posterior (Entry)
open DiskCovering.N27.Lower.B16.PhaseClosure
def bank : Array (Residual.PhaseClosure.FiniteExitBank.Entry 15) :=
  DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.paths allRows (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.part00Checked).1).2).1
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path001
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path002
open Residual.Posterior (Entry)
open DiskCovering.N27.Lower.B16.PhaseClosure
def bank : Array (Residual.PhaseClosure.FiniteExitBank.Entry 15) :=
  DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.paths allRows (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.part00Checked).1).2).2
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path002
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path003
open Residual.Posterior (Entry)
open DiskCovering.N27.Lower.B16.PhaseClosure
def bank : Array (Residual.PhaseClosure.FiniteExitBank.Entry 15) :=
  DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.paths allRows (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.part00Checked).2).1
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Path003
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix000
open Residual.Posterior (Entry)
open DiskCovering.N27.Lower.B16.PhaseClosure
def bank : Array (Residual.PhaseClosure.FiniteExitBank.Entry 15) :=
  DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.pre Residual.PhaseClosure.CompactSources.firstData Residual.PhaseClosure.CompactSources.firstAuxiliary dArms aArms PhaseClosure.CompactSourcesExclusion.first_excluded allRows (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.part00Checked).2).2).1
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix000
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix001
open Residual.Posterior (Entry)
open DiskCovering.N27.Lower.B16.PhaseClosure
def bank : Array (Residual.PhaseClosure.FiniteExitBank.Entry 15) :=
  DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.pre Residual.PhaseClosure.CompactSources.firstData Residual.PhaseClosure.CompactSources.firstAuxiliary dArms aArms PhaseClosure.CompactSourcesExclusion.first_excluded allRows (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.part00Checked).2).2).2
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix001
end
