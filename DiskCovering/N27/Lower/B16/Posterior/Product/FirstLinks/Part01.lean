module

public import DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.Data.Part00
meta import DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.Data.Part00
public import DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.Source
meta import DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.Source
public import DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.Data.Part01
meta import DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.Data.Part01

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix002
open Data.B16FirstLinks.Prefix002 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows part07Rows part08Rows part09Rows part10Rows)
open Residual.PhaseClosure DiskCovering.N27.Lower.B16.PhaseClosure
def allRows := part00Rows ++ part01Rows ++ part02Rows ++ part03Rows ++ part04Rows ++ part05Rows ++ part06Rows ++ part07Rows ++ part08Rows ++ part09Rows ++ part10Rows
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix002
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix003
open Data.B16FirstLinks.Prefix003 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows part07Rows part08Rows part09Rows)
open Residual.PhaseClosure DiskCovering.N27.Lower.B16.PhaseClosure
def allRows := part00Rows ++ part01Rows ++ part02Rows ++ part03Rows ++ part04Rows ++ part05Rows ++ part06Rows ++ part07Rows ++ part08Rows ++ part09Rows
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix003
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix004
open Data.B16FirstLinks.Prefix004 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows part07Rows part08Rows part09Rows part10Rows)
open Residual.PhaseClosure DiskCovering.N27.Lower.B16.PhaseClosure
def allRows := part00Rows ++ part01Rows ++ part02Rows ++ part03Rows ++ part04Rows ++ part05Rows ++ part06Rows ++ part07Rows ++ part08Rows ++ part09Rows ++ part10Rows
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix004
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix005
open Data.B16FirstLinks.Prefix005 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows part07Rows part08Rows part09Rows)
open Residual.PhaseClosure DiskCovering.N27.Lower.B16.PhaseClosure
def allRows := part00Rows ++ part01Rows ++ part02Rows ++ part03Rows ++ part04Rows ++ part05Rows ++ part06Rows ++ part07Rows ++ part08Rows ++ part09Rows
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix005
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix006
open Data.B16FirstLinks.Prefix006 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows part07Rows part08Rows part09Rows part10Rows)
open Residual.PhaseClosure DiskCovering.N27.Lower.B16.PhaseClosure
def allRows := part00Rows ++ part01Rows ++ part02Rows ++ part03Rows ++ part04Rows ++ part05Rows ++ part06Rows ++ part07Rows ++ part08Rows ++ part09Rows ++ part10Rows
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix006
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks
open Residual.PhaseClosure DiskCovering.N27.Lower.B16.PhaseClosure
theorem part01Checked : ((Prefix002.allRows.toList.all (DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.mapCheck Residual.PhaseClosure.CompactSources.firstData Residual.PhaseClosure.CompactSources.firstAuxiliary dArms aArms) && Prefix003.allRows.toList.all (DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.mapCheck Residual.PhaseClosure.CompactSources.firstData Residual.PhaseClosure.CompactSources.firstAuxiliary dArms aArms)) && (Prefix004.allRows.toList.all (DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.mapCheck Residual.PhaseClosure.CompactSources.firstData Residual.PhaseClosure.CompactSources.firstAuxiliary dArms aArms) && (Prefix005.allRows.toList.all (DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.mapCheck Residual.PhaseClosure.CompactSources.firstData Residual.PhaseClosure.CompactSources.firstAuxiliary dArms aArms) && Prefix006.allRows.toList.all (DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.mapCheck Residual.PhaseClosure.CompactSources.firstData Residual.PhaseClosure.CompactSources.firstAuxiliary dArms aArms)))) = true := by
  native_decide
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix002
open Residual.Posterior (Entry)
open Residual.PhaseClosure DiskCovering.N27.Lower.B16.PhaseClosure
def bank : Array (Residual.PhaseClosure.FiniteExitBank.Entry 15) :=
  DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.pre Residual.PhaseClosure.CompactSources.firstData Residual.PhaseClosure.CompactSources.firstAuxiliary dArms aArms PhaseClosure.CompactSourcesExclusion.first_excluded allRows (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.part01Checked).1).1
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix002
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix003
open Residual.Posterior (Entry)
open Residual.PhaseClosure DiskCovering.N27.Lower.B16.PhaseClosure
def bank : Array (Residual.PhaseClosure.FiniteExitBank.Entry 15) :=
  DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.pre Residual.PhaseClosure.CompactSources.firstData Residual.PhaseClosure.CompactSources.firstAuxiliary dArms aArms PhaseClosure.CompactSourcesExclusion.first_excluded allRows (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.part01Checked).1).2
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix003
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix004
open Residual.Posterior (Entry)
open Residual.PhaseClosure DiskCovering.N27.Lower.B16.PhaseClosure
def bank : Array (Residual.PhaseClosure.FiniteExitBank.Entry 15) :=
  DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.pre Residual.PhaseClosure.CompactSources.firstData Residual.PhaseClosure.CompactSources.firstAuxiliary dArms aArms PhaseClosure.CompactSourcesExclusion.first_excluded allRows (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.part01Checked).2).1
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix004
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix005
open Residual.Posterior (Entry)
open Residual.PhaseClosure DiskCovering.N27.Lower.B16.PhaseClosure
def bank : Array (Residual.PhaseClosure.FiniteExitBank.Entry 15) :=
  DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.pre Residual.PhaseClosure.CompactSources.firstData Residual.PhaseClosure.CompactSources.firstAuxiliary dArms aArms PhaseClosure.CompactSourcesExclusion.first_excluded allRows (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.part01Checked).2).2).1
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix005
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix006
open Residual.Posterior (Entry)
open Residual.PhaseClosure DiskCovering.N27.Lower.B16.PhaseClosure
def bank : Array (Residual.PhaseClosure.FiniteExitBank.Entry 15) :=
  DiskCovering.N27.Lower.B16.Posterior.Product.B16PrefixPath.pre Residual.PhaseClosure.CompactSources.firstData Residual.PhaseClosure.CompactSources.firstAuxiliary dArms aArms PhaseClosure.CompactSourcesExclusion.first_excluded allRows (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.part01Checked).2).2).2
end DiskCovering.N27.Lower.B16.Posterior.Product.FirstLinks.B16FirstLinks.Prefix006
end
