module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLinks.Prefix017.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLinks.Prefix017.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLinks.Source
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLinks.Source

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16SecondLinks.Prefix017

open PhaseClosure

theorem part00Gate : part00Rows.size=24 ∧ part00Rows.toList.all (B16PrefixPath.mapCheck CompactSources.secondData CompactSources.secondAuxiliary dArms aArms)=true := by
  native_decide

def part00 : Array (FiniteExitBank.Entry 15) :=
  B16PrefixPath.pre CompactSources.secondData CompactSources.secondAuxiliary dArms aArms CompactSourcesExclusion.second_excluded part00Rows part00Gate.2

theorem part01Gate : part01Rows.size=24 ∧ part01Rows.toList.all (B16PrefixPath.mapCheck CompactSources.secondData CompactSources.secondAuxiliary dArms aArms)=true := by
  native_decide

def part01 : Array (FiniteExitBank.Entry 15) :=
  B16PrefixPath.pre CompactSources.secondData CompactSources.secondAuxiliary dArms aArms CompactSourcesExclusion.second_excluded part01Rows part01Gate.2

theorem part02Gate : part02Rows.size=24 ∧ part02Rows.toList.all (B16PrefixPath.mapCheck CompactSources.secondData CompactSources.secondAuxiliary dArms aArms)=true := by
  native_decide

def part02 : Array (FiniteExitBank.Entry 15) :=
  B16PrefixPath.pre CompactSources.secondData CompactSources.secondAuxiliary dArms aArms CompactSourcesExclusion.second_excluded part02Rows part02Gate.2

theorem part03Gate : part03Rows.size=24 ∧ part03Rows.toList.all (B16PrefixPath.mapCheck CompactSources.secondData CompactSources.secondAuxiliary dArms aArms)=true := by
  native_decide

def part03 : Array (FiniteExitBank.Entry 15) :=
  B16PrefixPath.pre CompactSources.secondData CompactSources.secondAuxiliary dArms aArms CompactSourcesExclusion.second_excluded part03Rows part03Gate.2

theorem part04Gate : part04Rows.size=24 ∧ part04Rows.toList.all (B16PrefixPath.mapCheck CompactSources.secondData CompactSources.secondAuxiliary dArms aArms)=true := by
  native_decide

def part04 : Array (FiniteExitBank.Entry 15) :=
  B16PrefixPath.pre CompactSources.secondData CompactSources.secondAuxiliary dArms aArms CompactSourcesExclusion.second_excluded part04Rows part04Gate.2

theorem part05Gate : part05Rows.size=24 ∧ part05Rows.toList.all (B16PrefixPath.mapCheck CompactSources.secondData CompactSources.secondAuxiliary dArms aArms)=true := by
  native_decide

def part05 : Array (FiniteExitBank.Entry 15) :=
  B16PrefixPath.pre CompactSources.secondData CompactSources.secondAuxiliary dArms aArms CompactSourcesExclusion.second_excluded part05Rows part05Gate.2

theorem part06Gate : part06Rows.size=24 ∧ part06Rows.toList.all (B16PrefixPath.mapCheck CompactSources.secondData CompactSources.secondAuxiliary dArms aArms)=true := by
  native_decide

def part06 : Array (FiniteExitBank.Entry 15) :=
  B16PrefixPath.pre CompactSources.secondData CompactSources.secondAuxiliary dArms aArms CompactSourcesExclusion.second_excluded part06Rows part06Gate.2

theorem part07Gate : part07Rows.size=24 ∧ part07Rows.toList.all (B16PrefixPath.mapCheck CompactSources.secondData CompactSources.secondAuxiliary dArms aArms)=true := by
  native_decide

def part07 : Array (FiniteExitBank.Entry 15) :=
  B16PrefixPath.pre CompactSources.secondData CompactSources.secondAuxiliary dArms aArms CompactSourcesExclusion.second_excluded part07Rows part07Gate.2

theorem part08Gate : part08Rows.size=24 ∧ part08Rows.toList.all (B16PrefixPath.mapCheck CompactSources.secondData CompactSources.secondAuxiliary dArms aArms)=true := by
  native_decide

def part08 : Array (FiniteExitBank.Entry 15) :=
  B16PrefixPath.pre CompactSources.secondData CompactSources.secondAuxiliary dArms aArms CompactSourcesExclusion.second_excluded part08Rows part08Gate.2

theorem part09Gate : part09Rows.size=24 ∧ part09Rows.toList.all (B16PrefixPath.mapCheck CompactSources.secondData CompactSources.secondAuxiliary dArms aArms)=true := by
  native_decide

def part09 : Array (FiniteExitBank.Entry 15) :=
  B16PrefixPath.pre CompactSources.secondData CompactSources.secondAuxiliary dArms aArms CompactSourcesExclusion.second_excluded part09Rows part09Gate.2

theorem part10Gate : part10Rows.size=24 ∧ part10Rows.toList.all (B16PrefixPath.mapCheck CompactSources.secondData CompactSources.secondAuxiliary dArms aArms)=true := by
  native_decide

def part10 : Array (FiniteExitBank.Entry 15) :=
  B16PrefixPath.pre CompactSources.secondData CompactSources.secondAuxiliary dArms aArms CompactSourcesExclusion.second_excluded part10Rows part10Gate.2

theorem part11Gate : part11Rows.size=24 ∧ part11Rows.toList.all (B16PrefixPath.mapCheck CompactSources.secondData CompactSources.secondAuxiliary dArms aArms)=true := by
  native_decide

def part11 : Array (FiniteExitBank.Entry 15) :=
  B16PrefixPath.pre CompactSources.secondData CompactSources.secondAuxiliary dArms aArms CompactSourcesExclusion.second_excluded part11Rows part11Gate.2

def bank : Array (FiniteExitBank.Entry 15) :=
  part00 ++ part01 ++ part02 ++ part03 ++ part04 ++ part05 ++ part06 ++ part07 ++ part08 ++ part09 ++ part10 ++ part11

end DiskCovering.N27.Posterior.Product.B16SecondLinks.Prefix017
