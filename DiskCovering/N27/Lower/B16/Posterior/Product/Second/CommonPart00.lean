module

public import DiskCovering.N27.Lower.B16.Posterior.Product.Second.Data.Part00
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Second.Data.Part00
public import DiskCovering.N27.Lower.B16.Posterior.Product.Second.CommonCheck
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Second.CommonCheck
public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle00
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle00

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.Common000
open Data.B16Second.Common000 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows part07Rows part08Rows part09Rows part10Rows part11Rows part12Rows part13Rows part14Rows part15Rows)
open Residual.Posterior.Product (Block direct directCheck join)

private def parts : List (List (Nat × Nat)) :=
  [part00Rows, part01Rows, part02Rows, part03Rows,
    part04Rows, part05Rows, part06Rows, part07Rows,
    part08Rows, part09Rows, part10Rows, part11Rows,
    part12Rows, part13Rows, part14Rows, part15Rows]

private theorem checked : DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.check parts = true := by native_decide

theorem part00Gate :
    part00Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨0, by decide⟩

def part00 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part00Rows part00Gate

theorem part01Gate :
    part01Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨1, by decide⟩

def part01 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part01Rows part01Gate

theorem part02Gate :
    part02Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨2, by decide⟩

def part02 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part02Rows part02Gate

theorem part03Gate :
    part03Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨3, by decide⟩

def part03 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part03Rows part03Gate

theorem part04Gate :
    part04Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨4, by decide⟩

def part04 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part04Rows part04Gate

theorem part05Gate :
    part05Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨5, by decide⟩

def part05 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part05Rows part05Gate

theorem part06Gate :
    part06Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨6, by decide⟩

def part06 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part06Rows part06Gate

theorem part07Gate :
    part07Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨7, by decide⟩

def part07 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part07Rows part07Gate

theorem part08Gate :
    part08Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨8, by decide⟩

def part08 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part08Rows part08Gate

theorem part09Gate :
    part09Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨9, by decide⟩

def part09 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part09Rows part09Gate

theorem part10Gate :
    part10Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨10, by decide⟩

def part10 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part10Rows part10Gate

theorem part11Gate :
    part11Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨11, by decide⟩

def part11 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part11Rows part11Gate

theorem part12Gate :
    part12Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨12, by decide⟩

def part12 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part12Rows part12Gate

theorem part13Gate :
    part13Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨13, by decide⟩

def part13 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part13Rows part13Gate

theorem part14Gate :
    part14Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨14, by decide⟩

def part14 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part14Rows part14Gate

theorem part15Gate :
    part15Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨15, by decide⟩

def part15 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part15Rows part15Gate

def certified : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext := join [part00, part01, part02, part03, part04, part05, part06, part07, part08, part09, part10, part11, part12, part13, part14, part15]

end DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.Common000
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.Common001
open Data.B16Second.Common001 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows part07Rows part08Rows part09Rows part10Rows part11Rows part12Rows part13Rows part14Rows part15Rows)
open Residual.Posterior.Product (Block direct directCheck join)

private def parts : List (List (Nat × Nat)) :=
  [part00Rows, part01Rows, part02Rows, part03Rows,
    part04Rows, part05Rows, part06Rows, part07Rows,
    part08Rows, part09Rows, part10Rows, part11Rows,
    part12Rows, part13Rows, part14Rows, part15Rows]

private theorem checked : DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.check parts = true := by native_decide

theorem part00Gate :
    part00Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨0, by decide⟩

def part00 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part00Rows part00Gate

theorem part01Gate :
    part01Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨1, by decide⟩

def part01 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part01Rows part01Gate

theorem part02Gate :
    part02Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨2, by decide⟩

def part02 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part02Rows part02Gate

theorem part03Gate :
    part03Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨3, by decide⟩

def part03 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part03Rows part03Gate

theorem part04Gate :
    part04Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨4, by decide⟩

def part04 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part04Rows part04Gate

theorem part05Gate :
    part05Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨5, by decide⟩

def part05 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part05Rows part05Gate

theorem part06Gate :
    part06Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨6, by decide⟩

def part06 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part06Rows part06Gate

theorem part07Gate :
    part07Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨7, by decide⟩

def part07 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part07Rows part07Gate

theorem part08Gate :
    part08Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨8, by decide⟩

def part08 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part08Rows part08Gate

theorem part09Gate :
    part09Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨9, by decide⟩

def part09 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part09Rows part09Gate

theorem part10Gate :
    part10Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨10, by decide⟩

def part10 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part10Rows part10Gate

theorem part11Gate :
    part11Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨11, by decide⟩

def part11 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part11Rows part11Gate

theorem part12Gate :
    part12Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨12, by decide⟩

def part12 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part12Rows part12Gate

theorem part13Gate :
    part13Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨13, by decide⟩

def part13 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part13Rows part13Gate

theorem part14Gate :
    part14Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨14, by decide⟩

def part14 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part14Rows part14Gate

theorem part15Gate :
    part15Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)=true :=
  DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck.partGate checked ⟨15, by decide⟩

def part15 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second_binding part15Rows part15Gate

def certified : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext := join [part00, part01, part02, part03, part04, part05, part06, part07, part08, part09, part10, part11, part12, part13, part14, part15]

end DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.Common001
end
