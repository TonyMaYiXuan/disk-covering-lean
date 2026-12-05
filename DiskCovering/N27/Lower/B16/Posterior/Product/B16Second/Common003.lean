module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Second.Common003.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Second.Common003.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16Second.CommonCheck
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16Second.CommonCheck
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondColumns
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondColumns

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Second.Common003

private def parts : List (List (Nat × Nat)) :=
  [part00Rows, part01Rows, part02Rows, part03Rows,
    part04Rows, part05Rows, part06Rows, part07Rows,
    part08Rows, part09Rows]

private theorem checked : CommonCheck.check parts = true := by native_decide

theorem part00Gate :
    part00Rows.all (directCheck B16SecondExits.fetch B16Context.secondContext B16Context.secondCommon)=true :=
  CommonCheck.partGate checked ⟨0, by decide⟩

def part00 : Block 15 B16Context.secondContext :=
  direct 15 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding part00Rows part00Gate

theorem part01Gate :
    part01Rows.all (directCheck B16SecondExits.fetch B16Context.secondContext B16Context.secondCommon)=true :=
  CommonCheck.partGate checked ⟨1, by decide⟩

def part01 : Block 15 B16Context.secondContext :=
  direct 15 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding part01Rows part01Gate

theorem part02Gate :
    part02Rows.all (directCheck B16SecondExits.fetch B16Context.secondContext B16Context.secondCommon)=true :=
  CommonCheck.partGate checked ⟨2, by decide⟩

def part02 : Block 15 B16Context.secondContext :=
  direct 15 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding part02Rows part02Gate

theorem part03Gate :
    part03Rows.all (directCheck B16SecondExits.fetch B16Context.secondContext B16Context.secondCommon)=true :=
  CommonCheck.partGate checked ⟨3, by decide⟩

def part03 : Block 15 B16Context.secondContext :=
  direct 15 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding part03Rows part03Gate

theorem part04Gate :
    part04Rows.all (directCheck B16SecondExits.fetch B16Context.secondContext B16Context.secondCommon)=true :=
  CommonCheck.partGate checked ⟨4, by decide⟩

def part04 : Block 15 B16Context.secondContext :=
  direct 15 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding part04Rows part04Gate

theorem part05Gate :
    part05Rows.all (directCheck B16SecondExits.fetch B16Context.secondContext B16Context.secondCommon)=true :=
  CommonCheck.partGate checked ⟨5, by decide⟩

def part05 : Block 15 B16Context.secondContext :=
  direct 15 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding part05Rows part05Gate

theorem part06Gate :
    part06Rows.all (directCheck B16SecondExits.fetch B16Context.secondContext B16Context.secondCommon)=true :=
  CommonCheck.partGate checked ⟨6, by decide⟩

def part06 : Block 15 B16Context.secondContext :=
  direct 15 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding part06Rows part06Gate

theorem part07Gate :
    part07Rows.all (directCheck B16SecondExits.fetch B16Context.secondContext B16Context.secondCommon)=true :=
  CommonCheck.partGate checked ⟨7, by decide⟩

def part07 : Block 15 B16Context.secondContext :=
  direct 15 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding part07Rows part07Gate

theorem part08Gate :
    part08Rows.all (directCheck B16SecondExits.fetch B16Context.secondContext B16Context.secondCommon)=true :=
  CommonCheck.partGate checked ⟨8, by decide⟩

def part08 : Block 15 B16Context.secondContext :=
  direct 15 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding part08Rows part08Gate

theorem part09Gate :
    part09Rows.all (directCheck B16SecondExits.fetch B16Context.secondContext B16Context.secondCommon)=true :=
  CommonCheck.partGate checked ⟨9, by decide⟩

def part09 : Block 15 B16Context.secondContext :=
  direct 15 B16SecondExits.fetch B16Context.secondContext B16Context.secondData B16Context.second_binding part09Rows part09Gate

def certified : Block 15 B16Context.secondContext := join [part00, part01, part02, part03, part04, part05, part06, part07, part08, part09]

end DiskCovering.N27.Posterior.Product.B16Second.Common003
