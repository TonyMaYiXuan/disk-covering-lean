module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.Common000.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.Common000.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16First.Common000

@[no_expose] def parts : List (List (Nat × Nat)) :=
  [part00Rows, part01Rows, part02Rows, part03Rows, part04Rows, part05Rows, part06Rows, part07Rows, part08Rows, part09Rows, part10Rows, part11Rows, part12Rows, part13Rows, part14Rows, part15Rows]

private theorem checks : B16FirstExits.checkCommon parts = true := by native_decide

private theorem partGate (i : Fin parts.length) :
    parts[i.val].all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon) = true := by
  have h := checks
  rw [B16FirstExits.checkCommon_eq] at h
  exact List.all_eq_true.mp h _ (List.getElem_mem i.isLt)

theorem part00Gate :
    part00Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨0, by decide⟩

def part00 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part00Rows part00Gate

theorem part01Gate :
    part01Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨1, by decide⟩

def part01 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part01Rows part01Gate

theorem part02Gate :
    part02Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨2, by decide⟩

def part02 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part02Rows part02Gate

theorem part03Gate :
    part03Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨3, by decide⟩

def part03 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part03Rows part03Gate

theorem part04Gate :
    part04Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨4, by decide⟩

def part04 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part04Rows part04Gate

theorem part05Gate :
    part05Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨5, by decide⟩

def part05 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part05Rows part05Gate

theorem part06Gate :
    part06Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨6, by decide⟩

def part06 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part06Rows part06Gate

theorem part07Gate :
    part07Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨7, by decide⟩

def part07 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part07Rows part07Gate

theorem part08Gate :
    part08Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨8, by decide⟩

def part08 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part08Rows part08Gate

theorem part09Gate :
    part09Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨9, by decide⟩

def part09 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part09Rows part09Gate

theorem part10Gate :
    part10Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨10, by decide⟩

def part10 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part10Rows part10Gate

theorem part11Gate :
    part11Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨11, by decide⟩

def part11 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part11Rows part11Gate

theorem part12Gate :
    part12Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨12, by decide⟩

def part12 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part12Rows part12Gate

theorem part13Gate :
    part13Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨13, by decide⟩

def part13 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part13Rows part13Gate

theorem part14Gate :
    part14Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨14, by decide⟩

def part14 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part14Rows part14Gate

theorem part15Gate :
    part15Rows.all (directCheck B16FirstExits.fetch B16Context.firstContext B16Context.firstCommon)=true :=
  partGate ⟨15, by decide⟩

def part15 : Block 15 B16Context.firstContext :=
  direct 15 B16FirstExits.fetch B16Context.firstContext B16Context.firstData B16Context.first_binding part15Rows part15Gate

def certified : Block 15 B16Context.firstContext := join [part00, part01, part02, part03, part04, part05, part06, part07, part08, part09, part10, part11, part12, part13, part14, part15]

end DiskCovering.N27.Posterior.Product.B16First.Common000
