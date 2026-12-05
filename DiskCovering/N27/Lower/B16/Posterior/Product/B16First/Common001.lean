module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.Common001.Data
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.Common001.Data
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16First.Common001

@[no_expose] def parts : List (List (Nat × Nat)) :=
  [part00Rows, part01Rows, part02Rows, part03Rows, part04Rows, part05Rows, part06Rows]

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

def certified : Block 15 B16Context.firstContext := join [part00, part01, part02, part03, part04, part05, part06]

end DiskCovering.N27.Posterior.Product.B16First.Common001
