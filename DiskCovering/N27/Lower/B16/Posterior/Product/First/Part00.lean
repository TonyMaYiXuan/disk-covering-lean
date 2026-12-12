module

public import DiskCovering.N27.Lower.B16.Posterior.Product.First.Data.Common000
meta import DiskCovering.N27.Lower.B16.Posterior.Product.First.Data.Common000
public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle01
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle01
public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle00
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle00
public import DiskCovering.N27.Lower.B16.Posterior.Product.First.Data.Common001
meta import DiskCovering.N27.Lower.B16.Posterior.Product.First.Data.Common001
public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N27.Lower.B16.Posterior.Product.First.Data.Residual000
meta import DiskCovering.N27.Lower.B16.Posterior.Product.First.Data.Residual000
public import DiskCovering.N27.Lower.B16.Posterior.Product.First.Data.Residual001
meta import DiskCovering.N27.Lower.B16.Posterior.Product.First.Data.Residual001

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.First.B16First.Common000
open Data.B16First.Common000 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows part07Rows part08Rows part09Rows part10Rows part11Rows part12Rows part13Rows part14Rows part15Rows)
open Residual.Posterior.Product (Block direct directCheck join)
open DiskCovering.Geometry.Basic (length)

@[no_expose] def parts : List (List (Nat × Nat)) :=
  [part00Rows, part01Rows, part02Rows, part03Rows, part04Rows, part05Rows, part06Rows, part07Rows, part08Rows, part09Rows, part10Rows, part11Rows, part12Rows, part13Rows, part14Rows, part15Rows]

private theorem checks : DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.checkCommon parts = true := by native_decide

private theorem partGate (i : Fin parts.length) :
    parts[i.val].all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon) = true := by
  have h := checks
  rw [DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.checkCommon_eq] at h
  exact List.all_eq_true.mp h _ (List.getElem_mem i.isLt)

theorem part00Gate :
    part00Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨0, by decide⟩

def part00 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part00Rows part00Gate

theorem part01Gate :
    part01Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨1, by decide⟩

def part01 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part01Rows part01Gate

theorem part02Gate :
    part02Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨2, by decide⟩

def part02 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part02Rows part02Gate

theorem part03Gate :
    part03Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨3, by decide⟩

def part03 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part03Rows part03Gate

theorem part04Gate :
    part04Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨4, by decide⟩

def part04 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part04Rows part04Gate

theorem part05Gate :
    part05Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨5, by decide⟩

def part05 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part05Rows part05Gate

theorem part06Gate :
    part06Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨6, by decide⟩

def part06 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part06Rows part06Gate

theorem part07Gate :
    part07Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨7, by decide⟩

def part07 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part07Rows part07Gate

theorem part08Gate :
    part08Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨8, by decide⟩

def part08 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part08Rows part08Gate

theorem part09Gate :
    part09Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨9, by decide⟩

def part09 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part09Rows part09Gate

theorem part10Gate :
    part10Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨10, by decide⟩

def part10 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part10Rows part10Gate

theorem part11Gate :
    part11Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨11, by decide⟩

def part11 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part11Rows part11Gate

theorem part12Gate :
    part12Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨12, by decide⟩

def part12 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part12Rows part12Gate

theorem part13Gate :
    part13Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨13, by decide⟩

def part13 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part13Rows part13Gate

theorem part14Gate :
    part14Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨14, by decide⟩

def part14 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part14Rows part14Gate

theorem part15Gate :
    part15Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨15, by decide⟩

def part15 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part15Rows part15Gate

def certified : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext := join [part00, part01, part02, part03, part04, part05, part06, part07, part08, part09, part10, part11, part12, part13, part14, part15]

end DiskCovering.N27.Lower.B16.Posterior.Product.First.B16First.Common000
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.First.B16First.Common001
open Data.B16First.Common001 (part00Rows part01Rows part02Rows part03Rows part04Rows part05Rows part06Rows)
open Residual.Posterior.Product (Block direct directCheck join)
open DiskCovering.Geometry.Basic (length)

@[no_expose] def parts : List (List (Nat × Nat)) :=
  [part00Rows, part01Rows, part02Rows, part03Rows, part04Rows, part05Rows, part06Rows]

private theorem checks : DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.checkCommon parts = true := by native_decide

private theorem partGate (i : Fin parts.length) :
    parts[i.val].all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon) = true := by
  have h := checks
  rw [DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.checkCommon_eq] at h
  exact List.all_eq_true.mp h _ (List.getElem_mem i.isLt)

theorem part00Gate :
    part00Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨0, by decide⟩

def part00 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part00Rows part00Gate

theorem part01Gate :
    part01Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨1, by decide⟩

def part01 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part01Rows part01Gate

theorem part02Gate :
    part02Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨2, by decide⟩

def part02 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part02Rows part02Gate

theorem part03Gate :
    part03Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨3, by decide⟩

def part03 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part03Rows part03Gate

theorem part04Gate :
    part04Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨4, by decide⟩

def part04 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part04Rows part04Gate

theorem part05Gate :
    part05Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨5, by decide⟩

def part05 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part05Rows part05Gate

theorem part06Gate :
    part06Rows.all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstCommon)=true :=
  partGate ⟨6, by decide⟩

def part06 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  direct 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding part06Rows part06Gate

def certified : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext := join [part00, part01, part02, part03, part04, part05, part06]

end DiskCovering.N27.Lower.B16.Posterior.Product.First.B16First.Common001
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.First.B16First

def address : Array Nat := #[
  825, 0, 826, 1, 827, 828, 829, 830, 831, 832, 2, 833, 3, 834, 835, 836, 837, 4, 5, 6, 7, 544, 545,
  8, 838, 546, 9, 10, 11, 839, 12, 13, 840, 841, 14, 15, 16, 17, 842, 18, 19, 20, 21, 22, 23, 24, 25,
  26, 27, 28, 29, 843, 30, 31, 844, 845, 32, 33, 34, 35, 36, 37, 38, 846, 39, 40, 847, 848, 41, 42,
  43, 849, 850, 44, 45, 851, 46, 47, 48, 852, 49, 50, 51, 52, 53, 54, 55, 56, 57, 853, 58, 59, 854, 60,
  61, 855, 62, 63, 64, 856, 857, 65, 66, 67, 858, 859, 860, 68, 861, 862, 863, 69, 70, 71, 72, 73, 864,
  865, 866, 867, 74, 868, 869, 870, 871, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90,
  91, 92, 93, 872, 873, 94, 95, 96, 97, 98, 99, 874, 875, 876, 100, 101, 877, 102, 103, 878, 879, 104, 105, 106,
  107, 108, 109, 110, 111, 880, 881, 882, 112, 547, 113, 114, 115, 548, 116, 883, 884, 885, 117, 549, 118, 550, 886,
  887, 119, 888, 889, 120, 890, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 891, 132, 892, 893, 894, 895, 896,
  897, 133, 898, 134, 899, 900, 901, 902, 135, 136, 137, 138, 551, 552, 139, 140, 141, 142, 143, 144, 145, 553, 146,
  147, 148, 149, 150, 151, 152, 153, 154, 155, 554, 555, 156, 556, 557, 157, 158, 159, 160, 161, 162, 163, 558, 164, 165,
  166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 559, 560, 561, 180, 181, 182, 183, 184, 562,
  185, 186, 903, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207,
  208, 209, 563, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 904, 229,
  905, 906, 907, 908, 909, 910, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 564, 565, 242, 566, 243,
  244, 245, 246, 247, 567, 568, 248, 569, 570, 249, 571, 572, 250, 251, 252, 573, 574, 575, 576, 911, 253, 577, 254, 912,
  913, 255, 256, 257, 578, 579, 258, 259, 580, 260, 581, 582, 583, 584, 914, 261, 262, 263, 264, 265, 266, 267, 268,
  269, 270, 271, 585, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 586, 587, 283, 588, 589, 284, 590, 591, 285,
  286, 287, 288, 289, 592, 593, 290, 594, 595, 915, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303,
  596, 597, 304, 598, 599, 305, 306, 307, 308, 600, 601, 309, 602, 603, 604, 310, 605, 606, 311, 312, 313, 314, 607, 315,
  316, 608, 317, 318, 319, 609, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 610, 611, 612, 332, 333, 334,
  335, 336, 337, 338, 339, 340, 613, 341, 342, 614, 343, 344, 345, 346, 347, 348, 916, 349, 350, 351, 352, 353, 354,
  615, 355, 356, 357, 358, 359, 360, 361, 616, 617, 362, 363, 364, 618, 619, 620, 365, 366, 367, 368, 369, 370, 371, 372,
  373, 374, 375, 376, 377, 621, 622, 378, 379, 380, 623, 381, 624, 382, 383, 384, 385, 625, 386, 387, 388, 389, 390,
  391, 392, 393, 394, 626, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 627, 405, 406, 407, 408, 409, 410, 411, 412,
  413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 628, 429, 629, 917, 430, 630, 631,
  431, 432, 433, 632, 434, 633, 435, 634, 635, 436, 437, 438, 439, 440, 441, 636, 442, 443, 444, 445, 446, 447, 448, 449,
  637, 450, 451, 452, 453, 454, 455, 638, 456, 639, 457, 458, 459, 460, 640, 461, 462, 463, 464, 465, 466, 467, 918, 468,
  919, 920, 921, 922, 923, 924, 469, 470, 471, 472, 641, 473, 474, 475, 642, 476, 477, 478, 479, 643, 480, 481, 482,
  483, 484, 485, 486, 487, 488, 644, 645, 646, 647, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502,
  503, 504, 505, 506, 507, 508, 509, 648, 649, 510, 650, 651, 511, 512, 652, 653, 513, 514, 654, 655, 656, 657, 515,
  658, 659, 660, 661, 662, 516, 663, 517, 664, 665, 518, 666, 519, 667, 668, 669, 670, 671, 672, 520, 521, 673, 522, 523,
  524, 525, 526, 674, 675, 527, 528, 676, 677, 678, 679, 529, 680, 681, 682, 683, 530, 531, 532, 533, 534, 684, 685,
  686, 687, 535, 688, 689, 690, 691, 692, 536, 537, 693, 694, 538, 539, 695, 696, 697, 540, 698, 541, 542, 699, 543, 700,
  701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724
]

end DiskCovering.N27.Lower.B16.Posterior.Product.First.B16First
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.First.B16First.Residual000
open Data.B16First.Residual000 (part00Code part00Exits part00Keys part01Code part01Exits part01Keys part02Code part02Exits part02Keys part03Code part03Exits part03Keys part04Code part04Exits part04Keys)
open Residual.Posterior.Product (Block join)
open DiskCovering.Geometry.Basic (length)

@[no_expose] def parts : List DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.ResidualPart :=
  [⟨part00Exits, part00Keys, part00Code⟩,
   ⟨part01Exits, part01Keys, part01Code⟩,
   ⟨part02Exits, part02Keys, part02Code⟩,
   ⟨part03Exits, part03Keys, part03Code⟩,
   ⟨part04Exits, part04Keys, part04Code⟩]

private theorem checks : DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.checkResidual DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values parts = true := by
  native_decide

private theorem partGate (i : Fin parts.length) :
    gate16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData
      DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values parts[i.val].exits parts[i.val].keys parts[i.val].code = true := by
  have h := checks
  rw [DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.checkResidual_eq] at h
  exact List.all_eq_true.mp h _ (List.getElem_mem i.isLt)

theorem part00Gate : gate16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData
    DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part00Exits part00Keys part00Code=true :=
  partGate ⟨0, by decide⟩

def part00 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  result16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part00Exits part00Keys part00Code part00Gate

theorem part01Gate : gate16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData
    DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part01Exits part01Keys part01Code=true :=
  partGate ⟨1, by decide⟩

def part01 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  result16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part01Exits part01Keys part01Code part01Gate

theorem part02Gate : gate16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData
    DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part02Exits part02Keys part02Code=true :=
  partGate ⟨2, by decide⟩

def part02 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  result16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part02Exits part02Keys part02Code part02Gate

theorem part03Gate : gate16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData
    DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part03Exits part03Keys part03Code=true :=
  partGate ⟨3, by decide⟩

def part03 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  result16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part03Exits part03Keys part03Code part03Gate

theorem part04Gate : gate16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData
    DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part04Exits part04Keys part04Code=true :=
  partGate ⟨4, by decide⟩

def part04 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  result16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part04Exits part04Keys part04Code part04Gate

def certified : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext := join [part00, part01, part02, part03, part04]

end DiskCovering.N27.Lower.B16.Posterior.Product.First.B16First.Residual000
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.First.B16First.Residual001
open Data.B16First.Residual001 (part00Code part00Exits part00Keys part01Code part01Exits part01Keys part02Code part02Exits part02Keys)
open Residual.Posterior.Product (Block join)
open DiskCovering.Geometry.Basic (length)

@[no_expose] def parts : List DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.ResidualPart :=
  [⟨part00Exits, part00Keys, part00Code⟩,
   ⟨part01Exits, part01Keys, part01Code⟩,
   ⟨part02Exits, part02Keys, part02Code⟩]

private theorem checks : DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.checkResidual DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values parts = true := by
  native_decide

private theorem partGate (i : Fin parts.length) :
    gate16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData
      DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values parts[i.val].exits parts[i.val].keys parts[i.val].code = true := by
  have h := checks
  rw [DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.checkResidual_eq] at h
  exact List.all_eq_true.mp h _ (List.getElem_mem i.isLt)

theorem part00Gate : gate16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData
    DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part00Exits part00Keys part00Code=true :=
  partGate ⟨0, by decide⟩

def part00 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  result16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part00Exits part00Keys part00Code part00Gate

theorem part01Gate : gate16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData
    DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part01Exits part01Keys part01Code=true :=
  partGate ⟨1, by decide⟩

def part01 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  result16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part01Exits part01Keys part01Code part01Gate

theorem part02Gate : gate16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData
    DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part02Exits part02Keys part02Code=true :=
  partGate ⟨2, by decide⟩

def part02 : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext :=
  result16 DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstData DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first_binding DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstColumns.values part02Exits part02Keys part02Code part02Gate

def certified : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext := join [part00, part01, part02]

end DiskCovering.N27.Lower.B16.Posterior.Product.First.B16First.Residual001
end
