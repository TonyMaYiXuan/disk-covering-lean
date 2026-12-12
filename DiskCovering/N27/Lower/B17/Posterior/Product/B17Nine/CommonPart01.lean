module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Data.CommonPart01
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Data.CommonPart01
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check

private def groups : List (List (List (Nat × Nat))) := [
  [Data.Common013.part205Rows, Data.Common013.part206Rows, Data.Common013.part207Rows, Data.Common013.part208Rows, Data.Common013.part209Rows, Data.Common013.part210Rows, Data.Common013.part211Rows, Data.Common013.part212Rows, Data.Common013.part213Rows, Data.Common013.part214Rows, Data.Common013.part215Rows, Data.Common013.part216Rows, Data.Common013.part217Rows, Data.Common013.part218Rows, Data.Common013.part219Rows, Data.Common013.part220Rows],
  [Data.Common014.part221Rows, Data.Common014.part222Rows, Data.Common014.part223Rows, Data.Common014.part224Rows, Data.Common014.part225Rows, Data.Common014.part226Rows, Data.Common014.part227Rows, Data.Common014.part228Rows, Data.Common014.part229Rows, Data.Common014.part230Rows, Data.Common014.part231Rows, Data.Common014.part232Rows, Data.Common014.part233Rows, Data.Common014.part234Rows, Data.Common014.part235Rows],
  [Data.Common015.part236Rows, Data.Common015.part237Rows, Data.Common015.part238Rows, Data.Common015.part239Rows, Data.Common015.part240Rows, Data.Common015.part241Rows, Data.Common015.part242Rows, Data.Common015.part243Rows, Data.Common015.part244Rows, Data.Common015.part245Rows, Data.Common015.part246Rows, Data.Common015.part247Rows, Data.Common015.part248Rows, Data.Common015.part249Rows, Data.Common015.part250Rows, Data.Common015.part251Rows],
  [Data.Common016.part252Rows, Data.Common016.part253Rows, Data.Common016.part254Rows, Data.Common016.part255Rows, Data.Common016.part256Rows, Data.Common016.part257Rows, Data.Common016.part258Rows, Data.Common016.part259Rows, Data.Common016.part260Rows, Data.Common016.part261Rows, Data.Common016.part262Rows, Data.Common016.part263Rows, Data.Common016.part264Rows, Data.Common016.part265Rows, Data.Common016.part266Rows, Data.Common016.part267Rows],
  [Data.Common017.part268Rows, Data.Common017.part269Rows, Data.Common017.part270Rows, Data.Common017.part271Rows, Data.Common017.part272Rows, Data.Common017.part273Rows, Data.Common017.part274Rows, Data.Common017.part275Rows, Data.Common017.part276Rows, Data.Common017.part277Rows, Data.Common017.part278Rows, Data.Common017.part279Rows, Data.Common017.part280Rows, Data.Common017.part281Rows, Data.Common017.part282Rows, Data.Common017.part283Rows],
  [Data.Common018.part284Rows, Data.Common018.part285Rows, Data.Common018.part286Rows, Data.Common018.part287Rows, Data.Common018.part288Rows, Data.Common018.part289Rows, Data.Common018.part290Rows, Data.Common018.part291Rows, Data.Common018.part292Rows, Data.Common018.part293Rows, Data.Common018.part294Rows, Data.Common018.part295Rows, Data.Common018.part296Rows, Data.Common018.part297Rows, Data.Common018.part298Rows, Data.Common018.part299Rows],
  [Data.Common019.part300Rows, Data.Common019.part301Rows, Data.Common019.part302Rows, Data.Common019.part303Rows, Data.Common019.part304Rows, Data.Common019.part305Rows, Data.Common019.part306Rows, Data.Common019.part307Rows, Data.Common019.part308Rows, Data.Common019.part309Rows, Data.Common019.part310Rows, Data.Common019.part311Rows, Data.Common019.part312Rows, Data.Common019.part313Rows, Data.Common019.part314Rows],
  [Data.Common020.part315Rows, Data.Common020.part316Rows, Data.Common020.part317Rows, Data.Common020.part318Rows, Data.Common020.part319Rows, Data.Common020.part320Rows, Data.Common020.part321Rows, Data.Common020.part322Rows, Data.Common020.part323Rows, Data.Common020.part324Rows, Data.Common020.part325Rows, Data.Common020.part326Rows, Data.Common020.part327Rows, Data.Common020.part328Rows, Data.Common020.part329Rows, Data.Common020.part330Rows],
  [Data.Common021.part331Rows, Data.Common021.part332Rows, Data.Common021.part333Rows, Data.Common021.part334Rows, Data.Common021.part335Rows, Data.Common021.part336Rows, Data.Common021.part337Rows, Data.Common021.part338Rows, Data.Common021.part339Rows, Data.Common021.part340Rows, Data.Common021.part341Rows, Data.Common021.part342Rows, Data.Common021.part343Rows, Data.Common021.part344Rows, Data.Common021.part345Rows, Data.Common021.part346Rows],
  [Data.Common022.part347Rows, Data.Common022.part348Rows, Data.Common022.part349Rows, Data.Common022.part350Rows, Data.Common022.part351Rows, Data.Common022.part352Rows, Data.Common022.part353Rows, Data.Common022.part354Rows, Data.Common022.part355Rows, Data.Common022.part356Rows, Data.Common022.part357Rows, Data.Common022.part358Rows, Data.Common022.part359Rows, Data.Common022.part360Rows, Data.Common022.part361Rows, Data.Common022.part362Rows],
  [Data.Common023.part363Rows, Data.Common023.part364Rows, Data.Common023.part365Rows, Data.Common023.part366Rows, Data.Common023.part367Rows, Data.Common023.part368Rows, Data.Common023.part369Rows, Data.Common023.part370Rows, Data.Common023.part371Rows, Data.Common023.part372Rows, Data.Common023.part373Rows, Data.Common023.part374Rows, Data.Common023.part375Rows, Data.Common023.part376Rows, Data.Common023.part377Rows, Data.Common023.part378Rows],
  [Data.Common024.part379Rows, Data.Common024.part380Rows, Data.Common024.part381Rows, Data.Common024.part382Rows, Data.Common024.part383Rows, Data.Common024.part384Rows, Data.Common024.part385Rows, Data.Common024.part386Rows, Data.Common024.part387Rows, Data.Common024.part388Rows, Data.Common024.part389Rows, Data.Common024.part390Rows, Data.Common024.part391Rows, Data.Common024.part392Rows, Data.Common024.part393Rows],
  [Data.Common025.part394Rows, Data.Common025.part395Rows, Data.Common025.part396Rows, Data.Common025.part397Rows, Data.Common025.part398Rows, Data.Common025.part399Rows, Data.Common025.part400Rows, Data.Common025.part401Rows, Data.Common025.part402Rows, Data.Common025.part403Rows, Data.Common025.part404Rows, Data.Common025.part405Rows, Data.Common025.part406Rows, Data.Common025.part407Rows, Data.Common025.part408Rows, Data.Common025.part409Rows]
]

private theorem checked : DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.checkGroups groups = true := by native_decide

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common013
open Data.Common013 (part205Rows part206Rows part207Rows part208Rows part209Rows part210Rows part211Rows part212Rows part213Rows part214Rows part215Rows part216Rows part217Rows part218Rows part219Rows part220Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part205Gate :
    part205Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨0, by decide⟩
def part205 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part205Rows part205Gate

theorem part206Gate :
    part206Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨1, by decide⟩
def part206 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part206Rows part206Gate

theorem part207Gate :
    part207Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨2, by decide⟩
def part207 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part207Rows part207Gate

theorem part208Gate :
    part208Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨3, by decide⟩
def part208 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part208Rows part208Gate

theorem part209Gate :
    part209Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨4, by decide⟩
def part209 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part209Rows part209Gate

theorem part210Gate :
    part210Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨5, by decide⟩
def part210 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part210Rows part210Gate

theorem part211Gate :
    part211Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨6, by decide⟩
def part211 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part211Rows part211Gate

theorem part212Gate :
    part212Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨7, by decide⟩
def part212 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part212Rows part212Gate

theorem part213Gate :
    part213Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨8, by decide⟩
def part213 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part213Rows part213Gate

theorem part214Gate :
    part214Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨9, by decide⟩
def part214 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part214Rows part214Gate

theorem part215Gate :
    part215Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨10, by decide⟩
def part215 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part215Rows part215Gate

theorem part216Gate :
    part216Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨11, by decide⟩
def part216 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part216Rows part216Gate

theorem part217Gate :
    part217Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨12, by decide⟩
def part217 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part217Rows part217Gate

theorem part218Gate :
    part218Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨13, by decide⟩
def part218 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part218Rows part218Gate

theorem part219Gate :
    part219Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨14, by decide⟩
def part219 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part219Rows part219Gate

theorem part220Gate :
    part220Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨0, by decide⟩ ⟨15, by decide⟩
def part220 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part220Rows part220Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part205, part206, part207, part208, part209, part210, part211, part212, part213, part214, part215, part216, part217, part218, part219, part220]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common013
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common014
open Data.Common014 (part221Rows part222Rows part223Rows part224Rows part225Rows part226Rows part227Rows part228Rows part229Rows part230Rows part231Rows part232Rows part233Rows part234Rows part235Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part221Gate :
    part221Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨0, by decide⟩
def part221 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part221Rows part221Gate

theorem part222Gate :
    part222Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨1, by decide⟩
def part222 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part222Rows part222Gate

theorem part223Gate :
    part223Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨2, by decide⟩
def part223 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part223Rows part223Gate

theorem part224Gate :
    part224Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨3, by decide⟩
def part224 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part224Rows part224Gate

theorem part225Gate :
    part225Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨4, by decide⟩
def part225 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part225Rows part225Gate

theorem part226Gate :
    part226Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨5, by decide⟩
def part226 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part226Rows part226Gate

theorem part227Gate :
    part227Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨6, by decide⟩
def part227 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part227Rows part227Gate

theorem part228Gate :
    part228Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨7, by decide⟩
def part228 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part228Rows part228Gate

theorem part229Gate :
    part229Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨8, by decide⟩
def part229 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part229Rows part229Gate

theorem part230Gate :
    part230Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨9, by decide⟩
def part230 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part230Rows part230Gate

theorem part231Gate :
    part231Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨10, by decide⟩
def part231 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part231Rows part231Gate

theorem part232Gate :
    part232Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨11, by decide⟩
def part232 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part232Rows part232Gate

theorem part233Gate :
    part233Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨12, by decide⟩
def part233 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part233Rows part233Gate

theorem part234Gate :
    part234Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨13, by decide⟩
def part234 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part234Rows part234Gate

theorem part235Gate :
    part235Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨1, by decide⟩ ⟨14, by decide⟩
def part235 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part235Rows part235Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part221, part222, part223, part224, part225, part226, part227, part228, part229, part230, part231, part232, part233, part234, part235]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common014
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common015
open Data.Common015 (part236Rows part237Rows part238Rows part239Rows part240Rows part241Rows part242Rows part243Rows part244Rows part245Rows part246Rows part247Rows part248Rows part249Rows part250Rows part251Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part236Gate :
    part236Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨0, by decide⟩
def part236 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part236Rows part236Gate

theorem part237Gate :
    part237Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨1, by decide⟩
def part237 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part237Rows part237Gate

theorem part238Gate :
    part238Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨2, by decide⟩
def part238 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part238Rows part238Gate

theorem part239Gate :
    part239Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨3, by decide⟩
def part239 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part239Rows part239Gate

theorem part240Gate :
    part240Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨4, by decide⟩
def part240 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part240Rows part240Gate

theorem part241Gate :
    part241Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨5, by decide⟩
def part241 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part241Rows part241Gate

theorem part242Gate :
    part242Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨6, by decide⟩
def part242 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part242Rows part242Gate

theorem part243Gate :
    part243Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨7, by decide⟩
def part243 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part243Rows part243Gate

theorem part244Gate :
    part244Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨8, by decide⟩
def part244 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part244Rows part244Gate

theorem part245Gate :
    part245Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨9, by decide⟩
def part245 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part245Rows part245Gate

theorem part246Gate :
    part246Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨10, by decide⟩
def part246 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part246Rows part246Gate

theorem part247Gate :
    part247Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨11, by decide⟩
def part247 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part247Rows part247Gate

theorem part248Gate :
    part248Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨12, by decide⟩
def part248 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part248Rows part248Gate

theorem part249Gate :
    part249Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨13, by decide⟩
def part249 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part249Rows part249Gate

theorem part250Gate :
    part250Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨14, by decide⟩
def part250 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part250Rows part250Gate

theorem part251Gate :
    part251Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨2, by decide⟩ ⟨15, by decide⟩
def part251 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part251Rows part251Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part236, part237, part238, part239, part240, part241, part242, part243, part244, part245, part246, part247, part248, part249, part250, part251]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common015
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common016
open Data.Common016 (part252Rows part253Rows part254Rows part255Rows part256Rows part257Rows part258Rows part259Rows part260Rows part261Rows part262Rows part263Rows part264Rows part265Rows part266Rows part267Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part252Gate :
    part252Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨0, by decide⟩
def part252 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part252Rows part252Gate

theorem part253Gate :
    part253Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨1, by decide⟩
def part253 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part253Rows part253Gate

theorem part254Gate :
    part254Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨2, by decide⟩
def part254 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part254Rows part254Gate

theorem part255Gate :
    part255Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨3, by decide⟩
def part255 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part255Rows part255Gate

theorem part256Gate :
    part256Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨4, by decide⟩
def part256 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part256Rows part256Gate

theorem part257Gate :
    part257Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨5, by decide⟩
def part257 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part257Rows part257Gate

theorem part258Gate :
    part258Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨6, by decide⟩
def part258 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part258Rows part258Gate

theorem part259Gate :
    part259Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨7, by decide⟩
def part259 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part259Rows part259Gate

theorem part260Gate :
    part260Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨8, by decide⟩
def part260 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part260Rows part260Gate

theorem part261Gate :
    part261Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨9, by decide⟩
def part261 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part261Rows part261Gate

theorem part262Gate :
    part262Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨10, by decide⟩
def part262 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part262Rows part262Gate

theorem part263Gate :
    part263Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨11, by decide⟩
def part263 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part263Rows part263Gate

theorem part264Gate :
    part264Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨12, by decide⟩
def part264 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part264Rows part264Gate

theorem part265Gate :
    part265Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨13, by decide⟩
def part265 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part265Rows part265Gate

theorem part266Gate :
    part266Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨14, by decide⟩
def part266 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part266Rows part266Gate

theorem part267Gate :
    part267Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨3, by decide⟩ ⟨15, by decide⟩
def part267 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part267Rows part267Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part252, part253, part254, part255, part256, part257, part258, part259, part260, part261, part262, part263, part264, part265, part266, part267]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common016
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common017
open Data.Common017 (part268Rows part269Rows part270Rows part271Rows part272Rows part273Rows part274Rows part275Rows part276Rows part277Rows part278Rows part279Rows part280Rows part281Rows part282Rows part283Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part268Gate :
    part268Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨0, by decide⟩
def part268 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part268Rows part268Gate

theorem part269Gate :
    part269Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨1, by decide⟩
def part269 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part269Rows part269Gate

theorem part270Gate :
    part270Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨2, by decide⟩
def part270 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part270Rows part270Gate

theorem part271Gate :
    part271Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨3, by decide⟩
def part271 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part271Rows part271Gate

theorem part272Gate :
    part272Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨4, by decide⟩
def part272 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part272Rows part272Gate

theorem part273Gate :
    part273Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨5, by decide⟩
def part273 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part273Rows part273Gate

theorem part274Gate :
    part274Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨6, by decide⟩
def part274 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part274Rows part274Gate

theorem part275Gate :
    part275Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨7, by decide⟩
def part275 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part275Rows part275Gate

theorem part276Gate :
    part276Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨8, by decide⟩
def part276 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part276Rows part276Gate

theorem part277Gate :
    part277Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨9, by decide⟩
def part277 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part277Rows part277Gate

theorem part278Gate :
    part278Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨10, by decide⟩
def part278 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part278Rows part278Gate

theorem part279Gate :
    part279Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨11, by decide⟩
def part279 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part279Rows part279Gate

theorem part280Gate :
    part280Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨12, by decide⟩
def part280 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part280Rows part280Gate

theorem part281Gate :
    part281Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨13, by decide⟩
def part281 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part281Rows part281Gate

theorem part282Gate :
    part282Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨14, by decide⟩
def part282 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part282Rows part282Gate

theorem part283Gate :
    part283Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨4, by decide⟩ ⟨15, by decide⟩
def part283 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part283Rows part283Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part268, part269, part270, part271, part272, part273, part274, part275, part276, part277, part278, part279, part280, part281, part282, part283]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common017
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common018
open Data.Common018 (part284Rows part285Rows part286Rows part287Rows part288Rows part289Rows part290Rows part291Rows part292Rows part293Rows part294Rows part295Rows part296Rows part297Rows part298Rows part299Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part284Gate :
    part284Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨0, by decide⟩
def part284 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part284Rows part284Gate

theorem part285Gate :
    part285Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨1, by decide⟩
def part285 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part285Rows part285Gate

theorem part286Gate :
    part286Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨2, by decide⟩
def part286 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part286Rows part286Gate

theorem part287Gate :
    part287Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨3, by decide⟩
def part287 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part287Rows part287Gate

theorem part288Gate :
    part288Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨4, by decide⟩
def part288 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part288Rows part288Gate

theorem part289Gate :
    part289Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨5, by decide⟩
def part289 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part289Rows part289Gate

theorem part290Gate :
    part290Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨6, by decide⟩
def part290 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part290Rows part290Gate

theorem part291Gate :
    part291Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨7, by decide⟩
def part291 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part291Rows part291Gate

theorem part292Gate :
    part292Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨8, by decide⟩
def part292 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part292Rows part292Gate

theorem part293Gate :
    part293Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨9, by decide⟩
def part293 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part293Rows part293Gate

theorem part294Gate :
    part294Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨10, by decide⟩
def part294 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part294Rows part294Gate

theorem part295Gate :
    part295Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨11, by decide⟩
def part295 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part295Rows part295Gate

theorem part296Gate :
    part296Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨12, by decide⟩
def part296 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part296Rows part296Gate

theorem part297Gate :
    part297Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨13, by decide⟩
def part297 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part297Rows part297Gate

theorem part298Gate :
    part298Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨14, by decide⟩
def part298 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part298Rows part298Gate

theorem part299Gate :
    part299Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨5, by decide⟩ ⟨15, by decide⟩
def part299 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part299Rows part299Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part284, part285, part286, part287, part288, part289, part290, part291, part292, part293, part294, part295, part296, part297, part298, part299]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common018
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common019
open Data.Common019 (part300Rows part301Rows part302Rows part303Rows part304Rows part305Rows part306Rows part307Rows part308Rows part309Rows part310Rows part311Rows part312Rows part313Rows part314Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part300Gate :
    part300Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨0, by decide⟩
def part300 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part300Rows part300Gate

theorem part301Gate :
    part301Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨1, by decide⟩
def part301 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part301Rows part301Gate

theorem part302Gate :
    part302Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨2, by decide⟩
def part302 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part302Rows part302Gate

theorem part303Gate :
    part303Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨3, by decide⟩
def part303 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part303Rows part303Gate

theorem part304Gate :
    part304Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨4, by decide⟩
def part304 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part304Rows part304Gate

theorem part305Gate :
    part305Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨5, by decide⟩
def part305 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part305Rows part305Gate

theorem part306Gate :
    part306Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨6, by decide⟩
def part306 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part306Rows part306Gate

theorem part307Gate :
    part307Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨7, by decide⟩
def part307 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part307Rows part307Gate

theorem part308Gate :
    part308Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨8, by decide⟩
def part308 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part308Rows part308Gate

theorem part309Gate :
    part309Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨9, by decide⟩
def part309 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part309Rows part309Gate

theorem part310Gate :
    part310Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨10, by decide⟩
def part310 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part310Rows part310Gate

theorem part311Gate :
    part311Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨11, by decide⟩
def part311 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part311Rows part311Gate

theorem part312Gate :
    part312Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨12, by decide⟩
def part312 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part312Rows part312Gate

theorem part313Gate :
    part313Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨13, by decide⟩
def part313 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part313Rows part313Gate

theorem part314Gate :
    part314Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨6, by decide⟩ ⟨14, by decide⟩
def part314 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part314Rows part314Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part300, part301, part302, part303, part304, part305, part306, part307, part308, part309, part310, part311, part312, part313, part314]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common019
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common020
open Data.Common020 (part315Rows part316Rows part317Rows part318Rows part319Rows part320Rows part321Rows part322Rows part323Rows part324Rows part325Rows part326Rows part327Rows part328Rows part329Rows part330Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part315Gate :
    part315Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨0, by decide⟩
def part315 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part315Rows part315Gate

theorem part316Gate :
    part316Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨1, by decide⟩
def part316 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part316Rows part316Gate

theorem part317Gate :
    part317Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨2, by decide⟩
def part317 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part317Rows part317Gate

theorem part318Gate :
    part318Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨3, by decide⟩
def part318 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part318Rows part318Gate

theorem part319Gate :
    part319Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨4, by decide⟩
def part319 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part319Rows part319Gate

theorem part320Gate :
    part320Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨5, by decide⟩
def part320 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part320Rows part320Gate

theorem part321Gate :
    part321Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨6, by decide⟩
def part321 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part321Rows part321Gate

theorem part322Gate :
    part322Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨7, by decide⟩
def part322 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part322Rows part322Gate

theorem part323Gate :
    part323Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨8, by decide⟩
def part323 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part323Rows part323Gate

theorem part324Gate :
    part324Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨9, by decide⟩
def part324 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part324Rows part324Gate

theorem part325Gate :
    part325Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨10, by decide⟩
def part325 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part325Rows part325Gate

theorem part326Gate :
    part326Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨11, by decide⟩
def part326 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part326Rows part326Gate

theorem part327Gate :
    part327Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨12, by decide⟩
def part327 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part327Rows part327Gate

theorem part328Gate :
    part328Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨13, by decide⟩
def part328 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part328Rows part328Gate

theorem part329Gate :
    part329Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨14, by decide⟩
def part329 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part329Rows part329Gate

theorem part330Gate :
    part330Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨7, by decide⟩ ⟨15, by decide⟩
def part330 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part330Rows part330Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part315, part316, part317, part318, part319, part320, part321, part322, part323, part324, part325, part326, part327, part328, part329, part330]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common020
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common021
open Data.Common021 (part331Rows part332Rows part333Rows part334Rows part335Rows part336Rows part337Rows part338Rows part339Rows part340Rows part341Rows part342Rows part343Rows part344Rows part345Rows part346Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part331Gate :
    part331Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨0, by decide⟩
def part331 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part331Rows part331Gate

theorem part332Gate :
    part332Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨1, by decide⟩
def part332 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part332Rows part332Gate

theorem part333Gate :
    part333Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨2, by decide⟩
def part333 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part333Rows part333Gate

theorem part334Gate :
    part334Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨3, by decide⟩
def part334 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part334Rows part334Gate

theorem part335Gate :
    part335Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨4, by decide⟩
def part335 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part335Rows part335Gate

theorem part336Gate :
    part336Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨5, by decide⟩
def part336 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part336Rows part336Gate

theorem part337Gate :
    part337Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨6, by decide⟩
def part337 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part337Rows part337Gate

theorem part338Gate :
    part338Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨7, by decide⟩
def part338 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part338Rows part338Gate

theorem part339Gate :
    part339Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨8, by decide⟩
def part339 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part339Rows part339Gate

theorem part340Gate :
    part340Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨9, by decide⟩
def part340 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part340Rows part340Gate

theorem part341Gate :
    part341Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨10, by decide⟩
def part341 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part341Rows part341Gate

theorem part342Gate :
    part342Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨11, by decide⟩
def part342 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part342Rows part342Gate

theorem part343Gate :
    part343Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨12, by decide⟩
def part343 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part343Rows part343Gate

theorem part344Gate :
    part344Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨13, by decide⟩
def part344 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part344Rows part344Gate

theorem part345Gate :
    part345Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨14, by decide⟩
def part345 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part345Rows part345Gate

theorem part346Gate :
    part346Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨8, by decide⟩ ⟨15, by decide⟩
def part346 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part346Rows part346Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part331, part332, part333, part334, part335, part336, part337, part338, part339, part340, part341, part342, part343, part344, part345, part346]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common021
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common022
open Data.Common022 (part347Rows part348Rows part349Rows part350Rows part351Rows part352Rows part353Rows part354Rows part355Rows part356Rows part357Rows part358Rows part359Rows part360Rows part361Rows part362Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part347Gate :
    part347Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨0, by decide⟩
def part347 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part347Rows part347Gate

theorem part348Gate :
    part348Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨1, by decide⟩
def part348 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part348Rows part348Gate

theorem part349Gate :
    part349Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨2, by decide⟩
def part349 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part349Rows part349Gate

theorem part350Gate :
    part350Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨3, by decide⟩
def part350 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part350Rows part350Gate

theorem part351Gate :
    part351Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨4, by decide⟩
def part351 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part351Rows part351Gate

theorem part352Gate :
    part352Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨5, by decide⟩
def part352 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part352Rows part352Gate

theorem part353Gate :
    part353Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨6, by decide⟩
def part353 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part353Rows part353Gate

theorem part354Gate :
    part354Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨7, by decide⟩
def part354 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part354Rows part354Gate

theorem part355Gate :
    part355Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨8, by decide⟩
def part355 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part355Rows part355Gate

theorem part356Gate :
    part356Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨9, by decide⟩
def part356 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part356Rows part356Gate

theorem part357Gate :
    part357Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨10, by decide⟩
def part357 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part357Rows part357Gate

theorem part358Gate :
    part358Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨11, by decide⟩
def part358 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part358Rows part358Gate

theorem part359Gate :
    part359Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨12, by decide⟩
def part359 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part359Rows part359Gate

theorem part360Gate :
    part360Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨13, by decide⟩
def part360 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part360Rows part360Gate

theorem part361Gate :
    part361Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨14, by decide⟩
def part361 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part361Rows part361Gate

theorem part362Gate :
    part362Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨9, by decide⟩ ⟨15, by decide⟩
def part362 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part362Rows part362Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part347, part348, part349, part350, part351, part352, part353, part354, part355, part356, part357, part358, part359, part360, part361, part362]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common022
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common023
open Data.Common023 (part363Rows part364Rows part365Rows part366Rows part367Rows part368Rows part369Rows part370Rows part371Rows part372Rows part373Rows part374Rows part375Rows part376Rows part377Rows part378Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part363Gate :
    part363Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨0, by decide⟩
def part363 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part363Rows part363Gate

theorem part364Gate :
    part364Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨1, by decide⟩
def part364 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part364Rows part364Gate

theorem part365Gate :
    part365Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨2, by decide⟩
def part365 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part365Rows part365Gate

theorem part366Gate :
    part366Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨3, by decide⟩
def part366 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part366Rows part366Gate

theorem part367Gate :
    part367Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨4, by decide⟩
def part367 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part367Rows part367Gate

theorem part368Gate :
    part368Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨5, by decide⟩
def part368 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part368Rows part368Gate

theorem part369Gate :
    part369Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨6, by decide⟩
def part369 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part369Rows part369Gate

theorem part370Gate :
    part370Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨7, by decide⟩
def part370 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part370Rows part370Gate

theorem part371Gate :
    part371Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨8, by decide⟩
def part371 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part371Rows part371Gate

theorem part372Gate :
    part372Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨9, by decide⟩
def part372 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part372Rows part372Gate

theorem part373Gate :
    part373Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨10, by decide⟩
def part373 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part373Rows part373Gate

theorem part374Gate :
    part374Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨11, by decide⟩
def part374 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part374Rows part374Gate

theorem part375Gate :
    part375Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨12, by decide⟩
def part375 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part375Rows part375Gate

theorem part376Gate :
    part376Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨13, by decide⟩
def part376 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part376Rows part376Gate

theorem part377Gate :
    part377Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨14, by decide⟩
def part377 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part377Rows part377Gate

theorem part378Gate :
    part378Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨10, by decide⟩ ⟨15, by decide⟩
def part378 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part378Rows part378Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part363, part364, part365, part366, part367, part368, part369, part370, part371, part372, part373, part374, part375, part376, part377, part378]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common023
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common024
open Data.Common024 (part379Rows part380Rows part381Rows part382Rows part383Rows part384Rows part385Rows part386Rows part387Rows part388Rows part389Rows part390Rows part391Rows part392Rows part393Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part379Gate :
    part379Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨0, by decide⟩
def part379 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part379Rows part379Gate

theorem part380Gate :
    part380Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨1, by decide⟩
def part380 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part380Rows part380Gate

theorem part381Gate :
    part381Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨2, by decide⟩
def part381 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part381Rows part381Gate

theorem part382Gate :
    part382Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨3, by decide⟩
def part382 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part382Rows part382Gate

theorem part383Gate :
    part383Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨4, by decide⟩
def part383 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part383Rows part383Gate

theorem part384Gate :
    part384Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨5, by decide⟩
def part384 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part384Rows part384Gate

theorem part385Gate :
    part385Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨6, by decide⟩
def part385 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part385Rows part385Gate

theorem part386Gate :
    part386Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨7, by decide⟩
def part386 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part386Rows part386Gate

theorem part387Gate :
    part387Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨8, by decide⟩
def part387 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part387Rows part387Gate

theorem part388Gate :
    part388Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨9, by decide⟩
def part388 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part388Rows part388Gate

theorem part389Gate :
    part389Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨10, by decide⟩
def part389 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part389Rows part389Gate

theorem part390Gate :
    part390Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨11, by decide⟩
def part390 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part390Rows part390Gate

theorem part391Gate :
    part391Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨12, by decide⟩
def part391 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part391Rows part391Gate

theorem part392Gate :
    part392Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨13, by decide⟩
def part392 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part392Rows part392Gate

theorem part393Gate :
    part393Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨11, by decide⟩ ⟨14, by decide⟩
def part393 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part393Rows part393Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part379, part380, part381, part382, part383, part384, part385, part386, part387, part388, part389, part390, part391, part392, part393]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common024
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common025
open Data.Common025 (part394Rows part395Rows part396Rows part397Rows part398Rows part399Rows part400Rows part401Rows part402Rows part403Rows part404Rows part405Rows part406Rows part407Rows part408Rows part409Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part394Gate :
    part394Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨0, by decide⟩
def part394 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part394Rows part394Gate

theorem part395Gate :
    part395Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨1, by decide⟩
def part395 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part395Rows part395Gate

theorem part396Gate :
    part396Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨2, by decide⟩
def part396 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part396Rows part396Gate

theorem part397Gate :
    part397Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨3, by decide⟩
def part397 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part397Rows part397Gate

theorem part398Gate :
    part398Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨4, by decide⟩
def part398 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part398Rows part398Gate

theorem part399Gate :
    part399Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨5, by decide⟩
def part399 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part399Rows part399Gate

theorem part400Gate :
    part400Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨6, by decide⟩
def part400 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part400Rows part400Gate

theorem part401Gate :
    part401Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨7, by decide⟩
def part401 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part401Rows part401Gate

theorem part402Gate :
    part402Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨8, by decide⟩
def part402 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part402Rows part402Gate

theorem part403Gate :
    part403Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨9, by decide⟩
def part403 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part403Rows part403Gate

theorem part404Gate :
    part404Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨10, by decide⟩
def part404 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part404Rows part404Gate

theorem part405Gate :
    part405Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨11, by decide⟩
def part405 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part405Rows part405Gate

theorem part406Gate :
    part406Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨12, by decide⟩
def part406 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part406Rows part406Gate

theorem part407Gate :
    part407Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨13, by decide⟩
def part407 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part407Rows part407Gate

theorem part408Gate :
    part408Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨14, by decide⟩
def part408 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part408Rows part408Gate

theorem part409Gate :
    part409Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart01Check.checked ⟨12, by decide⟩ ⟨15, by decide⟩
def part409 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part409Rows part409Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part394, part395, part396, part397, part398, part399, part400, part401, part402, part403, part404, part405, part406, part407, part408, part409]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common025
end
