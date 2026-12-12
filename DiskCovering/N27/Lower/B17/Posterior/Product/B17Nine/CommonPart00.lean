module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Data.CommonPart00
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Data.CommonPart00
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check

private def groups : List (List (List (Nat × Nat))) := [
  [Data.Common000.part000Rows, Data.Common000.part001Rows, Data.Common000.part002Rows, Data.Common000.part003Rows, Data.Common000.part004Rows, Data.Common000.part005Rows, Data.Common000.part006Rows, Data.Common000.part007Rows, Data.Common000.part008Rows, Data.Common000.part009Rows, Data.Common000.part010Rows, Data.Common000.part011Rows, Data.Common000.part012Rows, Data.Common000.part013Rows, Data.Common000.part014Rows],
  [Data.Common001.part015Rows, Data.Common001.part016Rows, Data.Common001.part017Rows, Data.Common001.part018Rows, Data.Common001.part019Rows, Data.Common001.part020Rows, Data.Common001.part021Rows, Data.Common001.part022Rows, Data.Common001.part023Rows, Data.Common001.part024Rows, Data.Common001.part025Rows, Data.Common001.part026Rows, Data.Common001.part027Rows, Data.Common001.part028Rows, Data.Common001.part029Rows, Data.Common001.part030Rows],
  [Data.Common002.part031Rows, Data.Common002.part032Rows, Data.Common002.part033Rows, Data.Common002.part034Rows, Data.Common002.part035Rows, Data.Common002.part036Rows, Data.Common002.part037Rows, Data.Common002.part038Rows, Data.Common002.part039Rows, Data.Common002.part040Rows, Data.Common002.part041Rows, Data.Common002.part042Rows, Data.Common002.part043Rows, Data.Common002.part044Rows, Data.Common002.part045Rows, Data.Common002.part046Rows],
  [Data.Common003.part047Rows, Data.Common003.part048Rows, Data.Common003.part049Rows, Data.Common003.part050Rows, Data.Common003.part051Rows, Data.Common003.part052Rows, Data.Common003.part053Rows, Data.Common003.part054Rows, Data.Common003.part055Rows, Data.Common003.part056Rows, Data.Common003.part057Rows, Data.Common003.part058Rows, Data.Common003.part059Rows, Data.Common003.part060Rows, Data.Common003.part061Rows, Data.Common003.part062Rows],
  [Data.Common004.part063Rows, Data.Common004.part064Rows, Data.Common004.part065Rows, Data.Common004.part066Rows, Data.Common004.part067Rows, Data.Common004.part068Rows, Data.Common004.part069Rows, Data.Common004.part070Rows, Data.Common004.part071Rows, Data.Common004.part072Rows, Data.Common004.part073Rows, Data.Common004.part074Rows, Data.Common004.part075Rows, Data.Common004.part076Rows, Data.Common004.part077Rows],
  [Data.Common005.part078Rows, Data.Common005.part079Rows, Data.Common005.part080Rows, Data.Common005.part081Rows, Data.Common005.part082Rows, Data.Common005.part083Rows, Data.Common005.part084Rows, Data.Common005.part085Rows, Data.Common005.part086Rows, Data.Common005.part087Rows, Data.Common005.part088Rows, Data.Common005.part089Rows, Data.Common005.part090Rows, Data.Common005.part091Rows, Data.Common005.part092Rows, Data.Common005.part093Rows],
  [Data.Common006.part094Rows, Data.Common006.part095Rows, Data.Common006.part096Rows, Data.Common006.part097Rows, Data.Common006.part098Rows, Data.Common006.part099Rows, Data.Common006.part100Rows, Data.Common006.part101Rows, Data.Common006.part102Rows, Data.Common006.part103Rows, Data.Common006.part104Rows, Data.Common006.part105Rows, Data.Common006.part106Rows, Data.Common006.part107Rows, Data.Common006.part108Rows, Data.Common006.part109Rows],
  [Data.Common007.part110Rows, Data.Common007.part111Rows, Data.Common007.part112Rows, Data.Common007.part113Rows, Data.Common007.part114Rows, Data.Common007.part115Rows, Data.Common007.part116Rows, Data.Common007.part117Rows, Data.Common007.part118Rows, Data.Common007.part119Rows, Data.Common007.part120Rows, Data.Common007.part121Rows, Data.Common007.part122Rows, Data.Common007.part123Rows, Data.Common007.part124Rows, Data.Common007.part125Rows],
  [Data.Common008.part126Rows, Data.Common008.part127Rows, Data.Common008.part128Rows, Data.Common008.part129Rows, Data.Common008.part130Rows, Data.Common008.part131Rows, Data.Common008.part132Rows, Data.Common008.part133Rows, Data.Common008.part134Rows, Data.Common008.part135Rows, Data.Common008.part136Rows, Data.Common008.part137Rows, Data.Common008.part138Rows, Data.Common008.part139Rows, Data.Common008.part140Rows, Data.Common008.part141Rows],
  [Data.Common009.part142Rows, Data.Common009.part143Rows, Data.Common009.part144Rows, Data.Common009.part145Rows, Data.Common009.part146Rows, Data.Common009.part147Rows, Data.Common009.part148Rows, Data.Common009.part149Rows, Data.Common009.part150Rows, Data.Common009.part151Rows, Data.Common009.part152Rows, Data.Common009.part153Rows, Data.Common009.part154Rows, Data.Common009.part155Rows, Data.Common009.part156Rows],
  [Data.Common010.part157Rows, Data.Common010.part158Rows, Data.Common010.part159Rows, Data.Common010.part160Rows, Data.Common010.part161Rows, Data.Common010.part162Rows, Data.Common010.part163Rows, Data.Common010.part164Rows, Data.Common010.part165Rows, Data.Common010.part166Rows, Data.Common010.part167Rows, Data.Common010.part168Rows, Data.Common010.part169Rows, Data.Common010.part170Rows, Data.Common010.part171Rows, Data.Common010.part172Rows],
  [Data.Common011.part173Rows, Data.Common011.part174Rows, Data.Common011.part175Rows, Data.Common011.part176Rows, Data.Common011.part177Rows, Data.Common011.part178Rows, Data.Common011.part179Rows, Data.Common011.part180Rows, Data.Common011.part181Rows, Data.Common011.part182Rows, Data.Common011.part183Rows, Data.Common011.part184Rows, Data.Common011.part185Rows, Data.Common011.part186Rows, Data.Common011.part187Rows, Data.Common011.part188Rows],
  [Data.Common012.part189Rows, Data.Common012.part190Rows, Data.Common012.part191Rows, Data.Common012.part192Rows, Data.Common012.part193Rows, Data.Common012.part194Rows, Data.Common012.part195Rows, Data.Common012.part196Rows, Data.Common012.part197Rows, Data.Common012.part198Rows, Data.Common012.part199Rows, Data.Common012.part200Rows, Data.Common012.part201Rows, Data.Common012.part202Rows, Data.Common012.part203Rows, Data.Common012.part204Rows]
]

private theorem checked : DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.checkGroups groups = true := by native_decide

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common000
open Data.Common000 (part000Rows part001Rows part002Rows part003Rows part004Rows part005Rows part006Rows part007Rows part008Rows part009Rows part010Rows part011Rows part012Rows part013Rows part014Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part000Gate :
    part000Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨0, by decide⟩
def part000 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part000Rows part000Gate

theorem part001Gate :
    part001Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨1, by decide⟩
def part001 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part001Rows part001Gate

theorem part002Gate :
    part002Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨2, by decide⟩
def part002 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part002Rows part002Gate

theorem part003Gate :
    part003Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨3, by decide⟩
def part003 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part003Rows part003Gate

theorem part004Gate :
    part004Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨4, by decide⟩
def part004 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part004Rows part004Gate

theorem part005Gate :
    part005Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨5, by decide⟩
def part005 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part005Rows part005Gate

theorem part006Gate :
    part006Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨6, by decide⟩
def part006 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part006Rows part006Gate

theorem part007Gate :
    part007Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨7, by decide⟩
def part007 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part007Rows part007Gate

theorem part008Gate :
    part008Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨8, by decide⟩
def part008 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part008Rows part008Gate

theorem part009Gate :
    part009Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨9, by decide⟩
def part009 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part009Rows part009Gate

theorem part010Gate :
    part010Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨10, by decide⟩
def part010 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part010Rows part010Gate

theorem part011Gate :
    part011Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨11, by decide⟩
def part011 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part011Rows part011Gate

theorem part012Gate :
    part012Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨12, by decide⟩
def part012 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part012Rows part012Gate

theorem part013Gate :
    part013Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨13, by decide⟩
def part013 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part013Rows part013Gate

theorem part014Gate :
    part014Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨0, by decide⟩ ⟨14, by decide⟩
def part014 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part014Rows part014Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part000, part001, part002, part003, part004, part005, part006, part007, part008, part009, part010, part011, part012, part013, part014]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common000
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common001
open Data.Common001 (part015Rows part016Rows part017Rows part018Rows part019Rows part020Rows part021Rows part022Rows part023Rows part024Rows part025Rows part026Rows part027Rows part028Rows part029Rows part030Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part015Gate :
    part015Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨0, by decide⟩
def part015 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part015Rows part015Gate

theorem part016Gate :
    part016Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨1, by decide⟩
def part016 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part016Rows part016Gate

theorem part017Gate :
    part017Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨2, by decide⟩
def part017 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part017Rows part017Gate

theorem part018Gate :
    part018Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨3, by decide⟩
def part018 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part018Rows part018Gate

theorem part019Gate :
    part019Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨4, by decide⟩
def part019 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part019Rows part019Gate

theorem part020Gate :
    part020Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨5, by decide⟩
def part020 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part020Rows part020Gate

theorem part021Gate :
    part021Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨6, by decide⟩
def part021 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part021Rows part021Gate

theorem part022Gate :
    part022Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨7, by decide⟩
def part022 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part022Rows part022Gate

theorem part023Gate :
    part023Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨8, by decide⟩
def part023 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part023Rows part023Gate

theorem part024Gate :
    part024Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨9, by decide⟩
def part024 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part024Rows part024Gate

theorem part025Gate :
    part025Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨10, by decide⟩
def part025 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part025Rows part025Gate

theorem part026Gate :
    part026Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨11, by decide⟩
def part026 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part026Rows part026Gate

theorem part027Gate :
    part027Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨12, by decide⟩
def part027 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part027Rows part027Gate

theorem part028Gate :
    part028Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨13, by decide⟩
def part028 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part028Rows part028Gate

theorem part029Gate :
    part029Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨14, by decide⟩
def part029 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part029Rows part029Gate

theorem part030Gate :
    part030Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨1, by decide⟩ ⟨15, by decide⟩
def part030 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part030Rows part030Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part015, part016, part017, part018, part019, part020, part021, part022, part023, part024, part025, part026, part027, part028, part029, part030]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common001
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common002
open Data.Common002 (part031Rows part032Rows part033Rows part034Rows part035Rows part036Rows part037Rows part038Rows part039Rows part040Rows part041Rows part042Rows part043Rows part044Rows part045Rows part046Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part031Gate :
    part031Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨0, by decide⟩
def part031 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part031Rows part031Gate

theorem part032Gate :
    part032Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨1, by decide⟩
def part032 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part032Rows part032Gate

theorem part033Gate :
    part033Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨2, by decide⟩
def part033 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part033Rows part033Gate

theorem part034Gate :
    part034Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨3, by decide⟩
def part034 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part034Rows part034Gate

theorem part035Gate :
    part035Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨4, by decide⟩
def part035 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part035Rows part035Gate

theorem part036Gate :
    part036Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨5, by decide⟩
def part036 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part036Rows part036Gate

theorem part037Gate :
    part037Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨6, by decide⟩
def part037 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part037Rows part037Gate

theorem part038Gate :
    part038Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨7, by decide⟩
def part038 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part038Rows part038Gate

theorem part039Gate :
    part039Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨8, by decide⟩
def part039 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part039Rows part039Gate

theorem part040Gate :
    part040Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨9, by decide⟩
def part040 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part040Rows part040Gate

theorem part041Gate :
    part041Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨10, by decide⟩
def part041 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part041Rows part041Gate

theorem part042Gate :
    part042Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨11, by decide⟩
def part042 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part042Rows part042Gate

theorem part043Gate :
    part043Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨12, by decide⟩
def part043 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part043Rows part043Gate

theorem part044Gate :
    part044Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨13, by decide⟩
def part044 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part044Rows part044Gate

theorem part045Gate :
    part045Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨14, by decide⟩
def part045 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part045Rows part045Gate

theorem part046Gate :
    part046Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨2, by decide⟩ ⟨15, by decide⟩
def part046 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part046Rows part046Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part031, part032, part033, part034, part035, part036, part037, part038, part039, part040, part041, part042, part043, part044, part045, part046]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common002
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common003
open Data.Common003 (part047Rows part048Rows part049Rows part050Rows part051Rows part052Rows part053Rows part054Rows part055Rows part056Rows part057Rows part058Rows part059Rows part060Rows part061Rows part062Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part047Gate :
    part047Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨0, by decide⟩
def part047 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part047Rows part047Gate

theorem part048Gate :
    part048Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨1, by decide⟩
def part048 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part048Rows part048Gate

theorem part049Gate :
    part049Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨2, by decide⟩
def part049 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part049Rows part049Gate

theorem part050Gate :
    part050Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨3, by decide⟩
def part050 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part050Rows part050Gate

theorem part051Gate :
    part051Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨4, by decide⟩
def part051 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part051Rows part051Gate

theorem part052Gate :
    part052Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨5, by decide⟩
def part052 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part052Rows part052Gate

theorem part053Gate :
    part053Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨6, by decide⟩
def part053 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part053Rows part053Gate

theorem part054Gate :
    part054Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨7, by decide⟩
def part054 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part054Rows part054Gate

theorem part055Gate :
    part055Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨8, by decide⟩
def part055 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part055Rows part055Gate

theorem part056Gate :
    part056Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨9, by decide⟩
def part056 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part056Rows part056Gate

theorem part057Gate :
    part057Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨10, by decide⟩
def part057 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part057Rows part057Gate

theorem part058Gate :
    part058Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨11, by decide⟩
def part058 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part058Rows part058Gate

theorem part059Gate :
    part059Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨12, by decide⟩
def part059 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part059Rows part059Gate

theorem part060Gate :
    part060Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨13, by decide⟩
def part060 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part060Rows part060Gate

theorem part061Gate :
    part061Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨14, by decide⟩
def part061 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part061Rows part061Gate

theorem part062Gate :
    part062Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨3, by decide⟩ ⟨15, by decide⟩
def part062 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part062Rows part062Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part047, part048, part049, part050, part051, part052, part053, part054, part055, part056, part057, part058, part059, part060, part061, part062]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common003
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common004
open Data.Common004 (part063Rows part064Rows part065Rows part066Rows part067Rows part068Rows part069Rows part070Rows part071Rows part072Rows part073Rows part074Rows part075Rows part076Rows part077Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part063Gate :
    part063Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨0, by decide⟩
def part063 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part063Rows part063Gate

theorem part064Gate :
    part064Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨1, by decide⟩
def part064 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part064Rows part064Gate

theorem part065Gate :
    part065Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨2, by decide⟩
def part065 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part065Rows part065Gate

theorem part066Gate :
    part066Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨3, by decide⟩
def part066 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part066Rows part066Gate

theorem part067Gate :
    part067Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨4, by decide⟩
def part067 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part067Rows part067Gate

theorem part068Gate :
    part068Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨5, by decide⟩
def part068 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part068Rows part068Gate

theorem part069Gate :
    part069Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨6, by decide⟩
def part069 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part069Rows part069Gate

theorem part070Gate :
    part070Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨7, by decide⟩
def part070 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part070Rows part070Gate

theorem part071Gate :
    part071Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨8, by decide⟩
def part071 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part071Rows part071Gate

theorem part072Gate :
    part072Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨9, by decide⟩
def part072 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part072Rows part072Gate

theorem part073Gate :
    part073Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨10, by decide⟩
def part073 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part073Rows part073Gate

theorem part074Gate :
    part074Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨11, by decide⟩
def part074 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part074Rows part074Gate

theorem part075Gate :
    part075Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨12, by decide⟩
def part075 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part075Rows part075Gate

theorem part076Gate :
    part076Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨13, by decide⟩
def part076 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part076Rows part076Gate

theorem part077Gate :
    part077Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨4, by decide⟩ ⟨14, by decide⟩
def part077 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part077Rows part077Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part063, part064, part065, part066, part067, part068, part069, part070, part071, part072, part073, part074, part075, part076, part077]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common004
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common005
open Data.Common005 (part078Rows part079Rows part080Rows part081Rows part082Rows part083Rows part084Rows part085Rows part086Rows part087Rows part088Rows part089Rows part090Rows part091Rows part092Rows part093Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part078Gate :
    part078Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨0, by decide⟩
def part078 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part078Rows part078Gate

theorem part079Gate :
    part079Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨1, by decide⟩
def part079 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part079Rows part079Gate

theorem part080Gate :
    part080Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨2, by decide⟩
def part080 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part080Rows part080Gate

theorem part081Gate :
    part081Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨3, by decide⟩
def part081 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part081Rows part081Gate

theorem part082Gate :
    part082Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨4, by decide⟩
def part082 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part082Rows part082Gate

theorem part083Gate :
    part083Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨5, by decide⟩
def part083 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part083Rows part083Gate

theorem part084Gate :
    part084Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨6, by decide⟩
def part084 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part084Rows part084Gate

theorem part085Gate :
    part085Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨7, by decide⟩
def part085 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part085Rows part085Gate

theorem part086Gate :
    part086Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨8, by decide⟩
def part086 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part086Rows part086Gate

theorem part087Gate :
    part087Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨9, by decide⟩
def part087 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part087Rows part087Gate

theorem part088Gate :
    part088Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨10, by decide⟩
def part088 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part088Rows part088Gate

theorem part089Gate :
    part089Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨11, by decide⟩
def part089 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part089Rows part089Gate

theorem part090Gate :
    part090Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨12, by decide⟩
def part090 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part090Rows part090Gate

theorem part091Gate :
    part091Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨13, by decide⟩
def part091 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part091Rows part091Gate

theorem part092Gate :
    part092Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨14, by decide⟩
def part092 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part092Rows part092Gate

theorem part093Gate :
    part093Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨5, by decide⟩ ⟨15, by decide⟩
def part093 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part093Rows part093Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part078, part079, part080, part081, part082, part083, part084, part085, part086, part087, part088, part089, part090, part091, part092, part093]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common005
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common006
open Data.Common006 (part094Rows part095Rows part096Rows part097Rows part098Rows part099Rows part100Rows part101Rows part102Rows part103Rows part104Rows part105Rows part106Rows part107Rows part108Rows part109Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part094Gate :
    part094Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨0, by decide⟩
def part094 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part094Rows part094Gate

theorem part095Gate :
    part095Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨1, by decide⟩
def part095 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part095Rows part095Gate

theorem part096Gate :
    part096Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨2, by decide⟩
def part096 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part096Rows part096Gate

theorem part097Gate :
    part097Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨3, by decide⟩
def part097 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part097Rows part097Gate

theorem part098Gate :
    part098Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨4, by decide⟩
def part098 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part098Rows part098Gate

theorem part099Gate :
    part099Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨5, by decide⟩
def part099 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part099Rows part099Gate

theorem part100Gate :
    part100Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨6, by decide⟩
def part100 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part100Rows part100Gate

theorem part101Gate :
    part101Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨7, by decide⟩
def part101 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part101Rows part101Gate

theorem part102Gate :
    part102Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨8, by decide⟩
def part102 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part102Rows part102Gate

theorem part103Gate :
    part103Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨9, by decide⟩
def part103 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part103Rows part103Gate

theorem part104Gate :
    part104Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨10, by decide⟩
def part104 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part104Rows part104Gate

theorem part105Gate :
    part105Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨11, by decide⟩
def part105 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part105Rows part105Gate

theorem part106Gate :
    part106Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨12, by decide⟩
def part106 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part106Rows part106Gate

theorem part107Gate :
    part107Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨13, by decide⟩
def part107 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part107Rows part107Gate

theorem part108Gate :
    part108Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨14, by decide⟩
def part108 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part108Rows part108Gate

theorem part109Gate :
    part109Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨6, by decide⟩ ⟨15, by decide⟩
def part109 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part109Rows part109Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part094, part095, part096, part097, part098, part099, part100, part101, part102, part103, part104, part105, part106, part107, part108, part109]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common006
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common007
open Data.Common007 (part110Rows part111Rows part112Rows part113Rows part114Rows part115Rows part116Rows part117Rows part118Rows part119Rows part120Rows part121Rows part122Rows part123Rows part124Rows part125Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part110Gate :
    part110Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨0, by decide⟩
def part110 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part110Rows part110Gate

theorem part111Gate :
    part111Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨1, by decide⟩
def part111 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part111Rows part111Gate

theorem part112Gate :
    part112Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨2, by decide⟩
def part112 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part112Rows part112Gate

theorem part113Gate :
    part113Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨3, by decide⟩
def part113 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part113Rows part113Gate

theorem part114Gate :
    part114Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨4, by decide⟩
def part114 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part114Rows part114Gate

theorem part115Gate :
    part115Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨5, by decide⟩
def part115 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part115Rows part115Gate

theorem part116Gate :
    part116Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨6, by decide⟩
def part116 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part116Rows part116Gate

theorem part117Gate :
    part117Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨7, by decide⟩
def part117 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part117Rows part117Gate

theorem part118Gate :
    part118Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨8, by decide⟩
def part118 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part118Rows part118Gate

theorem part119Gate :
    part119Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨9, by decide⟩
def part119 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part119Rows part119Gate

theorem part120Gate :
    part120Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨10, by decide⟩
def part120 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part120Rows part120Gate

theorem part121Gate :
    part121Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨11, by decide⟩
def part121 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part121Rows part121Gate

theorem part122Gate :
    part122Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨12, by decide⟩
def part122 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part122Rows part122Gate

theorem part123Gate :
    part123Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨13, by decide⟩
def part123 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part123Rows part123Gate

theorem part124Gate :
    part124Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨14, by decide⟩
def part124 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part124Rows part124Gate

theorem part125Gate :
    part125Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨7, by decide⟩ ⟨15, by decide⟩
def part125 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part125Rows part125Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part110, part111, part112, part113, part114, part115, part116, part117, part118, part119, part120, part121, part122, part123, part124, part125]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common007
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common008
open Data.Common008 (part126Rows part127Rows part128Rows part129Rows part130Rows part131Rows part132Rows part133Rows part134Rows part135Rows part136Rows part137Rows part138Rows part139Rows part140Rows part141Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part126Gate :
    part126Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨0, by decide⟩
def part126 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part126Rows part126Gate

theorem part127Gate :
    part127Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨1, by decide⟩
def part127 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part127Rows part127Gate

theorem part128Gate :
    part128Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨2, by decide⟩
def part128 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part128Rows part128Gate

theorem part129Gate :
    part129Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨3, by decide⟩
def part129 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part129Rows part129Gate

theorem part130Gate :
    part130Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨4, by decide⟩
def part130 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part130Rows part130Gate

theorem part131Gate :
    part131Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨5, by decide⟩
def part131 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part131Rows part131Gate

theorem part132Gate :
    part132Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨6, by decide⟩
def part132 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part132Rows part132Gate

theorem part133Gate :
    part133Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨7, by decide⟩
def part133 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part133Rows part133Gate

theorem part134Gate :
    part134Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨8, by decide⟩
def part134 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part134Rows part134Gate

theorem part135Gate :
    part135Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨9, by decide⟩
def part135 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part135Rows part135Gate

theorem part136Gate :
    part136Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨10, by decide⟩
def part136 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part136Rows part136Gate

theorem part137Gate :
    part137Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨11, by decide⟩
def part137 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part137Rows part137Gate

theorem part138Gate :
    part138Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨12, by decide⟩
def part138 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part138Rows part138Gate

theorem part139Gate :
    part139Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨13, by decide⟩
def part139 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part139Rows part139Gate

theorem part140Gate :
    part140Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨14, by decide⟩
def part140 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part140Rows part140Gate

theorem part141Gate :
    part141Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨8, by decide⟩ ⟨15, by decide⟩
def part141 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part141Rows part141Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part126, part127, part128, part129, part130, part131, part132, part133, part134, part135, part136, part137, part138, part139, part140, part141]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common008
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common009
open Data.Common009 (part142Rows part143Rows part144Rows part145Rows part146Rows part147Rows part148Rows part149Rows part150Rows part151Rows part152Rows part153Rows part154Rows part155Rows part156Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part142Gate :
    part142Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨0, by decide⟩
def part142 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part142Rows part142Gate

theorem part143Gate :
    part143Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨1, by decide⟩
def part143 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part143Rows part143Gate

theorem part144Gate :
    part144Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨2, by decide⟩
def part144 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part144Rows part144Gate

theorem part145Gate :
    part145Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨3, by decide⟩
def part145 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part145Rows part145Gate

theorem part146Gate :
    part146Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨4, by decide⟩
def part146 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part146Rows part146Gate

theorem part147Gate :
    part147Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨5, by decide⟩
def part147 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part147Rows part147Gate

theorem part148Gate :
    part148Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨6, by decide⟩
def part148 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part148Rows part148Gate

theorem part149Gate :
    part149Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨7, by decide⟩
def part149 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part149Rows part149Gate

theorem part150Gate :
    part150Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨8, by decide⟩
def part150 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part150Rows part150Gate

theorem part151Gate :
    part151Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨9, by decide⟩
def part151 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part151Rows part151Gate

theorem part152Gate :
    part152Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨10, by decide⟩
def part152 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part152Rows part152Gate

theorem part153Gate :
    part153Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨11, by decide⟩
def part153 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part153Rows part153Gate

theorem part154Gate :
    part154Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨12, by decide⟩
def part154 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part154Rows part154Gate

theorem part155Gate :
    part155Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨13, by decide⟩
def part155 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part155Rows part155Gate

theorem part156Gate :
    part156Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨9, by decide⟩ ⟨14, by decide⟩
def part156 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part156Rows part156Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part142, part143, part144, part145, part146, part147, part148, part149, part150, part151, part152, part153, part154, part155, part156]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common009
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common010
open Data.Common010 (part157Rows part158Rows part159Rows part160Rows part161Rows part162Rows part163Rows part164Rows part165Rows part166Rows part167Rows part168Rows part169Rows part170Rows part171Rows part172Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part157Gate :
    part157Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨0, by decide⟩
def part157 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part157Rows part157Gate

theorem part158Gate :
    part158Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨1, by decide⟩
def part158 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part158Rows part158Gate

theorem part159Gate :
    part159Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨2, by decide⟩
def part159 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part159Rows part159Gate

theorem part160Gate :
    part160Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨3, by decide⟩
def part160 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part160Rows part160Gate

theorem part161Gate :
    part161Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨4, by decide⟩
def part161 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part161Rows part161Gate

theorem part162Gate :
    part162Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨5, by decide⟩
def part162 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part162Rows part162Gate

theorem part163Gate :
    part163Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨6, by decide⟩
def part163 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part163Rows part163Gate

theorem part164Gate :
    part164Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨7, by decide⟩
def part164 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part164Rows part164Gate

theorem part165Gate :
    part165Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨8, by decide⟩
def part165 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part165Rows part165Gate

theorem part166Gate :
    part166Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨9, by decide⟩
def part166 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part166Rows part166Gate

theorem part167Gate :
    part167Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨10, by decide⟩
def part167 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part167Rows part167Gate

theorem part168Gate :
    part168Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨11, by decide⟩
def part168 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part168Rows part168Gate

theorem part169Gate :
    part169Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨12, by decide⟩
def part169 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part169Rows part169Gate

theorem part170Gate :
    part170Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨13, by decide⟩
def part170 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part170Rows part170Gate

theorem part171Gate :
    part171Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨14, by decide⟩
def part171 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part171Rows part171Gate

theorem part172Gate :
    part172Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨10, by decide⟩ ⟨15, by decide⟩
def part172 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part172Rows part172Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part157, part158, part159, part160, part161, part162, part163, part164, part165, part166, part167, part168, part169, part170, part171, part172]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common010
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common011
open Data.Common011 (part173Rows part174Rows part175Rows part176Rows part177Rows part178Rows part179Rows part180Rows part181Rows part182Rows part183Rows part184Rows part185Rows part186Rows part187Rows part188Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part173Gate :
    part173Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨0, by decide⟩
def part173 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part173Rows part173Gate

theorem part174Gate :
    part174Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨1, by decide⟩
def part174 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part174Rows part174Gate

theorem part175Gate :
    part175Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨2, by decide⟩
def part175 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part175Rows part175Gate

theorem part176Gate :
    part176Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨3, by decide⟩
def part176 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part176Rows part176Gate

theorem part177Gate :
    part177Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨4, by decide⟩
def part177 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part177Rows part177Gate

theorem part178Gate :
    part178Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨5, by decide⟩
def part178 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part178Rows part178Gate

theorem part179Gate :
    part179Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨6, by decide⟩
def part179 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part179Rows part179Gate

theorem part180Gate :
    part180Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨7, by decide⟩
def part180 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part180Rows part180Gate

theorem part181Gate :
    part181Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨8, by decide⟩
def part181 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part181Rows part181Gate

theorem part182Gate :
    part182Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨9, by decide⟩
def part182 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part182Rows part182Gate

theorem part183Gate :
    part183Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨10, by decide⟩
def part183 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part183Rows part183Gate

theorem part184Gate :
    part184Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨11, by decide⟩
def part184 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part184Rows part184Gate

theorem part185Gate :
    part185Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨12, by decide⟩
def part185 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part185Rows part185Gate

theorem part186Gate :
    part186Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨13, by decide⟩
def part186 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part186Rows part186Gate

theorem part187Gate :
    part187Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨14, by decide⟩
def part187 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part187Rows part187Gate

theorem part188Gate :
    part188Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨11, by decide⟩ ⟨15, by decide⟩
def part188 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part188Rows part188Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part173, part174, part175, part176, part177, part178, part179, part180, part181, part182, part183, part184, part185, part186, part187, part188]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common011
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common012
open Data.Common012 (part189Rows part190Rows part191Rows part192Rows part193Rows part194Rows part195Rows part196Rows part197Rows part198Rows part199Rows part200Rows part201Rows part202Rows part203Rows part204Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part189Gate :
    part189Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨0, by decide⟩
def part189 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part189Rows part189Gate

theorem part190Gate :
    part190Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨1, by decide⟩
def part190 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part190Rows part190Gate

theorem part191Gate :
    part191Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨2, by decide⟩
def part191 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part191Rows part191Gate

theorem part192Gate :
    part192Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨3, by decide⟩
def part192 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part192Rows part192Gate

theorem part193Gate :
    part193Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨4, by decide⟩
def part193 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part193Rows part193Gate

theorem part194Gate :
    part194Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨5, by decide⟩
def part194 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part194Rows part194Gate

theorem part195Gate :
    part195Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨6, by decide⟩
def part195 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part195Rows part195Gate

theorem part196Gate :
    part196Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨7, by decide⟩
def part196 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part196Rows part196Gate

theorem part197Gate :
    part197Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨8, by decide⟩
def part197 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part197Rows part197Gate

theorem part198Gate :
    part198Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨9, by decide⟩
def part198 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part198Rows part198Gate

theorem part199Gate :
    part199Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨10, by decide⟩
def part199 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part199Rows part199Gate

theorem part200Gate :
    part200Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨11, by decide⟩
def part200 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part200Rows part200Gate

theorem part201Gate :
    part201Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨12, by decide⟩
def part201 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part201Rows part201Gate

theorem part202Gate :
    part202Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨13, by decide⟩
def part202 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part202Rows part202Gate

theorem part203Gate :
    part203Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨14, by decide⟩
def part203 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part203Rows part203Gate

theorem part204Gate :
    part204Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart00Check.checked ⟨12, by decide⟩ ⟨15, by decide⟩
def part204 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part204Rows part204Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part189, part190, part191, part192, part193, part194, part195, part196, part197, part198, part199, part200, part201, part202, part203, part204]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common012
end
