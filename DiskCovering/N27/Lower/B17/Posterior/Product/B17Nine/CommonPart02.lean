module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Data.CommonPart02
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Data.CommonPart02
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check

private def groups : List (List (List (Nat × Nat))) := [
  [Data.Common026.part410Rows, Data.Common026.part411Rows, Data.Common026.part412Rows, Data.Common026.part413Rows, Data.Common026.part414Rows, Data.Common026.part415Rows, Data.Common026.part416Rows, Data.Common026.part417Rows, Data.Common026.part418Rows, Data.Common026.part419Rows, Data.Common026.part420Rows, Data.Common026.part421Rows, Data.Common026.part422Rows, Data.Common026.part423Rows, Data.Common026.part424Rows, Data.Common026.part425Rows],
  [Data.Common027.part426Rows, Data.Common027.part427Rows, Data.Common027.part428Rows, Data.Common027.part429Rows, Data.Common027.part430Rows, Data.Common027.part431Rows, Data.Common027.part432Rows, Data.Common027.part433Rows, Data.Common027.part434Rows, Data.Common027.part435Rows, Data.Common027.part436Rows, Data.Common027.part437Rows, Data.Common027.part438Rows, Data.Common027.part439Rows, Data.Common027.part440Rows, Data.Common027.part441Rows],
  [Data.Common028.part442Rows, Data.Common028.part443Rows, Data.Common028.part444Rows, Data.Common028.part445Rows, Data.Common028.part446Rows, Data.Common028.part447Rows, Data.Common028.part448Rows, Data.Common028.part449Rows, Data.Common028.part450Rows, Data.Common028.part451Rows, Data.Common028.part452Rows, Data.Common028.part453Rows, Data.Common028.part454Rows, Data.Common028.part455Rows, Data.Common028.part456Rows, Data.Common028.part457Rows],
  [Data.Common029.part458Rows, Data.Common029.part459Rows, Data.Common029.part460Rows, Data.Common029.part461Rows, Data.Common029.part462Rows, Data.Common029.part463Rows, Data.Common029.part464Rows, Data.Common029.part465Rows, Data.Common029.part466Rows, Data.Common029.part467Rows, Data.Common029.part468Rows, Data.Common029.part469Rows, Data.Common029.part470Rows, Data.Common029.part471Rows, Data.Common029.part472Rows],
  [Data.Common030.part473Rows, Data.Common030.part474Rows, Data.Common030.part475Rows, Data.Common030.part476Rows, Data.Common030.part477Rows, Data.Common030.part478Rows, Data.Common030.part479Rows, Data.Common030.part480Rows, Data.Common030.part481Rows, Data.Common030.part482Rows, Data.Common030.part483Rows, Data.Common030.part484Rows, Data.Common030.part485Rows, Data.Common030.part486Rows, Data.Common030.part487Rows, Data.Common030.part488Rows],
  [Data.Common031.part489Rows, Data.Common031.part490Rows, Data.Common031.part491Rows, Data.Common031.part492Rows, Data.Common031.part493Rows, Data.Common031.part494Rows, Data.Common031.part495Rows, Data.Common031.part496Rows, Data.Common031.part497Rows, Data.Common031.part498Rows, Data.Common031.part499Rows, Data.Common031.part500Rows, Data.Common031.part501Rows, Data.Common031.part502Rows, Data.Common031.part503Rows, Data.Common031.part504Rows],
  [Data.Common032.part505Rows, Data.Common032.part506Rows, Data.Common032.part507Rows, Data.Common032.part508Rows, Data.Common032.part509Rows, Data.Common032.part510Rows, Data.Common032.part511Rows, Data.Common032.part512Rows, Data.Common032.part513Rows, Data.Common032.part514Rows, Data.Common032.part515Rows, Data.Common032.part516Rows, Data.Common032.part517Rows, Data.Common032.part518Rows, Data.Common032.part519Rows, Data.Common032.part520Rows],
  [Data.Common033.part521Rows, Data.Common033.part522Rows, Data.Common033.part523Rows, Data.Common033.part524Rows, Data.Common033.part525Rows, Data.Common033.part526Rows, Data.Common033.part527Rows, Data.Common033.part528Rows, Data.Common033.part529Rows, Data.Common033.part530Rows, Data.Common033.part531Rows, Data.Common033.part532Rows, Data.Common033.part533Rows, Data.Common033.part534Rows, Data.Common033.part535Rows, Data.Common033.part536Rows],
  [Data.Common034.part537Rows, Data.Common034.part538Rows, Data.Common034.part539Rows, Data.Common034.part540Rows, Data.Common034.part541Rows, Data.Common034.part542Rows, Data.Common034.part543Rows, Data.Common034.part544Rows, Data.Common034.part545Rows, Data.Common034.part546Rows, Data.Common034.part547Rows, Data.Common034.part548Rows, Data.Common034.part549Rows, Data.Common034.part550Rows, Data.Common034.part551Rows],
  [Data.Common035.part552Rows, Data.Common035.part553Rows, Data.Common035.part554Rows, Data.Common035.part555Rows, Data.Common035.part556Rows, Data.Common035.part557Rows, Data.Common035.part558Rows, Data.Common035.part559Rows, Data.Common035.part560Rows, Data.Common035.part561Rows, Data.Common035.part562Rows, Data.Common035.part563Rows, Data.Common035.part564Rows, Data.Common035.part565Rows, Data.Common035.part566Rows, Data.Common035.part567Rows],
  [Data.Common036.part568Rows, Data.Common036.part569Rows, Data.Common036.part570Rows, Data.Common036.part571Rows, Data.Common036.part572Rows, Data.Common036.part573Rows, Data.Common036.part574Rows, Data.Common036.part575Rows, Data.Common036.part576Rows, Data.Common036.part577Rows, Data.Common036.part578Rows, Data.Common036.part579Rows, Data.Common036.part580Rows, Data.Common036.part581Rows, Data.Common036.part582Rows, Data.Common036.part583Rows],
  [Data.Common037.part584Rows, Data.Common037.part585Rows, Data.Common037.part586Rows, Data.Common037.part587Rows, Data.Common037.part588Rows, Data.Common037.part589Rows, Data.Common037.part590Rows, Data.Common037.part591Rows, Data.Common037.part592Rows, Data.Common037.part593Rows, Data.Common037.part594Rows, Data.Common037.part595Rows, Data.Common037.part596Rows, Data.Common037.part597Rows, Data.Common037.part598Rows, Data.Common037.part599Rows],
  [Data.Common038.part600Rows, Data.Common038.part601Rows, Data.Common038.part602Rows, Data.Common038.part603Rows, Data.Common038.part604Rows, Data.Common038.part605Rows, Data.Common038.part606Rows, Data.Common038.part607Rows, Data.Common038.part608Rows, Data.Common038.part609Rows, Data.Common038.part610Rows, Data.Common038.part611Rows, Data.Common038.part612Rows, Data.Common038.part613Rows, Data.Common038.part614Rows, Data.Common038.part615Rows]
]

private theorem checked : DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.checkGroups groups = true := by native_decide

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common026
open Data.Common026 (part410Rows part411Rows part412Rows part413Rows part414Rows part415Rows part416Rows part417Rows part418Rows part419Rows part420Rows part421Rows part422Rows part423Rows part424Rows part425Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part410Gate :
    part410Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨0, by decide⟩
def part410 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part410Rows part410Gate

theorem part411Gate :
    part411Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨1, by decide⟩
def part411 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part411Rows part411Gate

theorem part412Gate :
    part412Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨2, by decide⟩
def part412 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part412Rows part412Gate

theorem part413Gate :
    part413Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨3, by decide⟩
def part413 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part413Rows part413Gate

theorem part414Gate :
    part414Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨4, by decide⟩
def part414 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part414Rows part414Gate

theorem part415Gate :
    part415Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨5, by decide⟩
def part415 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part415Rows part415Gate

theorem part416Gate :
    part416Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨6, by decide⟩
def part416 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part416Rows part416Gate

theorem part417Gate :
    part417Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨7, by decide⟩
def part417 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part417Rows part417Gate

theorem part418Gate :
    part418Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨8, by decide⟩
def part418 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part418Rows part418Gate

theorem part419Gate :
    part419Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨9, by decide⟩
def part419 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part419Rows part419Gate

theorem part420Gate :
    part420Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨10, by decide⟩
def part420 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part420Rows part420Gate

theorem part421Gate :
    part421Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨11, by decide⟩
def part421 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part421Rows part421Gate

theorem part422Gate :
    part422Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨12, by decide⟩
def part422 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part422Rows part422Gate

theorem part423Gate :
    part423Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨13, by decide⟩
def part423 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part423Rows part423Gate

theorem part424Gate :
    part424Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨14, by decide⟩
def part424 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part424Rows part424Gate

theorem part425Gate :
    part425Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨0, by decide⟩ ⟨15, by decide⟩
def part425 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part425Rows part425Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part410, part411, part412, part413, part414, part415, part416, part417, part418, part419, part420, part421, part422, part423, part424, part425]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common026
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common027
open Data.Common027 (part426Rows part427Rows part428Rows part429Rows part430Rows part431Rows part432Rows part433Rows part434Rows part435Rows part436Rows part437Rows part438Rows part439Rows part440Rows part441Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part426Gate :
    part426Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨0, by decide⟩
def part426 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part426Rows part426Gate

theorem part427Gate :
    part427Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨1, by decide⟩
def part427 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part427Rows part427Gate

theorem part428Gate :
    part428Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨2, by decide⟩
def part428 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part428Rows part428Gate

theorem part429Gate :
    part429Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨3, by decide⟩
def part429 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part429Rows part429Gate

theorem part430Gate :
    part430Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨4, by decide⟩
def part430 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part430Rows part430Gate

theorem part431Gate :
    part431Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨5, by decide⟩
def part431 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part431Rows part431Gate

theorem part432Gate :
    part432Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨6, by decide⟩
def part432 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part432Rows part432Gate

theorem part433Gate :
    part433Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨7, by decide⟩
def part433 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part433Rows part433Gate

theorem part434Gate :
    part434Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨8, by decide⟩
def part434 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part434Rows part434Gate

theorem part435Gate :
    part435Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨9, by decide⟩
def part435 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part435Rows part435Gate

theorem part436Gate :
    part436Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨10, by decide⟩
def part436 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part436Rows part436Gate

theorem part437Gate :
    part437Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨11, by decide⟩
def part437 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part437Rows part437Gate

theorem part438Gate :
    part438Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨12, by decide⟩
def part438 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part438Rows part438Gate

theorem part439Gate :
    part439Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨13, by decide⟩
def part439 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part439Rows part439Gate

theorem part440Gate :
    part440Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨14, by decide⟩
def part440 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part440Rows part440Gate

theorem part441Gate :
    part441Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨1, by decide⟩ ⟨15, by decide⟩
def part441 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part441Rows part441Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part426, part427, part428, part429, part430, part431, part432, part433, part434, part435, part436, part437, part438, part439, part440, part441]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common027
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common028
open Data.Common028 (part442Rows part443Rows part444Rows part445Rows part446Rows part447Rows part448Rows part449Rows part450Rows part451Rows part452Rows part453Rows part454Rows part455Rows part456Rows part457Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part442Gate :
    part442Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨0, by decide⟩
def part442 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part442Rows part442Gate

theorem part443Gate :
    part443Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨1, by decide⟩
def part443 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part443Rows part443Gate

theorem part444Gate :
    part444Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨2, by decide⟩
def part444 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part444Rows part444Gate

theorem part445Gate :
    part445Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨3, by decide⟩
def part445 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part445Rows part445Gate

theorem part446Gate :
    part446Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨4, by decide⟩
def part446 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part446Rows part446Gate

theorem part447Gate :
    part447Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨5, by decide⟩
def part447 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part447Rows part447Gate

theorem part448Gate :
    part448Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨6, by decide⟩
def part448 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part448Rows part448Gate

theorem part449Gate :
    part449Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨7, by decide⟩
def part449 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part449Rows part449Gate

theorem part450Gate :
    part450Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨8, by decide⟩
def part450 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part450Rows part450Gate

theorem part451Gate :
    part451Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨9, by decide⟩
def part451 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part451Rows part451Gate

theorem part452Gate :
    part452Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨10, by decide⟩
def part452 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part452Rows part452Gate

theorem part453Gate :
    part453Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨11, by decide⟩
def part453 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part453Rows part453Gate

theorem part454Gate :
    part454Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨12, by decide⟩
def part454 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part454Rows part454Gate

theorem part455Gate :
    part455Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨13, by decide⟩
def part455 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part455Rows part455Gate

theorem part456Gate :
    part456Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨14, by decide⟩
def part456 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part456Rows part456Gate

theorem part457Gate :
    part457Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨2, by decide⟩ ⟨15, by decide⟩
def part457 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part457Rows part457Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part442, part443, part444, part445, part446, part447, part448, part449, part450, part451, part452, part453, part454, part455, part456, part457]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common028
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common029
open Data.Common029 (part458Rows part459Rows part460Rows part461Rows part462Rows part463Rows part464Rows part465Rows part466Rows part467Rows part468Rows part469Rows part470Rows part471Rows part472Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part458Gate :
    part458Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨0, by decide⟩
def part458 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part458Rows part458Gate

theorem part459Gate :
    part459Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨1, by decide⟩
def part459 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part459Rows part459Gate

theorem part460Gate :
    part460Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨2, by decide⟩
def part460 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part460Rows part460Gate

theorem part461Gate :
    part461Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨3, by decide⟩
def part461 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part461Rows part461Gate

theorem part462Gate :
    part462Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨4, by decide⟩
def part462 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part462Rows part462Gate

theorem part463Gate :
    part463Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨5, by decide⟩
def part463 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part463Rows part463Gate

theorem part464Gate :
    part464Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨6, by decide⟩
def part464 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part464Rows part464Gate

theorem part465Gate :
    part465Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨7, by decide⟩
def part465 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part465Rows part465Gate

theorem part466Gate :
    part466Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨8, by decide⟩
def part466 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part466Rows part466Gate

theorem part467Gate :
    part467Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨9, by decide⟩
def part467 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part467Rows part467Gate

theorem part468Gate :
    part468Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨10, by decide⟩
def part468 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part468Rows part468Gate

theorem part469Gate :
    part469Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨11, by decide⟩
def part469 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part469Rows part469Gate

theorem part470Gate :
    part470Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨12, by decide⟩
def part470 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part470Rows part470Gate

theorem part471Gate :
    part471Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨13, by decide⟩
def part471 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part471Rows part471Gate

theorem part472Gate :
    part472Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨3, by decide⟩ ⟨14, by decide⟩
def part472 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part472Rows part472Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part458, part459, part460, part461, part462, part463, part464, part465, part466, part467, part468, part469, part470, part471, part472]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common029
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common030
open Data.Common030 (part473Rows part474Rows part475Rows part476Rows part477Rows part478Rows part479Rows part480Rows part481Rows part482Rows part483Rows part484Rows part485Rows part486Rows part487Rows part488Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part473Gate :
    part473Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨0, by decide⟩
def part473 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part473Rows part473Gate

theorem part474Gate :
    part474Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨1, by decide⟩
def part474 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part474Rows part474Gate

theorem part475Gate :
    part475Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨2, by decide⟩
def part475 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part475Rows part475Gate

theorem part476Gate :
    part476Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨3, by decide⟩
def part476 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part476Rows part476Gate

theorem part477Gate :
    part477Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨4, by decide⟩
def part477 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part477Rows part477Gate

theorem part478Gate :
    part478Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨5, by decide⟩
def part478 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part478Rows part478Gate

theorem part479Gate :
    part479Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨6, by decide⟩
def part479 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part479Rows part479Gate

theorem part480Gate :
    part480Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨7, by decide⟩
def part480 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part480Rows part480Gate

theorem part481Gate :
    part481Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨8, by decide⟩
def part481 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part481Rows part481Gate

theorem part482Gate :
    part482Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨9, by decide⟩
def part482 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part482Rows part482Gate

theorem part483Gate :
    part483Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨10, by decide⟩
def part483 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part483Rows part483Gate

theorem part484Gate :
    part484Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨11, by decide⟩
def part484 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part484Rows part484Gate

theorem part485Gate :
    part485Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨12, by decide⟩
def part485 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part485Rows part485Gate

theorem part486Gate :
    part486Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨13, by decide⟩
def part486 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part486Rows part486Gate

theorem part487Gate :
    part487Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨14, by decide⟩
def part487 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part487Rows part487Gate

theorem part488Gate :
    part488Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨4, by decide⟩ ⟨15, by decide⟩
def part488 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part488Rows part488Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part473, part474, part475, part476, part477, part478, part479, part480, part481, part482, part483, part484, part485, part486, part487, part488]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common030
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common031
open Data.Common031 (part489Rows part490Rows part491Rows part492Rows part493Rows part494Rows part495Rows part496Rows part497Rows part498Rows part499Rows part500Rows part501Rows part502Rows part503Rows part504Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part489Gate :
    part489Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨0, by decide⟩
def part489 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part489Rows part489Gate

theorem part490Gate :
    part490Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨1, by decide⟩
def part490 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part490Rows part490Gate

theorem part491Gate :
    part491Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨2, by decide⟩
def part491 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part491Rows part491Gate

theorem part492Gate :
    part492Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨3, by decide⟩
def part492 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part492Rows part492Gate

theorem part493Gate :
    part493Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨4, by decide⟩
def part493 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part493Rows part493Gate

theorem part494Gate :
    part494Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨5, by decide⟩
def part494 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part494Rows part494Gate

theorem part495Gate :
    part495Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨6, by decide⟩
def part495 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part495Rows part495Gate

theorem part496Gate :
    part496Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨7, by decide⟩
def part496 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part496Rows part496Gate

theorem part497Gate :
    part497Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨8, by decide⟩
def part497 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part497Rows part497Gate

theorem part498Gate :
    part498Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨9, by decide⟩
def part498 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part498Rows part498Gate

theorem part499Gate :
    part499Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨10, by decide⟩
def part499 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part499Rows part499Gate

theorem part500Gate :
    part500Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨11, by decide⟩
def part500 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part500Rows part500Gate

theorem part501Gate :
    part501Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨12, by decide⟩
def part501 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part501Rows part501Gate

theorem part502Gate :
    part502Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨13, by decide⟩
def part502 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part502Rows part502Gate

theorem part503Gate :
    part503Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨14, by decide⟩
def part503 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part503Rows part503Gate

theorem part504Gate :
    part504Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨5, by decide⟩ ⟨15, by decide⟩
def part504 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part504Rows part504Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part489, part490, part491, part492, part493, part494, part495, part496, part497, part498, part499, part500, part501, part502, part503, part504]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common031
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common032
open Data.Common032 (part505Rows part506Rows part507Rows part508Rows part509Rows part510Rows part511Rows part512Rows part513Rows part514Rows part515Rows part516Rows part517Rows part518Rows part519Rows part520Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part505Gate :
    part505Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨0, by decide⟩
def part505 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part505Rows part505Gate

theorem part506Gate :
    part506Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨1, by decide⟩
def part506 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part506Rows part506Gate

theorem part507Gate :
    part507Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨2, by decide⟩
def part507 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part507Rows part507Gate

theorem part508Gate :
    part508Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨3, by decide⟩
def part508 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part508Rows part508Gate

theorem part509Gate :
    part509Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨4, by decide⟩
def part509 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part509Rows part509Gate

theorem part510Gate :
    part510Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨5, by decide⟩
def part510 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part510Rows part510Gate

theorem part511Gate :
    part511Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨6, by decide⟩
def part511 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part511Rows part511Gate

theorem part512Gate :
    part512Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨7, by decide⟩
def part512 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part512Rows part512Gate

theorem part513Gate :
    part513Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨8, by decide⟩
def part513 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part513Rows part513Gate

theorem part514Gate :
    part514Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨9, by decide⟩
def part514 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part514Rows part514Gate

theorem part515Gate :
    part515Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨10, by decide⟩
def part515 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part515Rows part515Gate

theorem part516Gate :
    part516Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨11, by decide⟩
def part516 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part516Rows part516Gate

theorem part517Gate :
    part517Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨12, by decide⟩
def part517 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part517Rows part517Gate

theorem part518Gate :
    part518Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨13, by decide⟩
def part518 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part518Rows part518Gate

theorem part519Gate :
    part519Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨14, by decide⟩
def part519 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part519Rows part519Gate

theorem part520Gate :
    part520Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨6, by decide⟩ ⟨15, by decide⟩
def part520 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part520Rows part520Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part505, part506, part507, part508, part509, part510, part511, part512, part513, part514, part515, part516, part517, part518, part519, part520]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common032
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common033
open Data.Common033 (part521Rows part522Rows part523Rows part524Rows part525Rows part526Rows part527Rows part528Rows part529Rows part530Rows part531Rows part532Rows part533Rows part534Rows part535Rows part536Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part521Gate :
    part521Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨0, by decide⟩
def part521 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part521Rows part521Gate

theorem part522Gate :
    part522Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨1, by decide⟩
def part522 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part522Rows part522Gate

theorem part523Gate :
    part523Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨2, by decide⟩
def part523 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part523Rows part523Gate

theorem part524Gate :
    part524Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨3, by decide⟩
def part524 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part524Rows part524Gate

theorem part525Gate :
    part525Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨4, by decide⟩
def part525 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part525Rows part525Gate

theorem part526Gate :
    part526Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨5, by decide⟩
def part526 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part526Rows part526Gate

theorem part527Gate :
    part527Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨6, by decide⟩
def part527 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part527Rows part527Gate

theorem part528Gate :
    part528Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨7, by decide⟩
def part528 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part528Rows part528Gate

theorem part529Gate :
    part529Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨8, by decide⟩
def part529 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part529Rows part529Gate

theorem part530Gate :
    part530Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨9, by decide⟩
def part530 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part530Rows part530Gate

theorem part531Gate :
    part531Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨10, by decide⟩
def part531 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part531Rows part531Gate

theorem part532Gate :
    part532Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨11, by decide⟩
def part532 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part532Rows part532Gate

theorem part533Gate :
    part533Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨12, by decide⟩
def part533 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part533Rows part533Gate

theorem part534Gate :
    part534Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨13, by decide⟩
def part534 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part534Rows part534Gate

theorem part535Gate :
    part535Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨14, by decide⟩
def part535 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part535Rows part535Gate

theorem part536Gate :
    part536Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨7, by decide⟩ ⟨15, by decide⟩
def part536 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part536Rows part536Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part521, part522, part523, part524, part525, part526, part527, part528, part529, part530, part531, part532, part533, part534, part535, part536]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common033
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common034
open Data.Common034 (part537Rows part538Rows part539Rows part540Rows part541Rows part542Rows part543Rows part544Rows part545Rows part546Rows part547Rows part548Rows part549Rows part550Rows part551Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part537Gate :
    part537Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨0, by decide⟩
def part537 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part537Rows part537Gate

theorem part538Gate :
    part538Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨1, by decide⟩
def part538 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part538Rows part538Gate

theorem part539Gate :
    part539Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨2, by decide⟩
def part539 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part539Rows part539Gate

theorem part540Gate :
    part540Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨3, by decide⟩
def part540 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part540Rows part540Gate

theorem part541Gate :
    part541Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨4, by decide⟩
def part541 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part541Rows part541Gate

theorem part542Gate :
    part542Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨5, by decide⟩
def part542 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part542Rows part542Gate

theorem part543Gate :
    part543Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨6, by decide⟩
def part543 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part543Rows part543Gate

theorem part544Gate :
    part544Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨7, by decide⟩
def part544 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part544Rows part544Gate

theorem part545Gate :
    part545Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨8, by decide⟩
def part545 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part545Rows part545Gate

theorem part546Gate :
    part546Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨9, by decide⟩
def part546 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part546Rows part546Gate

theorem part547Gate :
    part547Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨10, by decide⟩
def part547 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part547Rows part547Gate

theorem part548Gate :
    part548Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨11, by decide⟩
def part548 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part548Rows part548Gate

theorem part549Gate :
    part549Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨12, by decide⟩
def part549 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part549Rows part549Gate

theorem part550Gate :
    part550Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨13, by decide⟩
def part550 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part550Rows part550Gate

theorem part551Gate :
    part551Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨8, by decide⟩ ⟨14, by decide⟩
def part551 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part551Rows part551Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part537, part538, part539, part540, part541, part542, part543, part544, part545, part546, part547, part548, part549, part550, part551]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common034
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common035
open Data.Common035 (part552Rows part553Rows part554Rows part555Rows part556Rows part557Rows part558Rows part559Rows part560Rows part561Rows part562Rows part563Rows part564Rows part565Rows part566Rows part567Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part552Gate :
    part552Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨0, by decide⟩
def part552 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part552Rows part552Gate

theorem part553Gate :
    part553Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨1, by decide⟩
def part553 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part553Rows part553Gate

theorem part554Gate :
    part554Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨2, by decide⟩
def part554 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part554Rows part554Gate

theorem part555Gate :
    part555Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨3, by decide⟩
def part555 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part555Rows part555Gate

theorem part556Gate :
    part556Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨4, by decide⟩
def part556 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part556Rows part556Gate

theorem part557Gate :
    part557Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨5, by decide⟩
def part557 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part557Rows part557Gate

theorem part558Gate :
    part558Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨6, by decide⟩
def part558 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part558Rows part558Gate

theorem part559Gate :
    part559Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨7, by decide⟩
def part559 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part559Rows part559Gate

theorem part560Gate :
    part560Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨8, by decide⟩
def part560 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part560Rows part560Gate

theorem part561Gate :
    part561Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨9, by decide⟩
def part561 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part561Rows part561Gate

theorem part562Gate :
    part562Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨10, by decide⟩
def part562 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part562Rows part562Gate

theorem part563Gate :
    part563Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨11, by decide⟩
def part563 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part563Rows part563Gate

theorem part564Gate :
    part564Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨12, by decide⟩
def part564 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part564Rows part564Gate

theorem part565Gate :
    part565Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨13, by decide⟩
def part565 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part565Rows part565Gate

theorem part566Gate :
    part566Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨14, by decide⟩
def part566 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part566Rows part566Gate

theorem part567Gate :
    part567Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨9, by decide⟩ ⟨15, by decide⟩
def part567 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part567Rows part567Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part552, part553, part554, part555, part556, part557, part558, part559, part560, part561, part562, part563, part564, part565, part566, part567]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common035
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common036
open Data.Common036 (part568Rows part569Rows part570Rows part571Rows part572Rows part573Rows part574Rows part575Rows part576Rows part577Rows part578Rows part579Rows part580Rows part581Rows part582Rows part583Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part568Gate :
    part568Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨0, by decide⟩
def part568 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part568Rows part568Gate

theorem part569Gate :
    part569Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨1, by decide⟩
def part569 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part569Rows part569Gate

theorem part570Gate :
    part570Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨2, by decide⟩
def part570 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part570Rows part570Gate

theorem part571Gate :
    part571Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨3, by decide⟩
def part571 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part571Rows part571Gate

theorem part572Gate :
    part572Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨4, by decide⟩
def part572 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part572Rows part572Gate

theorem part573Gate :
    part573Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨5, by decide⟩
def part573 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part573Rows part573Gate

theorem part574Gate :
    part574Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨6, by decide⟩
def part574 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part574Rows part574Gate

theorem part575Gate :
    part575Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨7, by decide⟩
def part575 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part575Rows part575Gate

theorem part576Gate :
    part576Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨8, by decide⟩
def part576 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part576Rows part576Gate

theorem part577Gate :
    part577Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨9, by decide⟩
def part577 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part577Rows part577Gate

theorem part578Gate :
    part578Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨10, by decide⟩
def part578 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part578Rows part578Gate

theorem part579Gate :
    part579Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨11, by decide⟩
def part579 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part579Rows part579Gate

theorem part580Gate :
    part580Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨12, by decide⟩
def part580 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part580Rows part580Gate

theorem part581Gate :
    part581Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨13, by decide⟩
def part581 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part581Rows part581Gate

theorem part582Gate :
    part582Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨14, by decide⟩
def part582 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part582Rows part582Gate

theorem part583Gate :
    part583Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨10, by decide⟩ ⟨15, by decide⟩
def part583 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part583Rows part583Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part568, part569, part570, part571, part572, part573, part574, part575, part576, part577, part578, part579, part580, part581, part582, part583]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common036
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common037
open Data.Common037 (part584Rows part585Rows part586Rows part587Rows part588Rows part589Rows part590Rows part591Rows part592Rows part593Rows part594Rows part595Rows part596Rows part597Rows part598Rows part599Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part584Gate :
    part584Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨0, by decide⟩
def part584 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part584Rows part584Gate

theorem part585Gate :
    part585Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨1, by decide⟩
def part585 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part585Rows part585Gate

theorem part586Gate :
    part586Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨2, by decide⟩
def part586 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part586Rows part586Gate

theorem part587Gate :
    part587Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨3, by decide⟩
def part587 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part587Rows part587Gate

theorem part588Gate :
    part588Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨4, by decide⟩
def part588 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part588Rows part588Gate

theorem part589Gate :
    part589Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨5, by decide⟩
def part589 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part589Rows part589Gate

theorem part590Gate :
    part590Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨6, by decide⟩
def part590 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part590Rows part590Gate

theorem part591Gate :
    part591Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨7, by decide⟩
def part591 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part591Rows part591Gate

theorem part592Gate :
    part592Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨8, by decide⟩
def part592 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part592Rows part592Gate

theorem part593Gate :
    part593Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨9, by decide⟩
def part593 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part593Rows part593Gate

theorem part594Gate :
    part594Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨10, by decide⟩
def part594 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part594Rows part594Gate

theorem part595Gate :
    part595Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨11, by decide⟩
def part595 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part595Rows part595Gate

theorem part596Gate :
    part596Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨12, by decide⟩
def part596 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part596Rows part596Gate

theorem part597Gate :
    part597Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨13, by decide⟩
def part597 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part597Rows part597Gate

theorem part598Gate :
    part598Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨14, by decide⟩
def part598 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part598Rows part598Gate

theorem part599Gate :
    part599Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨11, by decide⟩ ⟨15, by decide⟩
def part599 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part599Rows part599Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part584, part585, part586, part587, part588, part589, part590, part591, part592, part593, part594, part595, part596, part597, part598, part599]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common037
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common038
open Data.Common038 (part600Rows part601Rows part602Rows part603Rows part604Rows part605Rows part606Rows part607Rows part608Rows part609Rows part610Rows part611Rows part612Rows part613Rows part614Rows part615Rows)
open Residual.Posterior.Product (Block checked coreMask direct directCheck join)

theorem part600Gate :
    part600Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨0, by decide⟩
def part600 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part600Rows part600Gate

theorem part601Gate :
    part601Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨1, by decide⟩
def part601 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part601Rows part601Gate

theorem part602Gate :
    part602Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨2, by decide⟩
def part602 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part602Rows part602Gate

theorem part603Gate :
    part603Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨3, by decide⟩
def part603 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part603Rows part603Gate

theorem part604Gate :
    part604Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨4, by decide⟩
def part604 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part604Rows part604Gate

theorem part605Gate :
    part605Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨5, by decide⟩
def part605 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part605Rows part605Gate

theorem part606Gate :
    part606Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨6, by decide⟩
def part606 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part606Rows part606Gate

theorem part607Gate :
    part607Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨7, by decide⟩
def part607 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part607Rows part607Gate

theorem part608Gate :
    part608Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨8, by decide⟩
def part608 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part608Rows part608Gate

theorem part609Gate :
    part609Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨9, by decide⟩
def part609 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part609Rows part609Gate

theorem part610Gate :
    part610Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨10, by decide⟩
def part610 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part610Rows part610Gate

theorem part611Gate :
    part611Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨11, by decide⟩
def part611 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part611Rows part611Gate

theorem part612Gate :
    part612Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨12, by decide⟩
def part612 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part612Rows part612Gate

theorem part613Gate :
    part613Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨13, by decide⟩
def part613 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part613Rows part613Gate

theorem part614Gate :
    part614Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨14, by decide⟩
def part614 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part614Rows part614Gate

theorem part615Gate :
    part615Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextNine (coreMask PhaseClosure.B17ProductFinite.coreNine)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck.groupPartGate DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonPart02Check.checked ⟨12, by decide⟩ ⟨15, by decide⟩
def part615 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part615Rows part615Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part600, part601, part602, part603, part604, part605, part606, part607, part608, part609, part610, part611, part612, part613, part614, part615]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Common038
end
