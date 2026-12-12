module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block007
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨232, r"0RdA(0ssN%5)cdrMMD/91prebFo#e8UNqvOUEo0*w1BMcFQ8CzTnqZ/UBoVc6z04TB:/g1QVY,@f7DdxyxQo^l]z1VfB]^;4iJ)~*EW:u)/rP/b.YPv:S$ofo!+E*l&5KM5PiiVcYx#w1h_,Pfr%S5Cr5+-kqH?O$.QNxG_B~L?4^04De0ILHI?Nd2n=8~5(xL~:FpD=1SquL&2er-2:/(S?~Z*wm72AZ$EDy1]&m=9v6w6c=8xkveo0cMW8ZKU:$Uy8UU_3(EPUt#Hx(*~9~;BDF%kO/!Yk[yql=en*LtncjRUy4tCg3?xj!Hp5O8[kcn+zTcr1;Z/oKBE/)_3pAy::6Ij-g#AT6#%gA8b*UFA8]U~V:IIv-=5wO8XMBGC3*FjJ?F3N=:RJQ^xBvp6Z&:XdUyou$HR/=YMl1(8xtKB]+k6Q6udct8n_*[ECLLAyK]XH[!pTiD6dreI(pS5cU!1-ilZRQK#2lC,TjB-lyOgpolC1;Lx40m10)iLK2nI6TlUK$$!M.WU1(22/sTR[Ys+-Pspusuzj;KBhH21B2IVK^7$3vys!FL;8zTt?gjM4i8Q0]cj9FivVAJTxg4gIIP%xaR*o6C*&C^2IG"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨1400,1450⟩
def row00 : Proposal := block.rows[0]?.getD default

def inner00 := Classification.TwoFanAttached.forest band00 row00.inner
attribute [irreducible] inner00
def annulus00 := Classification.TwoFanAttached.forest band00 row00.annulus
attribute [irreducible] annulus00
def boundary00 := Classification.TwoFanAttached.forest band00 row00.boundary
attribute [irreducible] boundary00

def result00 : Priced 18 11 false where
  span := band00
  inner := inner00
  inner_sound := by unfold inner00; exact Classification.TwoFanAttached.sound _ _
  annulus := annulus00
  annulus_sound := by unfold annulus00; exact Classification.TwoFanAttached.sound _ _
  boundary := boundary00
  boundary_sound := by unfold boundary00; exact Classification.TwoFanAttached.sound _ _
  otherPrice := 2151939559
  shellPrice := 3925664502
  outer_checked := by native_decide
  shell_checked := by native_decide
  extra_checked := by native_decide
  inner_target := by native_decide
  field_target := by native_decide
  boundary_target := by native_decide
  inner_misses := by native_decide
  field_misses := by native_decide
  total := by native_decide

theorem ordered00 : result00.otherPrice≤result00.shellPrice := by native_decide

def band01 : Span := ⟨1450,1500⟩
def row01 : Proposal := block.rows[1]?.getD default

def inner01 := Classification.TwoFanAttached.forest band01 row01.inner
attribute [irreducible] inner01
def annulus01 := Classification.TwoFanAttached.forest band01 row01.annulus
attribute [irreducible] annulus01
def boundary01 := Classification.TwoFanAttached.forest band01 row01.boundary
attribute [irreducible] boundary01

def result01 : Priced 18 11 false where
  span := band01
  inner := inner01
  inner_sound := by unfold inner01; exact Classification.TwoFanAttached.sound _ _
  annulus := annulus01
  annulus_sound := by unfold annulus01; exact Classification.TwoFanAttached.sound _ _
  boundary := boundary01
  boundary_sound := by unfold boundary01; exact Classification.TwoFanAttached.sound _ _
  otherPrice := 2152204145
  shellPrice := 3925250784
  outer_checked := by native_decide
  shell_checked := by native_decide
  extra_checked := by native_decide
  inner_target := by native_decide
  field_target := by native_decide
  boundary_target := by native_decide
  inner_misses := by native_decide
  field_misses := by native_decide
  total := by native_decide

theorem ordered01 : result01.otherPrice≤result01.shellPrice := by native_decide

end DiskCovering.N30.Lower.B18.OneDeep.Block007
