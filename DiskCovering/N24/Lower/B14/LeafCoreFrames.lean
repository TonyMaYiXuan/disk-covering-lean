module

public import DiskCovering.N24.Lower.B14.LeafCoreFrame
meta import DiskCovering.N24.Lower.B14.LeafCoreFrame

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafCoreFrame
open Exact.Certificate.CompactStream

def frameCode : Payload := ⟨577, "3jtF=0RjZU1p)[s2;z%UL@,k?0#HOV$O[_kf3t:z01?$9%c1dV9$&Khc17yol)xObzM/xAy)2?~14Aovtl2F=paYxikqO,h3UFfqSbzv%7m/CS:OcY*=e%-:W&,9WoRqSxCm.Cx^8pZPll?Q6/_a+&2-gFG(]zY]AVUFimd(oCz$Ef/krfCKR1:CtHGqHC10aIQh?R1xBb/wV!h]eRl$[9H0EPpmPGI5;DltqhT!V,pQ/FOEBEYI3Korb!0Qm(FiRQ[+IrxnNBtZz0%hk![2w+w~-tV1H%/LxjaA6Dvvg92R51:IdfeSvE]6vAAAb:fPTm.qE7!04ef+&CjhNW:h??jHlpijZ282]IjV3Yl9Korpz0Qm(FLjZD=J-j@9gG:X-)SZGvfO*c!,?c(WIVQU+G72Dp22IV.Cs08YupgcOIsyp:27Gt.0#gO"⟩
def entries : Array ℕ := (parse frameCode (readArray readNat)).getD #[]
theorem valid_entries : (parse frameCode (readArray readNat)).isSome=true := by native_decide

def lookupFrom (entries : Array ℕ) (k : ℕ) : Option Frame := Id.run do
  for i in [:entries.size/2] do
    if entries[2*i]?=some k then
      let v := entries[2*i+1]?.getD 320
      if h : v/16<20 then return some ⟨⟨v/16,h⟩,decide (v/8%2=1),⟨v%8,by omega⟩⟩
  return none

def lookup (k : ℕ) : Option Frame := lookupFrom entries k

@[noinline] private def checkCoverage (table : Array ℕ) : Bool :=
  coverage (lookupFrom table)

theorem covered : coverage lookup=true := by
  change checkCoverage entries = true
  native_decide
attribute [irreducible] frameCode entries lookup

end DiskCovering.N24.Lower.B14.LeafCoreFrame
