module

public import DiskCovering.N29.Lower.B17.K10.Twin.Ray
meta import DiskCovering.N29.Lower.B17.K10.Twin.Ray
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def readQ : CompactStream.Reader ℚ := fun p=>do
  let (a,p)←CompactStream.readInt p
  let (b,p)←CompactStream.readNat p
  if b=0 then none else return ((a:ℚ)/b,p)
def readTicket : CompactStream.Reader Ticket := fun p=>do
  let (k,p)←CompactStream.readNat p
  let (a,p)←readQ p
  let (b,p)←readQ p
  let (c,p)←readQ p
  let (d,p)←readQ p
  let (t,p)←readQ p
  let (u,p)←readQ p
  let (v,p)←readQ p
  return (⟨k,⟨a,b,c,d⟩,t,u,v⟩,p)
def data : CompactStream.Payload := ⟨691, String.intercalate "" [
    "0RdA(1OWxJ3knDZGBh9:0suv13gvK!k!_#qBu9~XKn58U!~p34Rf:Ft00)9qA~*m54w3==z--^9?$?ZMU.0N;$?dkc%;6($U61)21:RPNlC9,,J6RwOLpe&^",
    "b&y__bd+2GpCL*B[ePJ$10#)(GnFqRKz=z1=d4RRf5p5c-s5]u72v#80A(v*2S5X[YJgb~N[M0;3)GmPWuS(cizoroolpa-1(5)B3)GyjkawmTkX*#^-*9^9",
    "*%%oX9VkF^Pms8P/UICifB*mhh.J$dh/4j+[kojDun3GpI$%&_0O?4Mh&$]B(*/MI1FR;k2YrE51MmUSBOvdvli4d00slSXpjZF?Tl-Vo:j6IjSt_9%HbnUh",
    "01k1a2Sfk:e?;ceWFR]b+[(Fbhargp/9f:A00807D*zAxRtmn=p?%2ytRmbJrKZ3GP!5O?01U9J0O)]r0;CH94u_ro60-RRh761(E&KX:000MamEcqW30vE6",
    "iCw9YmBP*#Ss(]YtxSr*fDVLCKn^G-WUYZ@1(.+3La_97HE/A3G(,tg(10BfU/b?(Wt:N%NT8Kf#_YFVm^[mx1E&WR-9x9_yRJpJb;A]v0PM(Lq:=T]0000z",
    "A^P[AsDQF~,!5@l00%n6rqlocva^Ne"
  ]⟩
def bank : List Ticket := (CompactStream.parse data (CompactStream.readList readTicket)).getD []
theorem verified : bank.length=46 ∧ bank.all DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Ticket.valid=true ∧ (bank.map DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Ticket.code).Nodup:=by native_decide
attribute [irreducible] bank
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray
