module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block004
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0^8S*009Ak4h-+mXA%$(0C6Kl9]:OViTl5xBld5.4?elUJ^5oL[[:*P]T2Hhm0QEf!S6+9y1nk6vilx.]rUm.7Y[$V+?EhvbX7UQ*c^F:dy_@CT8^S~8$BjoH23][.L!m:/j:PK7)0y?V#cuWk:1B7Vw),v@N;A!i;mW1@SC3p+h8fI;Y5=Qx3e3k-w*4bmNCc%j:kJ26CGHts&?8*DdP(7r:8s29^,Seebc?j]tEpj36%i^TvQ(tNYLmAfkjRteH,+Q)QYk]QkF;GOa:*UHqe:%@9AsnL&?&DyeR@Iq?D(4VygvFis7^kEL~Obw9i:;-H7MAxAn^owbz@WF.:1p9fu&o@BS&YSx1bGX2:%Qq0G-Vp~Fjs06"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block004
