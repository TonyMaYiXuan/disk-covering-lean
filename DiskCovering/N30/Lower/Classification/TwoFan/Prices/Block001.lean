module

public import DiskCovering.N30.Lower.Classification.TwoFan.OneEar
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Prices
open Energy.Graph.Exact.CyclicAngleTransport

def zeroPayload : Exact.Certificate.CompactStream.Payload := ⟨3723, r"00C1&1Ogq47zhRhL[5DPF#uIZD]la29=]czcn?R9*?r7:?D8!u=:pc61xVjd!+N=VS@#F~2OLZ5!xnGX:YRF,rJdB+?~:vyJWtl.:3X:MRoEs8[_qptKjw,kA9)Y5i]+-K9:?K.?_b]f]gM33%=y9rh8FhAop+@ACjA,YvOi:hvo40m&[*6mRRodf,XIoB[Ds*;t;U*~kWXZ%W[4-15CSqkxH9pJdz4oH?_Tfl-QMurpJcm0c$?n;wy17I#iQN#$.=2/hw,u@Kuybab(vqgy:vF)@moO0cL]lmy:OiSarc)Z*k?E[@5%0jA^GD#qXO052ru/KVN,-=?JUPn:Bzd5Z7fc9mx0eWCh(kO&D_h%U6G@iCca!z+@#D:b$5jJrw.81s-If+vaqhKy12Hq$6:y@cAGtxaktxTo4wZO9v?Raz./KWahyj9oX081M=i6gY1nn0-CG$J84gE=7XvmxLG(Zfb]gO)v(*KpwC3++hj,ebst%@EOJ_sQyG:Aa0#5I;S_,PrrUc,ic?(IerRQnfEC+_J5J[cCq#zj(G~f@[A%FeA0%IRerC1isa6(u==*2U-1p~!?g1^Bpd3ZjLAO/i*5C~]v^4!f(s8g[TSjmtA-m~k8C5FaK=MOgR1O=;dWWd7[BrujTU/J]0Mm[[SuvDA~cCdv~M1W,A1fc*:ECZfD(SV=%0LhF20S5^1k/z3g6$#j6lMpj7NCDxonwp?M01pU?3*gC$VTu45YZ);NfDkSQz+i*u1:yp!4HgigBp;l(LBKo?3IRF70:j^2CMXBW@%Bcc;g7Z=OT[QSgcu^g118:y65+u44xuz,2+66c!9akH6!.b;i2.@%88TpD0umTY=i+w(7~n#KP/eV5P6z7.VQQEMb!Fj?V0-z.6tN4yF)(Du0RV/EF?H_Lfapii2~[FI$+x1$j&MLgS,HxgYHEY15F&yy44BYPbil.vm:6O_g(AjG0fzvC5TN[]ut3H*3c;g1fY_Rz4j[_!AU+[DCjf(mF?aAMfapii48#S~AuMFV.zVMHKzU-($&Q4-UJs+,z]49@FqSf84k!d9LkHq-!W4iN4ugTxEH(qjg1]&N91sbQKn$4B0f2C%F@nNV9SHgciosHFf!fARZB@x(1XMOM4_&HsWnp*:$&&*N5Rk%HiNHXh2Lcoy=f=lZe:fg7kOY,b0s8@-qu]U!EC+_JDG&oD4LAfGbrgbd0tGq1Rx)7*NZA^=O,)dB09XV=h45s:FvS3IMU0s+P5_oBLHL]k!z6Gaf%7Y]lZFT55U4QNJ@[V#K!Ct582~b3=PI/=-sPfCk,&6gNye&+pk&+8P]%kQ)G4&388tOQCyWt+9^lZdpg15CCQJ,5LBf$?Cjhg60nv"⟩
attribute [irreducible] zeroPayload

def zeroEntries : Array Int := zeroPayload.decode.getD #[]
attribute [irreducible] zeroEntries
def getZero (i : ℕ) : Int := zeroEntries.getD i 0
def zeroFin (n i : ℕ) [NeZero n] : Fin n := Fin.ofNat n (getZero i).toNat
def zeroRow : Row :=
  ⟨zeroFace 0 2,fun e => (getZero e.val).toNat, fun e => (getZero (51+e.val)).toNat⟩
def shortFanLength (p : Fin 2) : ℕ := 2+5*p.val
def shortTransport (a : Fin 9) (p : Fin 2) : Transport :=
  let k := 87+202*(2*a.val+p.val)
  ⟨fun i => zeroFin 31 (k+i.val), fun i => zeroFin 31 (k+31+i.val),
   fun i => zeroFin 51 (k+62+i.val), fun i => zeroFin 51 (k+113+i.val),
   ⟨decide ((getZero (k+164)).toNat = 1),fun i => zeroFin 9 (k+165+i.val),
     fun i => zeroFin 9 (k+174+i.val),fun i => zeroFin 9 (k+183+i.val),
     zeroFin 9 (k+192),fun i => getZero (k+193+i.val)⟩⟩

end DiskCovering.N30.Lower.Classification.TwoFan.Prices
