module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank7
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"0RdA(4gdtfARitQRbwI]0sv%0ARj@dJ%;m)3Z2jk/#xG#5fZX9*W7RhxXJfUCkPS8djJR_Z-=a-0^.-t-_9iL1Ndh.6CWCk1Voqws(y@Ey(OS@)l,l0[M;4Tp8=VX1JS,F]zw/?8Nmo/B9Wd+03fcsi~)p2/b.jh?BKCE0toC^jiCv^1[!Ad)L[vSCvLa(Dj;v3K=mU*h;O2,VJuLeAbv7(vT*/]LINRVd^ZHp)-;?:)I/@!C-.fdfD51/HwdsH.wf*XQ,_l.5D?98L;8qr8)6yf#QfA1pad7$iK5VW?uelI*o[,TJ^GYv2ndLih5W(~Ow4;_)FWjtJWv7%/:dkQDdit[CTNZ1SPu]g-6V]2=w(t[Pof_cLBQ%eAPC=qa3F~*s!6lYhd7euK=o]Q0tku#Iqg$R9jgqL4LO+OF8Ra)RD6+bbpZ&XRzVR%ul*mZ0tjc7SpZN34S.AAML&@Nh[RLD0D~_=G=/g@F8YX?q8V;d1Of+5$k@l-58k)~.E-8BiN!=54,?1[htuZ7FUjf&2.j;108j)1J@E;v+ewl8UTf/k0D]nZxB;Lr2qAYeBuc%A0uQrO;V$.4h(W9YvB*#[QWsUrrq,P@iU2[GhSCBEV3pW$?DlE92m_yB2t+^b0HUPO;inTfN$LXWLE;ZA%(,8(,AvO2K@Xh$#1tTao0W9~$E#clqTX,]4,?1[2@@C8;(X=U0dXGgV4(y8gT#O!nrAn7-@iM&g17PCpaAgzI1of2&MQv2+v[q55MyXT5d;T3pbB6idAD=,LjZ/P=IWB+]z2jh6KM-MA=yKe06_LaBrpexr#/MK(~h?@f&l@5o(~X5G7pC&vF@Ry0tYHq6c]]EHYZRhIP$y_5C^@dz.7c=bDaG7iFacx5OD&cz(OK[dsNuot9CzLf+EQHEIqIQgU8zd4eSZYtDh0!gHQM1zzD$r-2]wrzskEOII0jMAm)9sumPYzco0NLs!!nI5ok4b5M-TE0DCq7tR4@@REABw7+t6@1P9bCzQA~(V4jL(W@(mDAP[j~!0[mYJe2eqoV!@2Ae87ofP@T/-lDOa@R#;v1e@&R5KICAMPvdI:03AAgVvi_pac@*XpkU;2Q9Oy%ii0-z@98IlmsFqD?IBUHa6P#BPH:;gh?R2TGK:-:TTA#Zm%@VA_9d@!d)-3Ija$O1cK;e*)StDG64ig+:YRCWR]hG0S4x6&.r9d+n9EAmJGlo5J~EY0DCq71R=YVTZz%MwVR.KAnRcJK=mU*UiAh*zKW+Km2@.N3IKpXr2zy)lSo;q=[lwD0S24xbPOUWN6~/HY7H:+G)K-]1Q8NoSsDr82DBrqA:L=nNm(!v9RvY]6E:UzVhb@bPyz@OzK^G1sslq+M8Oy[03fhX3jiRHAOi=51M)y=Fhf#V1QG?8urP;AIrK9/kU1:2L1_W_AVf)kvpOAc7$L!C*WDCNPuPkFSHgW.?WZ(7z%WEYizPXvjr?zK1i*g6"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank7
