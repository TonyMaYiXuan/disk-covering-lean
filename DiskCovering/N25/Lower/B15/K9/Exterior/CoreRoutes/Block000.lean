module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.NineExterior.Block000
open DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior (Family checkFamiliesPayload decodeFamilies decodeFamilies_sound)

private def payload : Exact.Certificate.CompactStream.Payload := ⟨7986, r"00C1&0RTR,1q1?EM0W=WA?/im=CN]8en0:B@wbCy@_:fs?uBk:;^rYWeg7Ye*B!XvaD0B@@&;seA%W_cIT;%O=TdHJ,?m?vOb]slHhlnoKtCb~eoP/PkRV+E]Q3a/F2E1VFUQlVAUB9kJ/OuiPD1Th,Y[3%$QFc#0JJgZa7,,iSPgZ6L]SKL5d*8]RJOn!E&%Q(f;Px%]Fs*AfvT$j$c4=GHAlc6[Gu9B:Hy$[WnUDQ[Gtf*w*tt79+40~k]X,#JimZH@5t_Io%9b#BrcGLiRyqj3JHDOdPkrw$PBNjPzMA=2U8xEeS?]:9x=.l.p[4S9y8DfOW:c:)c^lv$WOrWM1R0^E!qKSx&h#c0r=4m#Hg2AkRD0]T#*CoAUwZdeRKi&.OA][59mPhePADwWUf:p%*F!w.ZCq.k-=&:gJ&cN5.nsw07RrI#_E(zAR.k[LwHH0$6iDP000P,01WB?5VrvYe*i/#6GSZC]32iZfcE_:;wAOL+xW~ov,6Msk40v0/,y~BbHShaLp2z9erSVH[CveyL8YbvUUAz%CE^(hLH,+!K..t@fOcce;1&%R5jnO1N7MzG%B2!P-BGM&s9R8]-vflsf8*!@rCosfx&Ziy0r3=9T~RgCM9/R7@gw(-/:YhUa-ZdvlyEL_06Zd9a71iwiL@k,ySf1Q:I-bwa9l[F@To1y8*q%oE^!2;ZV(gZKZO=:rUCIl+dx3A[hB?1f/H0fGMGz6=!-Zb[18RZRAOv%AfIMFrK4Qn=T3l^Y5~y?1EN9gBn7#k1QJ8z#D~)GqQOWPK3)zb!b9mWPL^vU)vzwaFkOlPyAuPeXb3l8$KXCp3%#f/c^H*uf!t1&tuPLWF4@ylU#IK0RU[:d12KrU]T=z7-*dNEGYj_eKkx[Au0TN]fd)l(yB5uM!0JH0fOJB9.dFMVKta3%K%J1E-RuE^&H=Ru.hCU(ebJ4*YCt(CKkWE?eE=.;f/q4cFx%At4_u@TBtgQ^;9I3bem)VI1Crole1dXJ%8hKo](3tS!LIR#92mlU*G.(x%z2.64]NXw*I*x!06!%sng&I:7c;3FBtzclO^Q=o+W:w]B3p:Mp9l%=wmd1mm.QyCZ3~^Ej^F!FmI@3Y%-IP/JTc(U#FKK7lU;8k,*69!0QiYfu_FjM$[=6F0ql[f=e;AtQa#uK!.nSK*uoE2[UKR74~YwnlwB*Z7gk@gE&zHWfpSEuM#6:nnG40x#L]Ro;_xLQNGH&o=Q;8X?8=(#Ir#y,h46s=J_w5/&:5t@:8d+&Jj=R2jkpJ9fDXv8=B@JzfOdc7;2%R5zY;hcBKSnQA3z=x@N)?V5gbdwx@3YyssKJDAbFp_4.teENUep)=hYGmnS:tcZ~=?Y3xXqK#6kk,h278xUr.~~0O*iA!rWggAtD%r5c7noKrIZfA~XSebxY%XFb^6)Q6uO*KPo+70gE"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.NineExterior.Block000
