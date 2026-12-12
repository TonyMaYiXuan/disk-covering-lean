module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank14
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"1p!k,2j~RB5)KFeA^W6ib4GT9LP!D!1V4a(+d:ohFAARm?h#%vafB0~;e;,8#M6bn2Z]he]n!CKFR),%1!yDR5=W-yLE!,rSFpdBYvwi2f-9&P0udAdbmm%ihnT)?4l(/DvEP6MlF4NL2aHOG4(Y2/ukdEH2V1sdAdSQVKoE#PGqqMw=H34eAYIcz0tTEw[vC_q6)^Nm+QXE+0t-)].O?lM/sX41yBinqUw(RT5EYoM:Ve]b-wrXy-@J]k0E5])5D@DB,YzU2!;Ke_NYkRe5kLqs&;_%J8%[i2+#?@cIDkO/5eNvD7)I?@nN=Rb.xy#eh=b/zi4]N~#Gy&C=s1KTtiZ6/TR/h_]oS_gZLr)w0x_K]2t.:UUAY/~9tD(3JYbTkf+Bzr:(~Z::naz72kFV?i.1H~nV1kn6[;_tMQt3zfDmPH0zkqd#/b5+Nhxjz0D:=/@yXB*01$]kpI44E?gjadAZ?.ifP@T/#s_wqA&xM%1,*HF5GVoxXe.N~6W?7a0YApkpad8dKJXxjUF[^Clr2^=z,WhGz/9yGF=/AyXww0Z6Z~4AM3a*N3a-P~!lnoK@UuP2B7hJ.9jk!CCXIwCA&/#9Z~%g*K(GSGuRtJ(w0PvY5yMhO03e7?-]k+4pgV;B!&35D0R;d%2oVKl/7tR.D##:a[dHaa76GgfM8v3g-_!t~e$L/1+YSM&-sFLkL;94aPd1.sK+QK:OO0^WP9P9LghBxWCIsGru6Sq/V;+UJC-$NkL;93V[_4:cgDrjr9?MhHh#(M9fPoPJ01_z&-IEjuL6Tva00y7]3K0kd387GOYS2WX]vR_$7651v5Q2C3dYM2W6-J9uqqlTwxPU/Q5eNhg@KNTX-A&[OdD?;i(_)BdVGw]o1SU,Yr-BEUIzRNlL[i@rnWQif1$3qSY4j,=a$q!cY61v:emvI*apNFO0uAcha2P~T(/yfZ=T,8pMoD8c2!V2769PvA]O=laa#wIAL]I@/9eB7P.M9ryUVZAS5C9NfLI$7%c![08Y(t#5ln]!L0s#bX1[!Y+aZB.1%Gim1mkB7BghZGK+HGlp/m_otgeF^#7bXHFuD~#eT%9W*Oyg6:03fvB+yVqeJ!vhCu$s&+0S3(&MgTs5fFML53tpp!-HxG$5N[sj3K0=u=q7m;zX-KM138S~La+dWKw%J8w6eP/R.-XuK[H4[L;~c=&5!^v1+rLL)H@1JC-.e4M^cb(].Fx&vLjZ(5C^,sFo/W=#@T?_RLdkPw$8Cz1VsQKi(X&;,f@GB*=s;2p=0Df3I,7v16H+-PHW()1QBehP%wy~;Q0CIGgb@/Ag%mHA[xIfzPCWa3s&~)UmfXl6aa$BMN^k800^I+)+&qHm.._?@#i^Th3c3qWUPcBB4=2L2$FJO?.9;)T!$lmJJX_ZL]I@?HWJ@]-t:pvrY(gl7yuA?-DHf_aGn*lY@k]zL9jgi1qg_&p]IOxrC1Tb54-OAA@~j[[S]QnAb)c-r7%T&0Dd"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank14
