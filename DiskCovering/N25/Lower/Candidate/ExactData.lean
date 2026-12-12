module

public import DiskCovering.N25.Upper.QuadraticPair
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

/-! Exact candidate data, decoded in Lean. The full mathematical check also
checks all expected sizes; a failed decode cannot pass that check. -/
namespace DiskCovering.N25.Lower.Candidate.Data

private def readRat : Exact.Certificate.CompactStream.Reader ℚ := fun c => do
  let (n, c) ← Exact.Certificate.CompactStream.readInt c
  let (d, c) ← Exact.Certificate.CompactStream.readNat c
  if d = 0 then none else some ((n : ℚ) / (d : ℚ), c)

private def readPair : Exact.Certificate.CompactStream.Reader Upper.QuadraticPair.Data := fun c => do
  let (a, c) ← readRat c
  let (b, c) ← readRat c
  return ((a, b), c)

private def readData (p : Exact.Certificate.CompactStream.Payload) : Array Upper.QuadraticPair.Data :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray readPair)).getD #[]

private def weightWordsPayload : Exact.Certificate.CompactStream.Payload := ⟨513, r"0RdA(0RRMn2L/TKQ!oh$BLD;6pdSDPYXz(g9ALJ/09G~tWPlG9!~os]Ve_vdunTY,0NQ~Y003Vo01~"⟩
@[no_expose] def weightWords : Array Upper.QuadraticPair.Data := readData weightWordsPayload

private def responseWordsPayload : Exact.Certificate.CompactStream.Payload := ⟨4673, r"0RdA(3.4y.A^M^fMRq15BLGxHkUt.,K:Ymt0YC5n28w@!f5LizzyTfr0CWWV=&E!FAOM&N6Yc-62xtM&U;.1[01$uz2S87@AOInt011GfKHvaChJYOb0(?h~0SEvlbOif/00J5S0GJ8#;f;WJXaUd=C&&N=5P$+-@)oY1@Ts$w1.VK?IlvEtjAuSeRj3fVBK/-8bUOELpi-T1e^1*FO[*]D9XVhtGf#b]9dd?vtT_rP2831/e%UG/RWR+.Ig[VPcyHU3/X7DtsCG[]s,t%]]X:Yus&M5R26]2gk?r([fNYQnD.lMD$pM)lz4gcr9I./ssFHQ+fFA_o.N#)KX%+RxC[_GI(CZ(!=[0)0:/VZh4_&kuwbwbo4%u#1EUI(ekMYpyM,H7ZI#pU_Yb7s;Srrbom~*:4=Eyp/E_se/,n8Yrca=iB:l:=6vS0:jkO[6i1Z040nIJ197!k..M:@!y:-yPq5aWY9jtui~RmH$VFc9HjI9L?N2YgHf4*;DyLx+Li-CI8o=bD1f1UPsd76n]9R_%paz(a+B-ox@~9q]lFyaYIS;)x0Et56^s@#HhG7+uH_Db4@VywxBB0vjXJ3ehUH;NvR(-#w;n=e#wQgBNVBX*s^TPXVuA3Q-bXAgOgvLy&y):v06=-9rzFv!%-:T?Lme2-i^!mH#Mo+iRVWyQc=/WAwjF02wZ0CP)Iwk?!.nfUJ,a2P@6-:-gC,2-+e~SP5_(d[tp30FE95hk)M;CBwiYFbLsbICu?5AJ4o3EC:7u:*N41#y9,m-0M8rj2ujy1]Z)!DszAzY,fPSM5=#apFJ.v06q+O$:!YWj9b.~%Xsy((8S#)s1Ux[,5!ZmEiq-5aF0(~IO/5AICq&yX.KEviB+f&u-*be3HwW#oLW?p:z5itO[dFUkx^d2Ef#%/Y+e!SJYrGN+=%iU0vs?hD$y#nXba4Tyz#]~XtY]8Nx5h]&S$+TYiYWD7~.CEWvFm:XE*[yn&cd*+Ci!uBG:1%F15BRnVqm:;][J4lsew7+4B/~!b-;4Ob*Ku0J1/aY:)^(Bm[uD0hu5xhDZ*]k@56qfozZ^Ya^S0*#ns%C?h:G0QfLo;cKAS)=;U0k14(^Mk6N.W2[yk9ZzR0l7R=i13YEWsC9+DqK23#P++*ju~6vqhcxBvY]*Cn*u.gAYYxICe&9%.mlJA,6?%NC4y9P?kh,O33nl.&$pD!kKt=Og8Il6Btbpv0D+9g,s;,QCxCzrlK!cweIdn:[9Y1E]D2LpRDzyS0k?nN%(TR[+q1Sa@VclfiqUAarP~qRm7R$r/9*I;[gFYqG:zk;@fivd9I.9*,&opwhx^++Rq0rY1N+FnAJlEPCbm85TpAgx80c3y,*&q[nNC;RQ401qL&cK6)0uC54IAF&+gB.J#?ROV]z/Mt)4mfko-m.b$JlqI4a3JG]I9M%l3tUVH69NtvgN1@EV70[+=h~9a2sn5:9uIsx,wy%~z/MZ@-o$efJ=D[#JP0?/4i*bsgWnSZ!=z=wAmL!OSS=idTucZ!0uB_ng=V=-@r$/1=F3yfI9M%k3tUVH69NtvgNK9PV70=*0Wcup"⟩
@[no_expose] def responseWords : Array Upper.QuadraticPair.Data := readData responseWordsPayload

private def contactWordsPayload : Exact.Certificate.CompactStream.Payload := ⟨585, r"0RdA(0RRNa2;PTILq!P*0RRAG$sYh;m-j#[FCIGO4Y:2yAOlMfr~.8VAO.iS/$H;(fcjzs1ET:E0uT+N2pzIuAR,@m.-*~A6@W#$u:lys.OE?[0x?Nv2SNfO5d:63b]s$=OaR0Ifn,3J0ip;XvVhGH#sp#jm/S~yff&FJ-$Q,pN(66us1uYN0SJKh1Y!lU5r@/L7]CsYge:X,fDV]T5O9UK6A%K@x*$#.q6K3CpeAq?fVhJk5=Y_nQL,20(J(g.fbUcdyqGhhApkW#j0-2p5a)-r6wC^6.N~1t1Tcb[EjS#~E.gq@0cAp6tUw^V=d5~d63nv*7(om[qX_;@Fngj71ThGGLl7F$v@K+2k%Ab&#s%R7kP3(]5W*2:wBU0]u:csr7(UVqKq3$U0tkStmof!$"⟩
@[no_expose] def contactWords : Array Upper.QuadraticPair.Data := readData contactWordsPayload

end DiskCovering.N25.Lower.Candidate.Data
