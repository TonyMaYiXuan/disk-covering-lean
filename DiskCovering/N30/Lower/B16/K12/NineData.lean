module

public import DiskCovering.N30.Lower.B16.K12.AreaPrice
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B16.K12.TwelveNineData
open DiskCovering.N30.Lower.B16.K12.TwelveAreaPrice

def charges : Array Fee := #[
  ⟨(-1399/10000),0,(-849/10000),(-1857/10000),0,(2083/5000)⟩,
  ⟨0,0,(-1347/10000),(-1347/10000),(-71/5000),(4891/10000)⟩,
  ⟨(-13909/10000),0,(71/5000),(-487/10000),0,(421/10000)⟩,
  ⟨(-13909/10000),(-1399/10000),(1857/10000),(487/10000),0,(4889/10000)⟩,
  ⟨(-1399/10000),0,(-849/10000),0,0,(4689/5000)⟩,
  ⟨(-13909/10000),0,(899/10000),(-487/10000),0,(1451/10000)⟩,
  ⟨(-13909/10000),0,(899/10000),0,0,(1577/5000)⟩,
  ⟨(-83/125),0,(849/10000),0,0,(1103/1250)⟩,
  ⟨(-83/125),0,(-899/10000),0,0,(5249/10000)⟩,
  ⟨(-83/125),0,(1347/10000),0,0,(10147/10000)⟩,
  ⟨(-13909/10000),0,(71/5000),0,0,(1099/5000)⟩,
  ⟨0,0,(-1347/10000),(-1347/10000),(-503/10000),(3617/10000)⟩,
  ⟨(-1399/10000),0,(503/10000),(-1857/10000),0,(2109/2500)⟩,
  ⟨(-1399/10000),0,(503/10000),0,0,(13043/10000)⟩,
  ⟨(-1343/5000),(-1343/5000),(-1683/10000),0,(-557/5000),(9/5000)⟩,
  ⟨0,0,(-1091/10000),(-317/1250),0,(3543/10000)⟩,
  ⟨(-809/625),0,(317/1250),(7/2000),0,(371/500)⟩,
  ⟨(-1563/1000),(-1343/5000),(1683/10000),0,(-7/2000),(11/5000)⟩,
  ⟨(-1343/5000),(-1343/5000),0,0,(-557/5000),(509/1250)⟩,
  ⟨(-809/625),0,(163/2000),(7/2000),0,(3807/10000)⟩,
  ⟨(-809/625),0,(163/2000),0,0,(3683/10000)⟩,
  ⟨0,0,(-1091/10000),(-1091/10000),0,(6773/10000)⟩,
  ⟨(-83/125),0,(557/5000),0,0,(381/400)⟩,
  ⟨(-83/125),0,(-163/2000),0,0,(337/625)⟩,
  ⟨(-83/125),0,(1091/10000),0,0,(1183/1250)⟩,
  ⟨0,0,(-1091/10000),(-1091/10000),(-317/1250),(9/5000)⟩,
  ⟨(-809/625),0,(317/1250),0,0,(1827/2500)⟩,
  ⟨0,0,(-1091/10000),(-1091/10000),(329/10000),(3973/5000)⟩,
  ⟨(-1343/5000),(-1343/5000),(-1683/10000),0,(-329/10000),(2393/10000)⟩,
  ⟨0,0,(-1091/10000),(329/10000),0,(11139/10000)⟩,
  ⟨(-1343/5000),(-1343/5000),0,0,(-329/10000),(3223/5000)⟩]

def shifts : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,(1343/5000),0,0,(1343/5000),(1343/5000),0,0,0,0,0,0,0,0,0,(1343/5000),0,(1343/5000)]

def depths : Array (ℚ×ℚ) :=
  let dA : ℚ×ℚ := ((-1399/10000),(-13909/10000))
  let dB : ℚ×ℚ := ((1343/5000),(-809/625))
  #[
  dA, dA, dA, dA, dA, dA, dA, dA, dA, dA, dA,
  dB, dB, dB, dB, dB, dB, dB, dB, dB, dB,
  dB, dB, dB, dB, dB, dB, dB, dB, dB, dB,
  dB, dB, dB, dB, dB, dB, dB, dB, dB, dB,
  dB, dB, dB, dB, dB, dB, dB, dB, dB, dB,
  dB, dB, dB, dB, dB, dB, dB, dB, dB, dB,
  dB, dB, dB, dB, dB, dB, dB, dB, dB, dB,
  dB, dB, dB, dB, dB]

def rows : Exact.Certificate.CompactStream.Payload :=
  ⟨1976, r"00C1&3.eLl5)lv&W]4CMVE_SO/6?r]!+tA+/bqmb%s9Ytb/ChG&A!CWdc^^ubkANYJ*0]3X,BtDADATkxO4Pm+,2Q.4VN0$aoJtRRNQ-j(E/AB&+_OQFswP8=Ee~111mC4y$YjlluYkzb:R5]Y1ulrYy&OOY[p~~0hET(@iE(%x@Q]*r)&c)Q*6Bd[2m!Hi#K2BG5_?+&!U!~$N[+os&-$-Kr9)%TR.5I0%hl/J%D5(kvGzOAeuDt?44H7f?5sqCfb0//&jd(#[[HL+W?aPQ!hGeXage)tX/mVTT%bR$YR@Exft1b&$t1X-U/#522t3fdA(,bm#!Sy@7JuKG^mVvqgjRkWYxF~0B17u95%o**bV-tcPkRzT/TVM2Fvi6EUz.ZwjHfmHn.^S:w;!X6K@=8:)~%n9lg]I9Ah_xh~v0dkU,pgDRLeY(Y+3fviZZ?S$I7@0j0m#JT;O-M7bAfG~sX.%Ze(y(G5!g%?E-5Ft[jT2:cs$47j(-ELfh%4fe7FP7LNAz$T0aW!-qWtHb,m3s$HMMuAy.0_2GzH)s2xa2auNzRO?mY#_ji;DgV=Kwt(]nE]qb3l9cMfHJpJd!=mhULCURL7iQ2%jhn_GqN5M&JY+,I6!2-00ET)loLQ5ux9[aIX2X3=fX$)11j+T%OgOrg3auJTYZ&:!2,_38+Iq!AQcA-Ko+PFKq=9*5DX+BKr&E)fXYGy111O%45%PNG7&Zaw!#F!H)h).nZvKxbAZSJFasb4mL3V%fMsn)M~Z~o93?$wm[#LxnSA/(fSU-R0&HL~39*35Cd30Mn,C0;Y#/g@uz.-e00SxsC/7?UzHzXd77The5P)#NLIl7v9xH&zCAEiwYVa9bb?GdJjl5F(m^BFDnSAwLaJ304!qlKJ3sL~cEl2^.wHOSL)L/4jQ2=z8L.1,b2n;7lATp4(0LaHkH(Co)V6m%fjXYBoC/7=upfVtv3;Olm[(HSK&maKFJs3G4Id]/L:0X,BJNPOY!dIqWFbo@spfVuOfXPEV10xLb445-:GC.ED$,@KgB=FR?pfkh+V9yW;Lp&fdM~DE*=mA&7GElWN/7T%]sZ83TtLUX4uV,m87N[M~qfiD$Zmd7d05X2oPeeLNuD$.5FNH4PI+&~,d]=;AfWkwi10fER43IiZG9c+N$wQ/^BMy:)m?w%UK.OY1!/zv[4v~P#Iz$5]/;Dy.q#!bIr~t_CidE;u445.CeW2+8/.~Lna95K50hhwfWqk*k]GLVt;NIW/f]+6zq7r%p?brt8C4:z-0;X$oIDxNq0B8Ui2pNE2AZG!PfusgP24EQo8USQMWdV?0oCZc9Kp7Z-fMkLO0g;zA21+1f88Cs6WWoj=lZY6/P9R^cMh,]=psy+a02wfJB;AG]Z@g,g05tSM45y!3E8=P$.C3fc:*#:PU.]wM02"⟩

def index : Exact.Certificate.CompactStream.Payload :=
  ⟨8192, r"00C1&0RTXN1q1?EXLbh$HUL62..9?=x@Dqe]s0f(!MuE7ApQUc1HrK^H6VTf00F@Zx-h]_5FP,)jsQTgUT6SQ1-C&I0HIibKmxxI.?lcO0Dap7BO(vr,~c/u8)ISz1K.E03/6Ze3keC_1wh~g02T&,hyYxQ=c-=PyNCc+Xl6hk[~U~LgKlm:KzslL0fBgUfnp*&0I3[RKmx;ju:cF9]vZKF@i+FVZcYdR4_bu7FfUI;EM#YZ6+;g!09hIUAOUtL!~iI?;jQk6[SAcAknjfOZ~@I8Ge82YF9iS#1scQv04sQafC1ga09:-YXaH6Y/%4]-qu7821+NeQ7MnPLrT_~QUkU&g3Pp$j0ABF[xv-Z]ejo$CDK-Ph0HDMGa4csKO0&-]1tuT;GUeES090q6AOTs300?"⟩

end DiskCovering.N30.Lower.B16.K12.TwelveNineData
