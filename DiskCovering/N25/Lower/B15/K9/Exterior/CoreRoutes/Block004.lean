module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.NineExterior.Block004
open DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior (Family checkFamiliesPayload decodeFamilies decodeFamilies_sound)

private def payload : Exact.Certificate.CompactStream.Payload := ⟨8324, r"00C1&0RTaS1q1?EL_dsEG5_IV=DBiFC^_:y=y&1RaX25[Q/!b]d:zim(Axa_*:1]nU!nlEFShJn9y[2Vn7%;7^Hspjli_YA]G.pp*WeIF5JW*5)2TMV$R97q9^VE!=ek]efFJ[cj0N(c0dzH*2;7LS2p#~TzF8_kMsqQMM!6czz!Y(SLPP]%03&2XG-9PQ00A0E27Ew5a[4o#QW5xw,[=Ol-EgaJ):EEmm@Q2U,=0)NnLEC?pu#-B^L3E5W8vQhqXX+addCC=fnY+Q70pZth#?:kn/RY&yiq:Qf5UO49;]Q-i2#k53cX++zEvoae*.xdc^ih&KtK=*07MXPD4S~m!S:u/KVl&W4*tgkBm:w+bJY9~T4.jnL[h))+jj1?$AhV8qu&Jog6cp#,k/WzB#8]3DTK6G5bh=PF(AF52pi,CEr7%m0_xCP4j=FoWL(=q9AJqNPJ17M78NMD(IkjKSKGF2%A^oQ=?CR0gWzB22Vy]!U.d+Z%du;RG.s75zJPrb;-KEfc90MTZzZuQL(.4D,mnhEEs0MYLh^HhyMP^WKzkGecf5Oh[+/A,RF5SGP@Y60zz6XqC32^)VlEcT8#$Q96$tYPrWo,G3wwCv(E:bbIqrT4c8Fbyw;x7sC13B[Wh=klznR3)BKT*)5fKa:,2i^j0sx?uyiz]a*Tb2l%G9C]d-t6;2m(R,*capI0KXH.Rw)sD$p!YXz[YR]]6(*:^3L8sh2rQSX*3y3![aN=BEk?&U.5djlx?URagb]&VaH?7@DPcp6YL~W)*:BffPy3tB4e9.T:D=Mg;R)GFT,+A74R4$pkRoIf+7d?nMmCMHrfH[?fm8bC]gf:7yW?FcgPol0RAEmeFz[ka0ntG0,0vRX2XCH00[2dzZ3!h1g1i8c1flgH7rLolt]VL)J.0?9^;wJSxohS8_f)CC9Xg~ARxhnj:#nhsbz-Jv](*[o=:Fx=Juh]+A6C6AOynx1P_]/;2.;@Dp+m?whH5#1Ti3d2Bwz0Z*TA*AP@[^PRP7N78Q_XQ53j91wsl&5IevSYQR7g0r+wX1cUbaFUQaj5;On&3TuEp[U3QJ5ClN,5d,V6Y8*j-z(y5FjfB(hY;Mk60T?5l780^Pn#R-XeY=w#umizB1UtF%3[7XxAceaDRt%C:3~Fo$)GyHi.Lp2d=+4S]6bwo9Fe./1=li#)0Pe?Kf50EbK[H@zYzS74kpT:BKo$^cLdhg,y,7Gy1OYRTDos+f0DloNL4.fOzWpR1%mHX0VjHNBO7MgM0ZiB71Pbf~:aY+6Kz.$9]6s(Q5I(#Dvgix(un$FRy&l).(F?]72dm==uE2f~5Iuws(YOQw1Zh~[(E$Je.Uz.3vIGl6Wh4?Q/m59V#GzJ4Fj^NL#o4cl4+O(1;@HX_jrl^n6IXyCk[Q9T5WDHV*]ZDS#KRJ[#fGpBpdQ4u(nJs27K!~d:WKWnL^GBKM!W.8z#qpJL5OXy!u2E&%mHa18:UE)F:p^V]ve;O0DL5%#,V~Y0tldhn1lG%)$j%IfL]p*d;E*zt#Vxf-MM[;1:ly0h/J^)2ls#/@/5f,PHx.8Y-OSs&,&16J+e;(MS&V]&ioaWt=uZ:y#Fd#1K_[%HKn1j5CnuGriMnq(n1T?u2_sIe.^OBVgR.G^8!:ocqRZ/AKW#7Tmb+m1OT8OKt!+j?s[AN5&8fvR;Hwj3QX#Z:W#o4U@Oa#],irMKaVKZ]hume9znX4)2(.wfInLHh+$oTCofj"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.NineExterior.Block004
