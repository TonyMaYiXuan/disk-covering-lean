module

public import DiskCovering.N24.Lower.B14.Leaf.Catalogue
public import DiskCovering.N24.Lower.B14.LeafDomain
meta import DiskCovering.N24.Lower.B14.Leaf.Catalogue
meta import DiskCovering.N24.Lower.B14.LeafDomain

import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafRoutes
open DiskCovering.N24.Lower.B14.LeafDomain Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks

def code00 : Payload := ⟨90, "0^8S*4F~~R6cZ5,L]/FU0suxc;4K_1d]r+v^NmY80:A(50R(vffC3T#-F$mh??N2QfC63rKmb+)0td(d3AzBx2m!zWqyQKI0wDk)02cxxfHVMn3-+an00?DP2*Us9D;k@kQc8fK$N^UzOaz1vnSb^?,XIkK04j;"⟩
def missed00 : List ℕ := (parse code00 (readList readNat)).getD []
theorem parsed00 : (parse code00 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code00 missed00
theorem complete00 : sorted (keys 0 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked00.val.get i))++missed00) := by native_decide

def missed01 : List ℕ := []
theorem complete01 : sorted (keys 0 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked01.val.get i))++missed01) := by native_decide

def code02 : Payload := ⟨223, "0^8S*2:_7$6A/#$cNrBF09G@cKQLthwG4-ecmMw5VB0@e-Mo8H(f^Sj00/+[8^eT91:gV7pai)9P0#?W0N0QffD75CFaQY*(gE-*hR@A$07XD9.Nz2]13-kx@8.!Y1Iz#Cf8Jmq0C6B2%~/2i$N&w%3%/+80T47$PzOptB1+H!Ispa%^NjUKa0B-$,6OidU~=.dfz//wfC~ZxdjNyh-Q@z;79a*u.NyXB6yFE_1yZO"⟩
def missed02 : List ℕ := (parse code02 (readList readNat)).getD []
theorem parsed02 : (parse code02 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code02 missed02
theorem complete02 : sorted (keys 1 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked02.val.get i))++missed02) := by native_decide

def missed03 : List ℕ := []
theorem complete03 : sorted (keys 1 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked03.val.get i))++missed03) := by native_decide

def code04 : Payload := ⟨137, "0^8S*2:_6#5)ls#W*HO]07ErJA238x:O6+T3jhD83JH(?^NUeD?Z+1=9QzOo0AMUY1OSGRfB?sj0SEz]fBgR,ATR),WCBmtA?.2FktqNeXaEoZ$S;pY!^&:S5G-T!2;7B6fH*J#5_$wmoq@/f4Ir2bL_;;;fFK@r0bl~71SWtS3xENF^NZ=X).6Ka1OoT_004w"⟩
def missed04 : List ℕ := (parse code04 (readList readNat)).getD []
theorem parsed04 : (parse code04 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code04 missed04
theorem complete04 : sorted (keys 2 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked04.val.get i))++missed04) := by native_decide

def missed05 : List ℕ := []
theorem complete05 : sorted (keys 2 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked05.val.get i))++missed05) := by native_decide

def code06 : Payload := ⟨47, "0^8S*4F:=)6cZ5,MO7IX0sur(JBL66:lH*qhyic?72p4TfG@]_UH[xQy#NRT00aQ.0038F04C4;6Z!$5fc?k/H~?Vm"⟩
def missed06 : List ℕ := (parse code06 (readList readNat)).getD []
theorem parsed06 : (parse code06 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code06 missed06
theorem complete06 : sorted (keys 3 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked06.val.get i))++missed06) := by native_decide

def missed07 : List ℕ := []
theorem complete07 : sorted (keys 3 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked07.val.get i))++missed07) := by native_decide

def code08 : Payload := ⟨164, "0^8S*2:_756A/#!b]Q2E0B1vGk1$jLp/(dk[~Uu9^2@Zyz32e.*#H1T=)ZK$qyguDF8~UE7Y4!r[T#K~L8bw&0B#Tf8uS2SKch$j0R%rFzy_4[P(Ty~24JWF?nk*k]P*+c41h8B0g?wUz+qA7fB!T+8Nh%K^BwU#KtKQp2Jg=WSReu*Kpy_W00Ja-Kn5V1gawx$K*GQP0TBZr1HcSmOArPS@s9dF^IZ*6fZzB1$Pmf&fLH(-TCf0s00"⟩
def missed08 : List ℕ := (parse code08 (readList readNat)).getD []
theorem parsed08 : (parse code08 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code08 missed08
theorem complete08 : sorted (keys 4 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked08.val.get i))++missed08) := by native_decide

def missed09 : List ℕ := []
theorem complete09 : sorted (keys 4 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked09.val.get i))++missed09) := by native_decide

def code10 : Payload := ⟨160, "0^8S*2:_716A/vyWEm9]09G;p.1kYKaV;7T&wu~azy0@B1b)y003aR!01!41egF0H3qR5WWB;QZAPFD/05Cu_2JHZ05D+8*0U!Wi1w-vt]O9z8Vg3KrKw-;tU.SnBg9Us4W&G*-0EVCdfB/uZ1Ixq!i^7Tw0l)x+ToH~yfrubVBdG!UKn6e&FhB=y@aHR@^G5COL9hGw]r?,p1^kTDgg[6+0CD"⟩
def missed10 : List ℕ := (parse code10 (readList readNat)).getD []
theorem parsed10 : (parse code10 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code10 missed10
theorem complete10 : sorted (keys 5 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked10.val.get i))++missed10) := by native_decide

def missed11 : List ℕ := []
theorem complete11 : sorted (keys 5 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked11.val.get i))++missed11) := by native_decide

def code12 : Payload := ⟨158, "0^8S*2:_6~6A%v#RT&i&09P^~OCVKZ%3Cq#&%ghe,~V@2A:U]KcsC#b0RRF3zy5wehx$NY0HHzw)B]gi0AT/;kN]_HDnNe*OP~Zu1fO&P02B)lPypBzt]+G!Kfn3E?aU?:,~I7Hr^t;J00S=U05Cu#BjErM[T%eM001Ez01+G&06YOe5zn9*[-Zl2,t:T3(g)=LBkw:NcmFU0&-_q9005tR"⟩
def missed12 : List ℕ := (parse code12 (readList readNat)).getD []
theorem parsed12 : (parse code12 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code12 missed12
theorem complete12 : sorted (keys 6 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked12.val.get i))++missed12) := by native_decide

def missed13 : List ℕ := []
theorem complete13 : sorted (keys 6 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked13.val.get i))++missed13) := by native_decide

def code14 : Payload := ⟨148, "0^8S*2:_6/5f2RuRT&f#097+Y$1p;!I$PJ^0:A&L],Buv[)C7igaJ$ckQ.NyNI(ce0KixPu:f-gLl6o8Kmh~*L&yiD0F!@~+5kZiNH72q]cq//9spW*phlP2UVy]?K#%~@02yKce0:1-2mpZ4XdpszqyT9F0q5xf&qx5s5E2vwkQo60:mU^-j]n~Oy#Rz00RV5"⟩
def missed14 : List ℕ := (parse code14 (readList readNat)).getD []
theorem parsed14 : (parse code14 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code14 missed14
theorem complete14 : sorted (keys 7 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked14.val.get i))++missed14) := by native_decide

def missed15 : List ℕ := []
theorem complete15 : sorted (keys 7 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked15.val.get i))++missed15) := by native_decide

def code16 : Payload := ⟨76, "0^8S*4F~~D6cZ5,RAw0%0svJr.)0u[nA%=a00+PSfCC2P1MmNw3yWw9^N7(r]y+i;P+-r,0LP:NHJ^@_dvX9M08s!yFtYb42l4.22Egvn01pL#06+j#4)g#J17X~N0U]xM69fqa@5c5X9?wUI000"⟩
def missed16 : List ℕ := (parse code16 (readList readNat)).getD []
theorem parsed16 : (parse code16 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code16 missed16
theorem complete16 : sorted (keys 0 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked16.val.get i))++missed16) := by native_decide

def missed17 : List ℕ := []
theorem complete17 : sorted (keys 0 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked17.val.get i))++missed17) := by native_decide

def code18 : Payload := ⟨165, "0^8S*2:_766A/#$cNrBF098a*KQIFUsT&WZJOBCP03HATXaEzC$w&aO0:P*NKmv4t%rXEjhyoA+1?fT[4jqk.Fb7Bg0HT2T,$($mF8_,B^Na^=761fqz,2oO1ZjbQNC/DpK$Jij3,o^205PZm.NzI=FlYf&V1Irf0V0Z5Dp)NVN&o~v0B]2-7eWAoJ1@_/3B(r/0AK-;02e"⟩
def missed18 : List ℕ := (parse code18 (readList readNat)).getD []
theorem parsed18 : (parse code18 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code18 missed18
theorem complete18 : sorted (keys 1 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked18.val.get i))++missed18) := by native_decide

def missed19 : List ℕ := []
theorem complete19 : sorted (keys 1 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked19.val.get i))++missed19) := by native_decide

def code20 : Payload := ⟨38, "0^8S*3kLxv6A/#$RaF=j0suuNIZH4D@Zv[Fz5mbO^NdY9EA_7[@uv2Uv-Y@X0AK(sS0DfY0Lq]M0un)74FCl!C)OZ700G1R"⟩
def missed20 : List ℕ := (parse code20 (readList readNat)).getD []
theorem parsed20 : (parse code20 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code20 missed20
theorem complete20 : sorted (keys 2 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked20.val.get i))++missed20) := by native_decide

def missed21 : List ℕ := []
theorem complete21 : sorted (keys 2 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked21.val.get i))++missed21) := by native_decide

def code22 : Payload := ⟨127, "0^8S*4+sH&6%,Q=HCGuJ0sv/I]y!iC.ES)[](JxZxIh/bX#fSn8vp-0[Q!iueF1y@5r6[d02CO2D1aHH0Pk:spa3Ao3_OOhdJqMGC-%Wu@h/]p/llQXLvUa3=E]0OC-(Zl0OMF7xCii^7zJF8fb#$hB;bn76X*ws0bziVU4Q[wV*xM#/ifkF03/EQ,~ngC]K0gAV1Pe/0bl=!00"⟩
def missed22 : List ℕ := (parse code22 (readList readNat)).getD []
theorem parsed22 : (parse code22 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code22 missed22
theorem complete22 : sorted (keys 3 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked22.val.get i))++missed22) := by native_decide

def missed23 : List ℕ := []
theorem complete23 : sorted (keys 3 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked23.val.get i))++missed23) := by native_decide

def code24 : Payload := ⟨132, "0^8S*2:_6w6A/#!W*HR_097+ZpCAMR(HW.~p8x)F$N:BQ]D1)803g==,~Z1D4xZ/:1CW3NAOeF31rP%;Kp/aNpeTSih5,ZJfKJ2*7O;-XJ?!r*J.u/!f[f2;=BU(YYrOy-d-ZV@^1/,~@XrF30YCr=Bd!4O09XT&1)[SuMY-m$fylrhn[8-XQ2-nV5&VD*bs)F[0EiQi00SN30l)u)00cYq"⟩
def missed24 : List ℕ := (parse code24 (readList readNat)).getD []
theorem parsed24 : (parse code24 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code24 missed24
theorem complete24 : sorted (keys 4 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked24.val.get i))++missed24) := by native_decide

def missed25 : List ℕ := []
theorem complete25 : sorted (keys 4 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked25.val.get i))++missed25) := by native_decide

def code26 : Payload := ⟨126, "0^8S*4+sH%6cZ8/WL6m%0sv++]*NG3G0vE8^DFH-9]/aR^Ih6JdH])c0DuD=0?wGGL8Jfy](q1F6aXy0fKfL.M8E)[$.~0OFcbs:6&L?z=)hX,ASieLFaWU3/6A:@?acC:On@8PNR)sIzWAs:0ModD0Kfr3!1/czf(aw,?LBtN,#_3V4vGQi*g#MSpbK$.+JK4u1D%Kw000$"⟩
def missed26 : List ℕ := (parse code26 (readList readNat)).getD []
theorem parsed26 : (parse code26 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code26 missed26
theorem complete26 : sorted (keys 0 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked26.val.get i))++missed26) := by native_decide

def missed27 : List ℕ := []
theorem complete27 : sorted (keys 0 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked27.val.get i))++missed27) := by native_decide

def code28 : Payload := ⟨268, "0^8S*3IPI)6cZ5,W*Hb20A=2ak1#_1vI4(@SO4;JAZ[Eu5Lb[=EE?yI0e_F20D,/chyn]h1(!ep]h$F55U+py21wZeY/92]0fDptfN6nXqE:)09uN/#lmKOT1eSCGC-]/f#On_gz(61b13)d2AOtjk41fY.Cz$^YB@IPZW(=!!PzV4F0v,STu:nSaBEUqA!~sA6fHnX7aRQQV@&2-juP1(h66Js.U=!q,2nm7clm$d=pbkI[T6_-600@c"⟩
def missed28 : List ℕ := (parse code28 (readList readNat)).getD []
theorem parsed28 : (parse code28 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code28 missed28
theorem complete28 : sorted (keys 1 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked28.val.get i))++missed28) := by native_decide

def missed29 : List ℕ := []
theorem complete29 : sorted (keys 1 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked29.val.get i))++missed29) := by native_decide

def code30 : Payload := ⟨97, "0^8S*4F~~Y6cZ5,Rc09&0sv+*=DDIVk.NY(^K9)q4*%!B06X:^00zha0:QR[fB*mzz5o06,*Es!U/-ud5$FIU0QaN,S[YvLzy5Fl@s@Wj00CR;0f+D)zyJkA00/+Bq.26c0IE.QZ7Bc-1E6RCz%By7[2Ym8R&)R?hzUXl04j)"⟩
def missed30 : List ℕ := (parse code30 (readList readNat)).getD []
theorem parsed30 : (parse code30 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code30 missed30
theorem complete30 : sorted (keys 2 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked30.val.get i))++missed30) := by native_decide

def missed31 : List ℕ := []
theorem complete31 : sorted (keys 2 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked31.val.get i))++missed31) := by native_decide

def code32 : Payload := ⟨200, "0^8S*2:_7f6AujwRT&i&08_$n%P:;=%Se?+[tSaD?Z:j6[v3tx!sG@Oc:n;o]~!SZ5F:y5v-ZIg2K)c(APRnvA&3A@XeaFe1jrsh01yYn&(Z)eFcu61^FQv75E~%d7-JzS75~%#fO,9(1%w75KKcU)fM?g3kYEEKAHS:)djmls4gfw#0E#w%1O$)0&-^fX*Z@.]A@._Z@4oZ+fdGRy[,0$~C/wbu13hR1kQomUKwtrJ1Olh,zxt2[13!/g0a6VR2H/3XCIBb^fdj_O009OB;Xn/uKo(B@01y5B"⟩
def missed32 : List ℕ := (parse code32 (readList readNat)).getD []
theorem parsed32 : (parse code32 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code32 missed32
theorem complete32 : sorted (keys 6 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked32.val.get i))++missed32) := by native_decide

def missed33 : List ℕ := []
theorem complete33 : sorted (keys 6 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked33.val.get i))++missed33) := by native_decide

def code34 : Payload := ⟨123, "0^8S*4F~~y6cZ5,L_nQn0sv++]SP2jF_oPg^K0!p4gc=&^L6RG2fzQG02uzz3he*]AlLu.FjpV^fG9B004y8aOaKf*hUf~c02DwxP%b?B0LOFyU-tF&xd2fC03ZT]$S5_m0+Om706+u408#5eN&.v*et-m^]$K$IR)7n;.N#^yBp)~*0BAr#6aoYQp6vlZ-CL7X2Vem:7!U~n5C9,R5daQG00"⟩
def missed34 : List ℕ := (parse code34 (readList readNat)).getD []
theorem parsed34 : (parse code34 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code34 missed34
theorem complete34 : sorted (keys 0 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked34.val.get i))++missed34) := by native_decide

def missed35 : List ℕ := []
theorem complete35 : sorted (keys 0 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked35.val.get i))++missed35) := by native_decide

def code36 : Payload := ⟨277, "0^8S*3IPI=6A/#$h#3@W0A(~~e/u_mr_(_ozyIeQ/h?=R/Y;.okN^uC006;W2oJ%s07FOsX3zi,0e/7fkOLu*08jv3BBTLv5C-ec5O+WU8~?8U09T]]uOI+2EGYmO;T7#^BIrSIpa7r@0I&@Um.*$!LjOnr0I-,x1AqVY0I,JQE$sjXq+Sp%&-Swz0doOm5CtKSU^awK0$2ce20#EJK-XM%7y+1o2silvfLq=P6A%ShN&p0K02lxfAUgMie_D7#Q6uhw0YLo):H?x+U-jLTAbbF[G.,tP(f_xc:0^*(1VAJJKn)7S00B."⟩
def missed36 : List ℕ := (parse code36 (readList readNat)).getD []
theorem parsed36 : (parse code36 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code36 missed36
theorem complete36 : sorted (keys 1 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked36.val.get i))++missed36) := by native_decide

def missed37 : List ℕ := []
theorem complete37 : sorted (keys 1 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked37.val.get i))++missed37) := by native_decide

def code38 : Payload := ⟨200, "0^8S*2:_7f6A/#$W*HR_097+(k04ZH+7Tn-p8xytKnDN+=BkCM=&fn%002X!0)cR8^M&EOfB/D412u:OIRF6/5CISfzW=Gv6CwElOaKTV5DfqY09*g,!~mzEbc1Qj!~j,700=9cedq&dfhZsdfS:;D3.ggA1#%Dy@w~c+z_PTX2oMm49r?%?i$w;t!Mlh8ngG_Z00-mF@y5,1,@P&-2rvLSJPp@&B$c/h017~;]6Jv3w=v[k1dn[xP%u~szz1+Z0aS.z5DgK-fVe:RD_oIISOc+u01N+r"⟩
def missed38 : List ℕ := (parse code38 (readList readNat)).getD []
theorem parsed38 : (parse code38 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code38 missed38
theorem complete38 : sorted (keys 3 0)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked38.val.get i))++missed38) := by native_decide

def missed39 : List ℕ := []
theorem complete39 : sorted (keys 3 1)=sorted
    ((List.ofFn fun i => rowKey (DiskCovering.N24.Lower.B14.Leaf.checked39.val.get i))++missed39) := by native_decide

def core : Fin 40 → ℕ := (fun _i => match _i.val with | 0 => 26 | 1 => 26 | 2 => 26 | 3 => 26 | 4 => 26 | 5 => 26 | 6 => 26 | 7 => 26 | 8 => 26 | 9 => 26 | 10 => 26 | 11 => 26 | 12 => 26 | 13 => 26 | 14 => 26 | 15 => 26 | 16 => 34 | 17 => 34 | 18 => 34 | 19 => 34 | 20 => 34 | 21 => 34 | 22 => 34 | 23 => 34 | 24 => 34 | 25 => 34 | 26 => 35 | 27 => 35 | 28 => 35 | 29 => 35 | 30 => 35 | 31 => 35 | 32 => 35 | 33 => 35 | 34 => 36 | 35 => 36 | 36 => 36 | 37 => 36 | 38 => 36 | _ => 36)

def root : Fin 40 → ℕ := (fun _i => match _i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 3 | 7 => 3 | 8 => 4 | 9 => 4 | 10 => 5 | 11 => 5 | 12 => 6 | 13 => 6 | 14 => 7 | 15 => 7 | 16 => 0 | 17 => 0 | 18 => 1 | 19 => 1 | 20 => 2 | 21 => 2 | 22 => 3 | 23 => 3 | 24 => 4 | 25 => 4 | 26 => 0 | 27 => 0 | 28 => 1 | 29 => 1 | 30 => 2 | 31 => 2 | 32 => 6 | 33 => 6 | 34 => 0 | 35 => 0 | 36 => 1 | 37 => 1 | 38 => 3 | _ => 3)

def ear : Fin 40 → ℕ := (fun _i => match _i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 1 | 8 => 0 | 9 => 1 | 10 => 0 | 11 => 1 | 12 => 0 | 13 => 1 | 14 => 0 | 15 => 1 | 16 => 0 | 17 => 1 | 18 => 0 | 19 => 1 | 20 => 0 | 21 => 1 | 22 => 0 | 23 => 1 | 24 => 0 | 25 => 1 | 26 => 0 | 27 => 1 | 28 => 0 | 29 => 1 | 30 => 0 | 31 => 1 | 32 => 0 | 33 => 1 | 34 => 0 | 35 => 1 | 36 => 0 | 37 => 1 | 38 => 0 | _ => 1)


def missed : Fin 40 → List ℕ := (fun _i => match _i.val with | 0 => missed00 | 1 => missed01 | 2 => missed02 | 3 => missed03 | 4 => missed04 | 5 => missed05 | 6 => missed06 | 7 => missed07 | 8 => missed08 | 9 => missed09 | 10 => missed10 | 11 => missed11 | 12 => missed12 | 13 => missed13 | 14 => missed14 | 15 => missed15 | 16 => missed16 | 17 => missed17 | 18 => missed18 | 19 => missed19 | 20 => missed20 | 21 => missed21 | 22 => missed22 | 23 => missed23 | 24 => missed24 | 25 => missed25 | 26 => missed26 | 27 => missed27 | 28 => missed28 | 29 => missed29 | 30 => missed30 | 31 => missed31 | 32 => missed32 | 33 => missed33 | 34 => missed34 | 35 => missed35 | 36 => missed36 | 37 => missed37 | 38 => missed38 | _ => missed39)

def route : Fin 40 → Σ terms : List CapacityTerm, Checked (fun p => packedCheck DiskCovering.N24.Lower.B14.Leaf.actual terms p = true) := (fun _i => match _i.val with | 0 => ⟨Leaf.G00.terms, DiskCovering.N24.Lower.B14.Leaf.checked00⟩ | 1 => ⟨Leaf.G01.terms, DiskCovering.N24.Lower.B14.Leaf.checked01⟩ | 2 => ⟨Leaf.G02.terms, DiskCovering.N24.Lower.B14.Leaf.checked02⟩ | 3 => ⟨Leaf.G03.terms, DiskCovering.N24.Lower.B14.Leaf.checked03⟩ | 4 => ⟨Leaf.G04.terms, DiskCovering.N24.Lower.B14.Leaf.checked04⟩ | 5 => ⟨Leaf.G05.terms, DiskCovering.N24.Lower.B14.Leaf.checked05⟩ | 6 => ⟨Leaf.G06.terms, DiskCovering.N24.Lower.B14.Leaf.checked06⟩ | 7 => ⟨Leaf.G07.terms, DiskCovering.N24.Lower.B14.Leaf.checked07⟩ | 8 => ⟨Leaf.G08.terms, DiskCovering.N24.Lower.B14.Leaf.checked08⟩ | 9 => ⟨Leaf.G09.terms, DiskCovering.N24.Lower.B14.Leaf.checked09⟩ | 10 => ⟨Leaf.G10.terms, DiskCovering.N24.Lower.B14.Leaf.checked10⟩ | 11 => ⟨Leaf.G11.terms, DiskCovering.N24.Lower.B14.Leaf.checked11⟩ | 12 => ⟨Leaf.G12.terms, DiskCovering.N24.Lower.B14.Leaf.checked12⟩ | 13 => ⟨Leaf.G13.terms, DiskCovering.N24.Lower.B14.Leaf.checked13⟩ | 14 => ⟨Leaf.G14.terms, DiskCovering.N24.Lower.B14.Leaf.checked14⟩ | 15 => ⟨Leaf.G15.terms, DiskCovering.N24.Lower.B14.Leaf.checked15⟩ | 16 => ⟨Leaf.G16.terms, DiskCovering.N24.Lower.B14.Leaf.checked16⟩ | 17 => ⟨Leaf.G17.terms, DiskCovering.N24.Lower.B14.Leaf.checked17⟩ | 18 => ⟨Leaf.G18.terms, DiskCovering.N24.Lower.B14.Leaf.checked18⟩ | 19 => ⟨Leaf.G19.terms, DiskCovering.N24.Lower.B14.Leaf.checked19⟩ | 20 => ⟨Leaf.G20.terms, DiskCovering.N24.Lower.B14.Leaf.checked20⟩ | 21 => ⟨Leaf.G21.terms, DiskCovering.N24.Lower.B14.Leaf.checked21⟩ | 22 => ⟨Leaf.G22.terms, DiskCovering.N24.Lower.B14.Leaf.checked22⟩ | 23 => ⟨Leaf.G23.terms, DiskCovering.N24.Lower.B14.Leaf.checked23⟩ | 24 => ⟨Leaf.G24.terms, DiskCovering.N24.Lower.B14.Leaf.checked24⟩ | 25 => ⟨Leaf.G25.terms, DiskCovering.N24.Lower.B14.Leaf.checked25⟩ | 26 => ⟨Leaf.G26.terms, DiskCovering.N24.Lower.B14.Leaf.checked26⟩ | 27 => ⟨Leaf.G27.terms, DiskCovering.N24.Lower.B14.Leaf.checked27⟩ | 28 => ⟨Leaf.G28.terms, DiskCovering.N24.Lower.B14.Leaf.checked28⟩ | 29 => ⟨Leaf.G29.terms, DiskCovering.N24.Lower.B14.Leaf.checked29⟩ | 30 => ⟨Leaf.G30.terms, DiskCovering.N24.Lower.B14.Leaf.checked30⟩ | 31 => ⟨Leaf.G31.terms, DiskCovering.N24.Lower.B14.Leaf.checked31⟩ | 32 => ⟨Leaf.G32.terms, DiskCovering.N24.Lower.B14.Leaf.checked32⟩ | 33 => ⟨Leaf.G33.terms, DiskCovering.N24.Lower.B14.Leaf.checked33⟩ | 34 => ⟨Leaf.G34.terms, DiskCovering.N24.Lower.B14.Leaf.checked34⟩ | 35 => ⟨Leaf.G35.terms, DiskCovering.N24.Lower.B14.Leaf.checked35⟩ | 36 => ⟨Leaf.G36.terms, DiskCovering.N24.Lower.B14.Leaf.checked36⟩ | 37 => ⟨Leaf.G37.terms, DiskCovering.N24.Lower.B14.Leaf.checked37⟩ | 38 => ⟨Leaf.G38.terms, DiskCovering.N24.Lower.B14.Leaf.checked38⟩ | _ => ⟨Leaf.G39.terms, DiskCovering.N24.Lower.B14.Leaf.checked39⟩)

def terms (g : Fin 40) : List CapacityTerm := (route g).1

def table (g : Fin 40) : Checked (fun p => packedCheck DiskCovering.N24.Lower.B14.Leaf.actual (terms g) p = true) :=
  (route g).2

theorem all_profiles (g : Fin 40) {k : ℕ} (member : k∈keys (root g) (ear g)) :
    (∃ i,rowKey ((table g).val.get i)=k) ∨ k∈missed g := by
  refine dispatch ?_ member
  fin_cases g
  · exact complete00
  · exact complete01
  · exact complete02
  · exact complete03
  · exact complete04
  · exact complete05
  · exact complete06
  · exact complete07
  · exact complete08
  · exact complete09
  · exact complete10
  · exact complete11
  · exact complete12
  · exact complete13
  · exact complete14
  · exact complete15
  · exact complete16
  · exact complete17
  · exact complete18
  · exact complete19
  · exact complete20
  · exact complete21
  · exact complete22
  · exact complete23
  · exact complete24
  · exact complete25
  · exact complete26
  · exact complete27
  · exact complete28
  · exact complete29
  · exact complete30
  · exact complete31
  · exact complete32
  · exact complete33
  · exact complete34
  · exact complete35
  · exact complete36
  · exact complete37
  · exact complete38
  · exact complete39

theorem row_checked (g : Fin 40) (i : Fin (table g).val.size) :
    leafCheck DiskCovering.N24.Lower.B14.Leaf.actual (((table g).val.get i).toLeaf (terms g)) = true :=
  packed_sound ((table g).property i)

end DiskCovering.N24.Lower.B14.LeafRoutes
