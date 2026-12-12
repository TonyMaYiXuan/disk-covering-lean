module

public import DiskCovering.N27.Lower.Classification.CompactPricesStream
meta import DiskCovering.N27.Lower.Classification.CompactPricesStream
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Neighbor.Rows
meta import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Neighbor.Rows

@[expose] public section

/-! Direct compact full-domain certificate; original row and original checker. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Neighbor.Row01

def baseStreams : DiskCovering.N27.Lower.Classification.CompactPricesStream.BaseStreams := {
  angLens := ⟨71, "00C1&0^Nj=0^NsC000mJ5C8xG01.is"⟩,
  angVals := ⟨355, String.join [
    "0^8S*00jc$7#0-1R305005UT(@h4WEf~#]G0Cz@fopug1=H[xb;g2RyzB]rgqvr3NtP*:&/fY0Rv7XtmT9c3i;b0ySS4*AEO.;8gqPKI]=jOaEXue_;l-j1rie-5[duxQ,C!HceCqOsXed-&(6#N^pN,R$D0!wNnrbhd=q;KOAdq-1toO1@b3Zby?-R2T1w7^EXyoM_&YF@Rm]u~pv?AoOp)9.^Sr07P[1[G^-&=/qe)#k4dWz641W4ol8yXw8a&HCNLL_0[7ZV*Mt&@BAkjj,$~Ds(a[Fk:oWl&I+i#tO)FYGgP*k-o1#-J.@_fKtOLE*f/65erfmK,AE@ceK10sJ%]J-qz~ZBzVsNa0A*?AWKO!jKe0+lew]s[_(;sOISI:!5:hT9AlJlKoB;@k)kN7Kcn@u5ARmG&.xp,.,Iq=;*Qs*i8B;if;iAS&HCwEaCUgM:DA31QLs&=Fb5/D6Gqh=x0hq*kT3soO+rMeW4;3E(Ryt!CXEbGVh3ZnVXEtj-Cm^h5HVh+lG5MY,P70-T#_y2mQ4DsnIA+ucx+A)km:i]I7z-hb^@YrX%NvnQKsTEMtt?XuEU)W#uSHmq*d54N.Hk(p5b*p;%akc,bUpO)ShOA6]Ew-t2cBMX^qbGj]Rnlu.3:/rbQ#op]Yy9&ja1].*39a5peiit-H/ulrG&mIvL7MJJluHNKDdpXsYiA:A-X)Ox-IK/uxir$?hyh(F:Yv@x8J%kD-(p@@yl*WJU&:@Rh^qdLV=+7v,aazCuxMi1e;Of/2)k,A4F,NP2BcK0lW)PJ5kQ.$a;]b6zv00w5uhp0NE#Cqg!k@B.fPJP@:Sf^n-DPgs7Nlc5@oY9DYCmpy[szH!^or,mO%Nz0ofwbp#[Oez]UpOd3xJJ:T$vP@v3ze/pDB~#fw@&2(WORND~[*I^4T:F^]6L(HFHS&[QONo)Lk~F9?Zo9=mHK*8s0qJ)y-@ggSf*TDW%wWK_fHmErBb@a*rA^mc[P%QNkmjkh",
    ".B6u+Ut@sdeen;GkXoUCp;Tb+@T#43J4Z/D=y:F3qC]!.z29PK#]2(U?-yjTlG2?hNaj1F4&3/~h!ss*B$lOvnnyA1;)K,)4ioIw,_:S4&_arYD$.v#gX=;wt.blyTSj;jO.]@q*C3Ap$x]oa.(-aGdsw~j+u2i[O+Ii+Zq^vo9g3hbnz:G@fRy_1K47Ovu/RqvL*J?@oxHwUv@4p&cD2Fsegou.va%$,zgG&yH4gKE6TTl@Z0gcv4jKgj=u-@)rL#[=8SMVhLIYY,?szNvd[c;8R4z+UJ6~ILvT?q5SfSQYkPrtuS)i@%jo?4X!XuD$te=m4Oj@R?F)^$tsC_-W8vMES4&d-o/VW*+Nm3/iCH4EwDed3t/ttfRI-CcMl*P&M*!Kp$uz)Koe~MOTe4etg[w=nuaQi1(g9Ve#tB*Y9$qJ(82B+z.&x/xKU5L~Yj[;Kay$usT+wlm/xmB?ya;EmKCB0iQoXj@O3.I(Z"
  ]⟩,
  ownA := ⟨52, "00C1&92=]N92?[R000miGXMYp2]rB=EHoBW,2;2)-j.+IxDRHn?;U+3M?pd-0mg9Kof3;Qr)dL$VWX4@K.Ei_1=O*tOcm7J13LTgCtJiS:^O9!u7#_zpWFi7q#z=(ItO*ypzg?VA/*FfJ3Op9YFP8Zz!oq!l^&lt5gQHRc[?&ThIY,AuID&n00"⟩,
  ownIdx := ⟨52, "00C1&0s#Ot1@cBIBPCV[Pyhg8O7,UekoXhv,=H$bOA=&o/Wbe!8DG14SJZE4sg+Cm*wog@FyY$3AFK/a2h*"⟩,
  stMeta := ⟨324, String.join [
    "0^8S*00siY9vvJTQXwE808:Oo$3sv9$8_g*S6B+64;;;F?I$56Vy)8vY[_ElV5q.ho+74O,Jc8xQ^ud(pI](yfB.+n/COW5u(eJt6+/$y-K2g0p3yvMq_)*4Cc)@Xh!;=CU=g6a/WU(7qN)Ap000OSKzUCnf&Nu?6A/(F,P]!*h)P+O+_vw#uz[4xBbI&8-~;taj8WB~xBvhKyw)$s1Il$z5AvJBHi&@QZ::$BR7k?-?H;g^L[-Keu5d&ESP?X)Z/9Aa001)_t?fys;n:J]BZ7&Pk][;)Y=/IO,IBcFV.5dM*a%GI[,nlhjw(9@YtfJk0U])X02@b+NI,!yBt0u8Ug,5Ag5YGe2wC35Qilnc-wdco)B0*./mfLP09*.A4CT?*.K0[Z8$N3nM9qMzy@W7W(F6!ti!GrOejlmIC]8rypYZwu)HoLc?0rt2#;-Hh0003126E_35Avee&2X87*bt~P+cv.[1s4ct)d3i)d&J2.vV+a$oXYV,L=g2!^ICgkCb572LyP:hmp!l*l,9sAM9d(6hWv@(mhov.y^B~3si/*VCU06k6!mvL.p*gDMYpV&L!p6cJ?TOuFUD]H+%LS/+;BR;+fI3*5_Oj)Dgc;9/NYh5%zpn+H!K?U*LPm;:qO5]E.ZEo=k#8VGG%Dk^I_P7=hgA7)H_YnzH1lb8v#=^0&fJ0L?w+Dp%;]D##G-,CAkcfBydpj6r*4e[U_zpkb2cc0J(dcFu(u+8%h=/3;P4%lKX+h-m+A?p69Y2$ZJ]B3BJ5wri:@LpxBccPMw@W@Z2J$0RTSKCz/2NI4:J5%R2#7KGKEALkJ([i.+:pZG,FprW,GG)F;[rw42Io]hf*v)]+uF?=0@*z%uFZ^Nq]D01tov0i3!F3]aPLKz3q;34Yz-^24BO0+_&ihc4!Ah!WyrZ=EKp^7:+zdwwuh^Nr-py#NE:*Nv8w4S/c_nJ.8a/XLlWdN=7Sp-!Q@*&]&3;j^U7te_G5G;LvRaIDF.m5:HC",
    "&@Vv!1F#I[ydZy,*bVbf[.luB+^BY(fT^oD137cmALTsk)QnFESwFiOKmhl1[DjgJ00)8lOR1S/gr:vYgw?yWz;-98hr/O~3Q.1vtZaW[[6g_M4gKzB2ZF#/gw@TCcptx(b9+DldNbz]vxO+19#]&YbzU1Os#0Z.&qj!XR5%CcKd$/$Q^i@:JP;8Ylj!gOR0[oYJP;8Y(V;IK4f*,/2ZF#/gw@NAcoV-t18v]]Sl5B)cq*kPv&f(TP~qgQ=SiLNKns8(1=Z+vvj~9)NPUt+?Q9B,cgsR*00)E.zkmh2p*3nCsvF.s9Dap:%4:[tiaroOLg~=Sg(#nTU#72zl$m5+LTdV^gb-Vjcf.e(An)#vyZ]dfz0Qvn0Pup&X[z?a-R5]xkc^KVQ@liBv/D**xFbyrzTE=wO?7Y~NO(-N1%VyNs6hWJe]@4j0C+%-riNkQgb4HzZr%U~J#juEf=n%;u7&?yEa,bz2!N*-c)]@/gb(tdDZl^Pd~x#,]!]KS06Y+Z!STmX1N?4/8bB^hFRk:l385*mO4~e*fT^o[x6-S$gr:s200c"
  ]⟩,
  stHas := ⟨216, "00C1&0RREm0RaI405bsrGXMYp6^Ddw05%]10Na=zy_%eG008"⟩,
  stTags := ⟨586, "0^8S*009Kb0^NsBR09J800003?8ipGZ(Mub3/ji8#ef@=fK-FXIN$[Om-#3Y40r=00pP!YJahw?bPFAT0_TKi$hZ+KfIM3OmjDhg2dkhKU.I%MivZ;/5CN6_"⟩,
  stADiff := ⟨311, "00C1&0008F00000009610000039bMT00"⟩,
  outAndAux := ⟨11, "00C1&0^5XF9UUD60YXC?00000i=$dOKKsuVNzjd=PESW?6G2)[1iWUp"⟩
}

def joint0 : DiskCovering.N27.Lower.Classification.CompactPricesStream.JointStreams := {
    jTags := ⟨475, "00C1&0RRKr0s-a81V91-K:z:%y88e?bFOo*0R#XqAeaM$DF8Y?B;-&OQ,Dq&A?];R)CCL$1OWkja0n.30r5boWPn3F$OQ%h2rL2daexUR7Xjq_C.G7zpbRh(0C4~,1SA8&FE9cS0YZS@C.g,ffC*3t32%UL1]4Fv6d(Z*-]Xz%#sJCy5Cjwg06D,N0Ahe40_KMA1Skp+aKKeCQ~[2-kOGhd0f3Sh"⟩,
    epTags := ⟨238, "00C1&0RRE+0s-a80yF]w1ONa4gqr]&C$j)A0Lf$m%Ruo!0HMGH6kK"⟩,
    epADiff := ⟨245, "00C1&1poo]1qB5K05b&z0ssI2+/BoRIphFl00"⟩,
    comDiff := ⟨238, "00C1&0005*0000000961000002W9]e00"⟩,
    shIdx := ⟨238, "0^8S*009B+1OoyAQU;YF097+HU-qUJcsCQvnsQh^55%D8RQd?Le2_M,$i*jVv[9c]Mu,AE0Y*-De5aUEg(naW#H@rM4^cPpAQ1i#62uWcA@2A@gaF=ZI;[/hz(I&2-s9;nW5ZI8Km?H3?nnNFhsYM$+yUAF]z!o6-WX$4D[Y;w5-Xwl]6HCqj#mgf3vNUhOCS(p(^G[ZMREmSeAo8u0Mb#"⟩,
    owIdx := ⟨238, "0^8S*009B+1OoyAMh6B309G;Ip8!MxyqNNwrd($!FcKvTfECL55dbntn=p~i(jXFHFr0u8*/;y!P#e2hw^yuxMu,Iv23$Z0fUWExgy-a@VsY~+IRHQ)SD*obAPh)+h$)d;q6P%)/jKqh1AxJjAl)k3ma-HaCKHGPFefltND9ILEGRyfAp%;/f@CL.5D6*#jg/qi%6qcqos_)WAR=ZY(v@J(3.L"⟩,
    stIdx := ⟨238, "0^8S*009B+1OoyAV+IBV00dJrk?o_=p[[[/3oVb8Aiy]f%N1h*kOT^r0HinU=&O~ln1N[b5FrEuieN%jAO!hV0pNfrix3uMga9FcfVq$ZHChj(wLn125x9UEQIn831Ovf;Hynr@IA8)WNDhL410aFZK$b1G0b).OcLV]5z/A]&0~cWc2;PWIu9vbP#X#f/wU2ji0U"⟩
  }

def jointStreams : Fin 4 → Option DiskCovering.N27.Lower.Classification.CompactPricesStream.JointStreams := ![(some joint0), none, none, none]

theorem checked : DiskCovering.N27.Lower.Classification.CompactPricesStream.checkFamily (DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Neighbor.families 1) baseStreams jointStreams = true := by
  native_decide

theorem exists_certificate : ∃ c : DiskCovering.N27.Lower.Classification.OneDeepFamily.Certificate,
    c.check (DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Neighbor.families 1) = true := DiskCovering.N27.Lower.Classification.CompactPricesStream.family_sound checked

end DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Neighbor.Row01
