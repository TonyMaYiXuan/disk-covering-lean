module

public import DiskCovering.N24.Lower.B14.PositiveTerminal
meta import DiskCovering.N24.Lower.B14.PositiveTerminal

@[expose] public section

namespace DiskCovering.N24.Lower.B14.SupplementalPrices
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14.PositivePacket DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress

def payload : Exact.Certificate.CompactStream.Payload := ⟨2503, "3jtF=0Rt1q0ss//3knDYQz8!yc5qWfL_6feDddG@j(BjYemY:%a_k05RFYlgUh/fESG/#1l_i/m2k:u6Qm6qQN~+4ZU]DXTC,(;eM)n.UxU+9_x9uLlNb0-IiHU2^vL^P5%Fkc&o)N?o[f0^8JorQaq&VP24$h;~C!$;@Vctz3qE]/T@hzS$gq-(Ru1z4GkhesFn!b,j?hgukG,E+Y(E%#;FQR-oZ;j0p3Fwe(H6a_nj*3Zn8Xp90M1w8OR^KB,1#)RST+P7^xv41V80fm4rLgQqod-*BpdE.Q!gBXDLKf^adYZ&Hq3BCX(_-8,ofs+1TpbAQu!8k9LM818;9F^LfD1.ZYC&9xdO0&.lst(FOL$qD;vEVgC$BXpB10@[LTpVC]SfdX;/&I-Hqe)X:gwV#(yr^@*hrJmC0VKvCIRR_Nv?qSwuEVyCsYvtTK74s#9^JHWi/HnW+z3$:h0D,5oo04cnn$)sLM]WDI)fVd~[;4/$qD4.*cYQr6!Wm![&JMXjA1YSJIPpDP8u3ELuNf(H!ij#N^Sc%3_4Rnr#/Z/)yKqRjFHYO4Ij5mB^wO=+jv-FEr@n.CWCLt-T=!r9eN(Th=hF=K:a)OTcE&@E(s!(Qs%FCU3ef:8e$H?h8ltc=YYIR(ePw=Q)Vm(;m2Br=_W!H?%_uKr1Od[X.D5#d2$0CL6jY*]t1q&qRhj(IM#LL.sBT/!oTS;9$!KdL)-dh?~z=qp.lks*eOYj6++Ru=M;xdYV!,/-(XL(Q)igVl?h*W4a?HK[PYN:[r=hH*-BH8_7uAsi%X]8E8tSTgRah(A@&T5zv;Uqx(_(/,WLA%golfw!1;9*MltyBHTOF4v159=L8JciJ[89u]8S_Hk_HkHQXGDaw9x*eV&N_LgMSqXb+8,z:%)ZkkB4bceGwQMf$jo(P.k?7Q$XqIklReiF%tyq_ISH%R.=PEgA?cLZW9iDTvhDMwHZNA]cZ=zgKu.!E[fbpRQJjw9;b8DRg#.y68f6qgvThe=cc0rN7!MkD*MI6qiK76s3@[ay@EYZi.Y[DGik*t15Onsqu7S)1x&sp;EU7QnI7NWnJe+Qu0Xy,bEDop]1Mucybn^I#^+.S1hiKr^wIXX/J2le?R_L(H.ZO%D76XKzKK](DI7o/b^uTn7++QF7Kiy(Cf&FTXM6~+fRgwdfAQy(1NN[-pmEan)^a!/w&]LOXSoU7n;$F)UU3IB8eO9hoW5iH4Bqbf++IQymvKYf=Y?g+;ui%neb0[/Csd8+7m5a]cuO%a?EJOBD28~ZfSHnomwfK(jn^gbWSGJKz1hFX2#spIv[JCIcjN.MN[?2/9TemI_.o^TF0U7(2DC*/b.NMW[]FP/t.*rCsR,&f9FDE/4piVx1oA.Md(BYz3OQ~[;;X$nz5Hf/b:jgQc/i+(2QF1!Qex~XWGQk(P4[MyUi;mYP2v@yS2E9p=^iym4vfh2UcsWM]rs(CXm%seW9.lnUw=xI!jJ!%tqK+x:HwLE5?^G)W.49S!mN&K7hI]9-K&QQt9m%anP,5L#t@27,b-m.#=+Mn.Jr+cSV7+Lcz+345fI7l@-GFlieJtx+x.nP$pD7X,Ims.M&5KJr+vJnI@6m8TFOqFD1N+enUWi/SLBq52g($s0a9Hdbq0$DRGsHSu@*bppJ;C%_5@ax+9pbBFK)(@bWX:x%fon/?*eTA?y2Z/!pNczRe,JPog1#$)*^!c7;SUvt1HbxHs9UMG5pp7bc]Sqcx)1%[zVZ$3/]7E(d~XCByDbQ/%OBaaQJ;1XA6ja%oxD?T97)X%-#sx)M2VSvDnHbXNycI@yfv/67:b/-BVqOVrd!:ia@oCj7mLIf1:+/(x9H&r;,0/ua9i?@i)lJnd+OnnFd9/w!QibI6iPN)4H(bV!~/g?8/DmoDgbX00X2ZbZ4xNm0/?/)$)1P~b!)S#?o75mi0_*P3F5v/)X3s8;4JXyV-z6/4;tz_1;h5tkN=q_2;yhqNU/Ir5-4(Ks2+7Ghn:1/5.x63aG(ey$TzDQH*!o#-9oF:/$aq;G7q@0d]vg,@C:D9XJ~N~#Wq**X/-x-9fPFve9MOsL?:U&[p%cSf_78LG.jn_?lSRIi0(eH)[.r$o$UNLyuVf@=.K&_45S5uhIPq#XF/#bh)GKTQ1nIFA4XIu#]pPJI#7mU8.vCb8~@&tBZJ5pey/a3v^er6-JJ7i_0!P2##EiPzh+fzcVB4a.]Cf+&j7oy]OeoY~NxCa[tjJQIdDS^@0s3E-1DxFlumZ.A7N[QVAvG@=TMEfsvXQ1&EdAeU,uI_=BbCvIwT5~r~[wKTMyh-1C+OC+[-iLcvpBhd1lgq5kSp%_erc4nAE9W$bfrkcZ]dJ!KsN@o,73?K1Xv;j6b;?9mfP0)*n)K0o7bRtU3nB++*DpQH7awL.w[.bqF:mMRe:Tfg%2+!+7Vrr3G2Z1a=HF@NyZ5PI[7Oo@qA,dC9!Z#Yxt2CMFacv2mS7fRq(dF8cmV!zOj;.db5udh*DX9/sXdaDk?.IWTE&H)+8&]w~OHQ(MLAo)I(2H7CemP1h8BvnxQ8Cbm6Qj_DfdV7@lFIasl=gsEG2IAh9S?4_BHEOrG?&MkNBg4(SL5hqbQkh,K4w;e/a3hY);V=@gFwDg2CfpWrEJ2kpdTXpshF]xVaD:1Huh9+4;RzdnlwZYL^;gmSrUQw.!7woKM2ysZyp5QJ]KuH6MQy;nnL+~L~H+jpy,*-,6hGX!6fl$dzw*o4NrArJen]@U.Uncz0ECVTeK=GXHwvmF2%l0iyfbWmAS3MD!FK.O,GBdhp(Z%%=!mD0l(Zm&#kkVB/1Pen&maI#Bz&!L+D!0ioj8Vx)Xd:d(73EKv-W*)QcXT05^hN/4xj%eW8BkIF?K.rH$%q(YksO.f7E)i7p)raWs$^OJ@np&2NVyA_vC?2G8fuH_3O75[A3]SdFHKT?VlZ4PUD+8Z#jon*EJo#9IM(?Ju_1XWeGJb?)W&41]3qs=():M6~9RbWfY2O=68M!Hk4^[lGyrmi.EwlcdlfuC7]jl*_Cylyq.Y/,IYc(bTI1(yp@jO%9AiIs?!h#8oLXw5zb@tRte)Cq~Y)8~~+xPL#[;RDN@(QE0aoASphW,pXM-5&[6v"⟩
def rows : List Row := (DiskCovering.N24.Lower.B14.PositivePacket.decode payload).getD []
theorem count : rows.length=6 := by native_decide
theorem ok : rows.all DiskCovering.N24.Lower.B14.PositivePacket.check=true := by native_decide
attribute [irreducible] payload rows

def row (i : Fin 6) := rows.get (i.cast count.symm)
theorem valid (i : Fin 6) : DiskCovering.N24.Lower.B14.PositivePacket.check (row i)=true :=
  List.all_eq_true.mp ok _ (List.get_mem rows _)

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}
    (P : Placement D C) (L : Labels D C P.O P.S) (i : Fin 6) (hu : D.rho≤comparisonRadius) :
    ¬∀ f∈(row i).faces,f∈source D C L := fun actual =>
  DiskCovering.N24.Lower.B14.PositiveTerminal.impossible P L.site (row i) (valid i) L.owner_eq
    (fun f mem => source_is_original D C L (actual f mem)) hu

end DiskCovering.N24.Lower.B14.SupplementalPrices
