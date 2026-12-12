module

public import DiskCovering.N24.Lower.B16.PhaseGrids.Rows
meta import DiskCovering.N24.Lower.B16.PhaseGrids.Rows

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PhaseGrids.Block000
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B16.PhaseGrid DiskCovering.N24.Lower.B16.PhaseDomain
def data : Payload := ⟨178, "1p!k,2j~H?6%!5x8W^WCWHdu]AaDZ%hmrh[z,,.gbBGT*7*LEtY3iKfxAX/UP?X7(K(ebe-aq872/C:P$6-&6^D[yAwBjt=iypWl1sy:IM^!Jdf_4yok?PV)Y#[LA?$1g%)VX0uG0%!DUxrEfpF$9ViNFFc0Boh9G%vk[AOISHfhRDH+W,LEG*Xj%LgK&xIDieRM6afgpRfQ817H#wn^aOv00TuXZ_eo&nxr5Dvl7u@C*uGC,/L#J[89w5XAr_m0xSRnaR!#F#NYrnH4^$O06;Gs7ErJ9&(e;RB^jY[8D$]E[sWd6:pY1+*b*@pXOCCm!!))GG:)ozQhMvF1m50A2#9_?Bz9IdDIwHQt]/LUJk5yFlhs_4b-.MN4:VwtMT65gWu:qH00TxK*~W_)m63/501Z%*8bPG6EC2&g(oW6wdl:)#Y]axsLE69o01cRt00Rn"⟩
def grid : Grid := (parse data readGrid).getD ⟨[],0,⟨#[],0,0,0,0,[]⟩,⟨#[],0,0,0,0,[]⟩⟩
theorem valid : (parse data readGrid).isSome=true := by native_decide
theorem accepted : DiskCovering.N24.Lower.B16.PhaseGrid.check grid rows=true := by native_decide
theorem actual {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) :
    ∃ c∈rows,c.word=grid.word ∧ c.source=grid.index ∧
      Projected c (x D hb) ∧ DiskCovering.N24.Lower.B16.PhaseAffine.check c=true := by
  obtain ⟨c,hc,w,i,h⟩ := cover_original D hb hu grid rows accepted
  exact ⟨c,hc,w,i,h,List.all_eq_true.mp all_accepted c hc⟩
attribute [irreducible] data grid
end DiskCovering.N24.Lower.B16.PhaseGrids.Block000

namespace DiskCovering.N24.Lower.B16.PhaseGrids.Block001
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B16.PhaseGrid DiskCovering.N24.Lower.B16.PhaseDomain
def data : Payload := ⟨146, "1p!k,2j~Hk4,Ezb6%!H:bwosDGjIX_E:XY5U.+t_,4k*dU9ZrQ&,x)Vpjyg!N^ZW(rUd?%M/H;H=QU-Y(&F&UYXe_NF[~JqaehFRzd_[Ux^AwVLNR8@R1L@8iD1M)+k!R[0g#,^(Ljs.NAU)^fRa!+h!cPUWBCVD!Y_^pyf4LvDRB#h/td9$T!KJYB[gVP8VJGwKrqq&1SP]tg8:*o3c3qE0F.DOpjaaanW=8z01_r4t3U;.3:(.(Ugusi:9z71?cUis:P%9W*fjh,iN8Wd]RtM/KMqS)p(V;aAwh*VJ6h^/&mcYzjG2p8TBY(pni_%]5eUzgn[w#.32C8CDfj:/kR:=A00ap;MCgbkfg@vEVE@=Pe2NeR&+yIxj35Fu8V:Q$k^~uj5rhCvK#!C*(n4euLNI?]3%jWXI!H3[xJD2Gx$LX:CrJAv6$rurE/)XH1Zkrif;*gyoQqs$0F5+O002,3"⟩
def grid : Grid := (parse data readGrid).getD ⟨[],0,⟨#[],0,0,0,0,[]⟩,⟨#[],0,0,0,0,[]⟩⟩
theorem valid : (parse data readGrid).isSome=true := by native_decide
theorem accepted : DiskCovering.N24.Lower.B16.PhaseGrid.check grid rows=true := by native_decide
theorem actual {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) :
    ∃ c∈rows,c.word=grid.word ∧ c.source=grid.index ∧
      Projected c (x D hb) ∧ DiskCovering.N24.Lower.B16.PhaseAffine.check c=true := by
  obtain ⟨c,hc,w,i,h⟩ := cover_original D hb hu grid rows accepted
  exact ⟨c,hc,w,i,h,List.all_eq_true.mp all_accepted c hc⟩
attribute [irreducible] data grid
end DiskCovering.N24.Lower.B16.PhaseGrids.Block001

namespace DiskCovering.N24.Lower.B16.PhaseGrids.Block002
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B16.PhaseGrid DiskCovering.N24.Lower.B16.PhaseDomain
def data : Payload := ⟨158, "0^8S*00IG;5)TFgQx@E!0An*pheBp[qlEg0Drq01?dVxOKsufV[=io(jkk0A8i9:k6[8?gg69oD/YRV8Xl0TIY_W/[I;W]bw(fy)kIyt$GYHSn37$;HlZOk;w+G5+DnwBVuhuYJg2D=NtVgCc2tD8)v$o(3-9gv(*8CJ8!L*[ng9Hcw#KDmb5K:2mXKlb5e^o7-)mEj8!U_K!N2WG]3S%Oyw%[p2^6[_K*GL=l?N~4x2p8W0zH6io0e^M4dyoL$!GaF_VqnOI2sk[Mv$o(3e^trz(R5;_)BAS0Ro!DS3G6ihoVYc$;BS:W9v0#E/RsNg(eiD;w-KhhnKlan.b@O=Y#Fwihl4ih2boXpV_fPD=kz~$-EjYGW2ZB/A[oD3:!tlJ1OP#L2VTblHRL?]!5auMz)ojvJP+Sq/c937f(V?r7]:(50YjTxZNVD^^Hn:eWCS4Us.j2u7hVF+G6E0;8Crtr0Nwy!,~+#q03"⟩
def grid : Grid := (parse data readGrid).getD ⟨[],0,⟨#[],0,0,0,0,[]⟩,⟨#[],0,0,0,0,[]⟩⟩
theorem valid : (parse data readGrid).isSome=true := by native_decide
theorem accepted : DiskCovering.N24.Lower.B16.PhaseGrid.check grid rows=true := by native_decide
theorem actual {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) :
    ∃ c∈rows,c.word=grid.word ∧ c.source=grid.index ∧
      Projected c (x D hb) ∧ DiskCovering.N24.Lower.B16.PhaseAffine.check c=true := by
  obtain ⟨c,hc,w,i,h⟩ := cover_original D hb hu grid rows accepted
  exact ⟨c,hc,w,i,h,List.all_eq_true.mp all_accepted c hc⟩
attribute [irreducible] data grid
end DiskCovering.N24.Lower.B16.PhaseGrids.Block002

namespace DiskCovering.N24.Lower.B16.PhaseGrids.Block003
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B16.PhaseGrid DiskCovering.N24.Lower.B16.PhaseDomain
def data : Payload := ⟨178, "1p!k,2j~H?6cPpl8W.NAWJ5$^AYcLn=#23EU9ZQ(Lm$#Xliz8ac5wmk10MEPMm5v/BJ!AYER;~htU3)Y2f97SoI$T2L%b=bbK*HH?wrKF,B~nSk%LDk#2aE2Xf%=_h&I8a7iK*M7VwhgAO;Tv;W9=4HF[B!Q$@#~06]GrZS:4QVgLd;5eaY:118V@2];-;m9ZEA009lYv/Qv1jbH#F2rUkuf?%p90X~Gg7ecE5zyLvMZ7mGAM@2#^0t,#dpsLyc2$+@dAO[:dc$A15U1(]?10C,XT6Kx~i*F@?*Itln[@gFKHJt]MLRCKES)_8sR_xKK(slVJ!/*XGDyX!vQp=a0GZNB*!/r5,,3xqlnplU=9.fxkAX5LLWw)dN0(_KLDd=fc00:nC-wh5&(xLz(lmtJNTJ3,U040^St5:sNH%Nd908FYH[LjmA=Bk26WtM7nEC2vS00"⟩
def grid : Grid := (parse data readGrid).getD ⟨[],0,⟨#[],0,0,0,0,[]⟩,⟨#[],0,0,0,0,[]⟩⟩
theorem valid : (parse data readGrid).isSome=true := by native_decide
theorem accepted : DiskCovering.N24.Lower.B16.PhaseGrid.check grid rows=true := by native_decide
theorem actual {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) :
    ∃ c∈rows,c.word=grid.word ∧ c.source=grid.index ∧
      Projected c (x D hb) ∧ DiskCovering.N24.Lower.B16.PhaseAffine.check c=true := by
  obtain ⟨c,hc,w,i,h⟩ := cover_original D hb hu grid rows accepted
  exact ⟨c,hc,w,i,h,List.all_eq_true.mp all_accepted c hc⟩
attribute [irreducible] data grid
end DiskCovering.N24.Lower.B16.PhaseGrids.Block003

namespace DiskCovering.N24.Lower.B16.PhaseGrids.Block004
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B16.PhaseGrid DiskCovering.N24.Lower.B16.PhaseDomain
def data : Payload := ⟨170, "1p!k,2j~H+6AcCf8W^TAV:C5YAYcOoTyVdKD/UZrfU7iqXlKPd7M$W4-tjf?c8gMU1E&xlsszL^OUFJ0AWsaeTOx5h,$HFoifrh5ByUeKcCruSLe-*3Tk-f_FQ78!SP+PZ4!&_X]L2_]c(EM365z-s.,-^2vk(A?4G;(J2!V(ISU;89+XyuEZ76?M0BEE]H!svcMj[+.8mN-BBufwgh/2[Dl1]?O,HZSR0B,?aQ~^^+umBC.x)D/i0Z]+_0Mtd4eP$?D01e0!41f.PV.N--(~i?eDHvlOelSTX$];7*ELehV7$-U[V$Lmrml:BE3%[jZSL3Dhb*RyT#K2M%2&;ESH7YcyFlC.tJ(09PiSbXFa7@niBAs+@jfvO*s^Wzp02,qKR*FMmQ6eA%0jU@Yuhv!oAOJT4DbR+_5KsUb00"⟩
def grid : Grid := (parse data readGrid).getD ⟨[],0,⟨#[],0,0,0,0,[]⟩,⟨#[],0,0,0,0,[]⟩⟩
theorem valid : (parse data readGrid).isSome=true := by native_decide
theorem accepted : DiskCovering.N24.Lower.B16.PhaseGrid.check grid rows=true := by native_decide
theorem actual {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) :
    ∃ c∈rows,c.word=grid.word ∧ c.source=grid.index ∧
      Projected c (x D hb) ∧ DiskCovering.N24.Lower.B16.PhaseAffine.check c=true := by
  obtain ⟨c,hc,w,i,h⟩ := cover_original D hb hu grid rows accepted
  exact ⟨c,hc,w,i,h,List.all_eq_true.mp all_accepted c hc⟩
attribute [irreducible] data grid
end DiskCovering.N24.Lower.B16.PhaseGrids.Block004
