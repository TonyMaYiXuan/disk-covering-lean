module

public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDispatch
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDispatch

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block010Charts
open DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates (chartCheck)

def p018 : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨1409, r"00C1&2muR$4GaqjWH/KMf&f!Q(gJWZLtjDtiD(pcfn$J&1^o.W+8$LP[:F+v/mx%%fJD$JSK^cy0p.b(0,#vk#y60CSNB2yG1rZKfUGbIS?dyfi~xdP1fWqPqL&*1*MD@D1sy2YJ0nmk(82*kW&pz#Kn#Zfudx2-0.t+@xQUctqed7&F$#=9ZpJ@mWylK1L]dXv6HvecmN0,_RRB1~21dRx+kbQ*B@Mn?0+FhW/^TvY(XY7vU-$DnKp/?]3daFZ=ZW*V=BqO.2?;]tL0k%-H4XUOkpLAGz5UdN7$GEIXke%WdjL@5s1[W*R0.]m=qcIcObW@]4j;KO0IUB09KZXf-!zm]1Mu9#1wgUHppI-69Hcx![/S8TM0CI@Qyc@6sKHSI+,e0C/zti9UoZ?*RRSbYuYwUEe85A9B2gH]LugPFK%uM],B2ur2qprbKtTew1?.Az5Ze#^iur)Y8biD/s(@#%42HyD8vf[&3ONz54Gy5x04tF]A)*;A0bF5U8*u[#R1l0fB32jxsAUipKmmXNBZCL[hh$.38c+aS42VEt4gi!uDSkp/LULRCd?Q(-vl=X+B2.y2.4@-~5vUZlWCD?%H3E/ePJv47(eKa5Au%t207uk6]Dj25@yHf#Lvj,mCGY^-V8Y_kOiSPd2*HiWkeHXihz5g8fq*4R$kYm7h,w8a83J68jX.P)h*J@1NHw@$5KqJfQd!_sKr2Q8.R(B6-9Owd#mG!cm%s;YgPV^-F)x4,BL^luLSkP407eh)+/Rrwd-p9guek^]68HfaF_rdTCMEC!1Z39a$V?M%zzEvq%aE9tFMtufg*PEFVqX9wM^*BUgv7o80FL)uxe1AU@yHa98FCX6CGY_0J9gwI5g[&K93U~@DHn!v;70ch68H/rJ?gYMCMEC!1biyw$V?M%zzF*l:yVh2FMtvI]+A&!pi:,-Aju3y3RN+H1tKWa1eXMA5MWgTpx?6ap#VWKB6z;8NHBn=82~[ZCqSi;Tz_r/$V?M%#p8d)6ICb@Sr[DU.&8k3Dn@7Eo(Kv@DPzV119/J1A2CqSDg_,BVY!FUs1&V(0a8bCEN(FI:??_^VGaWoodT99X#uy8f?Yx:i9,MtT:+:R!%@m0It3wM(gTknkx*p=2GRgjS_,4R01TM"⟩
attribute [irreducible] p018

def pages : List (DiskCovering.Exact.Certificate.CompactStream.Payload × Nat) :=
  [(p018, 64)]

def pagesOk : Bool := pages.all (fun p => chartCheck p.1 p.2)

theorem pagesOk_eq : pagesOk = true := by native_decide

theorem paid : ∀ p ∈ pages, chartCheck p.1 p.2 = true := by
  intro p hp
  exact List.all_eq_true.mp pagesOk_eq p hp

end DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block010Charts
