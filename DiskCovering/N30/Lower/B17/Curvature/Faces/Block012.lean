module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank12
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"0RdA(4FCkeARZDARbwI]0svG+ARj@juJrKO5=+uUYbv-xA$jylSau8%2D,I_KANvEz#xyhBG0Sj?@0jMp~#7K$dWc)ngBr?d4mK.k$O#%7-BhPAm^V+kYGG:h%g;:2~[FNR.2_?i:cQXU/T;G1@+umT42XZSCsexNS4c(5+-BU3Spq(h?P-d$E4cm2m%Tz93l[b[UkuWT~kwRLx.akNSXja(O(0EJUdsqIkKzvY6k43@a1+EA?/zf:DfU7/PxoBG;w:gVgUwL0tV2BJ@HDa0*90+nSD/l1Q:NC3niV12qF*&rJejd),1oAFM@@%!mAJn2!sL)LKjH?d,mRgX!7p$w8R1j5O@c!.;Ju!(0+ykSVo~31[!fqwSJFOyB]%5DnVl-K$$QsI3R)q=!jds2pFD^Py!4=92gixnV%1LAff9yz^?7_1Q7yc@/^RYs_A$E8R79R5Qv_z.T.8LU39s,fYk^K1K:a)2t)~x0M_eFsJiYdMrz?ULE;ZA7r$Josq*0YLEO+7APC=q0^amrAUs3=O]K0IdOZd#2qaJ4fIrg!2oVS=FRDH;[fn9gFG^=SfzS]LZr~7z7$%%Sk/anbKp;UKLLvu1GpWh^ZSdiot9~*i9RUD/i4Y;gtz82Mz~]Ih8U@8&m/Tj@fPx=Q3wQ#CwM)d2g9lzl0udAds[t!,DxcVe4u1lyAWWDRj2OT^(DY)6*yEj36aaz$LsbM11]BkQ#CSo=VhjyS#DE^[4jjV+z-5d11:Oe(:o5R/=Par4k:r9v-[lMX8XYJ61&__:T&aQL5dkbj&*Q.?Ab:&N0E9#fK@ZsZ-?a?HM8N1k-PEB]zWyuLShoXn(1a!H9t6pNYAd2#90NhZ8(x(U5Qv_z5r]URRSi2Kf_PRQ0%X99i3kD@ITl4QubxV&pac.oW*]JlJF#;;qi9$U03h4vY5;^3U.gDY;+?(:)Gh@m5Iffl5drWZ]K%j^8l.sHQN$:.Nq~u;u*eWZD4Y_o+ej-eU;O1H0tkUJguRP0rF2ic466K]7([G4)Q*r;Xdy/(jC/JS74QHc2!sg0tSBS]aN6dc8@Iz#M3=8-!utV)9CD~HI5mchzyb;w5d[uRdqwI5f7cx89.~HJI_ivW0sppyLxF=sP[KlhQLf+I0tzb@fDlAbV1jD43G4lAAc4Zb((mj*5+y~F#Qp#w^G/,efQH(-*nmN00id#3r2s,9R#=HIGmU%H0D;x##exqM%cny*960Olhy)0[0wv*9+VKOz-:q6JVu3oBC-.YE3WOXU4Z-v#Uj;9@&xiy8-Q.mPu)ml/.~7e(8iRtd2Z]he[[h#RB[]P+1)%/d0UrPY2!tAcC1)K3pRO-vxKiHzh=b/)p7sDRe&ZHHo+OLf7/S=H5eNvM])jpRPtf=WU;BYKh=b/*p~O%SwILf;AWmafj6fiD2!sSrQD$ZVd#Rsl5$7J2JWv7%6At7kIQeL[FgSr5"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank12
