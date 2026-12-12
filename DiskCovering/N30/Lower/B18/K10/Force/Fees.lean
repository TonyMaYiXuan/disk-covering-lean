module

public import DiskCovering.N30.Lower.B18.K10.Force.Rows
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Force.B18Actual.TenForceFees
def data : Exact.Certificate.CompactStream.Payload:=⟨315, r"00C1&1porO2;z%UG)D?x1ORg)-3EK5][Y=Wzz?g,*$&;NN#(J2cBuXSs;@?DW%AQfz2$&fDbIr*AhcTNd-[&w5)VKj])7YRnBss909U9y7qL$v0DvpUugpQ4krCnm@j#H^^46nbtE5,~!:[X^:Vs^[Y,xA3FPHLzkgSsZb3lD?wTr&:HcwD0-6DRI,ZUUa5CFeH+=L:k8EF;f([J/QrGx@BW&LdX9s?C26oo@r;cJfNiNmQxJr(%zj_Q%c+b]$8a$S;1XXui8Xv$.7s%6Vk(pf8cBu@3unx_!!kH.f]fJFIUp5T,oc)2Di5dephA)oH!asb*;.PZgU74Z$[V3~wK-Q&](Sv^x@YiT@_(,S)*lBWZyShy!mHKoaOfmh~%X9//w+X=ii2p[nT;p/k1cz[R;6k%tCQdq;%-1CFWbEMKraa#/Lh!x$_Br:xs53u"⟩
attribute [irreducible] data
def prices:=(Exact.Certificate.CompactStream.parse data (Exact.Certificate.CompactStream.readList (Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat))).getD []
end DiskCovering.N30.Lower.B18.K10.Force.B18Actual.TenForceFees
