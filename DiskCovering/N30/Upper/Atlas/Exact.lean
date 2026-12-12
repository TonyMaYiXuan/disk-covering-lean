module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Upper.Atlas.Checker
meta import DiskCovering.N30.Upper.Atlas.Checker
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Upper.Atlas

def payload : Exact.Certificate.CompactStream.Payload := ⟨1151, r"00C1&0RRa91q1?EMP&yD0stg4e[Ek.oKNin+6VxnSuGM^Ymy)X8Lr7D1[L_,8VG:Z1f]V7/gwOYC,Z_7AWHE7:mYzF6WIg-;BWEKp2QDnD9N%:l7Nv~f(50)igC?g;G]4/5;Sn/nEBZ)b7PY1v7X2v0;!~yf,D!_Xrg-S$Uyd?CXA5-teYlxc:P-OzG12$S^E=P:dnoV1WPnPMROlA7Cd%~SnUD[AZaK;v]9nYlFb)nf-DE18QqeKq#Cqsiq#NCAp@@=u2_:RW5/6lf%Ryx#35=zj:%^@oOfiW$buCf1zA0!HE6OR5I%T.fR(!_woTap2u0hvJ2cg@*[a^IL;Y;juvsy4j6gcYbz:IMl.fitQR&(&$S33g5#a.1fD!gg]n/%Z03T/zB(horw;q#go!t,x0%bcW)5^337PJTfuNM=6C^I@R&&9M5C^IHi6rcwXc8ekjY;y4*5D2Lj$!Mlo$-,/TPFqDXtsJ^yXx$J^qR~scb!G_Qq6g2kgcu~!@Vhq1DTo2S)3RRLr)0EVoubJE1k?aLESPNqa?bX6K:Fph5$dIor4R#z$xCRZwCydTQuAT_qR1dcOGK:gU&[_#7D,z[AO%@;(R+I-H-4c_cea59Do4~f2qacai2)]]1QFo[0Vb$a8r;0C3*%]Rwo5;)v[Xu8*uf=?%h?!;S^OLPf.$1Gm[GpPYOw=Yw9qV;:E$3SqG@~pD1vQd7K$ftv]?fCXziu#qzPBoK!0y:7]PyPdt^f,Dgk;I@qIU.9pDy==BP?/;[Vf)hzvd(ARBmJXdC;_f(P%=&+@^h1YM#CA7r!$fGflj0N&ha8X!:!VE[)0;PEw4KZ~]EAa=8WlGf2[M^h:J0IMf?Mc/v1#tIODWV8;^XtHtBE01rNJHF8Yw0id0q6iQ5Kt*kS,LBCZL/Y.4j#_9(Qq+LPU%isN08#/ivMIR2YV1J=vRVWY+BlxOyC6uoA@]e*Os~IQK#KJcO3;&J5J01rSBzJ!SFdQaf.zz]5MO&Bg6x&-@;?qz,)INX&yfSSyU(qYezt)KAU#6mxm_]jh(*w~j9D+%uVlYy0UESlyf4pP1SgOUA-be/gaOwZfmwWPU6RlsqS55[u:gzBp;umfWQ8C@@*+Id2etb_tB4Z9GW[%o11t1F3&-]8N&ymrAa4*Hqs=_gwo7l#fPq@ZTOk4bfuruYAS72.03ZH"⟩
attribute [irreducible] payload

theorem decodes : (decodeTree payload).isSome = true := by native_decide

def atlas : Tree := (decodeTree payload).get decodes

theorem accepted : atlas.check domain = true := by native_decide

end DiskCovering.N30.Upper.Atlas
