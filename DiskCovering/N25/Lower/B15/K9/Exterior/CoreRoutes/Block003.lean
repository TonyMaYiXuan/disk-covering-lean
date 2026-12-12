module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.NineExterior.Block003
open DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior (Family checkFamiliesPayload decodeFamilies decodeFamilies_sound)

private def payload : Exact.Certificate.CompactStream.Payload := ⟨8338, r"00C1&0RTag1q1?EL_myFG5_IV=D~77AO%Y+IE1:&f%)!w9L[4*-Ouoe]Nvx@,Ii#8yY?kO&AV:R?m#iL]zC9KfI1N$TPl[&0~v@865.Ef9;!?Lf7B.C2jjztr-krKTPl(SBY~L2U+=q&fj./2J[U!.@zdq~DFx(1]/aq)kwk&Pmdizgq^jn8&nGis#9j*jh!JSJ1ZfZfdjSXl07j7n5g,r%00K5d!$!bDf8Y?:A@zeS2dq+3C;H:+d-TDeMTq^c%l@&RJspX.4yeojghLw43/41$Z2&qE0O&_CtjXEz%;1(ZJO4c!g_o1W2#_mv1=Qa/@hAQI5WB./jotl.Ajk+%e~S%:D9m/o[![WC#**.wULyYuBw%^,U:/DGD3S@2afrTE0)=W/%s*?FPZXC^L5PlSL@q:D1#K]ogBG@==O3Q$ec,S7KF9_=)B)g,ks*[QFqVr19mL*cm^fX^#q0zCU@c6oq?c,4-CFm=;r4G:N+bLX0ct/[Rf,ftkU~TdgLVP]zz6~$qCyXMx2K8@kb_m5)vf]nq[Q%:[7Mb]jb[W=1F.l[dlq)Az.&_E]7;;.ktuxv=d5l$2k]C2a-XEv3AgJd#0Ji05g~3UP(l]Wa6Y*l4Rk:oLx@HY)J6&,(+aN56qQ0I5mSN]=G!lkqzEvNq8w[M34iorSO]XI7;Qs^fB?v@2o#@oiU/b=4/$%O*8vPz+jQQR$7h567sx]c[1*1)yglJ:M9M~z46E/Et?h$30~ACL5g?083]m@9M5oI50k+=_Uyr9#hxLfVU!Xq-0tk:FA^Qcy2Y1*AKLCOz[+k9n&.G,+Ac+D6m:u6hf!+u:.&wEjXEPWJLy=f1BF1xf-0kb%n5F@S0x-kTvLJ~f0uTTZj3yd3!/&E-2,E=P-5Wabshu#,QN/#1Qo%=)[J7D#H,=^&c;cj.SO=_(lJQ9U9?VdT!a.1$f%VuAR]%c.0Q=96tWqF&h2rU8X*3y3![aN=U+5rr#NXjQKC3e*C(zHp(Fg*:!w1=12qK8bBoKG,w7h@V5eecU3]mg^M8N*^3[f8a&/5p4ej8)zAiTdo67U2Opb$iYM2lY6F,PDKOx17D3j6?Cpb$iZL7=ZdZUF:D8dVthz(W855rlyjL;bWoLI46bVIYfuf8YEBj7ou:YbgYw@&NUr6T^?xcy_KDFvz?.2KWR4a1aDRfruZkDG1RpW$yy_D-,~myRFjD9z=VVl?B$R@!(V(3m0S05)uL+XdvyHU-,GT5Cb^1L/SiPqY]WA16!_rD!&N*JPJiZ;z?agMAF1u/uj/JGp4ox!K;$JM*/k]9,t6KbPq*j-:Arof)ltvZP%sIZ:-_-4k7=tH[_2hfPg.B=Z5mc98&fJ:I3kp=Sz-iYCCKLLwE/RD0Z1Ba5%)I2*Tif.Q2A.DWY(*QA9_+(NKejqHVAPNGoxC5+F9RqZpJx1$I&(N[Uk_AT/O/2UrK970RU&jKp6r4aTEM3.drif@RE)Cm0~ZQQ_M*Qvn!E1%W~Igi#(4Ac,Q7+Q2~*dqW/df*?Mcf(@sg7N9,^0Qe**jeFAAz:*Ay99&@jOcT=!NkfS/CL*_dm@bA/lh???C7~gctR6ee+.?EZ1K@BC-^Bw5GS5&4FqjKPZb5r%]xJTcpwwW(Kj2^;fGkD#UqhI%5Ufy:2V!9TZ.:!,pqpqD0q]w#!9Y8:K;djti%/f~fIAo~?IT#YU-4]0B*F_H7a95+H,rIWpPdI=d?5(7=)@3vfI%Pf1QCB.MUmFH7u&EuZvg!g1N2B/(IA1mx_Mk%df*O(0J$6L1V~S:1MGeQp%DDIu6;)zLfnelhwMT5f1q6mGy::C"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.NineExterior.Block003
