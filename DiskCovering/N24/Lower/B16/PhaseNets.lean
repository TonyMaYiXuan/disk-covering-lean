module

public import DiskCovering.N24.Lower.B16.PhaseNetwork
meta import DiskCovering.N24.Lower.B16.PhaseNetwork

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PhaseNets.Block000
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B16.PhaseNetwork
def data : Payload := ⟨430, "0^8S*00RTA1@cBHA^D(G0B43YM*;?UaG!xc]^EXs!!Ns@g&oag&[1yY/l.(([M78!e:i^IjWtTa::aH7L%QbYfb#-DhGEbh]zyX-9:Lsj,_(+EX+E$YWgF/Se-R(rxjhDGzrZnraBz2wU$;J(9owh^C!~yoe_4-:U&cU3jI_I)$$)pRvkrLl2YAE.Gi_=#XdfwF5=84je-1~QSOML,AKX!RLE0zJ.1S*r(+D;*sBjb/0,*a#7YB0cXbo=b2527@cq9cqcT7M2BJ1!FrVAkA+8iC*cDpVNf!#BJ;6pzIniu0x2L:s=F1S9NEfz3$]CW,5I[C$R44@Jn0tax&5qzwc+qyt+j~+t,$JRY3@+$pR28,$iiU)G(q2wG!cMJeu[4KVTh4Xl_cHm%k@O8KaFde(4.NXmm9iV?xE4UB=F#u_,3c.nKA]A^,kY/u!;yQQIFlL4V4t?Ly2W,RxcHxBxx[4Q!6HkHLJ)4a!R2]P*zRAA;9ijaj/-F[_/zZZ+kWU9]EHvq1kQQJ6U,%c%9h-+f)~3Lmp=KlvEAO,!GlHw6ZNkCYI9Qv4Kz6RUoQ7t?XvPB*nr^2fpW,-Fat8,!YqO91!P&Zi9v!h+SI71I1M*_8y04^u(&+j4%mOdh+JO!W:.,P-8g$3e;3n-(ZO(7t8_2T#pD?I.6ayVZusau6&gxXBJ4E:DA&bZuU.5JAW[TpS6ELE8An&~_e_Zga;GyJ2bH0FpkN40ZXb/wb&[Aj7gSPd+4DPN8v/9u$6RiP*5Hrb9NH]x/bJ0%e4(rwiZt*Y(IRPj**&rb90Xi~+Apq;dN[khlJ8xVOOL@Q+MEG0uD-VH2/KvI35QhV@JU$.vAnd&$yj!+]%;IF%3s54!!,NikcyJmHfJ/K&1cR:ivkkVugS3DA:sU7c&OeDgCHQDM1~dPXA[Yw5/Ul4@4$%Kq0iY%XI6oF6WuYMI2s,[*1p~cIfD,LGgS0;ZIJ;gPv-Zu-IAnx@P**?s:JHj]*BhF^4$(ofYqMJpls~t5sk#&neuxLrx];miL5:c/Iu4Y9Y/UjL4$wi.X#I,5ls@Puq52dKK6oi2=~#fh5gDR!EDn@cBzh:U4$-8.S8,DGl)rQo%(;-&KXM_UcB&51%[/?v8V-2_:^yYF4$weL^I%iXls-NDOj-HWew=rewx^x![Sq*75)PHXKtc=c4$(eE-WNBul^G0:RL~v]L6HmR(r?yZm_8%$Tn;3h8=;3;4$-2v+q@aDl)nyIdoCaj0fK=Yg2)cgsTmam$@^vkhZIci4$![Ey8p74mHz--uKW%TK6/6))KCu4K8gBo0uGeHYWoAs4$/Rn]sgp6l^N.U+o_)@K[0fd3SjS9:~.:OPyJ*IXD),S@qJ!)]U58#tozT*24oF"⟩
def net : Net := (parse data readNet).getD ⟨[],0,#[],[]⟩
theorem valid : (parse data readNet).isSome=true := by native_decide
theorem accepted : check net=true := by native_decide
attribute [irreducible] data net
end DiskCovering.N24.Lower.B16.PhaseNets.Block000

namespace DiskCovering.N24.Lower.B16.PhaseNets.Block001
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B16.PhaseNetwork
def data : Payload := ⟨430, "0^8S*00RTA1q1:CQXdEg0EaU_M*=cjIK%;~G5+K7-lb(K&M-ljgV7?7D?r4-;XR~!Jx&L&xX=nEAR7E1?/SF(&ekw]05@EN4+p(Y[+dsntDhgj0H@akg8QQ)APIkd9.9XZPOO?TGJ=F~i/YG0yhRI6kUfrnv:X3%zMBScmo^gcm/6t=7zd&+F4J@aU%NmR[UYAL^ACH7!~[CQn6Xd^0q#.N8[B]J?vEhCih2)j(.T!Pd:)BFcC].ie(e6Ar1CI5]EgC.bRcRa?;nio0^&WFin_B[,LU_oQADZ(KzM@;@@#gFnv?T$AbKJC*-b3,yf6z8V1t9(kJN[H83&;YS+3%FU#sBQa*_ip^Cts;Eyx-)f&-S(LV=j5Uj:XIX7IoliUNoaK%^ZO*nl30+uC6HJ$^nJj(3@EBKmFo$)Ip*N)KFa]sRZKoR7=ygWIuy#3p#Csz4dZ@5i3o]50:(&/7higXCYhS,U?,zcyn7qHoieK%5:2-G!SZoDW_]zkHzh8i~L1Kq90h:[]Pw0yzP_z#NIFY!6/SQjxOw9*DqFN:l[7ZT~;!u$Vo5)ESGU0BR,v#iem@2eC:4(5_G?v0y$xMF^7hENrZgh&@r:)0~!&Y9jqI.3727x-PCRj0_U.Cm^!0BL^]Ty8wKzUyGm?FBtR:zp0BI)DW3^1J$_R4@Rxfq9Ah]IuRKM^2=M@Di2;a[VH+I9*F)9A)#~xQ3J,11-WAWFw81]p!Mu.-:y,1T7V1v@QEg?z8[]~d-_heFcY(H?/;i7q^#v?gZnK8d]F[D3F]wagV)~J&ni90ug]YllPO3Enz%hXEAW9;AbKSMPCX0)@q+QRPDX(B;qemZ6aee]&Hz1I42XwtgVd%2CNT6SqHoE_tEor@041n)7(F^K0huaQY9]^jdW#ic@P7TJQQ~0r2&YCBfkEhyrF9UX9+fyIOv%(N41+Fn06@F?!q)$qf#]R&bMd#K+VC5vK41gaj_@2YNC~fxfA51K,)kTQSI7Zx4[w0&z[%-GIDvF:$bew,:1^1vI1h81Qk*vIqho$U3sY7H01Fnjim+,F0IRApgh2E@[ZB@Uz3gZ3o=]IfU)m&yI$%G./+gFj0U*-sFc*P2c7cP=pwb3qz&(y%W8oW6*Ng^haS/cs]%+-AKtb$su*mZ=1JMV.x]Y_Pcz[jc8N,3/AZ(QqfP:Kh-Cg65Jx(Aw^BV1hjR6zXv;Lyvk]64-5IqqAeQ3+T(Bl2dQs]?Spe=1_L-:e[KKWW[1JM[yaNF#G&Tv0eY@M/V0ME]^h#psp$I=?tJrMn^4dGBA-Qx+aWQ2pr4.o_h&?;%,I-ee@dL#n!m_YPgKnC~C$pJw01e&&&0QZh4thXKR:gw;Qcf8)83BTFv"⟩
def net : Net := (parse data readNet).getD ⟨[],0,#[],[]⟩
theorem valid : (parse data readNet).isSome=true := by native_decide
theorem accepted : check net=true := by native_decide
attribute [irreducible] data net
end DiskCovering.N24.Lower.B16.PhaseNets.Block001

namespace DiskCovering.N24.Lower.B16.PhaseNets.Block002
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B16.PhaseNetwork
def data : Payload := ⟨430, "0^8S*00RTA1q1:CQX:ck0EaU_M*;?UoMHh#nE!G4?x*X?lWq2QLFj:#I-+Q*@Q&Ff(4@-]s7btmARGQ~?/SF(yaXV70M2aYAP2onCO12ztDoQ6I7AP2V_CASKokGIJzI&+j*sSuX8.Njc4P-ji5PY!KzkgYtKWHseKHK+,Ixcd?_q+hFb@oEH##6,zjpwtH:jK*]^mms7zjNRa5,d*1Kgziyu?,&:98FFg$N$qyFtl8AUzR+^IIBy]o45OZKW[J=(ff&DFLnf(0jHgnnlCbxk3vYPpB9N9^3JwZgves];~FsKznzGgg,;g?hNo,i9bT%d.wx]ioxskf8iMK15q#0cuJeaJ*p3v!EZQV83H;NOo8m)$GfmogV8u6+.rWc)z9GgXEq0~*Dtq*Bn;F0(hR+Q!1kzqss5GVb~Fn-w4*;K0AWqT5(l+T,/Pc74MhKZFT*SLH)p@]Z7^S#4KherBcSv[3;^:t:+=g*j,3;&AIU5k,N?$]5J[j8/rBEs7&9rr:)n^KJvGjOC:FAl]R=N9?B=eR2d~Y)%1_,eM8CIv6mb*]C-?zHYk[3F5Cv7ffO^GHhbuiXu^x(FcGD3De+W;wG4:5aKh[d#P.r/90zMN@?g-&xRaFFlXc^Uxo&oFe;8N&Z82[uJZj7_A;kXVl9YO?;1@9[d*iOWZ*W$-.W*&%xf25zLg8:JkF7?SGz.Sgm&~I6gdm0VZK,suG0B(q-j04uAcMr#L2BHs@d^?C0Ta%z?U!X[m]p,gF..NR1Pk;KY@4l#^x3~1*/kgR_%2EPrgbz-S]_%6n9*My+xdM/Y;foM3-SfE2juPRx06O~mq7PQZ;!UkJ?(jG92JXy&kK*aUCRqXKKUqA04?H67Fh?yEi9UWeuDC23uKq*;sBk=f7W30J=M.LnMd=bi2c/E&KK6.UgW%nL&:%e.l&g^k-Cd(it303N@ObwPZ0,Q];TVFXQUYu94_0Lqc%aVUi2%5,TlqL1evp)l2t9qTjMLLWI]f])4=SiR$fv)oDFNl[-iCZb?kt=_IrsRRx$KpF!oVK)8~Y65STz&-)RvWidivV]gr1.#LIZ=,ZCBvbhzhzSmJknf7L6ql2d(13W*CbPL^]rS&DzurIsXpOx*@291^_v=aC/=LE)m.2vCZ.xN23D/f8g)lXciAdm]-R?2d(2l4m*SeL:~_lePU(_IYAJV?I=R%7.S%v(0X1dPm8&*)J6DXnYE?1LzDmg$(^Yy0F(]:2M3+vKXME84Mg8:(Y=N#?Em.6l1#ziJRImwk#Kol:ManfVDwM+L5WmgBcJ_DfM?yE!Dyyk!vOYT;j53i@xO^$IFGTx$O#9cfbhE@2fT40a0X*nSC/[3,t&4t6F+CI"⟩
def net : Net := (parse data readNet).getD ⟨[],0,#[],[]⟩
theorem valid : (parse data readNet).isSome=true := by native_decide
theorem accepted : check net=true := by native_decide
attribute [irreducible] data net
end DiskCovering.N24.Lower.B16.PhaseNets.Block002

namespace DiskCovering.N24.Lower.B16.PhaseNets.Block003
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B16.PhaseNetwork
def data : Payload := ⟨430, "0^8S*00RTA1q1?EA^eO^0BBQI4+3_wUWx*Ls]Rl7f*F3d5cn6=@eYo=jt~OB!0mUVKA?Fd3!DO3@XU7.]K~n^t[6bHXNZi,ruBfFo7OBH]ITKB%rqIIg2upNLxJ8g2BjRQcW$r,SHoj~@wy.:ql^!!8Q2_[?ztJY0p2lzwpRWH+7H-lif94:m([Eea,er?j-3)qkY.JbW8tfg2Xw]@Bt85Ly5JQA]]sQs*PqKydO;~$:O3m0G#%3qyI0$kcIg8Rp0)=F^KY.6z[%D*NKlQCzrKU=:N+9%$tMSLV&dJZ$O^8zLEE_8WPv71nm8s*H0wh@!ynxca-!KV0OFpQJ@mB=f2&cDcML!V*m-4@i~D*mdH]fS55LUfgdMxC$H^j98hrkt:gcl^hsXgxf!neGA-hCCvj]FTX~AF_]]Vsvm0TU5PyKl%2WshnJalZCX#Z.a.9Uk)i~zn8iqLR&2)EGFkR6+:s9pUu8h[(zV(60~lE(uFAVWO^Itd48u9C!F=McVa3//Th9h.HVOALnmGXqrFCjkN3^0p!SQ~_x,4D43/b_qN+/S8NVkMk!f?PrG+=TmF42;t/qv2JYnzIwp4fZ&FMzqe8V=MHvUfarl6?w^7a!I&JgqYSDJzbXd)(x48^ydp,g2YmIwr,r4gXkY!17ki5a9RDBgX8]239SyA(5O&W*1B1e$W[p($Ch^*w-miTTrNRgf07Ey_JO@02H!be~&Kw][??-P,;HA]$KTN[4SRJ[P5x]oOFw[5dV7[O:al7Oz;h6C7YrD5ff!RG!L;0hhnlJ6TVFzvj2Pef4e8;y_0UU30=EzyYeMf)*8KHo,dG:Btxbyytdb0@G5J2GR&w.)~!ybcBL7Eriq30SzI_Zo%tOy85Q2_0%fFU67.RmcDA^TBN4MLC&0RZhBPsM@M+iySzL]iv6FcPhexe^fe?Ovl7!~xQmERet-LE1OpXy^wb(zq4W9Y]-TAO&cHehNX@.!QH4g+bD.jn))R!P+-)TCH^P=_M+S6SDDsk#Kg2RZ4qJP-]mE:_2y]c8Up[gnxpNqz+bl=)GcL@_cNN0g!f!oN6il0CcPI98c&Wc8Cc99//4NtO4?R?-J,G]aF)O5x]nj+.GwaFm$K)Bh$ihW]v(SZFoR]bgTyUYnl,,js$FWwqihb4*UkFb%1oH5qmk_&~_IkSH)!oyrcYs,7walL3ACWG&3z@U:z$0bB.J.9isif2632:D*lap+JsCUemQKi?dK3b^5RmxoJ.[lyEByV0p7BLiNJ(M[rtpZJ@lN#X8&F/e=_P+d+(j_6F.k,"⟩
def net : Net := (parse data readNet).getD ⟨[],0,#[],[]⟩
theorem valid : (parse data readNet).isSome=true := by native_decide
theorem accepted : check net=true := by native_decide
attribute [irreducible] data net
end DiskCovering.N24.Lower.B16.PhaseNets.Block003

namespace DiskCovering.N24.Lower.B16.PhaseNets.Block004
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B16.PhaseNetwork
def data : Payload := ⟨430, "0^8S*00RTA1@cBHA_1gS0EdP&M*;:S3Hd/k]^EbzVf-@1-9p(]N0=+35CY%#;Pt,:bJ16zlpPJgi,7D0w*w,_4&#?l,/&JU?+09*]D;bA5-DLl2s/mmnw,3,yk[M+o-(MG5M6F(g=EqeZsfxSK.y9Ute027=sI^SJrW2Gfr_,RBm/#5hQCm@JH^i=-oCrnM*b-CB*-KJ@zsy[WDf1utv[YA4$-5%b9H.KnZJBZDFEQ?9jXSas5@Tf4_1$)J4XU-l)R[2Xa2Ru28e?YBQz*#VD8,=,h5Gn:3^HG]sJ=(zXPa%G7t]X0Ex@pgSm8oBWPo%ukV62/)(jP.N%lM;pXjuld)Hzj0lLbxVR4Cz.yXPxDL;&,:-:Lw]$@$3hU8:U)VnylY=ga5J$MOkT5%DGT-yH4%N?G-;wRxUccjrbWxBEd4V1CJ60eOP^=xHX9daJ+(!d6U$@!Vl[w-_x=*yL!0g:0RfUJ.;Fao+N-E*Ai~f;uRw53[Pbfq,gRyjhosE=.v/6PQsL/w0Ff-A_Kv+8@2u#*Y4$aaBKK7b&nSkouae~0;:q%X!AN:6bV(H6DIF42aUml4+Ajk@Zz_EkIix3FBZ1(?if@#vSSV7n@8?x$DLD~n$nz@oD,hd7IXqr%W@_YyxU~p!K?*QB^1@yb[;N1_x+j@vz6V$:1C;9PFqQHULAOU1KC:@TzhiMytb;N~Ej,m+%pdAPvtZ,):=*]?l(BO8BK_T7[9k,wZuAAV5qJOp1nk)z%]GD1$13_tx6JiTnc3zkn@]t!Vh6w@HT&!;r!_k=eJq[z9D!]Uw!Pk1g=_xL_+AsE9DKP*+00l,G.TM:-BR~YY2UY5U!CBBP/wHjG-T:b/5Due=7Oxg^JJkVD;FQJmM*(XfCLjnq]Ndbv/y*Fv,Pd,D;WfcRCV#1*6cTAV7HQz?;s+-jVj$?TjE@kiAng.Sb3k5$/^ll6jtAr*90MZ1r$pfG-i;eIBYgQw9in2LNmS?ZDFF%Z#QcOEe]WoA&_1E.4BNyDL:(#qQxzYK9ijpV;yAi?D+2tH$sK$heC9oj*lZo5/^e):L:(!9rtTNy^D%4N&#qd4h/ZkXoRDXKgS0:lZ9F#(r7%TA9/NfC5FpIuxv2xRhNL?dhJ&R~z9;[pgS0Q[j@)xO.zPQqL7Z*#B5,zu*3S*r&~%~sa*hTtc7O~w*f%vGtOXVT2Np1N]L8N7-jngvdr-;/5Ok-f)qKzK])@$:,Jo=UA[X;jBJmIM;?(czcHYBabP;HU1FcW_.HL^1tLx)D&&:TFKWD7@0J"⟩
def net : Net := (parse data readNet).getD ⟨[],0,#[],[]⟩
theorem valid : (parse data readNet).isSome=true := by native_decide
theorem accepted : check net=true := by native_decide
attribute [irreducible] data net
end DiskCovering.N24.Lower.B16.PhaseNets.Block004
