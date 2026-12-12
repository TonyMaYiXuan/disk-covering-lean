module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Codec
public import DiskCovering.N19.Lower.Residual.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Codec
meta import DiskCovering.N19.Lower.Residual.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block039
open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨898, r"4FOX@2j~Za:y&?4sDK09fCstO0q(WR2nGTGC;6acWJN.nLI,nIkw^1R;29rH8~@SfV_JpWvJe0%q+ORJ8Zi(LNS#^NLIwFt[y;2S;HoiC0V__Iezu%7A_qD_h!4FdMY:2+z65I8oO(]NJt9BoM*oqf1*vEN0E77dzrlYTFG4]p%uN]UXAlV9eA~7.qyR4w[AoKvg9wDR!~qxp(vmO&xvZbjl@D~yPRQvPujAa,2nFH*Pf37l/CXgsU./wVG:91g,a_O#ALlAl1-[))qVMAXzyWoOdF@!nju03AYsYASc!f=%5EsA!-Q(ABzzZ,Ge+NoPrk:[qd&p]oIz**PyPC.[+_2Ow2:vpqaDb)^KsAH_UGro]H!gzmbO*(s;A;Y!e]R%p,h@m1o].2egM$2oR4(SSop!fUAx%KU,F[%2L3&vqV9;+n4s4D(=7P8dIdqx_-eF(QkOGEICxSWo-A1E~n@7QR1DquefT6#U5E7=a4/.)H0c1nwL!iT;Mo(odWnNL;LquSQ-sVJ49517lECA6YFmW+Pp)3&cLdX3zkB,cMo5YX(!Bw/&qQ][2zTkv0AM#y4LIgzR=Gp,ebeE!SiQU%e03ZQL6/VSw#cyfwEY84(FS89(V!~Rv2PHzt+VclRpYY(xk*sUJSU5e;03)g~6eW~E,CrS-lmAI!@(,dCv142p^Nl/g1XN-Cr=&Q?0v]E.HB7TRYUIAm2O*0I,U!iAz[cx]+v.Vh#(@X(,lRoFbX:vzlC)q=&_f=L3Q;uC9ZjGe%hUUkQE?lJf1hVc=xW6h8sfX576vwPS_m.j+z;QhWa,Z.g4mfExwGJhxc(7;*+c*X!0ACjsqRh.$CsH4^5p-o8/sZZ.3.njE3k7YY_OKKZ$u%X22CVToZozKA#JmDtrTH[1iDJRkbXMrD7k+)?!O4;TEky$38fM@a.ox~$_j0hv9R7qd?/-.(i39O,A3_^A0m[hzLh%&I/XligV^&;81]-]LC7=2n);r%?GkPid[FGd,0FNJtGN&!u_(Taf6di@z-yMAA@ebEMy/Ue6@[F=Gy=+e]h^EU=~,o&jml.&@FS7?p&4HzP8Do@1QXiU)C@z81zt!=6Kmp/=zv)V]DIb)r?e@eoyfGT79qkoBPW!I1J(?tEx23jcT$~u1wC.xm@,ZQq^Y_BE$1L%4!:d$jAyCQcTY~JI_M$R[CwccdX*Qay[eR$B=G$X@U^&xq]!MEw&@yEK1RpSs~ywfVE~yg@qJ)lU.emSQV.qbqn$?n0mjR?BBb?J/)&Bg]tp0AJX0sf$=?8-000^?cq0mc0[@t*FRBO28U-a=I*_C]Fmp%0lw9aiPW9qCd^-mU(3le#?,,r202R5O1S2Ch-Jk8yt&5r7awAe;,.(8v-DUpJU:@OVS[I)ZKJA=LvwTbpyANoz8m-:cu#Vm@J*s*QUkZjG!PWp,H!wwn-o,bd1Kp:W2)Z@nLEnFWt0IDxz:HOaDAXC7]mx)@6aWR7I~Y/w%R(f3uVps6I~zP(Q@ZzU5+V/ewIfkYN5O-&8*^xyM]96SYJ;J2X_kmlQvkaiin($[3LcDDqQ04n#Rz).QLsep7h/(?V,KP^0pVE2Vh%WDw]O:KN9!0be4I=xX&BVS1I_JvX%G;&+7akCAE6+X-lqgwvQx)4=YFi)@1B~4B!jRD;V?&&+j~(Ca5aA-#2cU!Rvfsfy]PK.s1dp44d%^@Y5@a4aFT,.DBJ:7b*TUhZl&/3T[vX+0)+$kqhkODc.oi^]tgraW2Q_Z09&Fv5g:R@96q9uK$e@.RPV&0vaY091ppi(S_B^)hyiBHIur$4oj2M1Xo&BKSSU~dMs#l?.M.PQX^v-6*a$EXrXfns*(VVSi_D_^j6^HQWe7H00VLGJ?XbN7fSlqTw%w4Uq#~WPC)s@pg[g)p3&LYdVMWIP;Eyl=MsKrv+Qv8lp&_PI99q+tfVN]QL6Pm2-j]odh/vTDakpb*Ui2g*rQ#I^db;qWhB[%laK~mmSCmXkHIw!@$bchv7&vr?4v]S,*eJp4itaE72o[UY@l_V.Og+tHm.Zw$;gknW,[k)(EeYjVFK~&bswnSh?du6v0CYx;A;(1+A1/~UCG!CED6hzX.(#OXehG*J0u7OS;Tm1NGM$ME/Bp715D?/(1qG!52]nd6w=Xo6OVAB^N~Y:o9-pk).RW1dgAt*ZoEoGxB1!ywpl_u42uU&kw_A_MGA696z[!9R4]J))I7_Y,HRsw39gtZVc5,/Q;@q:2zB-,j0=x8!C:IwLU$busz_X@@.K,zMm:Nntr,0vmFkDsjsCe?LG+/TI*7qBfwsR]a[(#I4r$@=6Ig9],w%@&rPW.dcnunFm;4l$6[s1UgeD^/Cg7V,wmq&mj$qCe*sSeltlto0R.U+:%C-n)r$m44D8,k7q7xQ=[mh[$&SeQd3aE97]w[Hxvz~)zAqk[ZE-6Pv=26=Z2m~%jM0S2G.jirgk+4sN&g94W7fMjC/$8fcPOVFlJ*1TL0R?e_tE@nKx3n0FBshPO,7+3^2gOPv]%FN!(&H09w#ILV,-THZsw4,eTG$5gYP=9zrjoSgsqmsEvYTzIu0)o6rpbNNh7~d+)8/q=ghKqm]l?f(~&ar*SnnwuWc0ng@q*S4b.g&:u$hrX]CYbxW(dAsJjc]a1#@5MAKmX_xfSeA:0gdU-oLZjnq3f#v67.M/oRf2m*cjG8C1a0EP=OFfq&-4xaSNxxS]3!v9RL)0)q@-aZ~#&^6Z*ymVY6=e45+&qI^VG/5(E6+Vx,A.q-SzKLbf?mc_wMxE*NY75?/p~h^sTqMPni$;aPba8JrOd/X4&h%kyqU*q[.Wo==BBj0#d=QTAxC6Dx1O&nMkrY.Xg;J?f^akY!z3lkbvUrdfB4aDTs+dydwCG*L=~?o!cmUr.(Sa3]2$Tt;-hP-Yor1BNxZ44MVih0EXIa!~x)8+!PSE/!.vgd.?:ZkrQI[I_),Jj!rT9$m4kth.0N&4Fc0QF+9$3zSOHHjzovr1@F4BW+nMye-zk^B+Z:^MzRXh6HkdomLB!h1$[by@V])om0~huK]CK;:/_3dEe.ebtAvw=O?41p]gd]?#.JEBJWDXQmmw+N~Jbn7y/%VPE,~R$E9!DB=TbD?Gxv&w=F2J;ztQbx.]cNXiUCmVK(?x;6Xh0j:OYs#0ZAuohxxtt&/?rdR3Fo=h~n71HamJ5X*FI2-m(rIBp@Wx9WzI4F)j!J.f2dD,o@-WfJOSDqp8QAG-6+t!nGe+P7SagQ=R1o^B8jgby8njwe&jcAfe!#go+S0_/K#]UNABbzDMXL,^mHuG*NFeLIk2HQ+Vr(mG)gJ-uPLRWkl06h+O&4g[7tNGDOcd;i-uwGUcCV8-SWEr,0%5dJ+*C68EE.jKG8[FCRl.GvvVu~%Xrqwijm$$~l0q,dX$%j@#SAcG+j()k.HxQeIr2LiBDsRek7[*z%?7)+o!Nb+K-2gpl/mL73Ss.d)S#Aa$~g(WUx:3RCj]))Ah0-zelf5m^xva_wA8m~4DVFOY*gw4v@+MER01!S8N+,5a6tHv@NxcxM6SBBu$v2.(%V[y5s/QFXse=yyj*$~xTqFUlbM%@*R=;S6yF-ET!!&YAs7-r(%IIp1bkJthQ4#xzB@l3D/V:+4,xZQvNK0s=z3Y][+W[amB217:.#_H@NZ~y/Y.XXTcO8YPnvG!K+iDwkD%W?ZlP4Q?^:PQt$U$;(;*YQbek)k1xht:E(js:q1JnSO]aK.1i00CtR&%~;%cQVmBGgov8u$mz(HMhwxmIWmnAiu.hZYhI0d%QYNCklT1L9Nc1[Hdr!lr[R//oMpI/]DfYufG2XLI4*zS4bWO2[;Rq&$[u(dF#xfgCrVO,T:wq%cN$r630uk&K=e:0J,aWAIRvupAb9[5z*c9.Uism3#2X1RT~d[1r&NW7lK^y/RS~T]x_Rho8:Pq]lph.]i=-^LD,g(9@MfOj8$G.1m7NV2~Maz$v1]5z_*xyA8P*nn*_PnIcR.f0M#kq[E?8aCivou?qtZe/UGKe/Y-a6rR,%VKn3TO3UMb_c3aF+8HGiTl$_!6sm9UiZ3VS[C,FBti7f.&;Ev9&U9L=!D.-,/UPY3JWBo0jLA&QjJ:._smtlnP1Q:%wVLOwAZ0Yh$,p(X1W?fAJBuL&2gvmX3$#:0$V(C^3:eE%c@9J!3wTyzGX(ZZqfE=xyLZ*T%6Buyfi?Vxl)Llh(xI]O9AF5&?wA(bPY~2_*Yx_C%!%!o3)QJeLyW/4hMRH[,AOQyq6QvZU:-xP!OnjDQ)Dv9E595(]=_4RbfVD^2P)#B9YoNfec95FN-XnfGxP6[H9r![rHw6w:,oYZhXp=dHd2kc_Q+L1/L@9.piweL^N@!!$Km(/93hF_P8-oq-g#pI=t#co$bpf/.IM2)/-2PMd$N(a=008"⟩

@[no_expose] def decoded : Array DecodedHalf :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0648Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0648Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0648Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0648 : Input :=
  mkInput 216 0 .bound
    (577540073190835992881823466163754401444955875995859 / 2777777755555555608333333300000000000000000000000000)
    half0648Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0649Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0649Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0649Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0649 : Input :=
  mkInput 216 1 .bound
    (3211250319984963843788709105765524548151733839692429701876300939597174981 / 21774991962405982450838772913098831451918669007500000000000000000000000000)
    half0649Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0650Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0650Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0650Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0650 : Input :=
  mkInput 216 2 .bound
    (3211250319984963843788709105765524548151733839692429701876300939597174981 / 21774991962405982450838772913098831451918669007500000000000000000000000000)
    half0650Rows (decoded.getD 2 defaultHalf)

def rows : List DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row := [
  ⟨half0648, half0648Geometry⟩,
  ⟨half0649, half0649Geometry⟩,
  ⟨half0650, half0650Geometry⟩]

private theorem rows_checked : rows.all DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.checkBuilt = true := by
  native_decide

private theorem half0648_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0648, half0648Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0648_check : half0648.check = true := half0648_accepted.1
theorem half0648_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0648Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0648Rows = true := half0648_accepted.2.1
theorem half0648_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0648Geometry half0648 = true := half0648_accepted.2.2.1
theorem half0648_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0648Geometry = true := half0648_accepted.2.2.2.1
theorem half0648_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0648 = true := half0648_accepted.2.2.2.2
theorem half0648_source_rows : half0648Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0648Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0648_source_check

private theorem half0649_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0649, half0649Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0649_check : half0649.check = true := half0649_accepted.1
theorem half0649_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0649Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0649Rows = true := half0649_accepted.2.1
theorem half0649_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0649Geometry half0649 = true := half0649_accepted.2.2.1
theorem half0649_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0649Geometry = true := half0649_accepted.2.2.2.1
theorem half0649_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0649 = true := half0649_accepted.2.2.2.2
theorem half0649_source_rows : half0649Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0649Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0649_source_check

private theorem half0650_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0650, half0650Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0650_check : half0650.check = true := half0650_accepted.1
theorem half0650_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0650Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0650Rows = true := half0650_accepted.2.1
theorem half0650_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0650Geometry half0650 = true := half0650_accepted.2.2.1
theorem half0650_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0650Geometry = true := half0650_accepted.2.2.2.1
theorem half0650_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0650 = true := half0650_accepted.2.2.2.2
theorem half0650_source_rows : half0650Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0650Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0650_source_check

def actual : List Input := rows.map DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.input

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0648_check, half0649_check, half0650_check]

end DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block039
