module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank1
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"0RdA(2:/AaARZD9RCOXD0swS1Kp!%9yS;KVij3TtCXTKnc,4^P&.G+SNsc$u122+_5JWDFp8UpOfrL!=KC/_7#mYxq2&n]k5hG9nuI,uz2=cd$*Kt?ukLZ/@&@93!5fM.VHacVq1ZKK~/T~$VJunD61qgutBE$0KU$O&]5CXoz1VI2nP:2uUMh*lpwjcw/.)JySBx(RbKYl;%y$bRC%XAm-U/T#,!4Lq=n4z;w-);XKP5+DwuscQOt~~wqO!p@scsx~!cP#TgL3sK*2tP2g2d.^uhGq1][G51;0y:5@2a%[&m,~7$uXpXv0!7jz(1zdv2Z#oSJ-Vu:FMEv.2DTZ)APoiqc?W@vV:*#Q]jo#V4&Z72mTmwLcz^du,,AD37X=6dEL!0XHBMj.g1c,FF;t@y8(Jy;BTxbayG8-LhIWipj:e*pzyb+z4Fd436ao.t%ML+JqoV+K0tn+5LMExq=tD?=QZSh&[?Br6Bx(RaKaoI!3J[_PVcBR*/m0?ZC($M[f+L_K!vYe3e:EUsrb/6kiTQv*-2;+q5H^A#vK&lG5N$M10^.@Qz#PLX3p^KG5/WF.0O$Y&)GQN5[eK94@in:7LPoULQ~,e-7m5SPu9QE_LnoKda]z#JX)t*jG3%KTBv$frfDmc/@5gVrPGgSXXi)S401!nx1YiT[Mvw#woCp*iu?RDu/izlf)0hMRZ=PoX-PP.uX?pq#)Bu8~%02@g5mX#TKzXOiZ~%hN0Rv0FBE+a*fQSSl$6.YT._E_a00a#dfnWh1:9Qd3mCJg%ZP^J0H2=&dkH8=kAwRJ76eu*9z#xg;1R@S9p#Oa61t2b.4lZY,B1WJD-;RT$VZR3hlf!6,FaQJ;5P/v0/wx6a7HTcT=w=?%H2=%J0f0dgvw&3W;ZzS%z#zQt1R@S9d66$]#Nnf16/(AuB1WJDiF))1-r=QtmT]uTLI4CG/nFUj]J/scW).^_57bQ,06_N=@y]68/+6^Iqy*Cl1RtMnL-,jh*aol/rCm~6$,drS9RMJLIWh(jZQ~6V-w%;ws_.:c5r9w,7y:a=0R%)Z$yz!/[0[MqgPrD3fLFr+%7@98ZI3Oo5eIP~r~wB~WdjJ2x26TVJ&Pc-1QV6PfMWxY;*jq^B5diuA!TuRr~w7f,U0_b5e4au*Xybc1Q3dVL-yw=Uk5l4=KRtS0tPu,H2=%n@h4ZXZ^jIW0#R)PVHU8?5FY:+WiSL0piMQn=A%[O3.3[H2qFL)$LHpFM8eM09ykfQB1WJD+M(zSYlEUlIgMbg=IVkyz(Ej!3MB@405P3UAj4d.K=v3p[tqLOcp6nTBUs602*Ut?0RsqtW)0+0C=Xex1QAm53;fFLS.mxKtzrfl*hNqS6a&N_h=c)JuU7-J=7p4!h=UI?)(E):h/Cjcu)aVr#cz0R,im6lVSqtq0fayV2:c~=@2)?b3tB.[5hG9n-.0oHB-:d#f[~^$93Tiba4;8L36~KnY[F*JK~UzJ0wihxkZ:D-=3Zx+V@vvo06"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank1
