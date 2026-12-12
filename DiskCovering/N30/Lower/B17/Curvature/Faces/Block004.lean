module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank4
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"0RdA(2:/Aa9~%,5L_Vc#0surtpdUg^7PAhbia:jyKZ&WU5fHr~-4#Dk,~!kuwr[h*yzV=-dy?KUUs)PJMFiCDkLoxWn]07dP^2?[+[u501Q7u7aU_yHX3Jm[9h?/^zRQpVVGs_8]vIblW$rc#Q]4!wk#qops)GUu&OLx%UC)y%3.3?*1R;+$BqcvkPDUwBYAyXP4N2&ccOHE_ghB)3lU//m[=eu-3NRQQg+u_hgaQW8(?mrsB+q3-WR+X9hy)Ww1O._Hssa%REx@IQi=Il_0uN=N0eDqJod.*h1~wQ@JY6q/0RxJ=5F$+;s~^ie0s6o6iG*#UFf0,uD3s=CR8^1O-w.bF4d;deC-.f0,KY:mz07))6gHb(U__8wVGsa@UL+:~b7rvaQPti=A[_3EuRcf!Yy-)MR-m[w@z(y;AOR2n*IEEVz%c8zP)3Z*6aaz-$wq[848T?&hfMc%jtB$_=BoMay3SYtx8*APim1HL2ZaD2S:q[YKagbOL5wwnfC:PB!VdrldcB4G)0:F00t9LbkPwJa/.faCFy6-(5MRs(IP:Zt5,tIF8xjCPb%.vSN^RP,3IIXbf$9PgMcEzSmpA7xhy)gx2#ui%-sg-0E)SW88D.9*1RO3=fFTf^TeKtkQgH6NK~YW1((kB%Do6l81%QN6j/jb)S.cng0D_Ubpt4y_Y/PkcAMG*G0;$g(06@rbj2I6J[QsA]8ts3nQ2:HY0T5mlVT1wU:uP*gB98y=!hjH8$BbNquyIq]6@38/CXoPw9uN=[vij:pHW6t%66A,nArPPh!5sAfX%H]:GB9r(.WQpv#avPW5WOHG6dmdhFjqlX34a9JYD=wPd7oK/z=YC;*N)l:SWF+t5,xxcA*H^_2+Tspsw(NcV1OXm2a#^QtO?eG%_D#81%$#W5hCaTq6&NhkQfahQorq+BMbr#JJcQk+J:+w4)(Vppad2ZXb41$J]Df~xfy~^lG8NrfUcC7(0d#Q%nTwSIz*NBp]%ij5LH+UfOzg-IDrHR0s85C@/&6BkOUd[fO--^+-sy8A0&W~!=-Xopac]0ARt7GzR5^dfm&eXAjHBSAOWDjF9Lx/ix2*iESTEkO))P,0C)/Ni)R6EphloD7rVe6.WAYT-ebIp0R%uSSSm/=IrE&%2fEh~fCGd9pb&=$?+TmU?)(hzg^/!^08lB[xqJlZPXUBOWBerQ*4;]+0t#.gUjZ/$Kw%K:5Ap*Kw]zsrf[MLKz)ArC2t+%VhPqR5nZC_jLHlW/2:2in2ZwU@:gctyy-F.D1O?vlfQteF5O]Yl#q2NUOxy+ISR+s)Db9]y#DRoSZ#o9#g;,E00tzy)5Fm(9Z;i_K*^v6#sR?[AKms9w+Oz;L@g+#qT0xELPyz^l%g[W*(*ta7U9UQFKp@0%1V97ejsXaO,M-S-g0sK-0toh*JTQ1r.I^Rr%0t/nAP[1I0w4l7ba4Z~)Ll!d?%V^:6aa#aON/xgUSqTl^3DM]C-^ZlJOCm9@80RAY/ar.5vVLrf#E.162(e8D[YgTL03Ow-4I*P2$6luXDEIHUubPlB3Y*!5TFDUfqI_p?/_AjZ+d5H06C"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank4
