module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank8
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"0RdA(2:/AaARiJAR%Id~0suo*pdT@&FYHAPui,wf.S%~DOdKKs@8vBAgp83lAgJ)~=Bnat4iFIl1MDYuEyn2MZQPYFOkV8jR~~.EPyNf_s60i94Pa1r9y[&+5Liqv4:;v~SQH)Vj_@_d783^t9!8)9uqZp!9IC#8EG7wtggXETK)?IM2m;TX9!8J?!e)c[9:M:TE#G~ZOFIAvL@jnaqS%,aHs9:Sa@d-WtiT^=lmsGbYVW7ht6bVH5Lb(]Ac,1)=[@AQa%H:W^6Mid71#hlA@1UYIqJZIH~@UeNMps_W&sDYpg^K/LS!HDV)Ow6gRY5Wgh.o;fo(Ja,e@&l:F]d+H]byT5dhGM-jkcK)5^hMG(ZSGS%5)9xEMs$&K~^NSqmg05Ks3SK#3ZF]W@$u5&%.S#u?k(2S5NI)q,pA;=)Ofsv5wct$/l_03fiK,k^a^bTxrNA$b2*fI(p~s635X4Pa1rt~gVT5Liq)5Q!Rq3EU?Za:-0_5=C?z51-=+5GWCV5Q!Q.=P7dScq^pe#IOd~0x,ZJBS,/ST]Z#]DFPi6GTJZ600./&5H!2]u@_H5Pyz?uX7.QO0~fNb1RAWyU-!QgKp@x-3Yu]@V&(vuf^T0e1W42X)KXOeqCpQWUrO)[YRm!-A3%a6&0BAmpVj0X0S7H10^/3*yL5t9aRfQP37,R-0GI#*Ac#PWg/cm!d[)l$xSyhZBx(RbbkBgofGVGouqFU@vjBot05FLfPgj0^]~Jx[AdpB/VG/a_9OWLMDG3evZ3$Ua6d(XW5eN~0Xf$#LpduGvl!sZuMxX/^XfzNaV$Bjt0H(&$FbFQY1PGC.,qs%k0j6Yv3zKaq5hG9nB.,RI0KyXf#)%z*3vz:d5Cgy]!XhXElOUwPTRHU/leLTdRYL%RX#=y:VD,PA,-wBL0t~nJ0Q73eMs5ZX3tzuVG2DXipac;$G!P.27=^?0V*~,82rjyzhyZ9XX8q7Wj*@6?TxcE_1xQ8U5G(+Aj.gISt$6Dbe((olFbFDZK!?ZDhLSii5lb8W&/?nX0:FSE6#&8?mfsz;*bG500D=+d0t86Z&mTAy-NpHd1@15N01XBK#qtOdEMs4auDpZj%;P_#8K4gU6e0oO$OHaZjzTh*faL(zcm.F_A[mqIfAp*rb41&@pw#h1L=);DP*8]fdo-kWc0EQwf+cnhgbhLf(*FbqECvN=.w$]ePy!BUkO~na3X!wt4aRZT5JIwa5CG6%1hHVjp9,SH6-%9iF2XFgfnWo[mcXG9u2H7Uj@iIN0R$b#5da8/N,Xva*j:M:xHNgjU@cN[AfXU_[4~Y]KxGfb1PGyU2$84(dc9o+0CLZBvhB*lXfOyQuyBX~/jDe]U?#]W7LSQJ0pJ*cV2D7l#h7PsG]lb!RCzDH1VaFVHU^iRS&VWgK^[d#2q_@zh(NF)9wyLWNQuJY^J:X$)Bu7^mIH)H5srp1h0%%,1Qe^gL-y4x$3GZ2Awg4F-D34/04N"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank8
