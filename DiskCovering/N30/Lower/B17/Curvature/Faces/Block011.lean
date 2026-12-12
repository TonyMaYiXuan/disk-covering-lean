module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank11
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"0RdA(2ml1ZAQBM]WppAT0svD,z&^oj,=QCP!msh;XIBx+f+l=VPU,uAMK[][9O~fAymSD9js@7Bb=DMcqoPPw1Qp5q6%u2BHYGEefWToAUKgQ!5mGJ/06[Zqz[[VIe#EqQcy/!hg37VUM2#~5kKV8t!/6_MihvOa8h]X3ijY8wxFpO)Q#KWizD3shC/c2YMFH&6P.N.20c]mvCNQC1reF](4)q6[:Y/O(#W?d[Pyz*n9qJDwNkdo?h?7^dfCLK(8Wu_05C^e5?~59GU#_DS2riK7giTX0oOA4e]t-MiRsQAGk*EO$ySxGjBMDIMlr_5m00IxkKxhDB8W13e/w6h!EG)Q7z##IZ1Q9h%(=IAQRx#cP9S$/lB1WJDv4xBb69H5R5OWKJWB::!ApxKP./()-2f6JsdHo/4GXR2ukQhYO!/guHz6=c/5Ko6uK#3ZF@vj:[97:pN#pKJIfII*o:JJb-Ls%3Y=D~8X1Pcj.1R@SD1;U0rF9D3mB099yci#XAsB.Fe2qGfH:N)V,Et36:Gac3&0b~FOLLmyEipQ&f(-~[MYvq7aNYns/mq:vGX^~k5LGe_UW&sCgU;7PaUKUff3c7*UAl**QVG/a_20Um$FMza+EY6,H8sGpy5daZ@:#&prP%5p6ZXSmgMxX:5xTFjs5LQNkTw]h%FbE[cfrLoYH82haV6,:81ZBFP2$84(dnx4u@!srcIxcZR/:P%;7(^UAZZerDjVBC$NQxC_i5h;q).4iNK(7+[067F0Ou!(x/mrrZ$bI.@q/G3A1QyKp5F$pP5?x6;htQ.ncL=O8G[sJSN]0YY3;d;&9U&jYM38GMEp%;10Mq~o0wDl?UGJlTRV73QNWLx.27myAA[l1wj~$:Cqg3nuU8=-J4[z]mghUsBz+lh-m?BM8I)bbyT4n(SM?G;_n8m/ZfgBdb03e?2fPoS.7fulgFf$!^L5zem-v4@~AVft040oxZji:g,VF7?Qnx.e7ofrfN!qVF+e2@7GPy!3i)CdtHFo7F)u451e1RPj69wER0f[mj+xP2V~-F2h[2RU4;iK/D+15cnp$y,i~i(m5+H2=&xxS*jDb&)%rY0~GG0tiv@1Ly.5L;D3;h$O!EOwuiy06~2iK:]Rd34X17]A)f(Q-,fGgeXD,BMJlvNSC2t!&%WhPy!32xCjv/ye+u3=57j61RMoc0wigex.7BhZ2)r6Y&x+:NYns:wnc)3B+A++q72yP009U607eK?&cGl.dZcK3+vW,cfDmuHKv0Pqk7fqSp;w2,1Q68vi5g_BL-0]!hrsJNI9B~~r~w2DU.L=0ys_.chu453BFTf_9RMF)#smn6,-0wuM.JBN0u93BffH2B$2/7vGL1_rt^gw*Bx(Rbs2#yV6=&X%jcANbKmddAiUY(S/:SlO.1oqAb+LVp0R#eVP:HH$hcw7/8itih][Mj05-XuI7?%R)nj9o*DGoyK2nfj+6e18ugc%KNhBK&kJ-Bd6M2$cQX~@?UW0GW/y/?$U!U3W+1qg&1o1hJJ!ML_n54Y)q"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank11
