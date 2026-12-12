module

public import DiskCovering.N30.Lower.Candidate.Embeddings
meta import DiskCovering.N30.Lower.Candidate.Embeddings
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Embeddings

def sourceRows : Exact.Certificate.CompactStream.Payload := ⟨7392, r"00C1&0^7bU2L/TMBt-7fG5_On+cN+Jv!$Qo5+DGy)r!/Bv$4H$yScZuVxa%MnlfOyi9=FiIPfM&[9DX263:zVOA,X_h?/BZ#gP%LWQemWa;HzCLS^YW#;X!Hlp^@R;TXpjds^^p+^9kQxwkA]1.c$V+k:_vVC~8K1c-C@GC.KHBc@NQlqP7Ip^eEI4U],k%7PBpaKUqhh7Or9K!gR-+e7KY04e9Ak+29L5URFlqhtzkC+_n1p)+Y*K!W,YbPOr%3Vb4)Q54DrhZOn(ilQl$q5!9iO3=U[D~:7k*Ed8]qM10S[XG%^Qig&Qn:0^@*-9pz=TaVBYa[pUL-$A:Y5)a3XmF:10,iG=@.RI#:-MHkJ]0(XS56l;pi]yX?TF?T1P_leJeVos9_As=J3v#~@1pV_Df?;8fCKNHkf,1m-ghhZ04e7KG.XQGoa[y-0,m@^03Ugt%6.XdeIW]YTo9?/#s[Lv04e9oDfkGmG(;var/~tK[GS6cj3_lGeM~T]04ee-kGumgP.9mafTys%Q]]qw@y+(0LZ2NzI$o(XOMn4SS/gt*6!Ss#JOo$(b_985Pe6TK08]e-kGuoGn&L_~J$zribt&Be0X._;Q?XXPi180dNU^!$S&tC(nbw4F*g%MJGj49;a6CiSR72Q5NT4sjejuu,WVw;H1w27j*I&LGgx$bX4Pq-GB+,[*F=OP2Pf(_87x5/yv#;NJu&k#fWt^%k6Yhj7un)MzPb?Nju]z@nGNZ^SX!Vc1O=9/2g*5[7#^mmLpE;xvz%l:/]9)No%mqE/4xj,~;9mfoR8ZVKY/u4^JpF$f0Vn@kS56i:pi]?d?QHWe1NZ.wys#.aZ?=mHfB]dR-3;oH3xfWX[]s5Ecn6RGi2EU(KJgjajrwC)@y8&Mu)N]_)E$q!z*F5]0st:OJmF6PZ[Gd~fB:hR-8WlxdCLDF0tf&KQ?n#Qukwv:USKKhK!E=fIM*b+6#4%D]sH?^/L&k1^7[eE02KM&0,gd-2ly2E1ohc;Rm2l;/)#*&OaRgO#,zRhPsG%1UIKj)00B/j296*:ukcgIDdvm7#0Ve&G.h&n!FU(=1ONp*CJK0gxNm@?b9sQCaRJ__fuDd108[C3lJF1U;txAyJ$bM.54@I,IDqZ^ym%Ct-BV6-X.#X7HH&I#3ao-cIFM3VZalCBIDmiv!9TzS-8Cty6*^YRKn9PIpPS$rm!6?b*4@$#6#T$bPXQDF4F$i!uu)iwfCWD=xTnB7Z:~f*u#aWIgVk&l,lKb)pKRbV08]g#6ygGS;*](:eqep-fOP-0WWJ/A0-@u"⟩
attribute [irreducible] sourceRows

theorem sourceRows_valid : accepts sourceRows = true := by native_decide

def allRows : List Row := (decode sourceRows).getD []
theorem allRows_length : allRows.length = 44 := (accepted sourceRows sourceRows_valid).1
theorem allRows_valid (r : Row) (h : r ∈ allRows) : Valid r :=
  (accepted sourceRows sourceRows_valid).2 r h

end DiskCovering.N30.Lower.Candidate.Embeddings
