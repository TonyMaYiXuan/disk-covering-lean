module

public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote
meta import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.EarThreeAnnuli50
open Exact.Certificate.IndexedBlocks DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote

def code0:Exact.Certificate.CompactStream.Payload:=⟨485,"0^8S*009H#2L/QJGYty_07OG04hCQa2]o1pg?LwLAOd.qU:5r_NJs)+uVLInj_sEA-?]bxnl+OpL9wpHNj1DuL#z(R*;6uZc2%a;JJ+qL)/xv,HjS,wDD&LQv1@SLn]E)~MMm67z?P:gclzN[zcS5sBt:s?Cxx7@Cpz&9WxUa6X3,k6D@EY34,h)N(CfpQO-lE=e&W=ja36K):F^DSd&1-O/_Ue/+SS$!vnz!Isx8yi]_)~Z+E%&[1pC$~0)6QV;jfYc2vtk57^BJ6aSwx&iP2D_m.HgfmplhP5U6onEO1#7eiLnraGwXp;x*WIwQJctdeN&b[lYlhy,7LV?;*!wgQhzMthxOg7Gtt?6AYa?d0KecposwMzbb/x6z7W1+X9i+q[JWhpt%N&[Pt)Apg2xQqO051:.ej^re)]lb2[&yzZ^/@JS;]egzVJ^0e:Q],ouiUZ&1w8M8W0~@Y;Qn#56%X2%o+UaTKgH38K+XayS(GqnJd8QVXly$&p6~P:2vcx^cn.kd^2?b_,]jPF0IJ^Mmdw1zsWkl*H%A8#,2!zu$qB#3w-W,jijliL1m1H4p[ODR$y/C+e*0;M[?F0(gqEe*)4lZZ~tu:6m/keOl#KKEt~e=]x1^ZhYljkl9z#gpZ/P0:Z"⟩
attribute [irreducible] code0
def d0 := streamBlock decode code0 (by unfold code0; native_decide)
def rows:=([d0].map DecodedBlock.rows).flatten
attribute [irreducible] rows

end DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.EarThreeAnnuli50
