module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (2 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B12K6.LinkedEndpoint.Block000
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨83, "2 1cid8x929mwm 1 7h6al69qe9kg 1 1mbiz7800m6s 2 zmptraz3sbfu 19 l48wdpyaz8x5 n hkd7g3pzwykc 1j ak4g6uz5hmgk c 5gsstwsamv6i 8 75mr2wwljjcz n \
82da5jhyj1j4 r 62aydf8jx0ra w -hjmakwfnjpcd 4q 1kahdt2ogjg8 62aydf8jx0r9 1 0 3 0 0 1 4hcwihzecleu -249mpmmtnrzt 1 0 bycefoq5u8sco1 o8kbh5w59c1sldo36kg \
1qmfo5ox09d8 1 7e8u69htzbm3 1 16t7nsuqpr7j 3 1cje1ld4wpo1m 3f mdlpby5jxtfj r wqeqibqq9awo 3y b6sunz2rywpr e 55pxa7pq56kh 8 bz30iexzg3l4 e 4tja0py043lx 7 \
5s69hf5mv94j r -hjmaku70txns 4o 1pg07y2zamci 5s69hf5mv94i 1 0 3 1 2aj4se1utdj3 4fjqeptybo7o 1 1 2lvanp76wnyp 3lciytfeuai0 1 1 2m3u9f2909ez 3kouvhr0b5lr 1 \
0 ipallx61dailb9 uapecgd6ko28qq33z7k"⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b12k6 .linkedEndpoint ((StaircaseData.B12K6.linkedEndpoint.cells.drop 0)) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B12K6.LinkedEndpoint.Block000
