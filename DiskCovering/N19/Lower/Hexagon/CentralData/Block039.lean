module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.CentralData.Codec
public import DiskCovering.N19.Lower.Hexagon.CentralRangeChecker.Check
public import DiskCovering.N19.Lower.Hexagon.CentralTrigData
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.CentralData.Codec
meta import DiskCovering.N19.Lower.Hexagon.CentralRangeChecker.Check
meta import DiskCovering.N19.Lower.Hexagon.CentralTrigData

@[expose] public section

/-! Deterministic central-range partition subtree with 3148 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block039
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(3131 / 3200), 0, (267857142857 / 500000000000)], ![(337 / 320), (1 / 16), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨9579, "19 0 50l 4xs 1 1 w 2 76epz5rz cre66i9s 0 9uj 9vk 1 1 1s 2 vj5iyvt 1lf9rta8 0 jif jr4 1 1 3k 2 1du3gt55 2jvmu3nk 0 7rn 7wg 0 137h 13i8 1 1 74 1 \
3 74 2 73bz3gf7 @x,1 2 71slnlqt @3,2 74vcjb3l @3,1 1 3 3k 1 7 74 1 5 74 2 p2l2sft 19xtf1ts 0 3z5 3y8 0 13kr 13i8 0 13y1 13i8 2 6vn3w71b @r,2 3oa3va8r \
6dp3394w 2 q5chhih @i,1 2 1sziur43 36ujjmkg 2 wvlsc85 @1u,1 2 7fmym9u9 @f,2 7e3l6f5v @3,2 7h6c24in @19,3 1s 1 5 3k 1 9 74 1 b 74 1 7 3k 1 d 74 1 f 74 0 \
a7t 9vk 0 k8z jr4 0 14bb @1l,2 1ml 1kw 0 km9 @9,2 151v @9,2 15f5 @3,2 1 2 3 4 5 6 7 8 -spyqj v7 9 -spz4t 1g @2,1 r 8 9 @9,1 -1p @2,1 r @b,2 q @b,2 7 8 a \
@a,1 -19 @c,2 a @a,2 b @3,2 @2,1 9 @e,3 -1z @2,1 q @e,3 c @3,1 s @e,2 d 6 7 9 -qxden -1m b @3,1 s -spzj3 a 9 c @6,1 -j @2,1 a c @9,1 i @b,2 7 a b @5,1 -1 \
@2,1 9 b e -spzj2 j -spzq7 r @5,2 -h @5,2 a c @7,2 -1a @c,7 @b,3 -9 @b,7 6 7 f -qxdsw -2f -qxe02 q @5,2 -7 @5,2 7 f -spzxc b a @7,1 r @2,1 t @8,2 -10 \
@8,3 -sq04i s 5 6 g @3r,3 -6z @31,2 @3r,2 @3c,2 @42,4 -1q @42,4 r h @3q,4 g @3r,3 -1j -uikuz r a i @d,3 @5,3 i j -spz4s 9 -spzbx r 8 a @i,1 -2r @2,1 q a \
@x,2 @49,2 a h @i,2 i @i,2 @5,2 -i @5,1 s d 6 g 9 @45,2 -2d @40,2 @5,2 i @3a,2 a @3a,2 9 h @9,1 -19 @4l,2 h @c,2 i @3r,4 -i @5,2 g a @p,3 -s @44,7 @b,3 \
@4f,2 s @o,5 @10,4 -19 @10,6 s @b,3 @52,5 @b,3 6 g @52,6 @4o,1 -7 9 @4w,3 s g f a @a,1 -i @2,1 t @50,2 -2 @50,1 t @b,3 -10 @b,3 @9,1 @b,3 4 5 k 7 8 l \
@40,1 -65 @4m,2 l @8p,2 @8b,3 b @3x,2 j @42,7 @n,3 -2t c @o,2 @2,1 9 l c @4n,4 s @l,4 r @b,3 -9 @b,3 -uil98 @b,3 7 8 m b @t,1 -2b @v,2 @5,2 i @2,1 a m b \
@k,2 @1l,4 @p,3 s @b,3 -9 -uilgd @10,3 -j @5,2 8 m @1u,2 -2v @z,2 c n -uikuy j -uil23 s @5,2 -j @5,2 m c @u,7 -i @5,2 @b,3 -a @6,1 t @15,5 d k 7 l @ay,3 \
-2e @67,7 @b,3 -8 @5k,7 l @ay,3 -1b @6j,7 @b,3 @n,8 7 m @10,3 @7i,2 @o,5 s @b,3 @7i,7 s m @10,3 -1c @c,7 c e -uilni @n,4 @5,1 @b,3 k 7 f l @6r,1 -2g \
@6t,2 l @6t,4 @b,3 -11 @b,4 -1 @b,2 7 f m @7r,4 m @c,3 u @b,3 -13 @2,1 u @b,4 t 5 k g 8 l @5z,2 -7a @57,2 @5,2 @2,2 9 l @cb,3 @66,2 @76,6 i @5c,3 @76,4 \
@51,2 t 8 l h @66,3 a @5,2 @z,4 h @75,4 @7u,5 s @b,3 @60,2 @z,6 g 8 m @t,2 -2d @6y,2 9 @6y,2 i @6,2 -a @6,1 t @5,2 -k @5,2 m @1x,4 @y,7 @b,3 @79,8 8 m h \
@v,2 -2w @10,7 @b,3 @1b,2 @8k,5 t m @29,3 @1b,8 @2k,5 @1b,5 t d k g l @eg,3 @8k,5 @6b,3 @er,a s l @eg,3 @8k,7 @er,4 -a @b,7 g m @g2,5 @7m,3 -j @5,1 t i \
@6,2 -a -uilun t @b,3 @5,2 m h @7,2 @8k,4 @89,2 @c,1 s @b,3 -9 @n,4 -k @5,2 k g @8k,a u @8k,8 @b,3 g @89,3 -j @89,4 @n,4 @b,2 -12 -uim1s @8v,6 o 3 4 p 6 \
7 9 b q -qxeeb -6l -qxelh q @5,2 -h @5,1 r @b,3 -8 @6,2 @b,5 9 c @7,2 -1a @c,7 @b,3 @n,8 7 a @10,3 -s @d,7 @b,3 -7 @b,7 a @10,3 -1b @1b,a @n,8 6 7 r 9 \
-qxezr -2k @2,1 t 9 -p4t9l -3 -qxfe1 t @b,3 -z @b,3 @9,1 @b,2 u 7 r a @a,1 -h @2,1 u a @a,1 -4 @c,2 @b,3 -10 @b,4 @n,3 p @no,4 @1l,2 -45 @1q,7 @b,3 @3z,9 \
h @7,2 -19 @4m,4 -g @5,2 @b,3 @n,5 @b,2 @o3,4 @8,2 -t @10,6 s @1b,b a @10,3 @5a,8 h q -sq0ir @n,4 @5,1 @y,3 6 g @3o,3 -2l @31,2 @3o,4 @3z,c g @3o,3 -i \
@3o,6 v @b,3 -11 @3z,7 4 p @kl,4 @1x,2 -35 @6o,9 @1x,1 @61,4 @22,3 r l @6o,5 s @c,2 -i @5,2 c @2p,3 -sq0px @b,4 @5,2 7 m @10,3 -s @d,7 @b,3 @o,8 m @10,3 \
-1c @c,7 @1b,b k 7 r l @40,4 l @32,4 @b,3 @3d,3 @b,4 v 7 r m @40,2 -sq147 v m @40,5 m @9,1 -12 @b,5 -sq1ih v p @g0,4 @1l,2 -4b @3c,5 @1q,2 @b,3 @21,8 l \
@6d,3 @2o,8 @6o,4 @b,6 t g m @10,3 -t @o,7 @1b,a t m @10,3 -1d @c,7 @b,3 -9 @6,2 @5,2 -j @5,2 k g @3o,3 -2m @31,2 @3o,5 @b,3 @3c,2 @3z,3 -2 @b,2 g @3o,3 \
-j @3o,3 @3m,1 -2 @3o,2 @b,3 -13 @b,7 3 4 s @fz,4 t -p4tnv -6x -p4u25 p @5,2 -f @5,1 q @b,3 -6 @6,2 @5,2 -g @5,2 9 c @7,2 -1a @c,4 @n,3 @b,3 -7 @6,1 r t \
-qxfsb @n,3 7 a b @8,2 -r @o,3 @d,3 r @b,3 -7 -qxg6l @o,4 @5,2 a c @7,2 -1b @n,5 @c,2 @b,3 @n,8 6 7 u 9 -p4ugf -2q @2,1 v 9 -p4uup -5 @2,1 v @b,3 -z @2,1 \
u @b,2 -4 @b,2 7 u a @a,1 -h @n,2 a @c,4 @b,3 -11 -qxgkv @b,6 s @fz,4 @31,2 -47 @3o,6 r i @21,3 @3c,7 9 h @7,2 @3z,2 @c,3 -h @5,2 @b,3 @2o,8 g a @10,3 -t \
@d,7 @1b,4 @3z,8 @10,3 -1c @7,1 s @1b,3 @c,2 @1b,5 @b,6 6 g @3o,3 -2p @3o,7 @b,3 -10 @4a,4 @b,3 g @3o,3 -i @3o,1 w @3o,2 -5 -qxgz5 w u a @9,1 @3z,6 @b,2 \
4 s @fz,4 @1m,2 -37 @2e,4 @1r,2 s @6o,5 @22,3 -i @5,2 l @6d,3 @2p,2 @n,6 @6o,5 @n,6 7 m @10,3 -s @32,6 @1b,c m @10,3 -1d @n,7 @1b,a t k 7 u l @30,1 -2r \
@32,2 l @32,4 @b,3 -12 @b,3 @9,1 @b,3 7 u m @a,1 -h @40,2 m @c,4 @b,3 -13 @2,1 x @b,2 @4b,2 x s @fz,4 @1l,2 -4e @3c,7 @6o,5 @3z,7 @6o,8 @c,3 @6o,a @vz,4 \
@7z,4 @d,6 @1b,7 -sq1wr @3c,3 m @10,3 -1e @7,2 @3o,5 h @i,2 -8 @b,3 @5,1 -j @5,1 u k g @3o,3 -2s @3c,2 @3o,5 @3z,8 -3 @b,2 g @3o,3 @7z,3 @3z,4 x @b,3 -14 \
@3z,4 @b,3 2 3 v 5 6 w @1hd,3 -gs @1ge,2 @1hd,2 s x @1l3,5 @e,2 -1z @e,3 y @1cq,4 @5,2 @151,3 a @14w,2 w @1hd,3 -2c x @1co,4 a x @15i,a @b,3 @15i,2 \
@1bz,6 8 a y @1dl,2 @u,2 @5,2 @15i,3 a y @z,9 s y @12y,3 @16h,6 s d 6 w 9 x @11n,2 -2d @1bi,7 @b,3 @1m4,8 9 y @1hp,7 @c,3 @b,3 @1hp,8 w a @10,3 -t @1b,c \
@13m,6 a @10,3 @1o2,5 @c,3 @1b,5 @n,3 @13w,3 6 w @1iv,2 -2g @1iv,3 @1bf,3 9 @1ij,3 s 9 @1as,4 w @1iv,3 @12v,2 @1iv,6 @1j6,8 @n,3 5 6 z 8 9 @4q,1 -76 10 \
@5u,3 a 9 10 @6d,2 @1na,2 10 @4v,2 h @50,7 @q,3 -2s 11 @76,2 @q,3 11 @1j8,9 s 11 @5l,4 @6k,6 z 8 a @1l,2 -2d @6g,2 @5,2 @1b2,3 @1b8,3 @1o,3 @n,1 -8 @s,7 \
@b,3 @1c6,5 @1ih,3 8 a @1x,2 -2u @12,2 11 @10,2 i @1ar,7 a @1x,3 @1jb,8 @b,3 -b @1ar,8 6 z 9 10 @7t,7 @5v,3 @b,3 @1a4,8 9 11 @6i,4 @c,6 @b,3 @n,8 z a \
@10,3 -u @d,7 @1b,5 t @76,5 a @10,3 @1c2,8 11 @1be,3 @n,3 @1bp,4 6 z @7l,3 @1ar,2 @7l,6 @7w,5 t @b,5 z @7l,3 -k @7l,7 @b,3 @1be,3 @b,5 v 5 k w 8 l @dp,2 \
-6c @58,2 x @58,4 @1ga,3 @1oj,3 l x @58,a @b,3 @6d,9 l @dv,2 -2v @7a,4 t y @6,2 -b @18,8 @dy,3 @18,2 @1i7,6 @e9,4 @6g,7 w 8 m @29,3 -2f @7h,7 @b,3 @1c,7 \
t m @2k,5 @1c,6 @2k,5 @1c,6 8 m @2c,3 -2x @1b,7 y n -wb6ze @1b,4 @5,1 @1b,4 @2n,a t @b,3 @93,2 u @5,2 -k @1ju,4 w l @fa,3 @1ju,2 @75,6 x @1qg,a l @fa,3 \
@7s,4 @c,4 y @1j6,a w m @10,3 -u @d,7 @b,3 @o,8 m @10,3 -1c @c,7 @1b,b k w @1jj,3 -2h @1j7,2 @1s3,5 @b,3 -12 @b,7 w @1ju,4 @1jj,4 0 @n,3 m @9,1 @1ju,5 0 \
-uim8y u 5 k z 8 l 10 @58,2 -7g @5d,7 @b,3 @80,9 @fl,4 @1p7,7 @fl,8 @1sq,5 @fg,3 @1qi,2 @1b,6 @b,3 @7z,8 l @fr,5 @6o,6 @fr,b z 8 m @2c,3 -2h @7p,7 10 \
@80,7 -k -wb76j u m @2n,5 @11,3 @7p,3 @2n,5 @b,5 u 8 m 11 @v,2 -2z @10,1 u @10,4 @2n,3 @1b,2 @16,2 @b,5 m @2c,3 @1b,5 @2n,8 u j -wb7do @1b,3 d k z l 10 \
@6x,2 @9b,4 @1r7,4 @b,3 @7d,8 l @gs,3 -1b @i,2 @c,5 @h3,4 @n,7 z m @10,3 @9b,8 @1b,b m @10,3 @9b,8 @1b,b k z @1t5,4 @8d,2 @90,4 @1t5,4 @8o,3 @b,2 @8o,2 t \
z @90,3 -k @2,1 u m @a,1 -1 @90,2 @b,3 -13 @b,4 @9b,3 o 3 v p @u9,4 @1kj,2 -6n @1l6,7 @b,3 @1p6,9 y @1nv,9 s @b,3 -9 @1nv,7 w a x @1h7,3 @d,7 @b,3 @1gk,2 \
@1hi,6 a y @7,2 @1mh,6 @c,2 @b,3 @1j5,8 6 w @1p6,a u @b,3 @1si,3 @b,5 w @1p6,a @1t5,5 @1hu,2 @b,4 v p @qf,4 @31,2 -47 @3o,7 10 @1r7,a 9 11 @2o,7 @n,3 \
@b,3 @3b,5 -h @5,2 @qf,3 @8,2 -u @31,7 @b,3 @3z,7 @qf,3 @1mh,4 @1kv,3 @n,3 @1b,8 @n,3 6 z @3z,j @1l6,2 u z r a @1l6,3 @3o,4 @1l6,3 @b,2 -11 @b,4 @1l6,2 u \
v p @lc,4 @1m,2 -39 @2p,7 @6o,5 @2d,6 l @6d,3 @1p6,7 t @b,3 @1nv,8 w m @10,3 @40,2 @10,6 @1b,5 u @o,5 m @10,3 @1p6,2 @10,6 @1b,a u k w r l @30,1 @1p6,2 \
@1ov,4 @3d,3 @b,2 @1p6,4 @1oj,4 w @1p6,m p @g0,4 @1l,2 -4d @3c,7 @b,3 -a @2z,6 @g0,3 @2o,7 @c,3 @b,3 @n,8 @g0,3 @3z,7 @3c,3 @7z,5 t q -uimn7 @3c,3 m \
@10,3 -1e @4b,3 @c,3 @1b,3 @6,1 @n,6 -uimud u k z @3z,7 @3c,5 @3z,4 v @b,5 z @3o,3 -k @3o,6 @4a,4 -14 @b,4 -1 @n,2 3 v s @fz,4 @1f4,2 -6z @1ov,5 @1hc,2 \
@b,3 @1f9,2 @b,6 9 y @7,2 -1b @c,7 @b,3 @1oi,5 @1gu,3 w a @10,3 @1p6,5 @d,3 @1b,5 @1hi,6 a @10,3 @1p6,8 @1b,5 @1it,6 6 w @1p6,4 -qxgkv @1p6,5 @b,3 @1oj,4 \
@b,3 @1h7,2 @1ov,4 @1h7,2 v a @1hu,5 @b,2 @1hu,2 w @b,5 s @fz,4 @1l,2 -4a @2o,7 @b,3 @2o,7 r 9 11 @3z,4 @30,6 @b,3 @4m,5 @b,3 @fz,3 @8,2 -u @o,7 @1b,a s \
a @10,3 @3z,7 @1b,6 @b,6 6 z @3o,3 -2q @3o,7 @3z,7 @1l6,3 v z @3o,3 -j @3o,7 @3z,8 @n,3 v s @fz,4 @1m,2 -3b @1r,7 @6o,5 @1nj,6 l @6d,3 @1nv,8 @b,3 @2p,4 \
@1oi,4 w m x @8,2 @1p6,4 @d,4 @b,3 -8 -sq2b1 @1oj,3 -i @5,2 m y @7,2 @1b,4 @c,4 @b,3 @n,5 -j @5,1 u k @1ov,4 @1p6,5 @1ov,3 @b,3 @1si,2 @b,6 w u m x @41,3 \
b @5,2 @1p3,2 b @1p1,2 -f @1pc,4 y @1pd,3 b -sq2pb m @1pf,5 s @g8,4 @3a,2 -4h @2a,5 @5,2 10 @6,2 -9 @b,7 l 11 @7,2 @1w2,2 @c,6 @b,3 -9 @3k,7 @g8,3 @8,2 \
-u @d,7 @1b,4 @3g,2 @3l,5 m @10,3 -1f @c,7 @1b,5 @b,6 k z u l 10 @49,3 b @5,2 @45,2 b @43,2 -e @4e,4 11 @4f,3 c @5,2 k @5,2 @h,2 @42,3 z u m @u,2 -k @d,2 \
@43,1 l @43,2 @4z,2 x u m @9,1 -14 @2,1 @1u4,3 -3 -sq33l x 1 2 12 4 5 13 7 8 14 b @13f,2 -fa @2v9,7 @b,3 @2wk,8 14 @34n,a t @b,b 8 14 @34t,3 -2y @172,7 \
@b,3 @1b,7 u 14 @354,8 @10,3 @354,a t 7 8 15 @2c,3 @1fd,2 @15r,4 @2n,4 @6,1 @1c,2 @14r,3 -l @14w,2 15 @2c,5 @11,6 @b,3 @1c,2 @1e2,3 -l @5,2 8 15 c @v,2 \
-30 @162,5 @1b,2 @b,3 -a @15x,2 @17d,5 15 @2n,5 @172,6 @2n,5 @162,3 @1b,3 d 13 7 14 b @13o,2 -2f @2xw,5 @13t,2 @b,3 @2x9,5 @b,3 14 @365,3 -1d @c,7 @b,3 \
@14r,8 7 15 @10,3 -t @8,1 u @2y9,5 @1b,5 @b,6 15 @1b,8 @c,2 u @1b,5 @n,5 u 13 7 f 14 -spzxc -2i @154,2 14 @1vp,3 v @b,3 @15f,2 t @b,2 @16d,3 7 f 15 @a,1 \
-i @n,2 15 @162,3 v @b,3 -15 @2,1 v @b,4 u 5 13 g 8 14 @1ui,3 -7l @90,7 i @6o,4 @6z,6 14 @35k,3 @1fd,8 @35v,a @9b,3 @35k,3 @1cq,2 @1e1,6 h @1e1,4 @1cq,6 \
14 @35k,3 @1e1,8 @35v,b g 8 15 @2c,3 -2g @7p,7 @b,3 @1e2,5 @9b,4 @2n,5 @80,6 i @7v,2 @80,8 8 15 @2c,3 -31 @1f2,7 @b,3 @9b,2 @1b,7 h @v,2 @1b,2 @10,6 @b,3 \
-a -wb7kt @b,4 @5,1 v d 13 g 14 @36w,3 -2g @8d,7 @b,3 @36k,7 u 14 @36w,3 @80,8 @b,3 @9b,8 g 15 @10,3 @9b,8 @1b,b 15 @10,3 -1e @90,7 @1b,5 @9b,7 g f 14 \
@8b,1 @9b,5 @1eq,4 @b,2 @1eq,3 14 @8o,4 g @90,3 @1oo,2 @9b,3 @1f2,2 @9b,6 @b,6 4 5 16 7 8 17 @fp,3 -6m @6p,7 @b,3 @6p,7 v 17 b @4y,2 @ep,2 @1kg,5 t @b,3 \
@5e,2 v @5e,4 u 8 17 @fp,3 -32 @6e,7 @g0,5 @b,6 17 c @6p,8 @15,2 @b,3 -b @1b,7 7 8 18 @2c,3 -2i @27,2 @5,2 -m @5,2 @2n,5 @b,6 18 @2c,3 -8 @7q,7 @2n,8 -m \
@5,2 8 18 @2c,3 -34 @2n,c @1b,7 @2n,4 @10,7 @b,3 @1b,8 d 16 7 17 @h1,3 @9c,2 @73,3 -l @5,2 @hc,8 @b,2 v 17 @h1,3 -1f @7q,7 c e -wb7ry @81,4 @5,1 @b,3 7 \
18 b @8,2 @9c,2 v @5,2 @1b,5 @o,2 -wb7z3 @b,4 @5,2 18 @10,3 -1g @c,7 @1b,4 @b,4 -m @5,1 w 16 7 f 17 @8c,1 -2j @8e,2 17 @91,3 w @b,3 -16 @i0,2 @b,4 v 7 f \
18 @9c,3 v 18 @9c,5 @b,2 -16 -wb868 @b,5 w 5 16 g 8 17 @fp,3 -7y @5d,7 @g0,5 @5d,6 17 @fp,3 @6o,8 @b,3 @80,8 8 17 @fp,3 -33 @ab,7 @in,4 @am,8 @g0,4 @1b,7 \
@b,3 @1b,7 v g 8 18 @2c,3 -2k @2c,7 i n -y3t3u @2n,4 @5,1 @b,2 w 18 @2n,5 @7p,6 @2n,5 w @9b,7 @2c,3 -35 @10,6 v h @1b,8 -y3taz w 18 @2n,5 @1b,5 w @2n,8 \
@b,3 d 16 g 17 @h1,3 -2h @80,3 @90,4 i @78,2 -b @8b,5 @7i,2 17 h @7,2 @9b,4 @90,4 @b,3 @8n,8 g 18 @10,3 -u @8d,7 @1b,4 @6,2 @b,5 18 @10,3 -1h @10,7 @1b,b \
16 g @9b,5 @90,5 @9b,9 @8z,3 g f 18 @8y,1 -k @90,5 -wb8de w @b,3 -17 @b,7 o 12 4 p @w0,4 @1k4,2 -6w @1kr,7 @b,3 @1q1,7 @w0,3 @1kr,4 @n,6 @3hv,5 @b,6 \
@w0,3 @8,2 @3f7,2 @d,5 u @1b,5 @1lq,3 -k @5,2 15 @10,3 -1f @1qd,4 @c,3 c @1m2,4 @n,6 13 7 r 14 -sq147 -2n @1l4,2 14 @1m2,5 @b,2 @1pe,3 @b,2 @1tp,2 w 7 r \
15 @a,1 @3j6,3 15 @1m2,5 @b,2 -15 @2,1 w @b,5 p @qo,4 @1w,2 -4i @31,7 @3hv,5 @b,6 14 @3hk,3 @1oq,4 @c,4 @3hv,5 @2o,6 @qo,3 @8,2 @3z,4 @1pq,4 @b,3 -9 \
@1p9,2 @o,3 @5,2 15 h @7,2 @3z,4 @c,4 @b,3 @n,7 v 13 g @3o,3 -2o @3z,6 w @b,3 @1pe,3 @b,5 g @3o,3 @1u0,2 @3o,6 @3z,4 -uin8n @b,6 4 p @lc,4 @1m,2 -3d \
@1r,7 @b,3 @2p,8 17 @6d,3 -1f @c,7 @6o,4 @t,2 @5,2 -l @5,2 @lc,3 @40,3 @1b,c @o,6 18 @10,3 -1h @c,7 @1b,a @lc,3 r 17 @32,1 -2q @32,1 x 17 @3d,5 17 @9,1 \
-16 @3d,2 @b,3 -uinmx x 7 r 18 @a,1 -j @n,2 18 @a,1 @c,3 @b,3 -17 @b,7 p @g0,4 @1l,2 -4p @2o,7 @b,3 -a @21,4 @b,3 17 @6d,3 @2o,5 @6o,8 @2z,6 @g0,3 @8,2 \
-u @31,7 @1b,5 w @3z,6 @1b,8 @n,3 @b,3 @n,5 -m @3z,3 g @3o,3 -2p @3o,7 @3z,7 @9,1 -1 @2,1 w g @3z,a y @b,3 -18 @b,4 @n,2 x 12 4 s @fz,4 @1lt,2 -7a @1pe,6 \
s b @1jq,2 @1w2,2 @1lh,6 14 c @1ki,3 @c,7 @b,3 @1pd,8 @fz,3 @1q1,3 @1kv,6 t @1b,4 @b,4 -k @5,2 15 @10,3 -1g @n,6 u @1b,5 @b,6 13 7 u 14 -qxgkv -2t @1pq,2 \
14 @3ek,5 @b,2 @3ek,3 @b,5 7 u 15 b @1y1,3 @1pk,3 15 @1lh,5 15 @9,1 -15 @2,1 x @b,2 -4 -sq33l y s @g2,4 @1o,2 -4m @1s5,7 @b,3 @24,8 14 @3hn,3 @1ok,2 \
@1sh,6 @3hy,4 @b,7 @g2,3 @42,7 @3r,3 @1b,5 v @42,6 @10,3 @42,8 @1b,5 @y,5 @g2,3 @42,4 i @43,2 @34,1 b @3u,2 @1ps,2 @45,3 h @c,1 -15 @3t,4 @e,2 @3t,3 g \
@3u,3 -j @2,1 y 15 @3s,1 @3u,3 @b,3 -16 @b,4 @1pm,3 4 s @g8,4 @1s,2 -3e @2v,7 @6x,a v 17 @6m,3 -1h @c,7 @6x,5 @3i,5 @g8,4 @1u1,4 @d,6 @b,3 @o,4 -uio17 -l \
@5,1 w 18 @10,3 -1j @7,2 @5,2 @c,2 v c @i,2 @n,2 w @n,5 16 7 u 17 @30,1 -2w @32,2 17 @3d,3 z @b,3 -17 @b,7 7 u 18 @40,3 z 18 @n,5 @b,2 -18 @n,2 @b,2 \
@40,2 z s @g8,4 @1w,2 -4u @2o,7 @b,3 @1w2,2 @b,6 17 @6j,3 @3z,2 @c,3 @2o,3 @6u,5 @3b,3 @n,3 @g8,3 @8,2 @3z,4 @d,4 @b,3 -8 -uiofh @3z,4 @5,1 @w8,3 @7,2 \
@3z,4 @c,4 @b,3 -9 @6,2 @b,4 x 16 g @3z,j @3c,2 y g @3z,8 @3o,3 @b,3 -19 -uiotr @b,6 2 12 v 5 13 w 8 14 x @11o,2 -ib @1ny,6 u @b,3 @1lm,8 14 @39z,3 \
@1lm,8 @b,3 @2zo,8 8 14 @39z,3 -30 @1g8,7 @3aa,4 @1b,8 @39z,3 @1b,8 y @12z,3 @1b,7 w 8 15 @2c,3 @1ex,2 @11,6 @2n,5 @15x,3 @1my,4 x @1g9,7 -k @173,2 @b,3 \
@14b,2 @179,6 8 15 @2c,3 @1hk,7 v @b,3 -c @1b,8 @2c,3 @189,5 @1b,3 @2n,4 @19k,7 d 13 w 14 @3bb,3 -2f @1ea,7 @b,3 @15m,2 @b,6 14 @3bb,3 @1o9,2 @c,5 @3bm,6 \
@n,6 w 15 @3cx,5 @1b,9 @1fl,5 @178,3 15 @10,3 @1o9,8 y @17k,a 13 w @1o9,7 @1wx,5 @b,2 -14 @b,4 @32z,3 w @1ny,3 @33m,3 @1o9,a @1xk,3 @n,3 5 13 z 8 14 \
@39z,3 -7r @80,7 @3aa,4 @80,8 10 @6o,8 @5,2 @b,3 @6o,9 14 @39z,3 @1ux,5 @10,3 @3aa,8 @6z,3 @n,2 @1o8,a @b,3 -c @6o,7 z 8 15 @2c,3 -2j @11,7 @b,3 @80,9 \
@2c,3 -7 @2c,7 @2n,c 15 @2c,3 @1hk,8 @b,3 @1b,7 v @n,2 @1ex,7 @2n,d v d 13 z 14 @3bb,3 @9b,8 @b,3 @9b,9 @3bb,3 @9b,7 u @b,3 @n,4 @1f8,4 z 15 10 @8,2 -v \
@1o8,6 v @b,3 @1ex,2 @8o,6 15 11 @1g8,3 @c,7 @b,3 @n,8 13 z @9b,8 @8o,4 @9b,a z @9b,f -wb868 @b,3 1 @b,2 v 5 16 w 8 17 @fp,3 -6u @5e,7 @b,3 @5e,8 17 \
@g0,4 @7q,7 @g0,5 @5e,6 8 17 @fp,3 @1ux,7 @g0,8 -y3t3u @1b,4 @g0,5 @10,6 @g0,8 @1lm,3 w 8 18 x @w,2 -2m @1nt,2 @1my,5 @b,3 -c @1mt,2 @1my,6 @2n,a v @2n,5 \
@1o9,3 -n @5,2 8 18 y @v,2 -37 @10,6 v @b,3 @1b,9 @2n,5 @1p9,5 w y j -y3ti4 @9c,2 w @5,2 @1o9,5 w 17 x @6y,2 -2h @73,7 @b,3 @1vm,8 17 @h1,3 @1w9,8 @hc,4 \
@1nl,7 @3c,3 @9c,3 @1b,a @1o9,9 @1b,a w @b,3 -c @n,6 x 16 @1ny,4 -2k @1nb,2 @1ny,5 f 17 @9,1 @1wx,3 @b,3 @1nm,2 @1ny,4 -l @1ny,3 @a,1 1 @2,1 v @1o9,5 w \
@b,2 @n,3 5 16 z 8 17 @fp,3 -84 @1ux,7 10 @5d,3 @6z,5 @5o,2 @n,2 @g0,4 @7p,6 @b,3 @5d,4 @b,4 8 17 11 @v,2 -36 @1vx,7 @b,3 -d @6o,7 @n,2 @6o,a @g0,b z 8 \
18 @2c,3 -2n @11,7 @b,3 @1c,8 @n,2 @2n,4 @7p,6 10 @80,7 -n -y3tp9 x 8 18 @2c,3 -39 @10,7 @2n,5 @ar,3 -n @5,2 @n,2 @v,2 @2n,4 @1b,4 @b,3 -c @16,2 @1b,5 d \
16 z 17 @h1,3 @9b,8 @hc,5 @80,6 17 @h1,3 @80,2 @c,6 @b,3 @80,7 w z 18 @in,4 @d,7 @b,3 @o,2 @9g,3 -n @5,2 18 @10,3 @1xk,2 @1b,b @n,3 @26v,4 z @90,3 -2j \
@90,6 @9b,8 @8z,4 z @9b,a @9m,4 -18 @9b,4 @b,3 o 12 v p @w0,4 @1sn,2 -6y @1w9,7 x @3ho,8 @b,2 14 y @1sa,7 @c,3 @b,3 @1kb,2 @b,4 @5,2 @w0,3 @8,2 -v @1ma,7 \
@1b,4 @1n8,7 15 @10,3 -1g @1mm,7 @1b,5 @y,5 @w0,3 @1tl,j @3iz,2 w w r 15 -uin8n -k @1ta,5 @1ly,2 @b,3 @1tl,5 @1m9,3 p @qo,4 @1l,2 -4l @3c,5 @2i,2 @b,3 \
@3c,5 @21,3 14 @3lz,3 @1tk,5 @n,3 @b,3 @n,8 @qo,3 @3z,7 @3c,3 @1b,5 @3c,6 15 @10,3 @3z,8 @1b,5 @3z,7 z @3z,4 @31,2 @3z,7 @9,1 -14 @2,1 @3z,4 @3c,2 z \
@3o,3 -l @3o,3 @1pa,4 @b,3 @1q8,3 @b,4 w v p @lc,4 @1m,2 -3h @22,7 @6o,5 @b,6 17 @6o,g @1sx,5 @lc,4 @8,2 -w @d,7 x q -wb8rn @o,4 @5,1 @1sy,3 18 @10,3 -1i \
@c,4 @n,3 y @6,2 -b @6,1 @s,3 @n,2 @lc,3 @1ta,3 @1xk,2 @1ta,5 @1tl,4 @1wx,3 @b,4 w w @1ta,3 @7z,2 @1ta,5 @1tl,4 -19 @2,1 y @b,4 x p @g0,4 @21,2 -4s \
@1vm,7 @b,3 @21,2 @2z,6 17 @6d,3 @1w9,8 11 @2o,9 @g0,4 @8,2 @3z,2 @d,6 @b,3 -a -wb8yt @3z,4 @5,1 @g0,3 @7,2 -1j @n,5 @c,2 @1b,4 @6,2 @5,2 -n @5,1 y 16 z \
@3z,l x z @3o,3 @7z,2 @3z,3 0 @21j,5 -18 -wb9d3 @b,6 12 v s @fz,4 @1kf,2 -7c @1w9,7 @3ma,5 @1ti,7 @3lz,3 @1ti,8 @3ma,5 @n,6 @fz,3 @1pc,4 @1q0,6 @b,3 \
@1mo,8 15 @10,3 @1mo,5 @c,3 @b,3 @n,8 13 w u 14 -sq2pb -2u @1wj,2 @1t1,3 @1se,2 @b,3 @1wu,3 14 @1ld,4 w @1t1,3 -k @1t1,6 @1tc,6 x @b,5 s @fz,4 @1l,2 -4p \
@31,7 @b,3 @1vj,8 14 @3lq,3 @1w6,2 @2d,6 @b,3 -a @b,4 @y,3 @fz,3 @8,2 -v @o,7 @3nc,5 @1pn,6 15 @10,3 @3z,8 11 @1pc,3 @1tb,7 13 z @3z,7 @1wd,4 @3z,b z \
@3z,j -2 @b,2 v s @fz,4 @1x,2 -3k @22,7 x @22,a 17 y @7,2 -1i @c,7 @b,3 -a @1s1,6 @fz,4 @8,2 -v @d,7 @1b,4 @1sk,2 @5,2 -m @5,2 18 @10,3 -1k @n,6 x @1b,5 \
@n,6 16 w @1tc,8 @1sp,4 @b,2 @1wo,3 @b,2 @3d,3 w @1t1,3 -k @1t1,4 @c,2 z u 18 @9,1 @1tc,5 -2 -uip81 z s @fz,4 @1l,2 -4y @1vd,7 @b,3 @21,5 @b,3 17 @6d,3 \
-1j @2o,7 @b,3 @3z,7 x @fz,3 @8,2 -x @31,7 @1b,8 @b,2 y 18 @10,3 -1l @1n,6 @1b,6 @n,6 16 @3o,4 -2x @31,1 @3o,6 @3z,4 @3c,2 @b,4 z @3o,4 -l @3o,7 @3z,6 \
@8,1 -2"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block039
