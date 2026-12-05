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

/-! Deterministic central-range partition subtree with 1701 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block047
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(3131 / 3200), (3 / 16), (267857142857 / 500000000000)], ![(337 / 320), (1 / 4), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨5235, "18 0 50l 4xs 1 7 w 2 76epz5rz cre66i9s 0 9uj 9vk 1 d 1s 2 vj5iyvt 1lf9rta8 0 jif jr4 1 p 3k 2 1du3gt55 2jvmu3nk 0 7rn 7wg 1 1d 74 2 6vn3w71b \
@r,1 2 p2l2sft 19xtf1ts 1 1f 74 0 137h 13i8 2 73bz3gf7 @c,2 71slnlqt @3,2 74vcjb3l @3,1 1 r 3k 1 1h 74 1 1j 74 0 3z5 3y8 0 13kr 13i8 0 13y1 @r,2 3oa3va8r \
6dp3394w 2 q5chhih @13,1 2 1sziur43 36ujjmkg 2 wvlsc85 @1u,1 2 7fmym9u9 @10,2 7e3l6f5v @3,2 7h6c24in @13,2 f 1s 1 t 3k 1 1l 74 1 1n 74 1 v 3k 1 1p 74 1 \
1r 74 0 a7t 9vk 0 k8z jr4 0 14bb @1i,2 1ml 1kw 0 km9 @9,2 151v @9,2 1 2 3 4 5 6 7 8 9 a b -y3t3u 18d -y3taz v @5,2 -k @5,2 @b,3 -f @b,7 9 a c -wb7do -6 \
-wb7kt v @5,2 -k @5,2 a c -y3ti4 -f @6,1 w @5,2 -l @5,2 8 9 d @v,2 -33 @10,7 @b,3 -g @6,1 w @5,2 -l @5,2 9 d @1b,6 @10,1 @1b,3 d @1b,8 -y3tp9 w 7 8 e \
@2c,3 -2t @11,4 -m @5,2 @2n,5 @b,5 x e @2c,3 -7 @w,2 @11,4 x @b,3 -g @b,7 8 e @2c,3 -36 @2c,7 @2n,5 x @1b,6 @2c,3 @1b,2 x @2c,5 @b,3 @1b,2 @b,3 -m @5,2 f \
6 7 9 a g -wb7ry -2e -wb7z3 w @5,2 -l @5,2 @b,3 -f @b,4 -k @5,1 v 9 d @7,2 -1c @7,2 @c,4 w @b,3 @n,5 @y,3 7 e @10,3 -11 @1b,e -y3twe @b,2 x e @10,3 -1e \
@7,2 @c,2 -m @5,2 d @6,2 @n,6 -y3u3j x 6 7 h 9 -wb868 -2h @2,1 t 9 -wb8de 3 @2,1 t @b,3 -12 @b,7 7 h e @a,1 -q @c,2 e @c,3 u @b,3 -13 @b,4 4 @n,2 5 6 i 8 \
9 j @4x,2 -80 @5d,7 @b,3 @80,9 j @4x,2 @80,2 @7p,6 @b,3 @6o,9 9 k @v,2 -35 @10,7 @b,3 @1b,9 k @1b,3 @10,7 @b,3 @1b,7 w i 8 e @2c,3 -2v @2n,c @80,7 @2n,4 \
@1c,7 @b,3 -h @8b,6 x 8 e @2c,3 -37 @2n,c x b -zwf8a @1b,4 @2n,5 @90,6 @2n,5 @9b,8 i 9 j @9b,7 @8o,3 @b,3 @80,7 w 9 k @c,2 -1d @80,3 @8n,4 k @i,2 -g \
@8b,4 @8n,3 i e j @8,2 -13 @8o,7 @b,3 -g @8j,2 @8o,5 e @10,3 -1e @c,4 -m @5,2 @1b,4 @6,1 y @b,5 6 i @9b,8 @8d,3 @9b,a u i @90,3 -s @2,1 u @9b,9 -y3uao \
@9b,5 u 4 5 l 7 8 m @fp,3 -7j @5e,7 @b,3 @6p,8 m @fp,3 @5e,8 @g0,5 @b,6 8 m @fp,3 -38 @10,7 d @6k,2 @6p,8 m @fp,3 @1b,8 @g0,5 y @5,2 -n @5,2 7 8 n a @w,2 \
-2x @11,7 @b,3 -g -zwfff @b,3 -n @5,1 y n @2n,5 @11,3 @2n,8 @1c,6 8 n @2c,3 -3b @16,1 y @10,5 @b,3 -h @6,2 @1b,6 @2c,3 -5 @2n,6 y @b,3 @an,2 y c -zwfmk \
@1b,2 z f l 7 m a @6y,2 -2f @81,5 @73,2 @b,3 @7e,8 m @h1,3 -1f @8d,7 @b,3 @n,8 7 n @10,3 -12 @8p,6 y @1b,8 -n @5,1 z n @10,3 -1h @10,6 y @1b,8 @n,3 l 7 h \
m @8e,1 -2i @8e,2 m @8e,4 h m @9,1 -14 @2,1 u @b,2 @90,3 7 h @9,1 -r -y3uhu y @5,2 -a @5,2 5 l i 8 m @fd,3 @8z,2 @6c,6 j @7o,7 @51,3 m @fo,5 @6c,6 @ib,5 \
@5c,6 8 m k @v,2 -3a @1b,5 @10,2 @b,3 -i @6c,7 m @fd,3 @6c,8 @b,3 @6c,4 @7n,4 i 8 n @2c,3 -2z @11,7 j -zwf8b -h @2,1 b n @26,3 t @77,6 y j @6,2 @8t,4 \
@b,4 8 n k @s,1 -3c @u,2 @5,2 h @z,3 k @j,2 @z,2 z @o,5 k -zwfml -h @2,1 b f l i m @g1,3 -1g @7d,7 @gc,5 @6o,6 m @g1,3 @n,7 y @b,3 -h @b,7 i n @10,3 -14 \
@78,2 @7d,4 y @1b,8 @8b,4 @10,3 @8b,2 @n,5 z @1b,5 @b,3 -o @5,1 10 l i @7j,2 -2j @7o,7 @b,3 2 @6,1 z @5,2 -b @5,2 o 3 4 p @uc,4 q -uimn7 -63 -uimud w q \
-wb8rn -k @5,2 a @6,2 -e @b,5 -wb8yt w 9 d @7,2 -1e @n,7 @b,3 -f @i,1 x @5,2 -l @5,2 7 e @10,3 -12 @v,2 @d,5 @1b,4 @b,6 y e @10,3 -1g @10,7 @1b,5 y @5,2 \
-m @5,2 6 7 r 9 -uin8n -2n @2,1 u 9 -uinmx 2 @2,1 u @b,3 -12 @b,6 v 7 r e @a,1 -q -wb9d3 u e @c,3 w r e @9,1 -14 @2,1 v @b,3 -wb9rd v p @p0,4 @1l,2 -4l \
@2d,4 @3o,3 @b,3 @3c,8 9 k @3z,3 @n,6 x @b,3 -g @n,6 y i e @10,3 -14 @10,7 @1b,5 @3c,6 e @10,3 @3z,2 @c,6 @1b,5 @b,3 @1b,3 6 i @3o,3 -2o @31,2 @3o,5 r 9 \
@9,1 -13 @3n,2 @b,2 3 @3c,2 i @3o,3 -s @3o,3 @a,1 @c,3 @3z,7 @b,4 4 p @jo,4 @1m,2 -3z @2p,7 @b,3 @2p,8 m @6o,l z 7 n @10,3 @40,2 @d,6 @b,3 @3d,2 z @5,2 \
-n @5,2 n @10,3 -1i @c,7 d q -y3uw3 @n,4 @5,1 @b,2 10 l 7 r m @30,1 -2p @32,2 m @30,1 @71,2 w @b,3 -15 @2,1 w @a,2 7 r @6,1 5 @6,1 y @5,2 -a @5,1 z p \
@ex,4 @1h,2 -3x @39,7 @b,3 @29,5 @3k,4 @5y,3 -1h @2w,7 @69,7 @29,1 @b,3 i n j @8,2 -15 @2m,7 @b,3 @1b,3 -y3uw5 -n n k @9,2 -j @k,5 -y3v39 z k @f,1 -g \
@2,1 c l i @2m,2 -1p @2r,4 -9 @5,2 @b,3 4 @2x,2 r -y3vhj @32,2 10 3 4 s @en,4 t -uio17 -6h -uiofh w @5,2 -j @5,2 @b,3 -d @b,4 -k @5,1 x 9 d @7,2 -1g @7,2 \
@c,4 w @b,3 @n,8 7 e @10,3 -13 @o,6 x @b,3 -e @b,4 -l @5,1 y e @10,3 -1h @n,7 @b,3 @n,8 6 7 u 9 -uiotr -2t @2,1 w 9 -sq33l 0 -uip81 w @b,3 -13 @b,3 @9,1 \
@b,2 x 7 u e @a,1 -q @2,1 x e @c,4 @b,3 -15 @b,4 1 @b,2 s @en,4 @1l,2 -4r @21,7 @b,3 @21,7 x 9 k @7,2 -1f @3o,7 @b,3 @n,5 @b,3 i e @10,3 -14 @2w,2 @31,5 \
@b,3 -f @b,3 -wba5n @3z,4 @10,3 @3z,5 @c,3 k @i,2 @1b,2 @n,3 -m @5,1 z 6 i @3o,3 -2u @3o,7 @3z,8 @3c,2 w i @3o,3 -r @3o,2 @b,2 u @5,1 -8 @5,1 z 4 s @ee,4 \
@1o,2 -36 @2g,4 @1i,2 y @6f,5 @2g,6 m @64,3 -1i @c,7 d @6,2 @33,2 z @2g,5 7 n a @8,2 @3r,2 @d,3 -n -wbajx z a -wba5p -e @2,1 c n @u,3 -k @c,2 @9,1 -m d \
@3,1 k @2,1 d l 7 @2h,2 -1x @2h,1 y @2m,5 7 u -wbay7 6 @6,2 @5,2 -9 @5,1 10 s @dq,4 @14,2 -42 @1y,7 @b,3 -f @1f,2 @b,3 @5,2 m @51,3 -1j @c,7 @1s,2 -g \
@1u,2 i n j @5,1 -5 @7,2 @25,2 n @f,2 -8 @8,3 l l i @26,2 -1k @20,4 @2b,3 i @2b,3 -wbbch 10 @5,2 -a @5,1 11 2 3 v 5 6 w 8 9 @178,3 -ik @18o,6 x @b,3 -h \
@b,7 9 @y9,3 @1fd,7 w @b,3 @18o,9 9 y @1oo,4 @15,3 @19z,3 @b,3 @1b,2 @18z,6 9 @z9,3 @18o,5 @1b,3 @b,3 @1b,8 w 8 e @w,3 @18o,4 @11,4 @117,3 @1c,4 @1gp,5 \
@w,3 @111,7 x @6,3 @111,5 @2n,4 e @10v,3 @1bb,4 @10,4 @b,3 @18o,8 e @2n,5 @10,6 @6,3 @1b,7 y f 6 w 9 @178,3 @18o,5 @1h2,3 @6,3 @z2,2 @1pd,6 9 @z9,3 -1d \
@c,7 @b,3 @1hc,8 w e @8,3 @10d,2 @d,6 @6,3 @111,8 e @7,3 @19z,2 @c,6 @6,3 @n,8 6 w @1hp,3 -2i @1i0,b @18z,2 @b,4 u w h e @a,1 -s @1hp,5 -y3uhu u @10v,2 \
-14 @18u,3 6 z 8 9 10 @6d,2 -7d @8u,7 10 @17j,3 @5i,4 @95,4 10 @7u,9 x @b,3 @1oi,5 @18u,4 9 11 @6i,7 @10,3 @b,3 @18u,2 @195,6 9 11 @1b,a @b,3 @1b,8 z 8 e \
@2c,3 -30 @7j,4 @11,2 @2n,5 @b,6 y e @2n,5 @7j,6 10 @187,2 -i @190,4 @2n,4 e @2c,3 -3a @8u,7 @2n,5 y -zwf8b -n e @29,3 @1a8,5 @x,3 11 @18,4 @19k,4 -zwftp \
y f 6 z 9 10 @6o,2 -2e @7r,7 @b,3 @74,8 9 11 @7,2 @1pr,5 @n,3 @b,3 @n,8 z e @10,3 -15 @d,7 @b,3 -i @193,7 e @10,3 @1aq,2 @c,6 @b,3 @n,8 6 z h 9 @85,1 \
@1hq,3 @8r,2 5 @8a,1 t @b,3 @92,4 @9,1 @8q,3 @19m,3 -t @1a2,7 v 5 l w 8 m @76,3 -6z @4z,7 @b,3 @4z,2 z @4z,2 m @73,3 s @67,7 x @4u,2 @1mp,7 y 8 m @13,3 \
-3b @18,6 z @62,2 -i @1fd,2 m @p,3 @64,8 @6,3 -i @5z,1 @64,5 z w 8 n x @t,1 -32 @v,2 @5,2 @1gd,4 @1u,3 u @k,2 -zwfml -n x @3,1 h @1ga,2 8 n @1l,2 -2f \
@2,1 c @2,1 g n y @d,1 16 @f,2 @2,1 i f l w m @6k,3 @61,8 @f3,5 @5e,6 m @i,3 @1gr,5 @c,3 @f3,5 @n,6 w n @1b,5 @1ft,5 z x -zwg0v -h @2,1 c n y @4,1 -i \
@6,2 @5,2 i @5,2 l w @62,2 -1j @67,7 @b,3 @1g9,8 5 l z 8 m 10 @39,1 -7q @3y,2 @5,2 g @53,3 @c4,3 u @aw,7 10 @1kg,4 8 m 11 @m,1 -2e @46,4 m @bm,3 15 @4t,4 \
11 @4t,4 z 8 n @j,1 -24 @2,1 s n @10,2 @4r,2 c @h,2 @e,4 -11p1cr r n @9,1 17 @2,1 t f l z m @as,3 @1ki,7 z @b3,5 10 @3j,1 -o m @c0,5 z g -zwg0u @b0,4 \
@45,4 z n @m,2 -6 @7,2 @2,1 h n @3,1 -5 @2,1 t l @3y,3 -16 @43,6 10 @6,3 0 @6,2 h -zwgf4 @b,3 o 3 v p @no,4 @186,2 -65 @1c1,7 @6,3 @1go,9 @18z,3 -1f \
@1f2,6 x @6,3 @1fd,5 @19r,3 w e @v,3 @1go,7 y @6,3 @o,8 e @7,3 @1go,5 @n,3 @6,3 -h @1b2,6 z 6 w @1gd,3 @1go,2 u 9 @1g1,5 @1go,6 @b,4 @1kc,4 @1go,3 @b,2 \
@1a3,4 z p @ic,4 @1c,2 -3u @2f,7 @b,3 @2f,8 9 11 @3q,7 @c,3 @b,3 @n,7 z @ic,3 @8,2 -16 @d,7 10 @1cg,2 @33,4 @1di,4 e 11 @7,2 @1e5,2 @1dh,5 z @b,3 -h \
@1d3,2 @n,3 @5,2 6 z @3q,5 v @3q,b @8,1 4 z @3f,2 @1gs,2 @1dn,5 z v p @el,4 @25,2 -3a @1z,6 y x @1i1,7 @2a,3 m @1fz,3 @1io,4 @1fr,4 @b,3 @2a,3 @1fr,2 w n \
x @5,1 -6 @2,1 d @5,2 j @1fm,2 n y @4,1 -j @b,2 @a,2 l w @22,2 -1d @1fj,3 @1il,4 w @1fp,2 @1fu,6 -y3vvt 10 p @c0,4 @1j,2 -41 @3t,4 @1h1,2 10 10 @15,1 -h \
@1f,2 m 11 @4,1 -i @1f,2 @5,2 i @5,2 z n @4,1 -7 @2,1 w @5,5 l @1d,3 -1c @1i,4 -9 @1i,2 @6,3 2 @6,1 11 @5,2 -b @5,2 3 v s @bn,4 @19a,2 -6k @1cq,7 @6,3 \
@1cd,4 @1c1,4 9 @7,3 @1hn,7 x @1a3,3 @1d0,7 z w e x @8,2 -16 @d,7 @b,3 -g @180,7 e @i,3 @1b8,2 @c,6 @b,3 @n,7 10 6 @1hc,4 -2v @1dd,6 @1do,4 -14 @1dc,4 w \
@18l,2 5 @1aw,3 @18l,4 s @bh,4 @16,2 -3x @1cu,7 @b,3 -g @1x,7 9 11 @7,2 @1fx,2 @n,4 @c,2 @b,3 @29,2 @b,6 @bh,3 @8,2 -17 @2m,7 @b,3 -h @6,2 @1db,2 e @x,3 \
-j @1dk,4 11 @3,1 @1bl,2 d 6 z @2o,2 -1v @2o,4 -7 @5,2 @1bf,3 4 @1df,2 @1dk,3 @1be,2 v s @aw,4 @15,2 -3c @15,4 x @15,4 m y @4,1 -j @1cu,4 w n @4,1 7 @2,1 \
x @5,2 -7 @5,2 l w @18,2 -1j @1cm,4 @1d,3 @b,3 5 @1cs,2 @1cx,5 s @a2,4 @u,1 -46 @19,4 m @3,1 -6 @13,2 z @19,2 6 @2,1 y -y3wa5 -7 l @2o,3 -l @10,4 @1b,3 z \
-wbay9 5 @2,1 r 1 2 12 4 5 13 7 8 14 a @nq,1 -gw @2,1 a @5,2 i @pk,2 14 a @un,7 @vh,3 a @o5,1 -g @pk,3 14 d @tq,3 b @5,2 @ug,3 14 d @qd,5 @l,1 -o d @tx,2 \
@q,2 7 8 15 @j,1 -22 @2,1 t 15 @13,2 15 @ue,3 j @e,3 -26 @e,3 @d,3 u f 13 7 14 @2i5,3 @up,5 @p3,3 @b,3 @pe,3 -y3twf -n 14 @2i2,3 -j @q7,7 d @f,1 @ty,3 7 \
15 a @5,1 -4 @2,1 b @2,1 j 15 @3,1 -8 @2,1 v 13 @2hy,3 -18 @pn,4 -c @5,2 @b,3 @10p,2 @b,5 10 5 13 i 8 14 @2fb,2 -7w @3j,2 @3n,2 14 j @2n,3 @sn,2 @h,3 \
@c,1 -25 @t1,2 14 @2eh,2 @xs,5 i @3f,3 -1s @t2,1 s @q,2 @t2,3 8 15 @9,1 -26 @b,4 18 @td,3 13 i 14 j @2v,1 -15 @2v,2 j @wn,4 14 k @st,3 @2z,3 i @30,2 7 \
@2,1 u @5,2 -7 @5,2 13 @2d4,3 -17 @ss,7 i @sn,2 @x6,2 @ss,3 -c -zwgma 11 4 5 16 7 8 17 @2a,1 -7a @1z,1 t @28,2 @2o,2 u 8 17 @9,1 -28 @2,1 u @b,2 @2,2 u 7 \
8 @9,1 -1u -11p1r1 22 @5,2 -1g @5,2 f 16 7 17 @1u,1 -a @51,2 @5,2 @56,3 @29,2 8 @2,1 n 16 7 @1q,3 @1v,4 -d @1v,2 7 -zwgf6 4 @2,1 o 5 16 i @17,2 -7a @1j,2 \
21 @1a,1 u @8,2 -29 @1f,2 @e,3 -11 @6,1 23 @5,2 -1h @5,1 24 f 16 @42,2 @1p,2 n -11p25b 13 16 i @14,1 c @16,2 @2,1 15 o 12 4 p @8l,4 @m3,2 -4n @qc,7 a \
@239,4 14 @nj,2 @nn,2 c @5,2 @23m,2 @8c,3 @4,1 -5 @2,1 x @5,2 -8 @m8,2 13 @26m,3 -1e @23f,2 @lx,3 @5,2 7 @6,2 5 @me,2 @m8,5 p @6o,4 @u,1 -46 @17,2 @1b,2 \
14 @nb,4 i @19,2 7 @1e,8 i @y,2 @pf,2 @13,6 @b,3 4 @6,2 -y3vhl -b 4 p @5f,3 @r,1 -2c @y,2 @x,2 7 -zwh0l 16 @2,1 o 16 7 @k,1 -g @2,1 p @2,1 18 p 16 i @d,1 \
-2n @2,1 p @j,2 16 @c,1 a -zwhm1 1x 12 4 s @48,4 @fz,1 -52 @1u9,4 14 @1ug,3 y 7 15 @4,1 8 @6,2 @5,2 @b,3 13 @1wp,3 -1k @1ue,7 7 @gf,1 @2,2 r s @3n,3 @n,1 \
-3a @p,2 @15,4 z i @he,1 8 @2,1 q 13 @1vd,3 @hg,3 @r,1 -a i @3,1 17 @2,1 s 4 s 16 7 @k,1 -2e @m,2 @2,1 19 16 @d,1 6 -y3x2p 21 s 16 @9,1 -2p @2,1 1z 16 \
@9,1 7 @2,1 22 2 12 v 5 13 w @d4,3 -io @ce,2 14 @cp,5 @b,2 @cp,2 t @b,5 w @d1,3 -1u @c,2 @dc,4 @96,3 -28 @8,2 @9e,3 f 13 w 14 @8x,1 -14 @ck,2 @5,2 @15o,2 \
u w @cv,2 6 @au,2 @cz,2 13 w @ar,7 @5,2 11 @b,3 1 @ax,2 @9m,1 -c 5 13 z 8 14 @1h,1 -74 @2e,4 @es,3 @b,3 @f3,3 @b,3 @1u,1 t z @23,2 -1v @ct,4 -1f @ct,3 13 \
z @20,2 @ct,3 @5,2 @eu,2 v z @24,3 o 13 z @17b,3 @1r,2 @ct,4 12 z @1x,1 0 @2,1 p v 5 16 w @18,2 -6j @e6,6 23 @b,3 -12 @cm,2 @5,2 -1i @5,1 25 f 16 w @1b,1 \
-9 @cp,1 o @cr,3 @11,1 d @2,1 1t 5 16 @2f,3 -6t @di,4 @12,2 24 z 8 -13hnh7 -14 @x,2 @5,2 @12,2 26 f 16 @x,1 -8 @2,1 1r @z,2 e -11p2jm 1u o 12 v p @59,3 \
@ae,1 -4p @bb,2 @br,4 x w @bq,2 @a6,2 13 @10p,3 -g @yw,4 -c @5,1 12 w @ag,1 3 @2,1 q p @43,3 @p,1 -37 @z,2 @r,1 -7 @2,1 13 13 z @ay,2 @2,1 r @2,1 14 v p \
@br,2 -1p @2,1 1v 16 @ba,1 @bc,2 1y @b,3 -2o @b,4 c @b,2 12 v s @28,3 @a8,1 -53 @96,1 @rn,2 -8 @2,1 17 13 w @9m,2 @ax,2 @9d,1 18 s 13 z @d,1 -2l @2,1 r \
@h,3 @9r,3 20 v @a3,3 -1r @2,1 21 @a3,4 23 s -zwiel -2s @5,1 2a"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block047
