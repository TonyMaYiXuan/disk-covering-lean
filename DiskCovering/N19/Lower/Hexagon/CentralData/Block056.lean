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

/-! Deterministic central-range partition subtree with 953 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block056
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(3131 / 3200), (1 / 4), (267857142857 / 500000000000)], ![(337 / 320), (3 / 8), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨3003, "1c 1 5 g 0 50l 4xs 1 9 w 2 76epz5rz cre66i9s 0 9uj 9vk 1 h 1s 2 vj5iyvt 1lf9rta8 0 jif jr4 1 x 3k 2 1du3gt55 2jvmu3nk 0 7rn 7wg 1 1t 74 2 \
6vn3w71b @r,1 2 p2l2sft 19xtf1ts 1 1v 74 0 137h 13i8 2 73bz3gf7 @c,2 71slnlqt @3,2 74vcjb3l @3,1 1 z 3k 1 1x 74 1 1z 74 0 3z5 3y8 0 13kr 13i8 0 13y1 @r,2 \
3oa3va8r 6dp3394w 2 q5chhih @13,1 2 1sziur43 36ujjmkg 2 wvlsc85 @1u,1 2 7fmym9u9 @10,2 7e3l6f5v @3,2 7h6c24in @13,2 j 1s 1 11 3k 1 21 74 1 23 74 1 13 3k \
1 25 74 0 a7t 9vk 0 k8z jr4 0 km9 jr4 1 b w 1 l 1s 1 15 3k 1 17 3k 1 n 1s 1 19 3k 1 1b 3k 0 1 2 3 4 5 6 7 8 9 a b c -zwf8a 1da -y3taz x @5,2 -m -zwfff y \
@b,3 -i @6,1 @b,6 a b d -y3ti4 -6 -y3tp9 y @5,2 -m @5,2 @b,3 -i @b,3 -zwfmk @b,3 9 a e @v,2 -39 @10,7 @b,3 -j @6,2 @1b,6 e @10,2 -5 @10,7 e @6,2 -j @6,1 \
z @5,2 -n @b,2 8 9 f @2c,3 -31 @11,4 -n @2n,3 -zwf8b -i @2,1 b f b @q,2 u @16,4 -n -zwftp z @b,3 -i @6,1 @b,6 9 f e @s,1 -3c @2,1 c @5,2 g @z,3 @1u,3 u \
@j,2 @o,5 e -zwfml -j @2,1 c g 7 8 a b h -y3twe -1g -y3u3j y @5,2 -m @5,2 @b,3 -h @b,7 a e @7,2 -1f @c,4 -l @5,2 @b,3 -i @n,7 8 f @10,3 -16 @8,1 z @5,2 \
-n @5,2 @b,3 @o,2 @b,6 f @10,3 @1y,2 @c,6 e h -zwg0u @n,3 -zwg0v -n 7 8 i -y3uao -1i -y3uhu y @5,2 -9 @5,2 @b,3 -1 @6,1 z @5,2 -a @5,2 6 7 j 9 a k @54,2 \
-7l @59,7 k @59,4 a k @45,2 t @64,6 z @b,3 -j @59,4 -m @59,3 a l @10,2 -3b @10,2 -zxtsr -m l @10,1 f @5,1 b a l @5c,a @b,3 @12,2 z @5f,1 -n j 9 f @1u,2 \
-25 @1u,2 @68,2 f k @e,1 16 @5v,2 @5,2 g @5,2 9 @19,2 -2e @2,1 r f l @a,1 17 @c,2 @g,2 g 7 j a k @4b,2 -13 @5g,7 @b,3 @53,8 a l @6e,4 @c,6 l @53,5 @5,2 \
@b,3 j f k @8,2 -17 @5g,4 k @3,1 h @2,1 c f l @4,1 -h @2,1 d @2,1 g 7 j @5d,2 -16 @5i,7 @b,3 @5t,2 10 i -zwgf4 -b @5,2 5 6 m 8 9 n @3l,2 -7a @3p,3 h n b \
@3p,3 @4,2 h 9 n @c,1 -23 -11p1cr s n @9y,2 @43,3 @e,2 8 9 o @d,1 -1v @f,2 o @a,1 18 @2,1 t @b,3 -26 @b,7 g m 8 n b @2g,1 -13 @2q,2 @5,2 @2v,3 n e @2v,3 \
c @2,1 i 8 o @4,1 5 @2,1 u @5,2 -6 @5,2 m @8o,3 @36,2 @2v,6 8 @6,2 -1 -zwgma 11 @b,3 @5,2 6 m j 9 n @1w,1 -80 @2o,3 @69,3 s @b,3 -24 @b,4 @29,2 s j 9 \
@2v,2 @2i,2 20 -11p1r1 t @8,2 -26 @5,1 21 g m j n @1w,1 -9 @2,1 t @5,2 -5 @23,2 j @2e,4 t @a,2 m j @1v,4 @2b,4 @20,2 j -zwgf6 -1 @2,1 p p 4 5 q @ef,4 r \
-wb8rn -56 -wb8yt y @5,2 -m @5,1 z b r -y3uw3 -h @b,3 @5,1 @b,3 a e @7,2 -1g @7,2 @c,5 @b,3 -i @b,5 -y3v39 z 8 f @10,3 -17 @d,7 @1b,4 @6,2 -y3uw5 -n f \
@x,4 @9,1 10 @5,2 -n @5,2 e @f,1 -i @2,1 d 7 8 s -wb9d3 -1p -wb9rd z @5,2 -9 @5,2 8 s -y3vhj 1 @6,1 10 @5,2 -a @5,2 q @b3,4 @12,2 -3x @2r,4 -l @1l,2 @b,3 \
@1i,2 @22,6 a l @7,2 -1h @1u,7 l @1u,4 j f k @5,1 -9 @7,2 @2,1 i f @f,2 -5 @8,4 7 j @1v,2 -1c @20,4 @2b,3 @b,3 1 -y3vvt @b,4 @5,2 5 q @96,4 @v,1 -3h @z,3 \
j n @3,1 -6 @2,1 v 8 o @4,1 6 @2,1 w @5,2 @b,2 w m @3f,3 -1c @14,4 -a @5,1 11 @3q,4 @6,1 12 -y3vhl -b q m @13,3 -34 @13,2 @5,2 @2e,2 v j -zwh0l 6 @2,1 \
@h,3 @r,2 -f @x,2 @r,2 j @3,1 13 @2,1 r 4 5 t @7n,4 u -wba5n -5m -wbajx z @5,2 -l @5,1 y @b,3 -g @b,4 -m @5,1 10 a e @7,2 -1i @c,7 e -wba5p -h @2,1 d 8 f \
b @5,1 -8 @2,1 @b,2 j f @4,2 -6 @8,4 7 8 v -wbay7 -1i -uip81 z @5,2 -8 -wbbch 10 @b,3 3 @6,2 @b,5 t @6w,4 @1j,2 -42 @1o,2 @z,1 -m k @12,2 @16,2 a l @4,1 \
-j @1c,3 i j f @4,1 5 @2,1 x @5,2 -5 -y3wa5 x 7 j @1n,3 @1c,7 @b,3 @1n,7 11 5 t m 8 n @w,1 -3j @11,2 @5,2 -6 @11,2 8 @3,1 6 @2,1 s m @2i,3 -l @q,1 12 \
-wbay9 -a 8 @3,1 15 @2,1 t t m j @j,1 -39 @l,2 @2,1 14 m j @d,1 @h,2 s -y3x2p 15 3 4 w 6 7 x 9 a @mz,2 -hv @2,1 c @5,2 @ls,2 c a @nn,3 @n1,8 y @sd,4 9 a \
z @m,1 -2d @o,2 @s,2 a @nb,2 @mg,3 @5,2 f @5,2 x @my,3 -27 @my,3 @gd,4 @b,3 -23 @b,7 g 7 x a y @lv,2 -12 @m8,7 y @g7,1 -j @ls,2 a @c,3 -g @mc,4 @3,2 g \
@e,2 x f @l,2 @h7,2 @ji,2 h f @3,1 -4 @h3,2 7 x @jc,2 -15 @mi,3 @h1,1 @mi,2 10 x @6,2 -2 @jn,5 @jc,3 7 10 9 a @2b,1 -7u @2d,2 a 11 -zxu71 17 @2,1 c @2,1 \
g 9 a -zz8d7 -22 @2,1 r a @9,1 18 @2,1 r 10 @33,3 -1w @33,3 @a,1 19 @2,1 s 9 @k,1 -24 @8,2 20 @8,2 g 7 10 a 11 @26,1 -11 @2f,3 g a @3,1 -3 @2f,2 10 @2l,2 \
3 @6,2 @2q,4 u 7 @2a,3 @2q,2 @5,3 -a @jw,2 @6,3 -3 @m2,6 12 w 6 m x @ls,3 -7m @ls,5 @lj,4 -25 @lj,2 x @6,2 -16 @6,1 23 @5,2 -1f @5,2 g m x @lu,4 u @lj,2 \
x -11p25b y @2,1 q m @4c,3 @47,3 @lg,1 -b x @3,1 z @2,1 q 6 m 10 @11,2 -76 @1c,2 9 -11qfx7 -1d @5,1 22 @b,3 -17 @6,1 24 @b,2 -1g @5,1 25 g m 10 @1g,2 \
@19,2 @1d,2 m 10 @11,1 g @13,2 -11p2jm z p 4 w q @7l,4 @iw,2 -4i @j1,7 y @j1,4 a @lg,2 -h @ht,3 h x f @4,1 4 @gm,2 @5,2 -4 @5,2 7 x @gm,2 -1b @is,7 @b,3 \
-1 @gx,2 @b,4 11 q @60,4 @u,1 -42 @k1,4 a @13,3 u 10 @1e,3 @hv,1 v @2,1 -4 7 @16,3 @hx,3 @iz,4 12 10 @hy,1 -2 @2,1 s w q m x @n,1 -2m @2,1 r @2,1 11 m x \
@e,1 c @ig,2 -zwhm1 12 q m 10 @d,1 -2f @h,5 @c,1 d @2,1 1u 4 w t @3t,4 @et,1 -4w @g7,4 a @g1,4 x f @4,1 5 @6,2 @2,1 -5 7 x @f3,4 11 @fy,5 x @ep,1 2 @er,2 \
t @38,3 @n,1 -34 @2,1 w @5,2 -4 @w,2 10 @3,1 4 @2,1 @h,3 @m,1 -k @fu,2 @ff,1 13 w t m @1d,2 -1v @fx,5 @d,1 9 @2,1 1z t m @9,1 -2j @2,1 1x @b,2 a @2,1 20 \
2 3 12 5 6 13 8 @7f,2 -hm @7q,3 @5,1 -1e @5,2 @b,3 -13 @97,4 @7q,2 24 g 13 8 @96,3 o @7q,1 11 13 8 @7o,1 d @ue,2 @2,1 12 6 13 @vy,3 -6m @8q,2 @a1,4 24 \
@b,3 @ac,2 25 9 -13hnh7 -1h @8v,3 13 @10,1 -8 @2,1 1p 13 @x,1 f @8p,1 1r 5 6 14 8 @k,2 -64 @p,4 -1i @5,1 26 @b,3 @10,2 27 @5,2 -1k -13hnvh 28 g 14 @y,1 \
-7 @2,1 1r 14 @y,1 g @2,1 1t 6 14 j @j,2 -70 @u,2 @5,2 -1j @t,2 @b,3 -17 @u,1 29 @5,2 -1l @5,2 g @y,2 @t,1 29 p 12 5 q 13 8 @71,1 -2v @q8,2 @2,1 13 @pz,2 \
b @75,1 1w q 13 @9,1 -2k @2,1 1u 13 @9,1 c @b,2 5 q -11p351 -1u @6,1 29 @5,2 -s @5,1 2b 12 5 t 13 @5f,1 -36 @2,1 1y 13 @5f,1 8 @2,1 21 @b,3 -2n -zwiel 1y \
@5r,2 5 t @6,1 6 @6,1 2c @5,2 -r -zwj75 2e 3 @fc,3 13 @ev,3 -hv @de,3 @2k,1 @de,3 x @2v,3 @4u,6 26 @4u,3 @3u,2 1p 13 @3u,3 1s 6 13 10 @j,2 -6u @o,7 @b,3 \
-18 @3p,1 @4t,3 -1j @4t,3 @z,2 -6 @2,1 1q @w,1 h w 6 14 @1l,3 -4n @h,2 @5f,4 29 @b,3 -19 @6,1 2a @5,2 -1m @5,1 2b g -13ho9r -6 @u,1 2b 6 14 @1f,3 -5f \
@59,6 2b @b,3 -1b @6,2 9 -15a9ln -1n @5,1 2d @t,2 -5 -13hoo2 2c p 12 w @56,3 -2w @2,1 1v @56,2 @cm,2 1x @50,2 -2m @5,1 2a w @6,2 -3 -11p3qh 2e @5,2 -u \
@5,1 2g 12 w @4m,2 -38 @4r,1 2a @5,2 -o @4r,1 2d @b,3 2 @6,1 2h @5,2 -t @5,1 2k 1 @r9,3 16 6 7 17 @mt,3 -ot @mt,6 @mh,3 -23 @8,2 @mh,3 17 @9,2 -1y @6,1 \
21 @5,2 -1c @5,2 g 7 17 @mk,2 @16d,3 a -zxulb -3 @2,1 t 17 @3,1 3 @2,1 q 7 17 @km,5 @mj,4 11 17 @av,1 -4 @2,1 r 6 7 18 @17,2 -72 -zz8rh 21 9 -100mxn -1c \
@5,2 @b,3 -18 @6,1 23 @b,2 -1e @5,2 g 7 18 @1a,1 -8 @2,1 r @2,1 v 7 18 @11,1 h -zxuzm r @2,1 w 16 6 m 17 @lf,2 @c0,2 23 @5,2 @e5,2 23 @b,3 -18 @7i,3 \
@lv,2 -11qgbh @lv,3 @86,3 1o m @78,2 @2,1 1q 6 m 18 @j,2 -6p @j,2 9 -11ruhn @o,2 26 @b,3 -1b @6,1 27 @b,2 -1h @5,2 @z,8 j @z,2 p 4 16 @3p,3 @kq,2 -4j \
@kk,2 a @kl,2 @5,2 17 @3,1 3 @2,1 s 7 17 @ks,4 @13g,2 -a 17 @3,1 10 @72,1 s q 7 18 @j,1 -33 @l,2 @2,1 y 7 18 @f,1 e @f,1 t @2,1 z 16 q m @d,1 -1z @2,1 1t \
@km,2 @e,2 1v @b,3 -2i @7s,1 1t @8,1 g 4 16 t 7 17 @ct,1 -33 @je,2 @2,1 11 7 17 @io,3 u @2,1 12 t 7 @c,1 -2e @2,1 1v 7 @9,1 b @2,1 1y 16 @jd,3 -21 @dl,3 \
c @8d,2 -m @8d,1 2c 3 4 19 6 7 1a @5z,2 -h6 @5z,1 22 @5,2 -1d @64,2 @b,3 -1a @6,1 24 @6f,4 24 g 7 -zz95r -7 @2,1 1m 7 @67,1 i @2,1 1o 6 7 1b @j,2 -6i \
-100nbx @73,4 @5,1 25 @b,3 -1c @6,1 26 9 -1021i3 -1g @5,2 @z,3 -6 @z,3 -zz9k2 j @2,1 1p 19 6 m 1a @5t,2 -6f @64,2 @5y,5 @b,3 -1c @6,1 28 @5,2 -1i @5,2 g \
-11qgpr -5 @63,1 28 6 m 1b @d,2 -56 -11ruvx 27 9 -11t923 -1h @5,1 28 @b,3 -1e @6,1 2a @b,2 -1k @5,1 2b @t,3 -11qh42 2a p 4 19 q 7 @57,1 -2t @2,1 1q 7 \
@58,2 @2,1 1t q 7 -zxvl1 -2e @2,1 1r @b,2 h @b,2 19 @dj,2 -24 @dj,1 2b @5,2 -o @5,1 2d 4 19 @5f,3 -35 @4y,1 @5f,3 d @5f,2 @56,2 -2h @56,1 2b 19 @6,2 -8 \
@ir,2 @5,2 -n @dz,2 15 3 12 16 6 13 17 @fx,2 -hc @hn,4 -1i @5,2 @b,3 -1a @gj,4 @hc,2 2a @h1,4 29 6 13 18 @d,2 -5a @hu,3 -13j21n @ig,2 29 @b,3 -1c @h1,3 \
@b,1 @hu,2 2c @h1,3 @hu,2 16 6 14 @1c,3 -4y @j,3 @id,3 2c 17 -15a9lp -1d @2,1 p @o,2 2b @hp,1 2e 6 14 18 @a,1 -5o @2,1 q @2,1 z @e,2 33 @e,1 2g p 12 16 \
@3t,2 -2x @3t,1 2c @5,2 -r @5,1 2f @b,3 -7 @6,1 2i -13hp9l -w @k,2 @3k,2 -p @3k,1 2f @5,2 -q @5,1 2i 16 -11p4j5 -2 @2,1 1s 3 12 19 6 13 1a @2k,2 -gt \
@2p,4 @k1,3 1a -13j21p -1e @2,1 q @1s,2 29 @1s,1 2d 6 13 1b @i,2 -5j -13j2fx 2c -13kgm5 -1m @2,1 x @h,2 32 @29,2 19 6 14 @2j,1 -5a @2,1 1p @c,2 36 @c,1 \
2j 6 -15bo65 -5y -15aaea 50 p 12 @6o,3 -d @k7,2 q -13hp9h -s @5,1 2j @2k,1 -c @e,2 @27,1 14 @2,1 1t @2,1 2g"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block056
