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

/-! Deterministic central-range partition subtree with 1405 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block098
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (1 / 2), (642857142857 / 1000000000000)], ![(723 / 800), (3 / 4), (3 / 4)]⟩

private def payload : CompactData.Payload :=
  ⟨4425, "1y 1 5 8 2 27zewb7t 36ujjmkg 0 21p 2gw 1 9 g 0 3wr 4xs 1 h w 2 49tc17q3 6dp3394w 0 1iz 1z4 1 x 1s 2 8dh6b0qn cre66i9s 0 f33 jr4 1 1t 3k 2 \
22llutuh @x,2 tzj 13i8 1 3l 74 0 uct 13i8 2 uge49t5 19xtf1ts 2 23r4xpur @f,1 1 3n 74 2 129ettlh 1lf9rta8 1 1v 3k 0 fgd jr4 0 uq3 13i8 0 v3d @o,2 1qr8d615 \
2jvmu3nk 2 8mpey4sx @1c,1 2 8l61ia4j @3,2 8o8sdzhb @3,1 1 3p 74 2 13lv36xt @u,1 2 vj5iyvt @16,2 4f752p3f @23,1 1 3r 74 1 z 1s 1 1x 3k 1 1z 3k 0 805 9vk 0 \
ftn jr4 0 19b 1kw 0 vtx @1f,2 38l 3y8 0 w77 @6,2 wkh @2f,2 j w 1 11 1s 1 21 3k 1 13 1s 0 ut zk 0 8df 9vk 0 gk7 jr4 0 gxh @3,2 8qp @9,2 har jr4 2 4m4bk155 \
@1u,1 2 9235cnkr @2c,2 8z0egy7z @3,2 8xh113jl @3,2 1swr6k6h @2r,2 4kky46gr @f,2 14ybcka5 @2i,2 2aobf1wh @3l,1 2 9ee4vgzt @f,2 1v29zybt @f,2 9curfmbf @6,2 \
2dd7xsl5 @c,2 4ri4liih @2u,2 b g 1 l w 1 15 1s 1 n w 0 1 2 3 4 5 6 7 8 9 a b c d -eu7o5 1tz -glf85 u d e -estw9 q @2,1 k e -gk1g9 b @2,1 k @h,3 -1v @h,1 \
v d @g,2 @b,1 v b c f -gk0np -1v @2,1 v f @o,2 @d,2 l @t,4 l c f @r,1 -1y @t,2 f @9,1 s @2,1 w g a b d e h -erg4b -28 -ergil s -erg4d -7 e h -ginob b \
-gio2l s -ginod -7 d i -esuot -b @2,1 l i @9,1 b -gk28t l b f @l,3 -v @l,1 t @c,1 -8 @8,3 c @8,4 f @o,2 -b @2,1 @t,3 c @5,2 a b j d -ergwv -2x -giogv x d \
-erhb5 -5 -ghaap x j @8,1 -i @8,2 s -giov5 y b j f @a,1 -13 @2,1 y f @i,1 @k,2 y @k,2 -j f @i,1 t @2,1 z 9 a k c @34,1 -79 d -eu8gp 1m -glg0p v c -gmtsl \
-1b @5,1 1m k @3l,3 -12 @3l,6 x @p,2 -1e f @i,1 1o @2,1 x g a k d @39,1 -29 @36,1 w @5,2 @3b,2 x k f @4,1 -b @6,2 @5,2 @b,2 y a k @1y,2 -2d @1x,2 j \
-gk31b @22,2 u @b,3 -7 @6,1 v @b,4 v 8 9 l b c m e @5z,1 -7o @2,1 k e -ib87p b @2,1 l m e -gimvt 7 @66,3 -i9uft c -ib909 l c m @2b,1 -20 @h,1 w m @2l,2 \
@b,1 x b c n @u,2 -1z @u,2 @5,2 c @5,2 n @u,2 8 @2,1 @z,4 @2,1 m c n @f,1 -23 @2,1 x n @x,1 u @z,2 g l b m @64,3 -2a @64,1 u @5,2 -9 @5,1 v e h -i9v8b -j \
-i8h25 v -i9v8d -9 m @6a,2 -c @2,1 m i @9,1 c @2,1 m b n @l,3 -v @l,4 e @f,4 n @l,2 -c @6,2 @2,1 d l b j m -gh9wf -2f -i8hgf z m @6i,2 -i8hup z j -i9w0v \
-l @5,1 v b j n @f,1 -5 @2,1 10 n @a,1 @h,2 10 @h,2 -m @5,1 w 9 l k @3x,3 -6r -icms5 @3x,3 t @2y,1 y c @8,1 -1h m @6g,1 1r @8,2 k c n @a,1 -22 @2,1 @3i,5 \
@k,3 -1i @5,1 1t g l k m @6h,1 -1e -ib9st z @5,2 a @5,2 k n @2j,1 -a @2,1 z n @9,1 @b,2 10 l k @1y,2 -2g -i9wf5 v @5,2 f @5,1 w @b,3 -7 @6,1 x @b,4 x o 7 \
8 p @c6,4 q -eq34z -8w -eq3j9 s @5,2 -6 @5,2 e q -ghaoz -g -ghb39 t @5,2 -7 @5,2 d i @i,2 -15 @i,1 t @n,4 t i @i,2 -i @i,1 u @n,4 u b f @10,3 -1r @10,4 \
-6 @5,2 @b,3 -h -gfwit @o,6 f @10,3 -17 @7,2 -ghap1 -7 @8,3 c @8,1 v @8,1 -8 a b r d -eq3xj -37 -ghbhj z d -eoprd -6 -gfxbd z @b,3 -i @b,3 -eq4bt -6 \
-ghbvt z b r f -gfwx3 -13 @2,1 10 f @l,1 -7 @2,1 11 r f @l,1 -k @2,1 @b,3 @y,2 11 p a k d s -erhph -47 @2,1 n s -gip9h c @2,1 n d @8,1 -c @5,1 z k f s \
@1z,1 -b @c,2 @5,2 d @2,1 n f @8,1 @h,2 10 a k @20,3 -2m @1d,2 @20,2 -7 @20,1 11 r -giq1z -j @5,1 u k r @e,1 -5 @6,1 v @5,2 h @5,2 8 p @ao,4 @3h,2 -4h \
@41,1 v @5,2 -8 @5,2 e q -i8i8z -i -i742t v @5,2 -8 @5,2 m @44,3 -18 @44,4 i -i8i91 d @2,1 o b n e q -i73oj -x @m,2 @a,1 -8 e -i73ol e @5,1 n n @l,2 -e \
@l,2 @2,1 e l b r m @47,1 -2o -i74h3 11 m @3y,2 -i74vd 11 r m @2b,1 -l @b,1 12 @b,2 -7 @b,1 13 b r @9,1 -16 @6,1 w @5,2 g @5,1 x p l k m @3y,2 -3g @3y,2 \
@1a,2 m @3y,1 a -i9wth 12 k @9,2 -b @2,1 12 n @9,1 b @5,2 l k r -i8j1j -2q -i8jft w @5,2 h @5,1 x @b,3 -5 @19,1 y -i8j1l h 7 8 t @9q,4 u -eoq5n -8l \
-eoqjx s @5,2 -5 @5,1 t e u -gfxpn -g -gejjh t @5,2 -6 -gfy3x u d i @i,2 -16 @i,2 @5,2 -6 @5,2 i @n,3 @i,2 @n,5 b f @10,3 -1s @10,5 @5,1 u @1b,5 @o,4 \
@5,2 f @10,3 -18 @10,6 v @b,3 -h @b,2 -gfxpp -6 a b v d e -encdr -3h @2,1 o -gejxr d d e -encs1 -9 @2,1 p -gekc1 d v d -eoqy7 -i -gfyi7 11 d @b,1 -8 @b,1 \
12 b v f @o,1 -14 @2,1 12 f @a,1 -9 @2,1 13 v f @l,1 -j @b,4 @n,2 14 t @9z,4 @3a,2 -4d @3a,1 u -eq4q5 -6 s @21,2 d @21,4 d w @c,1 -d @2,1 p w -ghca5 d \
@2,1 p k f s @g,1 -11 @2,1 p @5,2 e @2,1 o f @f,1 -d @2,1 13 a k @2c,3 -2w @1r,1 13 d -eorch -9 -gfywh 13 v @1z,2 @5,1 v k @6,2 -4 @6,1 w @5,2 j @5,2 8 t \
@ab,4 u -gej57 -4m @4h,1 v @4m,4 v e u -i5qp7 -h -i5r3h v -i5qp9 -7 m i @1q,1 -e @1x,2 i -i759p e @2,1 p b n e @g,1 -z @2,1 o @2,1 f n @c,1 a @2,1 15 l b \
v m @3t,1 -2y -i5rhr 14 m @46,2 -i5rw1 15 v @8,1 -m @5,1 w b @6,2 -2 -i4dbl x @5,2 j @b,1 x t l k m @1i,1 -3l @11,1 14 @5,2 b @5,2 k @1c,2 -b @1c,2 @2,1 \
b l k v -i7627 -1v @s,2 @5,2 k -i76gh x k @13,2 -3 @b,1 z -i7629 j 6 7 x 9 a y @sg,2 -h7 @lg,1 1n @5,2 -h -gmul5 1p @b,3 -15 @b,1 1q @5,2 -i @lw,2 g a y \
-glgt9 -1e @2,1 19 y @lc,1 m @5,1 1a a y @rk,2 -1g -gk3fl u -gk31d g @8,3 n @8,1 w @8,1 f 9 a z @11,2 -5u @1c,1 1q c -go8d1 -i @5,1 1s @b,3 -18 @6,2 @5,2 \
-j @5,1 1u g a -gmvdp -1f @1b,1 1x a -glhlt -6 @2,1 1z x 9 l @ne,3 -61 -icnkp 1s c -ie1cl -k @5,1 1t @b,3 -17 @6,1 1u @b,2 -l @5,1 1v g l y @nb,1 -1e \
-icod9 1b @5,2 o @2,1 1c l y -ibald -1i @2,1 1c y -i9w0x q @5,1 1d 9 l z @v,2 -6b @10,5 -ie255 1w @b,3 -1a @b,1 1x @5,2 -m @b,1 1z g l @18,1 -1f @2,1 21 \
l -icp5t -5 @z,1 24 o 7 x p a y @k1,2 -71 @k1,2 -gk3tx c y @js,2 o @2,1 11 @8,2 a y @jj,2 -1n -giqg9 v @5,2 i @5,1 w @b,3 @jz,2 w -giq21 i p a @x,2 -2h \
@2,1 1e @2,1 o a z @d,1 -a -gk4mh 1f @2,1 q x p l y @gs,1 -2k @2,1 1e @5,2 r @2,1 1f l @gh,2 -1p -i9xm1 1f @5,2 s @2,1 1h p l -ibbdx -2q @2,1 27 l @e,1 \
-9 @2,1 2b 7 x t a y d @cd,1 -7o @bt,1 12 d -erjal c @by,2 y @c4,4 14 @2,1 c a y v -ghd2n -1u @bv,2 @5,2 l -ghdgx w y @c0,5 -ghd2p l t a z -giqul -2l \
@2,1 1h @5,2 q @2,1 1j a z @g,1 -1w -girn5 1i @4,1 s x t l y -i8ju5 -2m @2,1 1h @5,2 u @2,1 1j l y @9n,1 -1y @2,1 1k @2,1 v t l -i9yel -1b @e,1 2f l \
-i8kmp -e @2,1 2i 5 6 10 8 9 11 b c 12 @zb,2 -jk @zb,2 -k2frp @8,3 @z6,1 u @z8,2 e -k11zt c @2,1 m c 12 @h,1 -25 @h,1 y 12 @vo,1 v -k2gk9 y b c 13 @a,1 \
-23 @2,1 z 13 @l,1 v @2,1 10 @b,3 -1m @n,2 @b,2 x @b,2 g 11 b 12 @yw,2 -2e @2,1 n e -jzo7x d -k12sd m 12 @8,1 -d @5,1 10 b 13 @4,1 -9 @d,1 11 @5,2 9 @2,1 \
11 11 b j -jzp0f -2i -jzpep w @5,2 e @5,1 x @b,3 -5 @6,1 y @5,2 d @5,1 z 9 11 k c 12 @ae,1 -7b @2i,4 w @2i,1 z c -k3uc5 -1l @5,1 1v k c @e,1 -17 @6,1 1x \
@b,2 -o @5,1 1y g 11 k @20,2 -1e @20,2 -k2hct b k @5,1 q @2,1 1c 11 k j -k13kv -1i @1l,2 -k13kx f k -jzp0h s @5,1 1d 8 9 14 b c 15 @18,1 -7o @3u,2 15 \
@3h,1 y @3u,3 @8,1 -1p @5,1 1y b c 16 -ls8r9 -17 @2,1 10 -ls9jt z c -ltnbp -q @5,1 21 g 14 b 15 @3j,1 -1f @2,1 12 @3k,2 b -lqvrx t @2,1 1c 14 @3c,3 -1i \
-jyau9 10 @1o,1 d b -lqwkh v @2,1 1e 9 14 @2x,3 -6x @2s,1 1z @5,2 -q @5,1 21 k @1c,2 -1a @1c,1 23 @5,2 -s -lto49 24 g 14 @30,2 -1f @2,1 1d -lsacd u 14 \
@2r,1 -6 @12,1 2b o 10 8 p @60,4 @u2,1 -7f @2,1 o -jyb8l e 12 @s9,1 a -jzpt1 13 b 13 @9,1 -a @2,1 14 @8,1 @88,3 r -jyc13 -1o -jycfd x @5,2 g @5,1 z @b,3 \
-4 -jwxux z -jyc15 g p @4x,3 @10,1 -2s @10,2 @2,1 b k @3,1 t @2,1 1g 11 k @j,1 -1q -jzqll 1g @2,1 v 8 p 14 b @1f,1 -2k @2,1 1f -lpisl w 14 b -jwxgp -a \
@k,1 1g -lpjl5 z p @1t,2 -1m -lqxd1 2f 14 @b,1 -a @b,1 2i 10 8 t @2q,3 @mq,1 -85 -jwy99 15 @5,2 a @5,1 16 b @3,1 -a @2,1 1h 11 b v -jwz1r -1w -jvkvl y \
-jwz1t i b -jvkhd @5,2 1j t 11 k -jyctp -2y @2,1 1i @2,1 x 11 k @d,1 -f @2,1 1k @2,1 z 8 t 14 @10,1 -2o -lo5t9 2j 14 @t,1 -g -lms1d 2o t 14 @o,1 -1o @b,1 \
2o -lo6lt -g 6 10 x 9 11 y @8n,2 -g1 @8s,5 -k3v4p 1z @b,3 -1a @66,3 @5,1 -p @b,1 22 g 11 @8x,1 -1g @2,1 24 11 -k2i5d -5 @5u,1 27 9 11 z c -k58wl -5g @j,1 \
20 @5,2 @z,2 21 @a8,3 -1d @6,1 23 -k58wp -r g 11 -k3vx9 p @2,1 26 @w,2 -4 @2,1 2b x 9 14 @1l,3 -70 @1l,1 23 @5,2 -r @5,1 24 y c -lv1w5 -1d @7m,1 26 @5,2 \
-u @5,1 29 g 14 @1u,1 -1h -ltowt 2a @7o,2 -5 -lsb4x 2e 9 14 @1l,3 -62 @1l,1 27 @1l,1 -t z -lv1w9 r @2,1 1g g @n,1 u -ltppd 2a o 10 x p 11 -k14dh -5i @2,1 \
2a 11 @6m,1 -9 @2,1 2e p 11 -k2ixx -1h @b,1 2f -k1561 -9 x p -lsbxh -f -lqy5l 29 @5,2 x @5,1 2f 10 x t 11 -jzre5 -67 @4r,1 2j 11 -jydm9 -e @2,1 2n t @a,1 \
-1k -jzs6p 2a x t -lpkdp -b -lpl69 2e -lqyy9 15 4 17 6 7 18 9 a 19 -go8d5 -mz @2,1 1a @5,2 j @2,1 1b @ps,3 h @2,1 1y a -gmw69 -4 @ps,1 21 9 a -gpmxl -4w \
@2,1 1w g -go9y5 1w @d,1 1x 18 9 l 19 -iffx5 -4l @2,1 1c 19 -ie1cp m @5,2 g -ie2xp m @oc,1 20 9 l -iguhl -37 @b,1 1z @b,2 24 -ie3q9 23 o 7 18 p a -glied \
-59 @2,1 24 a @nb,1 -9 @2,1 27 p -gmwyt -15 -glj6x 20 18 p l -icpyd -m @mv,1 2a -ibc6h -8 p @7,1 12 @5,1 27 7 18 t a -gk5f1 -5v @2,1 2b a @lj,1 -d @2,1 \
2e t @8,1 -16 -gk67l 22 18 t @l3,1 -i -i9z75 25 t -ibcz1 19 @5,1 2c 6 7 1a 9 -gr1i1 -g8 @2u,2 3y -goaqp 21 @8,2 -35 -gpoip 45 1a 9 @2h,1 -32 -ifhi9 4b 9 \
-ii921 -1d @5,1 4l o 7 1a @26,2 -3e -gmxrd 23 -gobjd 17 1a -ie4ix 1f @2,1 3k 7 1a t -gljzh -40 @1o,1 28 -gljzl 1e 1a -ibcz5 1n -icrjl 40 17 6 10 18 9 11 \
19 @7c,1 -j8 -k6nh5 1e @4,1 o g @8y,1 27 -k3wpt 26 9 11 @b,1 -3m @2,1 25 g -k5ahp 2c @b,1 2c 18 9 14 @l,1 -5f -lwggp 28 g -lv3h9 2g @7y,1 2g 9 -lxv15 -45 \
-lv3hd 4z o 10 18 p @7r,1 -3h @7p,1 2b -k3xih 12 18 -ltqi1 1t @2,1 3p @e,2 t -k15yl -46 @7a,1 2g -k15yp 1a -lsdip 25 6 10 1a 9 -k821l -dh -k5aht 4s @5,2 \
-1n -k6p29 54 1a @19,2 -3p -lwi1t 5d 9 -lz9ll -20 @5,1 5u o 10 -k5c2x -3v -lv52h 5y 10 -k3z3l -d -lts35 6n 3 1b 5 6 1c 8 9 1d b c @ke,1 -u6 @ix,1 22 \
@ix,3 @5,1 24 b c -njgb9 -1a -ni2jd 25 @5,2 -u -njh3t 27 g 1d @ke,1 -1g -ni3bx 2a 1d @j3,1 -5 -ngpk1 2e 9 1d @jw,3 -64 @u,1 25 @5,2 -u @5,1 28 k c -nkuvp \
-1e @u,1 2a -nkuvt -w g -njhwd u -ni44h 29 8 9 1e @1f,3 -4x @1f,1 29 @5,2 -x @l,1 2c b -panvd -1e @2,1 1d g -p9avx y -p7x41 2d 9 1e k -njgbd -49 @10,1 1f \
-pc2ft y @e,2 2h -p9boh 2k o 1c 8 p 1d @iw,1 -5w -ngqcl 2j -nfckp -a p -ni4x1 s -ngr55 2e 8 p -p7xwl -8 -p6k4p 2j -p7xwp s 1c 8 t -nfdd9 -3z -ndzld 2d \
@5,2 10 @5,1 2k -p6kxd -3 6 1c x 9 1d y @2s,2 -dl @ex,1 2a @e9,1 -w -nm9g9 v @2o,2 2d -njiox @3e,3 @b,1 -46 @b,1 2c -nkwgx 2k x 9 1e @26,1 -35 @26,1 2g \
-papgh 2p 9 -pdh09 -24 @5,1 5j o 1c x @20,2 -3n @20,1 2k -njjhl x -p9ch5 2c 1c -ngrxt -k -p7zht 6t 5 6 1f 8 9 1g @3g,1 -hw -r1vfd 2h -r0ig1 2m 9 @5,1 -27 \
@5,1 5g 8 9 -st2zd -39 -sqbfl 5t @5,2 -2o -srq01 6c o 1f -qz5gp -3z -qxqw9 6u -qxshd -p 6 1f x 9 -r39zt -as -r1x0h 5w @5,2 -2l @5,1 6g x 9 -suhjt -43 \
@r,1 6x -suhk1 -37 o -srrl5 33 -sqelt 65 1b 17 6 1c 18 9 -nno0p -mf @2v,1 58 @5,2 -22 -nmb1d 5o 18 @2s,2 -3t -pc40x 60 9 -pevkp -2j @5,1 6n o 1c -nky21 \
-47 -par1l 6q -p9e29 -e 6 1c 1a 9 -np2l5 -ap @r,1 67 -np2ld -2i -pga5d 21 o -pdk6h 76 -pasmp 5g 17 6 1f 18 -r4okh -e9 @2,1 3z -svw4h 2k -st65t 6o 6 \
-sxaox -57 -j1t -32g 2 3 1h 4 5 1i 7 8 1j @1im,4 1k -end6b 26i -elz05 t @5,2 -5 @5,2 e 1k -gekqb -f -gd6k5 u @5,2 -5 @5,2 d i @i,2 -18 -endkl @n,3 -4 \
@5,1 u i @i,2 -g -gel4l @n,4 @5,2 b f e 1k -gd65v -1u @10,6 v @b,3 -g @6,2 -gd65x -6 f @x,3 @1k,2 v -gekqd -5 i @3,1 f @2,1 q a b 1l d -elzef -3t -gd6yf \
14 d -elzsp -b -gd7cp 14 1l d -endyv -i @b,6 15 b 1l f @a,1 -15 @2,1 15 f @a,1 @c,2 16 @b,3 -k @2,1 16 @a,2 1j @1i4,4 @2s,2 -3d @2s,2 -end6d -4 s @1n,1 e \
@2,1 p d w -eorqt -e @2,1 q -gfzat f k f @f,2 -c @24,2 @28,2 @29,2 c @2,1 15 a k @20,3 -36 -geliv 15 d -ened5 -a @20,2 1l @8,1 -j -gelx5 v k @6,2 -1 @b,1 \
w @5,2 m @b,1 x 8 1j @1hv,4 @3q,1 -4s @2,1 q e -i4dpx f @2,1 q m @1b,1 -f -i5sad 16 b n @9,1 -b @2,1 17 @5,2 b @5,2 l b 1l -i4eif -39 -i30c9 w @5,2 l \
-i4ewp x @b,3 0 @b,1 y -i4eih l 1j l k @13,2 -2r @13,2 @2,1 c k @3,1 w @2,1 1k l k @o,2 -24 @u,1 y -i5t2x m k @r,1 @t,2 1n 7 8 1m @7q,4 1n -eklmi -a2 \
-eklto t 1n -em06y -3 @5,2 e 1n -gbt6i -e -gbtdo t @5,2 -3 @5,1 u d i @i,2 -19 @i,1 u @5,2 -4 -em0e4 u i -gd7r0 -f @2,1 r b f e -gbt6k -11 @2,1 q @5,2 g \
@2,1 r f i @4,1 -g @i,2 @2,1 g a b 1o d -ekm7y -3d -gbtry 16 d -ekmm8 -d -gbu68 17 @b,3 -j @b,1 17 @b,4 18 b 1o @9,1 -16 @6,1 v @5,2 o @5,1 w 1m @6w,4 \
-em070 -3h @2,1 r s @1b,1 f @2,1 s d -energ @1k,2 18 k @9,2 -c @6,2 @5,2 c @2,1 19 a k 1o -gd8ce -3i @16,3 @5,1 p -gd8qo w k @1c,2 1 @b,1 x -gd8cg p 8 1m \
l b m @2o,1 -41 -i30qk 19 @5,2 b @5,2 @3,2 -b @2,1 1l l b 1o -i31by -2b -i1n5s x -i31c0 o b -i1mrk 11 @5,1 1n 1m l k -i4fb0 -2x @2,1 1n @2,1 z l k @d,1 \
-q @2,1 1p @2,1 12 1i 7 x 1j a y d @9a,1 -9z @9a,1 15 @5,2 d @5,2 y f @4,1 -c @2,1 16 @2,1 d a y @8n,2 -23 @8n,1 w 1l -gg03b o @8s,2 y -gelix -3 @2,1 1m \
1j a z -ghdv9 -2q @2,1 1l @2,1 t a z -gg03d -j @2,1 1n @2,1 v x 1j l y -i76ut -2p @2,1 1l @2,1 x l @7p,2 -k @2,1 1o @2,1 z 1j l @c,1 -1c @2,1 2n l -i77nd \
-k @2,1 2t 7 x 1m a y @4y,2 -9b -gembg 19 @2,1 d y @3,1 w @2,1 1o a y @4p,2 -2d @4p,1 x -gemww r y @4m,1 @2,2 1q 1m a z @j,1 -2v -gg0vw 1p @2,1 x a @h,1 \
-p @2,1 2r x 1m l -i5tvg -2u @43,1 2s l -i4fwg -r @2,1 2x 1m @a,1 -1e -i5ugw 27 5 1i 10 8 1j 11 b -jvl9x -ay @2,1 1j @2,1 10 11 b -ju7i1 -l -jvm2h 1l \
@4,1 11 @h,2 -jwzud -1g @2,1 2n 11 @b,1 @d,2 2s 8 1j 14 @o,1 -2s -lmstx 2t -llf21 -n 1j @5,1 17 -lmtmh 2d 10 8 1m 11 -ju8ak -70 @2,1 2s 11 -jsubk -s @2,1 \
2x @b,2 -jvmv0 -1j @b,1 2x -ju8w0 -s 8 1m -llfuk 6 -lk1vk 2b -llfuo 1g 1i 10 x @1l,3 -6y @2,1 2t -jx0mx -l 1j -jyeet 1c @5,1 2f x -lo7eh -6 @2,1 40 10 x \
1m @12,1 -5b @10,1 2d -jx1fk 1n -lmuf4 2m 4 5 1p 7 8 1q @cr,4 -ej8g3 -k6 @2,1 r e -gag03 h @2,1 s d i -ekn0j -h @2,1 s -gbukj h b f @c,1 -b @2,1 19 @5,2 \
b @2,1 1b a b 1r -gaglh -3p -gagzr t @5,2 r @5,1 v @b,3 4 -g92fb v -gaglj s 1q a k d @13,1 -2p @13,1 19 @5,2 d @5,1 1b k @3,1 -d @2,1 1p a k @r,2 -2j \
@x,2 -gbv5z t k @u,1 10 @2,1 1r 8 1q l b -i1nk3 -48 @2,1 1n @2,1 13 l b -i09l3 -w -i1o5j 1p @4,1 14 1q l -i324j -1a @2,1 2v l @b,1 -x @2,1 31 7 8 1s a b \
d -ehv9m -a4 -g92tm 1b d -ej9u2 c @5,1 1c b @3,1 -b @2,1 1p a b 1t -g93f0 -2p -g7p8u t -g93f2 v b -g7oum 13 @5,1 1r 1s a k -gahe2 -2u @2,1 1q @2,1 12 a k \
@d,1 -11 -gahzi 1t @4,1 14 8 1s l -i0adm -2k @2,1 2z l -hywem -14 @2,1 34 1s l -i1oy2 -1c @b,1 37 -i0az2 -16 1p 7 x 1q a y -gd94z -7z @2,1 1q @2,1 10 a y \
@3d,1 -v @2,1 1t @2,1 11 1q a -genpf -16 @e,1 2w a -gd9qf -w @2,1 32 x @36,3 -30 @2,1 33 -i32pz -y 1q -i4goz 1s @5,1 2d 7 x 1s a y @28,1 -85 -gbvyi 1w \
@2,1 14 a @29,1 -13 @2,1 35 1s a @9,1 -17 @2,1 38 -gbwjy -15 x 1s @25,1 9 -i1pji 29 -i33im 26 5 1p 10 8 1q -jsv43 -a4 -jrh53 23 @5,2 1m -jsvpj 2a 8 \
-lk2o7 d @2,1 4a 10 8 1s -jrhxm -6e @33,1 27 -jrhxq 1y @2,1 32 @t,2 x -ju9on -3n @2,1 4j -llh8n 2q 10 -jswi6 -23 -lk426 6u 1h 4 17 1i 7 18 1j a -gisfp \
-ox @ep,1 2i a -ghent -i @2,1 2n 1j @a,1 -18 -git89 26 @h,2 -i8lf9 -f @e4,1 2a 1j -i9zzp 1h -i8m7t 2i 7 18 1m a @db,1 -7e @2,1 2s a -gg1hc @dd,2 2y 1m \
-ghfgc -1a @7,1 2a @h,2 -i78fw -a @d7,1 2g -i78g0 1t 1i 7 1a 1j -gk705 -6x @19,1 2d -gk709 1o -ibek9 1x 7 1a -giu0w -15 @2,1 4m -ia1kw 26 17 1i 10 18 \
-jyeex -7p -jzszd 4b -lr0jd 2i 10 -jyg00 -1b -lo8zk 6u 1i -lsf3t -3j -lr24g 58 4 17 1p 7 18 1q @5o,1 -gs -geoav 27 1q -gg29v 20 @5,1 2h 18 -i5v9j -5 @2,1 \
4n 7 18 1s -gdaiy -6p @4y,1 2d -gep3i 2e -i4i32 2f 1p 7 -ghguf -2s -i79tz 6m 7 -gg3ny -1k -i5wni 5h 17 1p -loadj -5n -llimm 48 -lpoy6 2k 3 1h 1b 5 1i 1c \
8 -ncltl -kn -ne0e1 3s -p57y1 2x 1c -ncneo -1i @2,1 7g @e,2 -nfeyh -4o @b,1 72 -p59j4 -16 5 -p57y8 8 -qxu2o 6b 1b 5 1p -ncosn -9n @57,1 4w -ncosu 2u -p72 \
-390 1h 1b 17 -p8134 36q -m80 -36q -m80 0 -p72 0 1 2 1u 4 1v 6 7 1w 9 -gsg2h 2eh -gpoip 4f @5,2 -1b -gr335 4q 1w @1ch,2 -3n -igw2p 4w -ijnmp -1k o 7 \
-gpq3t 1k -ifj3d 5b 7 -god4h -b -ie641 67 6 7 -gtun5 -du -il275 4n o -iic89 61 -igz8x 62 1v 6 10 1w 9 -k9gm1 -ee -k6p29 5k -k9gm9 -1z -m0o69 1i o -lxy7d \
6o -lwl81 66 6 -m22qp -ae -lzcs1 co 4 1x 6 -imgrl -f2 -ijqsx cg 6 -invc1 -3i -il5dd aa 1x 6 -m3hb5 -7x -j1t -33p -m4vw1 3aq 1u 1b 1v 6 -phopt -ck -peyr5 \
c1 6 -pj3a9 -3v -j1t -36c 1v 6 -syp9d 39d -j1t -39d -fw1 0 @2,2 2 1u 1h 4 1v 1i 7 -gn055 2y1 -ict4p 6m -ibg5c -x -ifm9s 3a -lwmtc 2u 4 1v 1p -ia2yv -1o \
-i8pse 3c -p72 -3bi @3y,2 -m8e @2,3"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block098
