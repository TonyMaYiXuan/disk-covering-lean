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

/-! Deterministic central-range partition subtree with 3403 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block013
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (5 / 16), (267857142857 / 500000000000)], ![(723 / 800), (3 / 8), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨10407, String.intercalate " " [
  "1u 0 ut zk 1 b w 2 76epz5rz cre66i9s 0 8df 9vk 1 l 1s 2 vj5iyvt 1lf9rta8 0 gk7 jr4 1 15 3k 2 1du3gt55 2jvmu3nk 2 73bz3gf7 @l,1 2 74vcjb3l @3,1 1 17 3k \
0 gxh jr4 0 y1l 13i8 0 xob 13i8 1 29 74 1 2b 74 1 2d 74 2 3oa3va8r 6dp3394w 2 q5chhih 19xtf1ts 0 wxr @l,2 6nt 7wg 2 1sziur43 36ujjmkg 2 wvlsc85 @1i,1 1 \
2f 74 2 7bsj0n5b @1c,2 7fmym9u9 @3,2 7e3l6f5v @3,2 qoq6u1t @r,1 2 7h6c24in @6,2 3qz0e0xf @10,2 xjtx0wb @26,2 2p9 35s 0 1vwj 270g 0 1w9t 270g 1 n 1s 1 19 \
3k 1 1b 3k 1 2h 74 1 2j 74 1 2l 74 1 2n 74 0 8qp 9vk 0 har jr4 0 yev @20,2 ys5 13i8 2 71slnlqt @3o,2 ho1 @c,2 713 7wg 2 p2l2sft @2i,2 zip @f,2 78ps4xsj \
@1u,2 7a95ksgx @i,2 e8t fsw 0 1wn3 @1r,2 1x0d @1r,2 4h e8 1 4j e8 1 4l e8 0 dvj @i,2 1xqx @f,2 4n e8 1 4p e8 0 1y47 @r,2 1yhh @3,2 1yur @3,2 1 2 3 4 5 6 \
7 8 -lw5cr x2 -lur6l 1f @5,2 -r @5,1 1g 7 8 -nncwr -w -nlyql 1g @5,2 -s -nndb1 1h 9 6 7 -lurkv -j @2,1 q 7 -nlz4v k @2,1 q 6 7 a -ltdeo -k -ltdlu p @5,2 \
0 @5,1 q 7 a -nkkyo -4 -nkl5u q @5,2 -1 @5,1 r 5 6 b @1i,2 -5o -lw5r1 1g 8 -lxjx7 -s @5,1 1h b @1i,2 -x @1i,2 8 -norh7 -t @5,1 1i 9 6 -lw65b -i b @1i,1 \
1a -nndpb q 6 b a -lurz4 @1k,2 q @5,2 0 -lus6a q b a -nlzj4 -5 -nlzqa r @5,2 -1 @5,2 4 5 c @2x,3 -61 @2x,1 1i @5,2 @1a,3 7 8 -pekgr -x d -pd6al 1i @2,1 n \
@8,2 -1h d -pekv1 1j @2,1 n 9 c 7 e @1q,1 -15 @2,1 o @5,2 1 @5,2 7 d f -pd6ov -2 @2,1 @5,3 b @5,2 d @3,1 -c g @3,1 o @8,2 c @3o,3 -1k @3j,2 @24,3 @5,2 7 \
a -pbsio -4 d -pbspu r @2,1 p a -pd734 -r @8,2 s @2,1 o 5 c @3u,3 -6l @2f,2 @3u,4 1j b @2c,2 -z @29,1 1k 8 -pfz17 -v @5,2 9 c b @29,2 -h @2,1 n e @47,1 2 \
@2,1 o b @23,2 -2 h @23,3 c d -pel9b -b @2,1 o c @4c,3 -16 @4c,7 b @20,2 -5 d -pd7aa s @2,1 @28,4 @7,2 i 3 4 j 6 7 k -lte05 -5h f -lrzfp o @5,1 d @8,2 -b \
g @3,1 @8,3 7 l f m -nj6zn -f -nj76t q m -nklk3 -d @5,2 @b,5 r @b,2 -e @5,2 l g @7,2 -12 @c,5 -nklr9 r @b,3 -g @b,4 -d @b,1 q 6 7 n -ls013 -2f k -ls0fd q \
@2,1 p @8,2 -o @8,2 p @2,2 7 n l -nj7l3 -s @2,1 p l -nj7zd 2 @2,1 p @b,3 -p @b,4 1 @b,2 j 6 b @2r,2 -3i h @2r,4 @8,2 -a @6,2 @8,3 b l h @21,3 @27,2 @21,5 \
@b,3 -f @b,4 @2n,3 l o @2z,3 @c,7 @b,3 @y,7 r 6 b n -ltelj -2g @2z,6 @8,1 -o k -ltezt r @2,1 o b n l -nkm5j -s @2,1 @2o,6 @b,3 -o @2,1 o l -nkmjt 2 @2,1 \
q 4 j c 7 e @57,3 -3s @57,7 f @4v,7 @b,2 s e @57,3 -13 @2j,7 @b,3 @36,8 7 d f m -pbt43 -16 -paeqt r @5,2 -e @5,1 s @b,3 -g @6,2 @5,2 -f @5,2 d g @7,2 -14 \
-pbtb9 @c,4 @5,2 @b,3 -g @b,7 c 7 n e @5z,1 -2g @61,2 e f @6d,3 d @5,2 c @2,1 e @h,3 -13 @h,3 g @h,4 @5,2 @h,3 7 n d f -paf53 -16 @2,1 @5,3 c @5,2 d f \
-pafjd -b @2,1 d f p -pafjc d -pafqh e @5,2 -1 @5,2 n d g @m,1 -1i @2,1 e @5,2 @t,4 g @t,4 g @t,a j c b e @7j,3 -4f @4d,6 s @85,8 @b,3 e @7j,3 @5b,4 \
-nm04j @c,3 @b,3 -h @6,2 @b,4 r b d h @5b,3 @48,1 @5b,4 @4d,2 @b,3 @4o,8 d o @5b,6 -pd7oj @c,2 t @b,3 -h @b,7 c b n e @8b,1 -2g @8o,2 e h @4u,4 @5,2 \
@5b,5 @f,1 -13 @h,3 @8u,2 o @3,1 p @2,1 e b n d h -pbtpj -17 @2,1 e @5,2 c @2,1 d d h @4f,4 h @58,c @l,1 -1i o @3,1 q @q,3 o -pbu3t -b @2,1 e @5,2 c @5,2 \
3 4 q 6 7 k f r -lqm97 -6v -lqmnh q @5,2 -c @5,1 p @b,3 -e @b,3 -ls0tn @b,2 q k g @7,2 -12 @c,5 -ls17x q @b,3 -f @b,7 7 l f r -nhtt7 -15 -nhu7h q r \
-nj8dn -d @5,2 @b,3 -e s -nhu7g q -nhuel e @e,2 -q @8,4 d l g @a,2 -1f @t,5 -nj8rx r @b,3 -f @l,2 r @l,2 @t,4 -nj8rw @11,3 6 7 t k f -lqn1r -2y @2,1 e \
@5,2 c @5,2 k f -lqng1 -e @2,1 e f u -lqng0 c -lp92p d @5,2 1 -lqnn5 d t k g @m,1 -1f @o,2 @5,2 @t,2 d k g @r,1 -d @t,2 g @t,3 @o,2 @t,5 7 t l f v -nhulq \
-1j -nhusv d @5,2 1 @5,2 @b,3 -1 @b,7 l f u -nhv00 -r -nggmp d @5,2 1 -nhv75 d @b,3 -1 @b,7 t l g @v,2 -1g @v,1 e @5,2 0 @10,2 @b,3 @1b,2 @b,5 e l g \
@1b,3 @v,2 @10,5 @b,3 -1 @b,7 q 6 b k h @68,2 -4c @68,2 @6d,5 @b,3 -e @b,4 -d @5,1 r k o @7b,3 @n,7 @b,3 -f @i,2 @n,4 q b l h @5z,2 -16 @6d,1 @6i,3 -c \
@5,2 @b,3 -f @6o,2 @6t,5 l o @7,2 -13 @c,7 @b,3 @n,8 6 b t k h @5z,1 -2k -ls1m7 d @5,2 c @5,1 e k h @66,4 h @66,a t k o @m,1 -1g @o,2 @5,2 @t,4 o @t,2 \
-ls20h e o @t,6 -ls20g @t,3 b t l h @58,2 -1k @6o,3 -nj966 @6o,3 @b,3 @5o,4 @b,1 @5o,4 h @5o,a @b,3 @5o,7 e t l o @v,2 -1h -nj9db @1b,4 @5,1 e @b,3 -2 \
@6,2 @1b,3 @5,2 l o @1b,6 -nj9kg @10,3 @b,3 -2 @6,2 @b,2 0 @5,2 4 q @on,4 @cp,2 -4l @cp,7 -r @c4,5 f r w @i,1 -s @2,1 d @c,2 e @k,3 w @l,2 @2,1 @b,6 e \
@d1,3 -1h @d1,7 -r @d1,2 @8,2 @h,3 @u,2 -t @u,4 f @k,3 @15,6 @n,1 @15,3 7 d f r x @1s,1 -1k -p91d7 d s -p91rg f -p91yl d r x @p,2 -pafxn @b,3 e @b,1 e f \
r y @l,1 -t @n,6 e r y @l,1 -s @n,4 @y,3 d g @10,3 -1i @d,6 e @b,3 @o,4 -pagbw @o,3 g @10,3 -t @2,1 e @1n,5 @1b,7 @n,3 e c 7 t e @ed,3 -2z @eo,c @dd,6 e \
@eo,g e @5,2 @6e,3 t e @ed,3 -1h @1b,4 @10,3 @eo,5 @1m,6 e @eo,5 @10,6 @eo,5 @b,6 7 t d f v -p925q -1k -p92cv d @5,2 1 @5,2 @b,3 0 @b,4 @5,2 e d f u \
-p92k0 -r -p7o6p e @5,2 0 -p92r5 e @b,3 -1 y @c,2 @e,4 -e y @f,2 @2,2 t d g @11,2 -1x @11,2 @16,5 @b,3 -1 @b,7 d g @1h,3 @v,2 @1h,5 @b,3 -1 @19,5 @1h,3 \
@5,2 q @tw,4 @97,2 -4i @97,3 -nj8z1 @ak,5 @8,4 h @9f,7 @94,2 @k,3 @b,2 -s @b,4 f @b,2 e @gg,3 -1i @a,2 s @15,4 -s @8,5 o @u,3 -u @u,7 @k,8 b d h @8v,3 \
-1l @88,4 e -pagj1 @96,a @b,2 h @96,5 @c,6 @96,9 @b,2 d o @10,3 -1j @o,8 @1b,a o @10,3 -u @ah,3 @1b,7 @1m,5 g @b,2 c b t e @hv,3 -30 @hv,7 @i6,5 @ih,6 e \
@i6,5 @8v,3 @i6,8 @ah,8 @hv,3 -1i @hv,7 @b,3 -1 @b,7 @hv,4 @i6,g @b,3 b t d h @8k,2 -1m @8p,3 -pagq6 @8p,3 @b,3 @90,4 @b,4 d h @90,a @b,3 -1 @b,7 t d o \
@v,2 -1j -pagxb @10,4 @5,1 f @b,3 -2 @b,7 d o @v,2 -s @10,3 -pah4g 1 @5,2 @b,3 @1b,4 @b,1 @1b,3 2 3 z 5 6 10 @1lp,2 -g8 @1lp,2 @5,2 -r -lxkbh 1h 10 \
@1hv,2 -z @1i0,5 -norvh 1j @1lu,4 10 -nndpb @1lu,4 10 @1lp,2 -j -lus6a r -lw6jm 0 10 @1ha,2 l @1hf,3 -nne3k @1hf,3 5 6 11 @1c,2 -5t @1c,1 1i 8 -lyyhn -t \
@5,1 1j 11 8 -nq61n -10 @1c,2 @5,2 -u @5,1 1k 9 6 -lxkpr -h 11 -nos9r 1a @2,1 q 6 11 @1c,1 -j @2,1 r 11 @19,2 l -nneaq @1e,4 @5,1 s z 5 c @2l,3 -69 \
@1kg,2 @5,2 @14,2 1j 10 @1kg,2 -z -pfzfh @1kl,4 @5,2 9 c 10 @1kg,2 -g @1kg,2 @1kl,4 n 10 @1kd,2 -2 @1kd,2 @5,2 2 @5,2 c @33,3 @1ki,2 s @33,5 10 @1ka,2 -6 \
-pd7aa t a -pelnk -2 @1kf,2 5 c @33,3 -62 @2y,2 @33,5 11 8 -phdln -11 @1u,1 1l @5,2 -w @5,1 1m 9 c @3c,2 -g @2,1 r 11 d -pfztr k @2,1 o @5,2 3 @2,1 n c \
@3i,3 -15 @3d,2 @3i,5 11 @1o,2 -6 -peluq s @1t,3 @5,1 t i 3 z j 6 10 k -luskl -5j 12 @3,1 o @2,1 e @8,2 -b 13 @8,4 10 l 12 -nm04l -g @2,1 d 12 @1ah,2 b \
@1ax,5 -nm0bp s l 13 @f,1 -12 @h,2 13 @h,3 @c,1 @h,6 6 10 @1ix,4 @1ip,3 p n -lut5z @1ix,6 10 @1im,3 -t @1ix,3 @1im,3 p n l -nm0pz -p @2,1 @b,5 q j 6 11 \
@2f,2 -3l @2e,2 k -lw751 4 @2,1 o 11 l 14 @1y,1 -3 @20,2 @5,2 b @2,1 e l -nnep1 -b 15 @3,1 o @2,1 e 6 11 @1u,2 -1o k -lutk9 r @2,1 @22,4 @7,2 11 n @1l,1 \
-5 l -nm149 r @2,1 q @8,2 -p @8,5 z j @7o,3 @3v,3 -3y @1eh,5 @3e,2 @b,3 @1es,6 @b,2 e @41,3 -14 @7,2 @c,5 @b,3 -h @b,7 10 @56,3 -pd7oj -18 @1eh,5 -pd7vp \
t @b,3 @1es,6 @b,2 @5c,3 @7,1 -14 @7,1 @c,6 @b,3 -h @6,2 @5,2 -g @5,2 c 10 @1ff,7 @4v,2 12 @4w,2 @1ey,2 n e @3e,1 -14 @59,2 @e,2 3 @d,2 10 @1eg,3 -v \
@1ef,2 d 12 -pbu3t 3 @2,1 @5,3 d @2,2 n d -pd89z -14 @2,1 p d 13 @h,3 e @5,2 @1eu,3 j c 11 e 14 @3b,2 -44 @3b,1 t @5,2 -f @3g,2 @b,3 @3r,2 @b,6 e 15 m \
-nneoz -13 @7,2 @6a,1 -e @8,3 @8n,2 s @5,2 @k,2 t 11 d 14 @38,2 -19 @3d,4 @3o,3 @b,3 -i @b,7 d 15 m -pem8z -15 @c,3 @5,1 @c,3 @b,3 @n,2 u @5,2 @4b,2 u c \
11 @3x,3 -2h @3x,3 @7b,1 3 @7l,3 @b,2 -q @b,7 11 @3r,3 -v @3r,3 -pd8o9 3 14 @3m,1 q @5,1 e @45,7 @9,1 4 @2,1 q 3 z @ir,3 k 12 r -ltfe3 -6k @1ak,3 @5,1 \
@1b7,3 @b,3 @1av,2 q @5,2 @1b6,3 k 13 @7,2 -12 -ltfsd @n,4 @5,2 @b,3 -g @6,1 s @b,5 @dq,3 r -nkmy3 -18 @1ak,3 @5,1 @1ak,3 @b,3 -g @6,1 s @5,2 -e @5,2 l \
13 @7,2 -13 -nkncd @n,4 @5,2 @b,3 -g @6,1 @n,4 @5,2 6 10 t k 12 -ls1m7 @1bi,2 e @5,2 b @5,2 k 12 -ls20h @1ap,3 12 @1ak,2 c -ls27l @1ap,4 @5,1 e t k 13 \
@1bi,4 @5,2 @1bi,4 13 @t,4 13 @t,a 10 t l 12 @rl,2 -1m @rl,2 -nj967 0 @8,3 c @1a4,8 12 @ri,2 -r -nj9rl @rn,4 @5,1 d @b,3 -1 @6,2 @b,4 e t l 13 @13,1 -1h \
@2,1 e 13 @15,b 13 @15,7 0 @5,2 @b,3 -2 @1g,6 e @o0,3 k 14 @5n,2 -4g @63,4 -c @5,2 @b,3 @63,2 @6e,6 k 15 @6q,6 -lutyj @c,3 @b,3 @6q,4 @b,1 -e @5,2 @hz,3 \
@5n,2 -19 @5s,7 @b,3 @63,2 @6e,5 s l 15 @7,2 -14 @n,3 -nm1ij @c,3 @b,3 -h @b,4 @y,2 t 6 11 t k -ltg6n -2m 14 @3,1 q @2,1 f k 14 @5u,4 @5,2 c @5,2 @k,3 \
-13 15 @k,5 15 -ltgkx -d @2,1 e @5,2 c @5,2 11 t l 14 -nknqn -19 @2,1 f @5,2 b @5,2 l 14 @4e,2 -d @4u,7 @b,3 @4u,8 t l 15 @s,1 -1i @u,2 @5,2 @z,4 15 u \
-nko4w @z,3 -nko4x 1 @8,3 c @w,3 @5,1 0 -nkoc1 f z q @kw,4 @3i,2 -4t @15a,6 @8,1 -s @ay,2 @b9,4 @e,8 @8,5 e @b4,3 -1i @5c,7 @bf,4 s -nkncc @t,7 @8,2 \
-nknjh f @lb,3 r x @c,1 -1n -pbui3 @14m,7 @8,1 -s @8,2 s @8,1 f 12 r y @a,1 -v @k,4 @148,3 @b,3 -t @b,7 d 13 @x,2 -1j s -pbuwc t @15,4 -t @8,3 -pbv3h \
@2j,3 @14,2 @h,4 f @8,2 -u @h,4 f c 10 t e @by,3 -30 @1md,7 @b,3 @1md,8 @e0,3 @c9,8 @b,4 @6a,5 @6l,2 f t @c4,4 -1j @10,7 @b,3 @15i,9 @cf,8 @1b,3 @cf,8 \
@1b,3 10 t d 12 @13r,2 -1n @13w,6 @2n,3 @6,1 -1 @b,7 @el,3 -pah4g -r -pahbl @13w,4 @5,1 f @b,3 -2 @6,2 @b,4 e @qw,3 @v,2 -1k @152,2 @10,5 @b,3 @15i,2 \
@b,6 d 13 @1b,a @b,3 @1b,8 q @pt,4 @7w,2 -4m @8f,6 t @b,3 @d4,2 t @5,2 -f @5,2 e @dr,8 @n,3 @dr,b @pw,3 @6z,2 -1a @6z,5 @77,3 -pbuwd u @e,3 -h @7u,5 \
@82,7 f d 15 @a,2 -1k @o,1 t r -pd92j -f @5,2 @b,3 -h @z,2 @b,2 -g @5,2 c 11 t e 14 v -nknqm -2m @6m,3 @5,1 0 -nknxr @b,4 @88,2 f @b,5 @e7,4 @6x,8 @ei,c \
e @ed,2 -1j @2,1 e 15 @10,2 c @10,1 f @8,1 0 e @el,5 f @ed,5 @b,3 -3 @b,7 11 t d 14 v -pbvam -1p @6d,3 @5,1 0 -pbvhr @2e,3 @6,1 @6o,4 @b,4 d 14 @6o,4 \
@6d,6 @b,3 @6o,7 f @uk,3 @v,2 -1l @v,1 @10,5 f @b,3 -3 @b,7 d 15 u -pbvow -s @10,3 @5,1 0 -pbvw1 @2n,3 @6,1 @1b,4 @b,4 1 2 16 4 5 17 @2xg,3 -h9 18 -pd6al \
1k @2xg,4 -1j 18 @2v0,2 @2,1 o 7 8 19 -r5s0r -1m @2,1 n 19 f -r4dul y @2,1 c @5,2 c @2,2 @h,3 -1x @2,1 o 19 -r5sf1 x g @3,1 o @2,1 d 9 17 7 18 f 1a \
-pd6ou -1h -pbsbj s -pd6ov -f @8,3 b @8,2 @5,2 -f -pd6vz s 18 @2y8,2 -14 @2y8,2 g @h,3 @c,1 t @5,2 -g @h,2 7 19 f 1a -r4e8u -16 -r2zvj t @5,2 -g -r4efz s \
@b,3 -g @b,1 s @b,4 t 19 g @7,2 -14 @i,2 @c,5 @b,3 -h @6,2 @b,5 17 7 a 18 -pbsio -2c @2,1 o 18 -pbspu 3 @2zm,3 18 @2xf,2 @2,1 p @b,5 7 a 19 -r302o -t \
@2,1 p 19 -r309u 3 @2,1 q a 19 -r4en4 -s @2,1 @b,6 5 17 b @1fb,2 -6v @4x,5 @8,2 -1k @8,2 1l @8,2 b 8 -r76l7 -1n @4l,2 1l @4k,2 @8,2 -1l @8,2 1m @8,2 9 17 \
b 18 @30b,2 -13 @30b,2 h @41,2 c @41,2 @46,4 t 18 o -pel9b -14 @2,1 d @5,2 b @5,2 b 19 h @3e,2 -e @3j,7 @b,3 -i @b,7 19 o 1a -r5sta -15 @c,3 @5,1 @c,3 \
@b,3 @4h,4 @b,4 17 b @46,3 -2c @46,3 -pd7aa 3 @31v,5 @8,2 t @8,2 b @43,3 -u @43,3 -r4eua 3 @2,1 @4e,8 @9,1 4 @2,1 p 4 5 1b 7 8 1c @8k,1 -73 @93,2 1c f 1d \
-r4duk y -r4e1p t @3x,1 -g @8,3 c @8,2 1d -r5sf0 -h @5,2 @q,3 -2r @9c,2 1c @9a,2 y @9a,2 g @i,2 b @i,1 u @8,1 -h 7 8 1e @j,1 -20 -swzkr o 1e @13,3 z \
@13,6 u f 1d -svlek -i -svllp u 1d -swzz0 @5,3 @t,3 -2t @t,3 @19,3 @t,2 u @t,3 -r5sm5 u g @o,5 @5,3 -sx065 u 9 1b 7 1c @9s,3 -2a @5b,7 @b,3 @9g,5 @5,2 u \
1c @9s,3 -16 @7,2 @h,5 @a3,5 @b,6 7 1e @be,4 @10,7 f 1a -svlsu -h -svlzz u @5,2 -i @5,2 1e @1b,a u g @i,5 @s,5 1b 7 a 1c @ap,1 -2d @ar,2 1c @ae,1 4 f \
@ah,2 @2,1 d a 1c @6e,1 -16 @6g,2 @e,3 @d,2 7 a 1e @o,1 -u -su7mo p 1e @o,2 @d,2 d f -su7tu d @2,2 a 1e @t,2 -svm74 p 1e g @h,3 e g @f,1 c @2,1 e 5 1b b \
8 1c @b5,1 -7j @2,1 o 1c h @6e,1 z @6o,2 @5,2 b @5,2 @h,3 -1z @h,3 @g,2 @gf,2 @gh,3 b 8 1e @d,1 -21 -sye57 n 1e h @61,2 10 @61,2 @7f,2 h @5y,2 c @5y,2 \
@63,4 v @q,3 -2v @q,1 o 1e @11,2 10 @13,2 o -swzz1 c @2,2 9 1b b 1c @bv,3 -1f @c6,c u @bo,4 u 1c @bv,3 @59,4 @c,4 @b,3 @n,6 -r5t0f u b 1e @10,3 -18 @o,7 \
h @5x,4 v 1a -sx0da @5,3 1e @10,3 -17 @10,7 o @i,5 @5,3 -sx0kf v 1b b @66,3 -2d @66,3 @cm,3 q @b,3 -t @b,4 5 @cx,2 b @60,3 -v @60,1 q 1e @c,2 -svmea q \
@b,3 -u @6b,3 @b,4 i 16 4 j @lr,4 @32m,2 -6d @38k,7 @38v,5 t @5,5 18 @38k,3 -15 @33w,6 t @38v,b @m0,3 m -r30o3 -16 -r1mat s @5,2 -f -r30v9 s @b,3 -g 1f \
-r1mas t -r1mhx @8,3 -v 1f -r30v8 @8,3 19 g @a,2 -1k @o,1 t @n,3 @5,2 @b,3 @6,3 @5,5 17 7 n 18 @398,2 -2h @39d,3 1g -paf52 d -pafc7 e @5,2 -1 @5,2 18 \
@39e,3 -p @346,7 @b,3 @6,3 @5,5 n 18 @39k,2 -1j @39p,3 @10,2 c @10,1 @1a,3 @15,4 @39q,3 @15,8 @b,3 @15,7 f 7 @ro,3 1g -r1mp2 -1l -r1mw7 e @5,2 -1 @5,2 \
@b,3 @6,3 @5,4 f 19 f p -r1n3c -q -r1nah e @5,2 0 @5,2 @b,3 -1 @b,4 @5,2 f n 19 g @1b,4 @15,6 @b,3 @1b,9 g @1b,4 @15,6 @b,3 @1b,8 j @ou,4 @6q,2 -4l @6v,7 \
@3bd,5 @7t,4 @5,2 18 @3b2,3 @7t,2 @1rz,4 @n,2 @3bd,5 @b,5 t @pc,3 @6k,2 -18 @6p,4 @7t,2 t @b,3 -h @70,6 u 19 o @8g,3 @c,3 -r4f8j @c,3 @b,3 @n,4 @b,4 17 b \
n 18 @3bn,2 -2i @3bs,6 e 18 @3bn,3 -b @61,7 @b,3 -2 @b,4 0 @7h,4 @3bw,2 -1k @u,2 @5,2 @z,4 o p -pbu3s @z,3 -pbu3t 0 @8,3 c @12,2 @5,2 -1 -pbuax f b n 19 \
h 1g -r319i -1n @5x,3 @5,1 -1 -r31gn e @b,3 @5x,4 @b,3 f 19 h @5x,9 f @b,3 -2 @68,7 n 19 o -r319j -1l @2,1 e @5,2 d @2,2 19 o p -r31ns -a @6l,3 @5,1 -1 \
-r31ux f @b,3 @z,4 @b,4 4 j @pc,4 @4o,2 -4r @d4,d @9,5 @h,9 u @8,1 e 1c @da,3 -1l @a,3 -r312d e @i,3 @5q,2 @e,3 -h @e,4 @w,3 -w @8,5 @px,3 @b,2 -1m @1f,2 \
@17,2 @j,7 @1w,4 1h -su883 -w @2,1 e 1f -sstus g -ssu1x g m @a,2 1f -su8f8 u @8,1 f 1e @1l,3 -1n @1l,7 @2h,4 @8,2 @r,7 -su8md f @8,7 g 1b 7 @w6,3 @bu,2 \
-2y @ca,7 @6,5 @5,3 -2 @5,2 1c @dl,5 @6d,6 @6,3 @6d,7 f n 1c @da,3 -1m @7o,4 @10,3 @dl,7 @7t,3 f 1c @dl,a f @b,3 @1b,8 7 n 1e @27,3 @1c,2 @em,6 f 1g \
-ssu92 -1 -ssug7 @5,3 -2 @5,2 1e @2n,d -ssunc -1 -ssuuh @5,3 -2 @5,2 n 1e @2c,3 @ab,6 @2n,4 @16,3 g 1g -su8ti @1b,4 @2n,5 @2h,6 g @1b,9 g j @s3,4 @65,2 \
-4s @em,7 @ex,5 u @5,5 1c o @eh,2 -17 @c,3 @ex,6 @6,1 -i @6,1 v @5,2 @n,3 @s3,3 @g8,4 @10,5 v h @7a,2 -i -su8f9 v @5,2 -h @5,1 u 1e @1b,8 @n,3 o m -svmsj \
@n,4 @5,4 1b b n 1c @e1,3 -2i @ec,b @e7,2 @6z,3 @5,2 1c @e1,3 -p @5c,4 @41,3 @b,3 @5i,3 @b,5 n 1c o @v,2 -1m @v,2 @ea,1 -1 @8,3 d @8,4 1c @e7,3 -b @e7,7 \
@ei,b b @yc,3 @y,2 -1o @y,1 g @26,5 h @6d,3 -su90n @6i,4 @5,2 1e @gt,7 @11,2 @2h,4 @6d,4 p -su97s @7t,5 @29,3 -1n @29,3 -2 o -su8tj e @2,2 1e @2e,5 g \
@28,3 @23,1 g o @x,5 @5,2 -1 -su9ex f 16 4 q @vn,4 r 1i -p91d7 -7i @3e8,4 @3cx,4 1i @3e8,8 e f r 1j 1k @3ew,3 7 @5,2 6 @5,2 @i,2 8 @t,3 1j 1l @u,3 6 @5,2 \
7 @2,2 @h,5 18 g @1c,3 @34q,4 @3f7,5 @b,2 @3ev,4 @3ek,4 g r 1j @34q,2 1m @d,2 @18,2 @q,2 9 @1k,4 @34t,7 @b,2 @xe,3 r 1n @2a,2 -1l @2c,2 1k -r08x7 7 @2,2 \
s -r09bg 8 -r09il e r 1n @2a,2 @w,2 7 1l -r1nhn 7 @2,1 6 @h,2 9 @h,2 f r 1o @u,2 -t @2,1 @z,a @h,3 @u,2 -u @w,2 @z,9 @tl,3 r 1n @2p,2 @39g,2 7 1m @h,2 \
@l,2 @1i,5 r 1n 1p @1z,3 6 1p @10,3 7 s -r1nvw @h,3 g r 1o @u,2 @1i,3 @z,b 1o @u,2 @h,3 @z,a 17 7 t 18 @3gb,3 -31 @3eu,7 @b,3 @365,2 @5,6 18 f u 1i \
@34v,2 @2,1 e 1i -p7o6p 0 @3ge,5 1i @3f5,4 f u 1j @a,2 @k,2 1j @k,5 @b,6 @l,1 @36q,4 18 @3gq,3 -1y @3h1,i 18 @3h1,4 @1l,5 @1t,5 f @2,1 @3hi,4 -e @1f,2 \
@h,6 @8,5 7 t 19 f v -r09pq -1z 1n @19,2 -r09wv e @8,2 -e @5,2 @e,3 -1 @6,1 @5,6 19 f u 1n @3n,2 -r0a40 e 1n @31,1 1 -qyvqp e @b,3 -f @b,3 @1e,1 1 -r0ab5 \
e f u 1o @a,1 @c,3 1o @l,1 @n,4 @b,6 @l,1 @n,3 t 19 g @22,3 @1z,4 0 @5,2 @b,3 @1z,9 g @1z,7 @1o,4 u @8,1 -e @8,2 e @8,2 g @9,2 -f @1i,2 f @h,4 @8,6 q \
@12b,4 @cj,3 -53 @3gm,7 @cu,5 @2d9,5 f h @cu,4 @c,7 @b,5 @3hv,5 f 18 o @10,3 -1k @o,8 @1b,a o @10,3 -v @10,7 @1b,b b 19 h r 1n @c,1 -1n 1q @ai,1 e @ak,4 \
8 -r1o31 @eg,3 @s,2 @d,2 @b,2 f @b,2 h r 1o @o,2 -v @o,2 @5,2 @bd,6 @i,1 @bu,3 @bt,3 @t,3 g @b,2 19 o @16,3 -1l @d,1 d @d,4 @1h,6 @b,6 o @10,3 @1g,2 \
@10,5 @f4,3 @b,9 17 b t 18 @3it,3 -32 @3j4,c @2cb,3 @cz,4 @3it,3 @3ht,2 @3tf,3 @3j4,7 @ax,8 @j,2 t 18 @3iw,3 -1l @2de,4 @2eu,2 @3j7,6 @2dp,6 18 @3iw,3 \
@3ki,4 @3iw,3 f @b,3 -2 @1p,3 @b,4 b t 19 h @9n,2 -1n @a3,3 -r1oa6 @a3,3 @b,3 @a3,4 @b,1 @a3,4 h @9b,2 -r @9s,5 @a0,3 @9i,2 @e,3 -1 @b,4 0 @b,2 t 19 o \
@y,2 -1m -r1ohb @13,4 @5,2 @b,3 -2 @b,4 0 @5,2 19 o @v,2 -s @v,2 u -r1oog @10,3 @b,3 -2 @b,7 4 q @16h,4 r 1r @le,2 -4u @lj,5 @jk,8 1r @lj,9 @h,6 f r 1s \
@u,2 @i,3 @5,2 @kj,7 @h,3 @u,2 @96,3 @z,9 f 1c g r 1r @le,2 -1m @lj,b @2g,3 @lj,4 @mi,a f g r 1s @u,2 @1i,3 @5,2 @i,8 r 1s @u,2 @h,3 @z,a 7 1e f r 1t \
@2v,2 -1n @30,4 @2j,8 r 1t @30,f f r 1h 1k -srgh7 -v -ssv1n 7 @5,2 7 @5,2 s -srgvg 9 -srh2l @h,3 1l @a,1 @h,2 6 @5,2 8 @5,2 @h,2 a @h,2 1e g r 1t @2v,2 \
@1z,3 @3z,6 @2j,1 a @1z,4 @2v,2 -w @30,9 @h,3 g r 1h 1m @1b,1 -w @1u,2 @1w,3 -ssvfw h @1w,4 @d,3 e @b,5 1b 7 t 1c @k6,3 -33 @kb,7 @ml,b 1c f u 1r @96,2 \
@km,2 1r @ly,5 @k5,2 1r @k5,4 f @av,3 @e,4 @ap,4 1c @lv,3 @c3,2 @19,6 @m6,b 1c @lm,3 @ap,4 @10,3 @lx,4 @16,3 @c5,4 f 7 t 1e @w,3 @1c,8 f v -srh9q -1 \
-srhgv g @5,2 -2 @5,2 1e @w,3 -s @2c,1 @11,6 f u -srho0 0 -sq3ap @5,3 -1 -srhv5 f t 1e @2c,3 -1o @2n,9 @16,1 0 @16,1 @1g,5 @6n,3 @2n,4 @5,3 @1b,3 g @16,4 \
@5,3 -2 @5,2 q @1ah,4 r 1r @kw,2 -4x @l1,b @bc,3 @jq,9 h r 1s @c,3",
  "@kp,3 h @n,3 @b,a 1c o @10,3 @8t,2 @l1,7 @1b,9 g o @10,3 @8z,2 @1b,h b 1e h r 1t @c,1 -1o @11,4 @p,4 @b,2 @10,2 @b,6 h @9g,9 -ssvn1 @9r,a @b,1 g 1e o \
@10,3 -1p @1b,h g o @10,3 -x @10,7 @b,b 1b b t 1c @la,3 -34 @la,7 @ll,b 1c @ll,4 @97,7 @li,5 @9t,5 @at,3 @l7,3 -1o @l7,7 @li,5 g @lt,5 1c @l7,3 @1b,4 \
@l7,1 @15,3 @b,3 @1b,4 @li,4 b t 1e @2c,3 -1p @27,1 @11,4 @2n,4 @9d,4 v -ssvu6 @ay,3 1e @2c,3 @c5,5 @16,2 g h @ao,5 @9n,5 t 1e @2c,3 -1p @o5,6 g o @16,2 \
-2 -ssw1b g @1b,3 @5,2 1e @o5,8 @1b,3 o @1b,6 -ssw8g @1b,3 2 16 z 5 17 @46v,3 -hk 18 @44s,2 @2,1 n @2rf,3 @7,2 10 @2r4,2 -11 19 -r76zh 1n @2,1 n @2rc,4 \
@8,3 o 9 @x,2 18 -pel9b -13 12 @470,2 @2qs,2 @8,2 -b 13 @8,4 10 19 12 @2cr,2 -f @2cr,2 -r5stb -h @8,3 c @8,1 @2qa,4 @5,2 19 13 @f,1 -15 @2,1 d @5,2 c @5,2 \
17 @47v,3 -1j @2qa,5 @465,2 -r @465,2 10 @2q4,3 -6 @2q4,6 q a -r5t7k -t @8,2 u @2df,2 5 17 @487,3 -71 @33,1 1n @5,2 -x @5,2 11 8 -r8l5n -13 @30,2 1o @30,2 \
@8,2 -1m -r8ljx 1o 9 @r,2 18 -pfztr -f @48g,2 @5,2 2 @5,2 11 19 14 @28,1 -2 -r77dr e 14 @3,1 b @2,1 d 19 @3,1 -b @2,1 o @t,2 @2c,2 -14 @2c,2 @5,2 -3 @5,1 \
u 11 @26,2 -7 -r5teq u @5,2 -3 @5,2 z 5 1b @56,3 -6n 1c @4y,4 @1y,3 @8,2 @26,3 10 @2k1,3 -1q @2k1,3 12 @b,1 11 @2,1 c 12 -syejh c @2,1 d 8 -szspn -21 1e \
@b,1 1p @8,1 p 9 1b 10 1c @57,3 -13 @5f,2 @2ib,5 @b,3 -i @b,7 1c 13 @2k9,3 @62,4 @8,3 @62,2 @k,5 v 10 1e @x,3 -19 @18,9 @2je,4 @5,5 1e @10,3 -17 @v,2 \
@1p,4 v @b,2 @i,1 -j @n,7 1b 10 a 1c @43,1 -2d @2,1 @2jv,5 @6o,4 1c @4e,2 @2,1 q 10 a 1e @a,1 -w -sx0rk @2k3,8 @b,1 -u @b,1 p 1e @l,1 6 -sx0yq q 5 1b \
@70,3 -7c @4u,2 1p @52,4 -1o 1c @71,1 1p @2,1 p 11 @4l,2 -1s @4l,2 1q @4l,1 o @8,2 -1p 1e @f,1 1r -szt3x o 9 1b 11 1c @74,2 -12 @79,7 1c @79,2 15 @3,1 p \
@8,2 11 1e 14 1a -r77dq @as,2 v @a,1 -i @8,2 -syexq c @3a,1 w -syexr -j 1e @o,2 -c @11,2 15 @9,1 c @2,1 d 1b @7u,3 -1i @3c,2 v @3c,2 @8,2 -u @7,2 11 a \
@33,1 -7 @33,2 w @33,2 @8,2 -v @5,1 w i 16 z j @d0,3 @4b5,3 -5p @2ek,4 @4ai,3 @4bg,5 @475,6 18 @4b5,3 @475,4 @4bg,7 @475,4 @y,4 @du,3 @1yi,2 @2fi,4 @1zy,2 \
-r4ffp u @b,3 @1zy,2 @209,4 @b,2 19 13 @7,2 -16 @7,2 @1za,3 @5,2 @b,3 -i @6,1 @20l,4 @b,2 17 10 n 18 12 -pbtpj -2h @5qf,2 @5,2 @4c9,2 d @b,2 -pbu3t -a \
@4c7,3 @2eb,2 d @2eb,2 @8,1 -1 n 18 -pd89z -16 13 @4cs,2 @5,1 e 18 @4c8,2 @5r7,3 @5,2 @4cu,2 e 10 n 19 12 -r319j -19 @2dm,2 @5,2 c @5,2 @b,2 @1wq,3 @1yo,2 \
@1yt,5 @b,3 @1ww,2 @b,6 n 19 13 @s,1 -1m -r4ftz e @5,2 d @5,2 @b,2 -r31nt -b @2,1 e @5,2 d @5,2 j @fi,3 @4ch,3 -4a @4p,7 @b,3 @4gg,7 u 18 @4cs,8 @c,3 \
@4cs,b @gi,3 @4k,2 -1a @50,4 @5c,3 @b,3 @50,2 @5n,7 15 m -r5tsz @5n,4 @5,1 @5c,2 v @b,3 -j @5n,3 @b,4 17 11 @4x,3 -2i @2,1 q 18 @4de,2 3 -pd8o9 f @5,2 c \
@4dj,3 @5e,3 @h,3 @4dj,4 11 n 19 @3y,1 -w @2,1 r 19 14 @3t,1 3 -r4g89 f @5,2 c @5,1 e @h,3 -17 @h,3 @9,1 4 @2,1 r z j @h3,4 @2l,2 -45 @2q,7 @8o,4 @81,7 1c \
@8d,3 -17 @c,6 v @b,3 @31,4 @b,4 @h6,3 @4c,4 @d,6 12 @28h,3 -svmzp @28m,4 @5,1 w 1e @10,3 -18 @n,4 @1s,2 w 13 @i,2 -j @i,2 @s,5 1b 10 n 1c @8j,2 -2i @7m,2 \
@5,2 @2ma,2 e @b,2 @2ma,3 @88,2 @3p,1 -1 @8,3 d @8,4 n 1c @8d,2 -18 @8i,7 @b,2 @g,1 -a @8i,7 10 n 1e @1c,2 -1a @a5,3 -su8tj d @26v,3 @1h,5 g @m,1 -2 12 \
-su97t e @2,2 n 1e @19,2 -19 @1e,3 @q,2 -svndz e @b,2 @1e,5 @n,4 j @hu,4 @3h,2 -4g @dl,6 v @8l,5 @4k,6 1c @8a,3 @49,4 @8l,9 w @5,2 @4k,3 @il,3 @v,2 -1b \
@d,3 @15,4 14 @5k,b @1b,a w 15 m -sx1cz -k @5k,3 @5,1 @n,2 x 1b 11 n 1c @3a,1 -2k @8m,2 1c @8y,2 @8n,2 e @5,2 d @98,2 @h,3 @3t,2 r 1c @9,1 5 @93,2 11 n 1e \
@a,1 -x @40,1 r 1e @o,2 @d,2 e 14 @3y,1 d -svns9 f @h,3 -1a @h,1 s 1e @9w,2 @b,1 s 16 z q @jw,4 r 1i -pbui3 -6s @49h,8 @b,2 @49h,8 12 r 1j @4a4,3 @1vs,8 \
@41w,2 @b,4 @n,3 18 13 @10,3 -1k @10,3 -pbuwc @d,2 @49q,9 13 @x,3 -w @x,3 @k,5 @1j,6 @b,2 @n,2 @l5,3 r 1n @c,1 -1o -r3223 @18u,5 e @b,3 -u @b,1 @1a3,6 12 \
r 1o @a,1 -w @c,7 @b,3 -v @b,7 19 13 @10,3 -1m @d,3 -r32gc @1wr,5 @20,2 @b,5 -r32nh g 13 @10,3 -x @c,4 @193,4 @1m,6 @b,2 @n,1 f 17 10 t 18 @4a2,3 -32 \
@4ad,c @1vo,6 @n,2 @4ad,k f @pt,3 @v,2 -1m @4ad,a @4bo,7 f @n,2 @4ad,k f 10 t 19 12 @175,7 @19s,3 @b,3 @1va,5 @17g,3 @n,2 @170,2 -s -r1ovl @19h,4 @5,2 \
@b,3 -2 @b,7 @152,3 @v,2 -1n @1b,7 @b,3 @1b,9 13 @1b,a @b,3 @1b,2 g @18r,3 @b,2 q @ot,4 @8y,2 -4t @8b,2 u @4bb,4 @96,3 @8,2 f @h,3 -w @9,5 @4jl,5 @8,3 18 \
@4bh,3 -1l @4bh,7 @b,3 -i @6,1 v @b,5 @p5,3 r @7b,1 -1a @7b,2 u @7b,2 @8,2 -v @8,4 g @h,3 -x @9,5 @8,2 -w @8,2 v @p,2 19 15 @a,2 -1n -r32gd v r -r4gmj -g \
@5,2 @b,3 -j @b,7 17 11 t 18 @4aq,3 -2o @4aq,6 f @4b1,8 -1 @b,2 @n,2 @4b1,9 f @4b1,8 -1 @5,1 g t 18 @4aq,3 -1n @4b1,a -2 @b,7 @n,2 @4b1,j @5,2 11 t 19 14 \
v -r32um -1q @71,3 @5,1 0 -r331r @2n,3 @6,1 @7c,4 @b,4 @n,2 @6w,2 -r @7c,4 @71,2 g @b,3 @8n,a 15 @v,2 -1n @v,2 @5,2 -1 @5,1 g @b,3 -2 @b,2 -r32un -1 @k,2 \
u -r338w -c @89,3 @5,1 @18,3 15 @18,6 @b,1 @18,3 z q @t2,4 r 1r @5p,1 -52 @fn,4 @en,4 @b,2 @g9,5 @b,3 12 r 1s @c,3 @h8,5 g @b,5 @n,6 1c 13 @10,3 @hw,2 \
@fy,5 g @1b,5 d @b,2 i @7y,2 13 @10,3 @gl,7 @8i,3 @8q,3 @8i,2 g @ub,3 r 1t @c,1 -1q @1m,6 g @b,3 @x,4 @b,1 i @2k,4 1h -su9m3 -x @2,1 @1pz,3 i @1rl,4 @b,8 \
g 1e 13 @10,3 -1p @1x,c w @2h,4 @w,2 s -sua0c w @15,3 @8,2 -sua0d w 1b 10 t 1c @fv,3 -2p @ek,7 @g6,5 @1py,7 @fv,3 @7j,7 @g6,4 @6h,3 @b,5 t 1c @fv,3 @1r9,8 \
@g6,5 @1b,5 g @n,2 @g6,k g 10 t 1e @2c,3 @a6,4 @2n,6 @1py,a @it,5 @2c,6 12 @1pt,3 -sswfl g @5,5 t 1e @2c,3 @1b,2 @2c,3 @2h,3 13 @1b,b @2n,5 @2c,6 13 @16,2 \
-2 @16,1 h @5,5 q @xq,4 @62,2 -52 @7z,5 @6a,3 @fz,1 w @e,3 -i @e,a 1c @gp,3 -19 @gp,4 -h @c,2 @b,3 -i @b,7 @xw,3 @d,2 -1c @8,2 @5,2 @d,3 14 @7d,2 -j @7d,1 \
x @5,2 -i @7i,2 1e @10,3 -1a @i,1 x @10,2 @15,2 @1b,3 @n,5 -svo6j @n,2 @xw,3 t 1c @fd,3 -2q @47,3 @ed,4 @fo,8 @6u,4 @fd,3 @47,8 @fo,5 @b,6 t 1c @fd,3 -1p \
@fd,3 0 15 @3,1 d @2,1 f @e,2 @m,2 @fi,d g -r338x -1 11 t 1e @20,3 -1c @1v,2 @gd,2 14 -suaen e @2,1 f @e,2 @10,6 @22,5 -ssw8h -2 @2,1 f t 1e @1o,2 -1a \
@1o,2 15 @t,5 15 -r1ooh -c @1f,1 f 15 @l,1 e -suasx g"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block013
