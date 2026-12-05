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

/-! Deterministic central-range partition subtree with 990 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block003
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), 0, (267857142857 / 500000000000)], ![(723 / 800), (1 / 8), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨3117, "1d 2 1i553lft 2jvmu3nk 0 21p 2gw 1 1 g 0 3wr 4xs 1 1 w 2 76epz5rz cre66i9s 2 3oa3va8r 6dp3394w 0 805 9vk 1 3 1s 1 3 w 0 1iz 1z4 1 5 1s 2 \
vj5iyvt 1lf9rta8 1 7 1s 2 7fmym9u9 @r,1 0 ut zk 0 8df @r,2 1 1s 0 8qp 9vk 2 73bz3gf7 @16,2 q5chhih 19xtf1ts 0 ho1 jr4 0 gxh @3,2 har jr4 1 9 3k 1 b 3k 2 \
1du3gt55 @26,1 1 d 3k 1 f 3k 2 wvlsc85 @1f,1 0 zip 13i8 2 7h6c24in @1f,2 713 7wg 2 7v0p0sm3 @16,2 1x7stch5 36ujjmkg 2 40l3e3nt @2f,1 2 y821pkh @l,1 2 \
7rxy539b @c,2 3z1py8zf @9,2 1mg6qdqh @13,2 7 3k 0 gk7 jr4 2 3tnwwrm3 @c,2 1kanwzl5 @3l,2 ys5 13i8 1 v 74 1 t 74 2 1zwpc35t @13,2 85sb3rcr @1f,2 1 2 3 4 5 \
-g5nvm 5k -g5po1 1k 5 -hya02 -m 6 -g5pnt 1p -g5r1t 17 4 5 7 @a,1 -1t -jqw4i 1k 6 -hybs9 s -hyd69 1a 5 7 @9,1 -2c 8 @3,1 1i @2,1 r 6 -jqxwp c 7 @r,1 1k \
@h,1 2e 3 9 5 -hzoki -81 @r,2 2a @a,1 15 5 a -g9vky -28 -i134y 1f 6 -hzqcp 15 a -g75m9 1j @e,1 27 9 5 7 b @12,1 -4p -jsaoy r b c -lji8t 12 -jqwwy 1r @5,2 \
-w @5,1 1v 6 7 @13,1 -1e @1i,1 2c 7 @s,1 -j -jqzap 2k 5 7 d c -jsaot -5w @j,1 1q c -jtp99 -t -jsbhe 1s d @u,2 -p -ljj1e 1z c -lkwt9 -10 @5,1 26 6 7 @x,1 \
-1j d @3,1 2h -ljk15 16 7 @10,1 -1o d @3,1 2n e -jqzal 18 -jr035 12 2 f 4 5 g h @24,1 -bl @2,1 p h @15,2 18 @1g,1 1u @5,2 -z @1a,2 6 g @12,1 -1i @2,1 2k \
g @24,1 -o h @12,1 2p @2,1 14 5 g 8 @m,2 -7d @2v,4 -x @r,1 1x @b,3 @27,2 26 c -nc4d9 -16 @27,3 @12,3 8 @25,1 2m @2,1 14 g 8 @16,1 -1p @13,2 8 @3,1 1o \
@2a,2 15 @2a,1 13 4 5 i @23,3 -88 @w,1 27 @11,2 -18 @5,1 28 h @6,2 -p j -nc55r 2b -ljjfm 17 @8,2 -2i @8,2 2e -nc5k2 16 6 i h @1e,1 -2q k -ljk11 14 -ljkmh \
14 h @6,2 l @6,1 15 k -nc65h -2 @5,1 17 i h @1n,2 -2w @1n,2 @5,2 2 @5,1 14 h e -ljlf1 o -ljm7l 16 @5,2 -1 l @c,1 16 @8,1 1j 5 i 8 @1m,2 -ba -nc55u 28 \
@5,2 -19 @1r,2 2c @1r,2 8 c l @a,1 -1z -p4qhp 1d @c,2 13 @c,2 c l @9,1 -2k @2,1 1c @b,2 14 @b,1 19 6 i 8 @26,2 -2q @26,3 @5,1 -1 @5,1 16 8 @2c,2 j -nc6qx \
17 k l @2i,2 @2,1 1g @2q,2 -8 @b,1 1h i 8 @27,2 -4d @26,1 15 @5,2 1 @2h,2 8 e l @7,1 m @2,1 1h l @a,1 -a @2,1 1i @b,3 -1j -nc7jh @b,5 1j f 9 5 g @9a,3 \
-gg @4y,1 22 @2y,2 -12 @5,1 25 b @6,2 -s @59,2 @5,2 -17 @2m,2 2a @58,2 6 g b @6j,1 -2o @6g,2 b @2m,2 1k @53,2 @5,2 1 @2w,2 g b @6m,1 -2t @4u,2 17 @4z,2 b \
@2d,2 i @2i,4 2 @2i,2 5 g d @1d,2 -9g @1i,4 -15 @1i,2 29 @1i,1 16 @e,3 -23 @6r,5 c m @9,1 -2h @4o,1 1b @4o,4 @22,3 d @1s,2 -2n @1x,4 2 @1x,2 d @4o,2 d \
@4u,2 @5,2 1 m @76,2 @4l,1 1f g d @1y,2 -49 @73,2 @5,2 4 @23,1 15 @b,3 g m @2a,2 @2,1 1g e @4r,2 -1e @2,1 1g @b,2 -9 @b,2 9 5 i b c n @22,1 -ak @22,1 1a \
@71,4 17 @b,3 -2i @2d,6 18 b @7d,3 -24 o @d,2 @2,1 k j -p4ra7 n l @7h,2 @2,1 1f c l p @d,1 -44 @f,2 p q -p4qhn s -p4qvx 1b @5,2 -r @5,1 1c j l @r,1 -o \
@2,1 1e @t,2 -4 -p4roi 1f 6 i b @38,2 -45 @37,2 @5,2 -1 n @6,1 18 @3d,2 b @8a,3 -z @8a,3 @a,1 -7 @8a,2 @b,3 -1k -p4s9x @b,4 p @c,2 @2,1 l i b e n @3i,1 \
-4x @3k,2 n @3k,3 1h @b,3 -1h @8o,2 @b,5 b @8p,3 -z @8p,1 1i @8p,2 -9 @bu,2 1i @2,1 m e l @c,1 -25 p @94,2 @2,1 m l p @d,1 -u @f,2 p -nc8c1 w @2,1 m 5 i \
d c n @3m,1 -ci r @4u,2 @46,5 n @46,3 1e c n s @d,1 -40 @f,2 s @41,2 r @41,1 1a @5,2 -q @4b,2 j n @r,1 -n @2,1 1d @t,2 @46,2 1e d c l r @k,2 -3o @4v,6 1b \
r q -qxcm3 -j @51,2 @5,2 -s @56,5 @10,2 1e l @y,1 -3 @56,2 c l s @j,2 -47 @o,7 @b,3 -k -qxd0d 1d @5,2 -t @5,2 @z,3 -m -qxden @z,4 s @10,2 @2,1 l 6 i d k \
n @5j,1 -4q @2,1 1f n @5e,1 -6 @66,2 @b,3 -1h @b,4 -5 @b,2 d @66,3 -12 r @67,2 @2,1 l l r @e,1 -r @2,1 m @5,2 v t -nc6qv m -nc755 o k l s @j,1 -2u @2,1 m \
@5,2 u u @6,2 @2,1 q l s @o,1 -1h @t,2 s t -p4svb v @r,2 @5,2 -2 -p4t9l o i d @70,3 -5m @67,1 @7b,3 -8 r @71,2 @2,1 n e n @c,1 -24 s @6o,4 n s @6o,3 n s \
@6m,1 u @2,1 n d e l r @h,1 -1o @2,1 n @5,2 v u @p,2 @2,1 r l r @k,1 -1l @m,2 r v -nc8bz w -nc8q9 n @5,2 -1 @5,1 o e l @1f,2 -2u w @r,4 s @x,2 4 @6,2 \
@5,2 -4 @12,3 s @s,2 -1l @s,2 @x,5 @b,3 8 @b,7 1 2 x 3 4 -ed6ip -rp y -g5smx 1f -ed83l 19 4 @6,2 12 7 @7,1 1j -g5u81 2p y 7 @9,1 -29 -hyerd 2n 7 @9,1 -t \
@2,1 2q 3 4 z -cknk9 -86 -ckp5d 1b z -ed9op n -edb9t 1g 4 z 7 @7,1 1g @2,1 2u 7 @f,1 -15 @c,1 2z @b,3 -2a -g5vt5 2w 7 @9,1 -13 8 @c,2 @2,1 1b x 3 9 @1o,2 \
-c5 a @1o,1 1f @1d,1 2k y a @9,1 -1y @1o,1 2i a @9,1 -s @2,1 2n 9 y 7 @a,1 -1m b @3,1 2o @2,1 19 @23,2 -21 b -hygch 2t @2,1 19 y 7 d @d,1 -3l @2,1 1a d \
10 -hyer9 1i -hyfjt 11 10 -jr0vp 8 -jr1o9 13 7 d @r,1 -33 @o,1 1a d 11 -hygcd 1l -hyh4x 12 @5,2 9 @5,2 3 9 z a @2j,1 -bd @2,1 2p a @2u,1 -10 @2g,1 2s \
@b,3 -1z @2u,1 2s a @9,1 -11 d @3,1 2w @2,1 1d 9 z 7 @d,1 -2y b @3a,2 12 -g5vt1 1c -g5wll 10 7 b @h,1 -3d @2,1 1c b -g5xe9 1p 13 -g5xe5 1d -g5y6p 10 z 7 \
d @o,1 -4o @o,5 d 12 -hyhxh m @6,1 12 @5,2 b -hyiq1 12 7 d @u,1 -3e @u,2 1e @u,1 z d @6,2 p @10,2 @5,2 d @5,1 12 2 x f 4 y g @3n,1 -d2 h @3,1 2u @2,1 16 \
g @3g,1 -22 h @3h,1 2y @3b,2 18 @3b,1 11 y g 8 @g,1 -4u @2,1 17 8 @45,2 1o @4a,1 13 @5,2 4 @4a,1 @vf,3 @r,1 -34 @r,5 8 @6,2 q @4d,4 6 @5,1 14 4 y i h \
@t,2 -3x @t,2 @5,2 3 @5,2 @b,3 q l @7,1 15 @2,1 1k 10 l @9,1 -1j -ljn05 1k @b,2 -e @2,1 1l i h @15,2 -4r @15,1 13 11 -jr2gt 5 @5,2 h 11 l @c,1 t @9,1 1l \
l @a,1 -g -jr39d 1m 11 l @9,1 -1j @b,7 y i @2u,3 -6x @1k,2 10 n @1x,2 @2,1 1i n @9,1 -d @2,1 1j 8 @1u,3 -v @1u,4 -d -ljnsp @25,3 @9,1 @25,2 1j @b,2 -c \
@b,2 i 8 @20,2 -4q n @3b,2 @2,1 1l 11 n @9,1 -1g @2,1 1k @b,2 -f @1r,1 1k 8 @23,3 -u @23,3 @a,1 @c,2 @2e,5 14 @c,2 @2,1 n @e,2 -11 14 @f,2 @2,1 n f 4 z g \
h @7e,1 -eb @2,1 18 @5,2 1u @7j,2 19 @7d,1 11 g h @85,1 -3f @2,1 1a h @7d,1 1w @72,2 1a @72,1 11 z g 8 @o,1 -4w @o,2 1a @o,2 8 @82,2 s @87,4 8 @87,2 g 8 \
@u,1 -3f @u,2 1b @u,2 8 @6,2 u @82,2 @5,2 a @5,2 4 z i h @t,2 -3v @t,1 13 @5,2 6 @5,2 h 12 l @7,1 w @2,1 1n l @a,1 -j @2,1 1o @b,3 -1j -jr41x @b,3 -i \
@b,2 i h @18,2 -55 @1j,2 13 -hyjil 9 @1d,2 h 13 l @c,1 z @9,1 1p l @a,1 -l -hykb5 1p 13 l @9,1 -1i @b,6 1q z i 8 12 n @1d,1 -72 @2,1 1m n @1d,3 1m @b,3 \
-1g @b,4 -h @b,2 8 @20,3 -t @20,4 @c,2 @2b,3 @9,1 -1k 14 @3,1 1o @2,1 n @e,2 -14 14 -jr4uh 1o @2,1 o i 8 13 n @26,1 -5u @1v,1 1o n @1v,2 @2,1 1p 13 n \
@9,1 -1g @2,1 1n @b,2 -k @2h,2 8 @2i,3 -s @2i,3 @a,1 @c,2 1q @b,3 -1j @b,6 1r x f 9 y g b @9g,2 -ho @ca,1 12 @5,2 6 @bc,2 @b,3 k @9r,3 @cl,2 m @bh,3 1i g \
b @b6,2 -4n @cg,4 8 @b6,2 b @9c,2 @9b,3 11 m @6,1 6 @2,1 1j m @99,4 y g d @14,2 -6m @19,4 5 @17,2 @2,2 1h d 10 m @a,1 -z @am,1 1h @1l,2 -b @1l,2 10 m \
@9,1 -1e @b,5 @ax,1 1i g d @1l,2 @1w,2 14 11 15 @1x,1 7 @8,1 1i 15 @9,1 -d @1l,1 1i d @1x,3 -y @1x,3 @a,1 @c,2 1j @b,3 -1e @b,6 1k 9 y i b @d4,3 -5v \
@1k,1 @d4,3 -c @d4,2 10 n @9,1 -1g @b,5 @cs,2 b @d4,3 -y o @d5,2 @2,1 n l @d,1 -y o @g,2 @2,1 n 10 l p @d,1 -26 @2,1 m @5,2 x u @l,2 @2,1 s l p @j,1 -1q \
@l,2 p 16 -ljnsn y -ljo6x n @5,2 0 @5,2 i b @dy,3 -61 @dy,3 @2f,1 -e @2,1 @e9,4 -1h @b,5 p @c,2 @2,1 o b 11 l o @e,1 -1k @5o,2 o -ljol9 y @2,1 n l o \
@e5,2 @j,2 @5,2 z @e7,2 11 l p @g,1 -27 @i,2 p u @o,3 t @5,2 -5 @5,2 l @1c,2 -1u @t,2 p 17 -ljpdr y -jr3nl n @5,2 1 -ljps1 n y i d @46,3 -8e r @47,2 \
@39,2 n @3u,2 r @3,1 1j @2,1 o 10 n s @d,1 -24 @f,2 @5,2 v 18 @3u,3 r n s @j,1 -1o @3u,2 @5,2 w @3r,2 o @3r,1 m d 10 l @19,2 -2a w @p,4 r @4p,2 5 -nc94l \
s u @3,1 -5 @5,2 l @1l,2 -1p @v,5 r @6,2 b @4x,7 10 l s @13,2 -2u @s,1 r w @3,1 -4 @x,2 @13,3 4 @18,4 -4 19 @6,2 @2,1 b l s @y,2 -20 @13,4 1 @5,2 s 16 \
-nc9x3 a @b,3 @5,1 0 -ncabd o i d @60,3 -62 r @61,2 @50,2 @63,2 -10 r @63,4 11 n s @f,1 -25 @f,1 o s 18 @4,1 w @2,1 @5,3 -4 @5,2 n s @m,1 -1s @o,2 s 17 \
-jr39b x @5f,1 m @5f,2 2 @5k,2 d 11 l r @t,2 -2a @q,2 @5,2 @6a,3 r @6g,2 5 @6l,8 r @11,2 -1t @11,6 m r @6,2 c @6m,2 @6r,5 11 l @16,3 -2v @v,2 @1b,5 s \
@1b,3 1a @7,2 @2,1 c u 19 @4,1 -h @6,2 @5,2 h @5,2 l s @14,2 -25 @19,7 @b,3 b @6,1 o @b,5 f 9 z g b @ld,2 -f7 @mg,4 9 @li,2 @b,3 p m @7,1 14 @2,1 1l 12 m \
@9,1 -1d @2,1 1k @b,2 -g @b,2 g b @lf,2 -51 @lf,3 @5,1 c @5,2 b 13 m @7,1 t @ib,1 1m m @iy,2 @2,1 1n 13 m @9,1 -1d @j9,2 @b,2 -j @im,1 1n z g @wj,3 -6q \
@ne,3 15 @6,1 a @2,1 1j 15 @1i,4 d @1u,3 -x @kv,1 @1u,5 1m 12 m @9,1 -1e s @3,1 1l @2,1 o @e,2 -13 s @r,2 @l9,1 p g d 13 15 @20,1 -5q @1p,1 1l 15 @1p,2 \
@2,1 1m @b,3 -1a @b,4 -i @b,2 d @2c,3 -w @2n,3 @2a,1 -i @2c,2 @2n,5 @b,3 -h @b,2 9 z i b @ns,3 -5x @1t,1 @ns,5 1n 12 n @9,1 -1h p @c,2 @27,2 @e,2 -14 p \
@f,2 @27,2 b 12 l o @e,1 -1l @g,2 @5,2 10 @5,2 l o @j,1 -15 @j,2 o @3,1 10 @o4,2 12 l @13,2 -28 @i,2 p u @o,3 u @5,2 -6 @5,2 l p @m,1 -1y @o,2 @5,2 10 1b \
-jr4uf p -jr58p m i b @op,3 -6h @p0,3 @o2,3 @p0,6 @b,3 @5r,2 1p b @op,3 -v o @3,1 1q -jr5n1 o @os,2 -17 o @p4,2 @2,1 p 13 l p @f,1 -29 @f,1 p p @3,1 11 \
@5,2 l p @l,2 @i,2 @5,2 11 -jr6fl q z i d 12 n r @2f,1 -80 @2,1 p @5,2 y @40,3 r @41,2 @3f,2 r @3,1 y @5,2 12 n @6p,2 -26 @n,2 s 18 @4,1 x @3a,2 @5,2 -5 \
@5,2 n s @m,1 -1x @o,2 @5,2 y @3f,5 d 12 l r w @l,1 -2a @n,2 @5,2 @s,3 r @4d,2 5 @4i,5 -ljq6d v l @1r,2 -1y @y,5 r @6,2 e @6,2 @5,2 3 @5,2 12 l s @13,2 \
-2w @18,5 @x,1 u s u @4,1 5 @6,2 @5,2 -5 19 @6,2 @2,1 d l s @y,2 -2a @13,6 n @b,3 d @6,2 1b -ljqyv 2 @5,2 i d @5r,3 -6k r @5s,2 @4v,1 q @5u,2 -18 r @5v,2 \
@2,1 q 13 n s @f,1 -26 @5a,2 s @3,1 z 18 @6,2 @2,1 v n s @j,1 -22 @l,2 @5,2 10 @5,2 d 13 l r @h,1 -1o w @m,4 r u @4,1 6 @6,2 @5,2 -6 @2,1 w l @1i,2 -23 \
@6a,2 r @3,1 11 1c -jr6fj q -jr6tt n 13 l s @x,2 -2x @r,2 @5,2 -5 @2,1 u s @12,7 @b,2 v l s @v,2 -22 -hykpd m @5,2 4 @10,2 @b,3 e @6,2 @5,2 3 @5,2"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block003
