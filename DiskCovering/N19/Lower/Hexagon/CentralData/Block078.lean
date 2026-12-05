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

/-! Deterministic central-range partition subtree with 2526 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block078
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (3 / 8), (642857142857 / 1000000000000)], ![(5067 / 6400), (13 / 32), (334821428571 / 500000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨7713, "19 0 1iz 1z4 1 p 1s 2 8dh6b0qn cre66i9s 0 f33 jr4 1 1d 3k 2 22llutuh 36ujjmkg 0 tzj 13i8 1 2p 74 2 44fizqcr 6dp3394w 0 1nsf 270g 2 1niy52t5 \
2jvmu3nk 0 c15 fsw 2 8bxsv629 @u,1 2 11l6p4xb 1lf9rta8 1 5d e8 1 5f e8 1 2r 74 1 5h e8 1 5j e8 0 uct 13i8 0 1oiz 270g 0 1ow9 @10,2 tx0ex9t 19xtf1ts 2 \
uge49t5 @3,2 23r4xpur @1l,1 2 8fs8gsr7 @13,2 8e8v0y2t @3,2 129ettlh @16,1 2 8hblwnfl @6,2 8iuzci3z @3,1 1 1f 3k 1 2t 74 1 5l e8 1 5n e8 1 2v 74 1 5p e8 1 \
5r e8 0 fgd jr4 0 uq3 @1l,2 1p9j @1i,2 883d9jdb @36,2 1pmt @1r,2 v3d @c,2 cef fsw 0 1qdd @9,2 1 2 3 4 5 6 7 8 9 -els9f 1dw @2,1 e a -elsno 8 -elsut b 8 9 \
-en6tv -h @2,1 @b,3 9 @b,2 7 8 b -gcztf -m @2,1 e a -gd07o 8 -gd0et c 8 b -geedv -i @2,1 @b,3 9 @b,2 6 7 c 9 -elt1z -y @2,1 e d -eltg8 8 -eltnd b @b,3 -h \
@2,1 f @b,5 7 c b -gd0lz -m e @3,1 f @2,1 8 d -gd108 0 -gbmmx b @e,3 -h @c,2 @g,2 9 @e,3 b -gd17d @2,2 f 5 6 g @2l,3 -2y @2l,3 -en784 @2l,3 @2w,7 @b,2 \
-en7f9 b g @2l,3 -n @2l,7 @2w,7 -gees4 @2w,4 g @2l,3 -z @2l,7 @2w,a c g c b h @2e,1 -n @2g,2 @5,2 5 @2l,7 c @2,1 e c b i @d,1 -w @f,2 @5,2 6 @3j,5 @k,5 4 \
5 j 7 8 k @5d,1 -39 @5f,4 @28,2 b 8 k @2h,1 -h f @c,2 @2,1 8 @e,2 1 @e,2 7 8 l @b,2 -n @2,1 9 @5,2 6 @i,3 l @j,2 @2,1 e l @m,1 -3 @2,1 f 8 l @10,2 -x \
@i,2 @5,2 @n,2 9 @n,b j 7 c k @5o,2 -1d @2l,2 @5,2 @2q,2 9 d k @2r,2 -gbmfs f k @6d,1 -4 @2,1 f c k @6d,2 @3d,2 8 @5,2 @n,7 @2,1 f k @3e,1 -3 @3g,2 7 c l \
e m -gd0ly -11 -gd0t3 c @5,2 -3 @5,1 b @b,3 -5 -gbm8n b @b,4 c d l @1l,1 -c @1n,2 l @1l,1 -3 @1n,3 l f @j,2 -x @z,7 @b,3 -5 @6,2 @z,7 @1x,1 -c @1z,2 @z,5 \
5 j g @53,3 -31 h @3,1 f @2,1 @53,6 @e,3 -i i @81,2 @2,1 9 @83,2 @e,3 g 8 l @r,2 @8r,2 8 @5,2 6 @i,3 @4u,2 0 @2,1 f @5h,7 @10,2 -x @n,2 @5,2 @n,6 @5h,9 g \
c k @8m,2 @5h,2 @8r,3 @87,4 @4u,9 f c k @8p,2 -x @8u,5 @3l,2 8 @3l,3 @q,2 -b @2,1 e @q,5 g c l h @k,2 -12 @4l,6 c @b,3 -6 @b,4 -4 @4l,5 @10,2 f l @y,1 -4 \
@1q,3 l i @5k,9 c @b,3 @z,5 @5k,a @1z,4 n 3 4 6 7 o 9 -ekfa3 -40 e @3,1 f @2,1 8 p -ekfoc 0 -ekfvh b o 9 -eltuj -g @c,2 @g,2 9 @e,2 -1 9 @f,2 @2,1 f 7 o \
b e -gbmu3 -10 @2,1 8 @5,2 6 @2,1 9 p b -gbn8c -1 @2,1 f b -gbnfh -4 @2,1 f o b f @g,1 -v @n,2 @5,2 @n,b -3 @n,2 6 g o 9 h @1v,1 -1p @2,1 8 @5,2 6 @2,1 9 \
p 9 @1y,2 @2,1 f @20,2 -3 @2,1 e o 9 i @g,1 -v @i,2 @5,2 @n,2 8 p 9 -elu8s 0 @n,1 e @n,4 f g o b h -gd1ej -11 @2,1 9 h q -gbmu2 6 -gbn17 b q -gd1ei -3 \
@5,1 c @26,3 -c @2t,9 i @r,1 -w @t,2 i @o,2 @t,2 c @t,3 -gd1ln b @t,8 @2z,3 4 j 7 o k @47,2 -20 @3k,2 e @1p,6 @5,1 @1p,4 k @w,4 k @1p,5 k f @j,2 -w @1k,3 \
@o,3 b @b,3 -5 @b,7 @z,8 @1v,3 7 o l @1o,3 -11 @1o,7 @b,3 -6 @10,6 c p l @10,4 l @1z,5 l @1z,j -4 @z,a @1z,3 j g o k @5d,3 -1r @4k,5 @5,2 @b,3 @20,9 \
@3z,c @5j,3 @20,4 @5j,4 @b,3 @20,4 @1a,3 @3z,c g o l @1o,3 -12 @1o,7 @1z,c @3z,9 @z,3 @1o,3 -x @1o,4 @3o,3 @1z,c @z,4 g @4y,5 3 4 r 6 7 s -ekg2m -42 9 \
-ekg9r b @2,1 f s 9 @9,1 -9 @2,1 f @b,2 -4 @b,2 7 s b -gbnmm -d @2,1 f b -gbntr -4 @2,1 f @b,3 -9 @b,6 g 6 7 t 9 -ej1wg -1g @2,1 f 9 -ej23l -4 @2,1 f t 9 \
-ekggw -8 @2,1 f 9 -ekgo1 @b,3 7 t b -ga9gg -e @2,1 f b -ga9nl -4 @2,1 g t b -gbo0w -9 @2,1 @b,5 f r 6 g @2c,3 -1p @2c,7 @2n,8 -3 @b,2 g @2c,3 -e @2n,f \
-3 @b,2 6 g @2c,3 -1g @2c,5 @2,1 @b,4 -9 @b,6 f @2c,4 -e @2,1 g b -gbo81 -4 @2,1 f @2n,7 @9,1 -3 @b,2 4 r j 7 s k @1o,1 -20 @1q,2 k @21,2 -ga99b f @b,3 \
@21,3 @b,2 @21,3 7 s l @2o,4 l @l,1 @n,2 g @b,3 -a @2,1 g l @2z,4 j 7 t k @4m,1 -1g @2,1 g k @4d,4 t k @21,4 @b,2 -3 @b,2 7 t l @5b,4 l @c,4 @b,3 -9 @b,4 \
@5m,3 r j g @2c,3 -1r @2n,5 @70,2 @b,3 @20,3 @b,4 f @2c,4 @2n,4 @2z,4 @b,3 @3a,3 @b,5 j g @2c,3 -1g @2c,3 @4o,3 @b,4 @2n,4 @b,4 g t l @5b,3 @2c,6 @b,3 \
@n,3 l @n,4 2 3 u 5 6 v @11j,3 -79 @11j,7 @b,3 -i @2,1 f @b,5 v @11u,7 @11j,2 -geez9 @11u,a @b,2 6 v c 9 -en7mf @14q,7 c @b,3 -h @2,1 @b,3 9 @125,2 v c b \
w @11u,4 @5,2 @11a,5 1 @14f,5 c b x -gef6f -w @2,1 8 x @k,2 @5,1 9 d b @tn,4 @l,2 @yh,3 5 6 y @2x,3 -30 @2x,7 8 9 -eoleb -h @2,1 @3j,5 c y @2x,3 -o @38,f \
a @38,3 y @2x,3 -z @2x,3 -en80o @2x,2 @38,4 -i @2,1 f @b,3 -en87t b y c b z @2h,1 -n @2j,2 @5,2 5 @2o,c f c b 10 @g,1 -x @i,2 @5,2 @3b,5 -gefko 0 @2,1 \
@n,6 u 5 j v @zg,3 -3d w @zg,7 @2s,3 @e,2 -j x @e,9 v 8 l @r,2 @3j,2 8 @5,2 @z7,5 @j,2 @2,1 e l @m,1 -2 @z7,1 e 8 l @10,2 @zu,3 @5,2 @n,c @2,1 f j v c k \
@6m,2 -1e @6r,3 @x6,2 6 @136,7 @za,5 @14u,6 c k @6v,2 @70,4 @t,6 -gef6e @y4,4 @t,2 @y4,3 @t,4 f v c l @1i,3 @103,5 @zs,3 @b,3 @z4,j c l @1o,3 @103,8 @b,3 \
@112,7 d @z,b 5 j y @5f,3 -33 z @15n,5 @5t,8 10 @e,6 2 @e,2 y 8 l @r,2 -p @51,2 @5,2 5 @56,7 f @56,2 -3 @56,2 8 l @10,2 -y @i,2 @5,2 @5t,2 8 @n,3 2 @5t,8 \
y c k @97,2 -1e @9c,3 @4v,2 @50,5 -4 -gefdj d @50,b c k @9i,4 8 10 @t,3 @o,1 @5t,4 @5,2 d k @9m,1 -b @2,1 @15w,3 -2 @6m,2 y c l @1i,3 -13 @4e,2 @1i,3 \
@1n,2 @b,3 @4u,4 @6t,5 @15w,7 @5t,5 @1o,3 -y @1o,7 @b,3 -6 @1z,8 l @1x,1 @5t,7 g n 3 u 6 v o 9 w -eltuj -42 @131,2 @5,2 @13o,5 -elu8s -1 @2,1 f 9 -elufx \
@131,3 o 9 x @g,1 -w @i,2 @5,2 @13o,7 @n,4 -4 @2,1 f v o b w @13o,4 w @12v,3 @x7,2 @xc,4 c p b -gd1ss -c @2,1 @13o,5 g o b x @w1,3 @j,2 @o,5 @b,3 -6 @b,7 \
@z,7 -gd1zx -4 @2,1 f 6 y o 9 z @2b,1 -1q @2i,2 @5,2 @35,6 @2i,2 e @35,3 @2i,2 o 9 10 @35,4 @5,2 @3s,c @n,2 y o b z @1w,2 -12 @21,7 @b,3 @2c,b -d @2c,4 \
-3 @2c,2 o b 10 @11b,3 @o,6 @b,4 -5 @4a,4 -2 @175,4 @3b,6 @z,3 u j v o k @51,3 -22 @1q,7 @b,3 @21,9 k @12,4 @12d,5 o k @5c,n @z,6 @5c,3 g v o l @1o,3 -13 \
@1z,j @16c,a o l @1z,n l @1z,4 l @40,2 @z,2 j y o k @5p,3 -1r @60,j @30,a o k @5p,3 @20,5 -4 @5,2 @60,5 @z,9 @6z,2 g @z,5 y o l @1o,3 @3z,8 @1z,c @30,8 \
@7z,3 l @1z,8 @o,3 @b,3 @z,j 3 u r 6 v @14g,3 -44 @14r,9 -elun2 -8 @2,1 @b,6 v @14r,8 @zg,4 @14r,b v @14r,a @17e,a @b,2 v @14r,5 @14g,6 @14r,b r 6 y \
@2c,3 -1q @2c,3 -eluu7 -4 @2,1 @2n,8 @b,4 y s b -gd272 -e @2,1 @2n,8 @9,1 -9 @b,3 -gd2e7 -3 @2,1 f 6 y @17e,d -elv1c -9 @2,1 @b,6 y @2c,3 -f @17e,c @b,5 \
g u r j v @14g,3 -23 @14g,7 @17e,b v @14r,n v @14r,j @4o,3 v @14r,7 @n,5 @14r,7 @5b,4 j y s k @4b,1 -1s @2,1 @2n,5 g @b,3 -a @b,3 @4m,1 -4 @2,1 g y s l \
@a,1 -f @2c,6 g @b,3 @n,3 l @n,2 @b,2 j y @2c,3 -1h @2c,7 @2n,5 g @2y,5 y @2c,3 @5b,3 @2n,8 -a @b,7 1 2 11 4 5 12 7 8 13 e 14 -gczte -80 -gd00j c @5,2 -4 \
@5,2 @b,3 -6 @b,4 -3 @5,2 a 13 -gd07o -b @1zl,2 13 @208,5 13 f @j,2 -x @z,7 @b,3 @z,j 7 8 15 e 14 -i47de -12 -i47kj c @5,2 -4 @5,2 @b,3 -6 @6,1 d @b,5 a \
15 -i47ro -b @2,1 f 15 -i47yt -3 @2,1 f 8 15 f @j,2 -y @z,7 @b,3 @z,2 @b,3 -3 @z,d 12 7 c 13 @26e,3 -1e -gbm8n @103,6 @b,3 -6 @b,6 b d 13 -gbmfs -b \
@26p,2 13 @26p,5 13 @26e,3 -y @112,7 @b,3 @121,9 13 @y1,4 @z,5 7 c 15 e m -i485y -12 -i2tsn c @5,2 -4 @5,2 @b,3 -5 @b,7 d 15 -i2tzs -b @2,1 f 15 -i2u6x \
-3 @2,1 f c 15 f @j,2 -y -i48d3 @o,3 -3 @5,2 @b,3 -6 @b,4 -4 @5,1 d d 15 -i48k8 -c @2,1 @z,6 5 12 g 8 13 h @6k,2 -33 @6p,3 -geedu @70,3 @b,3 @70,4 @b,1 \
@70,b @18d,4 13 i @j,2 @7z,4 @z,2 -geekz c @b,3 @z,6 @b,2 @z,b g 8 15 h @7z,6 -i5lxu @70,3 @b,3 @70,j 8 15 i @u,2 @7z,4 @z,2 -i5m4z @1z,3 @6,1 @8y,4 \
@1a,4 @7z,c g c 13 @28t,3 -1d @2de,7 @294,8 @70,a @138,5 13 @294,8 @147,3 @b,3 @2eo,2 @b,6 @z,3 @147,3 @z,5 g c 15 h @6k,2 -13 @70,7 @b,3 @70,5 @b,3 \
@70,7 -i48rd -3 @2,1 @z,3 i @j,2 -z @7j,2 @7o,4 c @b,3 @z,2 @b,6 @z,3 -b @z,5 i @3,1 f @2,1 9 4 5 16 7 8 17 @ds,3 -3n @d4,6 d @e3,5 @df,6 a 17 @55,4 17 \
@53,1 -2 @2,1 e 8 17 @e3,a d @e3,8 @z,d f 7 8 18 @1o,3 -14 @fr,7 @g2,c 18 @10,4 18 @74,2 e @11,2 @2,1 9 8 18 @1r,3 -18 @r,7 @22,5 @12,a f @13,2 @2,1 9 \
@15,2 -b @13,2 @2,2 8 16 7 c 17 @e1,3 -1m @ec,j 17 @ec,4 17 @ec,5 17 @ec,8 @e1,3 @ec,4 @z,5 @ec,3 @z,2 -c f @10,2 @2,1 9 @12,2 -c @2,1 g 7 c 18 e m \
-i2tli -13 @1r,6 d @b,3 @13,6 @b,2 d 18 @13,2 @2,1 g 18 @22,5 18 @1r,3 -z @o,4 @ge,7 @u,2 @8f,6 18 @1y,2 @32,2 8 @5,2 7 @25,2 18 f @26,3 9 @5,2 6 @5,2 5 \
16 g 8 17 @eg,3 -3f @7o,7 @er,8 @b,3 @7o,5 e @7o,5 8 17 @eg,3 -z @er,4 @ff,3 @er,5 @g1,5 @z,6 @8n,3 @er,3 g 8 18 @1o,3 @8n,7 @1z,4 -7 @7l,b h @7l,7 h \
@8q,6 @1u,3 @8q,2 @1u,6 i @15,6 @25,5 @15,3 i @15,3 @w,3 @16,2 @13,2 @5,2 6 @5,2 16 g c 17 @ev,3 -1n @f6,c @5s,7 17 @e7,2 h @7u,2 @5,1 9 17 h @5p,4 @5,2 \
@5p,3 c 17 @f4,3 -18 @x,6 d @ff,5 @92,8 i @gf,3 9 @5,2 6 @1b,3 @fj,2 -b @2,1 8 i @19,1 7 @fo,2 g c 18 @29,3 -1d @29,7 @b,3 -5 @1c,8 18 @2i,2 @1c,3 @5,2 7 \
@5,1 @5y,3 @17,1 -b @2,1 8 @5,2 7 @2n,3 18 @2n,5 @10,6 @i2,c 18 @2i,2 @i3,2 @2n,6 18 @2i,2 -c @2i,2 @2n,5 n 11 4 12 7 o 13 @2m5,3 -4d @2i6,7 @b,3 @2hi,2 \
@2of,7 13 @1f5,4 13 @1f5,5 13 @2m5,3 @2ih,4 @2of,e @z,4 -d @2ih,2 @z,2 @1nf,3 7 o 15 e q -i2ue2 -12 -i2ul7 c @5,2 -4 @5,2 @b,3 -5 @b,4 -3 @5,2 p 15 \
-i2usc -d @2,1 g 15 -i2uzh -4 @2,1 g o 15 f @j,2 -y @o,7 @b,3 -6 @z,a -c @2,1 f @z,2 -3 @2,1 @qf,3 o 13 @2m5,3 -1s @2mg,j @3z,c i @3z,6 @2pe,4 @b,3 @z,4 \
@b,4 @z,b @30,3 h @3z,a @b,3 @3z,b @30,8 o 15 i @3z,6 -i48yi @o,3 @b,3 @3z,2 d @1a,4 d p 15 i @4z,3 9 @5,2 7 @5,2 @15,2 -c @15,2 4 16 7 o 17 @5v,3 -22 \
@1w,7 @b,3 @18,7 c p 17 @27,3 g 17 @66,5 17 @66,8 @1w,3 @66,c @z,4 f @z,2 @36,2 g 7 o 18 @1o,3 -13 @1z,j 18 @1z,4 18 @46,5 18 @1o,3 -z @3v,7 @1z,c @z,7 \
@2y,3 16 @30,3 @5v,3 -1u @q,7 @66,8 @57,4 @30,a o 17 @5v,3 @20,2 @z,6 @66,c @z,a g o 18 @1o,3 -14 @1z,j @30,a o 18 @1z,n @z,a 11 4 r 12 7 s 13 -gbnmm -47 \
@1jy,2 13 @2qp,5 @b,2 @2op,3 13 @1k9,4 7 s 15 -i2v6m -e -i1gm6 g 15 -i1gtb -4 @2,1 g @b,3 -a @2,1 g 15 -i2vdr @b,3 12 7 t 13 -ga9gg -1h @2qe,2 13 @2qp,5 \
@b,2 @2qp,3 @b,2 @2od,3 7 t 15 -i1h0g -e @2,1 g 15 -i1h7l -4 @2,1 g @b,3 -a @b,7 r 12 @2c,4 -1t @1jb,2 @2c,2 @1ly,4 @b,2 @1ly,3 @b,5 @2c,4 -e @2,1 f \
@2c,2 -3 @2,1 @2n,6 @b,6 12 g t 13 @1jy,4 @2c,5 @b,3 @1ly,3 13 @1k9,4 @2c,4 @2n,a -i2vkw -a @2,1 @b,6 4 r 16 7 s 17 @4m,1 -23 @4o,2 17 @4o,5 17 @4o,4 \
@b,5 7 s 18 @l,1 @5b,3 18 @n,5 18 @n,4 @b,5 16 7 t 17 @1z,1 -1i @21,2 17 @1o,1 -3 @2,1 f @b,3 @4o,3 @b,4 g 7 t 18 @a,1 -f @c,2 18 @2d,3 h @b,3 -b @b,4 \
@n,3 r 16 @2c,4 -1v @2c,3 @70,2 @4o,3 @2n,6 @b,4 @2c,4 @5b,2 g 18 @7n,4 @2n,7 @n,4 16 g @2c,3 -1h @2,1 f @2c,5 t 17 @4o,4 @b,2 @4o,3 g @2n,5 h @2n,4 @b,3 \
@n,2 @2y,6 g 2 11 u 5 12 v 8 13 w @1fu,2 -7m @1fu,2 @1ga,5 @b,3 -6 @b,4 @1ga,5 -gees4 -b @2jt,2 @1p8,7 x @j,2 -y @z,6 d @b,3 -7 @6,2 @1a,5 @z,7 @2ks,4 v \
8 15 w @yy,2 -13 @1g5,2 @1ga,4 d @b,3 -7 @6,2 @b,4 c a 15 -i5mc4 -b @2,1 @1ga,3 @12i,4 15 x @12i,3 @z,4 -3 @5,2 @b,3 -6 @1a,7 @z,7 -i5mj9 -3 @2,1 f 12 v \
c 13 @2pz,3 -1e @1gy,7 @2qa,c @1h9,c @2qa,8 @2pz,3 @b,3 -7 @6,2 @b,5 @z,b v c 15 w @1h9,a @b,3 @1h9,d g @1ga,3 w @1ga,4 c 15 x @11x,a @b,3 -7 @b,7 @1ib,b \
5 12 y 8 13 z @6n,2 -36 @7r,7 @b,3 @82,5 @7e,3 @73,5 e @73,2 @2r8,3 8 13 10 @j,2 -z @7r,7 @b,3 @91,f @82,4 y 8 15 z @6n,2 -14 @7r,7 @b,3 @73,5 @7e,3 \
@73,8 -2 @73,2 8 15 10 @82,7 @7r,3 @b,3 @91,7 @82,d y c 13 @2s8,3 @82,4 @2s8,4 z @82,6 @b,4 @1oc,b c 13 @2sj,f @z,5 @b,2 @82,5 g @z,5 y c 15 z @6k,2 -14 \
@7r,3 -i5mqe @7r,3 @b,3 @16a,4 @b,1 @1oc,c @1pb,4 10 @j,2 @1pb,2 @z,4 -i5mxj @1z,3 @6,1 @91,4 @b,4 @z,b u 5 16 v 8 17 @ds,3 -3i @61,7 @b,3 @61,9 17 @52,2 \
@1o9,7 8 17 @ds,3 -10 @5q,7 @b,3 @61,9 @z,2 -c @61,2 17 @70,2 @z,2 v 8 18 @1o,3 @80,2 @g2,9 @1hl,6 @10,3 @1fg,3 w @1gl,7 w @1gl,6 @1u,3 -19 @25,j 18 \
@86,4 18 x @1ir,3 9 @5,2 @1gi,4 v c 17 @e4,3 @1gi,8 @ef,5 @1gi,a w @5f,2 @1f7,3 @eg,2 @1ck,3 @5,2 @1ck,3 c 17 @el,5 @1dv,6 @b,3 @fn,9 @18,3 x @18,5 x \
@18,4 @5,2 6 @5,2 v c 18 @26,3 @1gf,7 d @gw,8 @1gf,5 @2f,2 @1gf,3 @5,2 @1gf,2 9 18 @2k,b 18 @29,3 -19 @h5,j 18 @2i,2 @1b,3 @5,2 @1b,4 @2n,7 @1b,3 5 16 y \
8 17 @f7,3 @9h,2 @77,6 @fi,8 @8i,6 @6d,3 @8i,3 @fi,3 17 @f7,3 @9h,8 @fi,c @z,7 @fi,3 y 8 18 @hh,5 @1z,i @8c,6 @1z,2 z @9e,2 @5,1 @9e,3 @1r,3 @9e,8 @22,c \
@12,8 @22,2 16 y c 17 @fa,3 -1f @55,7 @b,3 @5g,9 17 z @5g,4 @5f,2 17 z @eq,3 9 @5,2 @80,3 c 17 @fj,3 @nt,4 @gi,3 d @b,3 @18,4 @b,4 @98,3 @ov,3 17 @fu,4 y \
c 18 @1x,3 -15 @9x,7 @ht,7 @7o,6 @28,5 @5,2 @7o,4 @26,2 @7o,3 @5,2 @8z,5 10 @8z,4 @j4,6 @b,3 @j4,7 @1b,3 10 @3j,6 18 @2e,4 n 11 u 12 v o 13 @33z,3 -46 \
-gbn17 d @31b,5 @b,3 @46n,6 @b,2 @1l6,d @33z,3 -y @34a,c @1a,5 d p 13 @32a,2 x @1p6,2 @5,1 9 @12,2 -c x @13,2 @2,1 9 v o 15 w @1k8,2 -1c @1kd,5 -i495n c \
@b,3 @1c8,4 @5,1 @1kd,5 w @1kd,4 @5,2 @1kd,4 w @1ke,3 9 @5,2 6 @5,2 o 15 x @v,2 -17 @16,2 @1b,5 @b,3 -6 @6,1 @1b,4 @5,2 p 15 x @1b,2 -i49cs 9 @5,2 @1b,4 \
x @1b,4 @5,2 @1b,3 12 y o 13 @34t,3 @3b2,8 @354,5 @3u,9 @345,3 13 @345,2 z @3r,2 @5,1 9 o 13 @34w,3 -17 @357,c @12,f @376,4 15 z @2z,2 -14 @3f,7 @b,3 \
@3f,a z @3d,1 @3f,2 a @5,2 6 @3k,2 15 z @3f,4 @5,2 7 @4q,4 10 @v,2 -18 @1b,7 @b,3 @1b,a 10 @14,1 -c @16,2 @5,2 @1b,4 10 -i49jx -c @2,1 9 @5,2 7 @5,2 u 16 \
v o 17 @74,3 -2d @1rs,7 w @1jn,6 @7f,5 17 @7f,a @1ls,2 @2o,2 g o 17 @6y,3 -z @79,b @15,5 @2j,3 17 @74,2 @1kt,2 @79,3 6 @15,3 @79,5 @3t,2 v o 18 @23,3 \
@1n0,4 @2e,g @1n0,c @28,4 @as,7 @28,9 @z,4 @28,5 @3c,2 @1s1,4 g 16 y o 17 @6v,3 -1v @76,j 17 @71,2 @5v,3 z @3c,2 @7b,2 17 @71,2 -d @76,8 17 @76,n @o,2 \
@1b,4 @2,1 7 @8,2 @6w,1 -3 @6y,2 @72,2 y o 18 @26,3 -15 @v,7 @b,3 -7 @b,4 @1h,2 @3l,3 @2c,2 @d2,3 @5,2 @6y,3 @3o,2 @6y,4 18 @20,3 -10 @15,7 @2b,c 18 \
@2a,3 g 18 @27,3 g 11 u r 12 v @1os,3 -49 @1p3,b x @c,2 @2,1 9 @e,2 -c @38h,2 v @1ov,3 -f w @1ow,2 @2,1 a @1oy,2 -d @1p9,4 x @1jz,3 9 @2,1 7 15 x @1k2,3 \
9 @2,1 7 12 v @1pf,7 @1p4,3 @1pf,4 @38q,3 @b,2 @38q,3 v @1p4,3 -f @1p4,3 -i2vs1 -4 @2,1 @1pf,4 -9 @2,1 f @b,2 -3 @b,2 r 12 y @2o,3 -1u z @1uf,2 @2o,4 -d \
@3bg,3 13 @3bg,2 10 @e,2 @5,1 @32,4 10 @3h,2 @2,1 a y s 15 z @2n,1 -p @2r,2 @5,2 7 @5,2 15 z @2q,1 -c @2u,2 @5,2 6 @2,1 a s 15 10 @g,1 -j @i,2 @5,2 6 \
@3v,3 10 @3w,3 9 @5,2 7 @5,2 12 y @39,3 -1r @39,4 @3cx,4 @1sz,4 @3k,6 y @3k,g @b,6 u r 16 v @1q1,3 -25 @1q1,4 @1v0,4 @1qc,4 f @b,5 v @1q1,3 -f @1q1,4 \
@n,4 @b,2 -b @b,7 16 v @1q1,3 -1i @1q1,3 @1q,3 h @b,3 -b @2,1 h @b,4 g v @1q1,3 @2o,3 18 @5x,2 @1qc,6 @b,4 @y,3 r 16 y @2c,3 -1w @1sz,9 @4v,2 @2o,2 a \
@4z,2 @2q,5 y @2q,g h @1t2,6 y @2q,8 @80,3 @1t2,7 @23,4 y @2f,3 -g @32,2 @2f,4 @2q,9 @y,3"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block078
