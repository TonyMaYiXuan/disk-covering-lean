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

/-! Deterministic central-range partition subtree with 1025 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block090
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(87 / 128), (3 / 8), (3 / 4)], ![(1207 / 1600), (7 / 16), (803571428571 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨3201, "16 0 3jh 4xs 1 d w 2 1zdbmqmh 2jvmu3nk 0 6wb 9vk 1 p 1s 2 4vck757f 6dp3394w 0 dlz jr4 1 1d 3k 2 9nmdil23 cre66i9s 0 r1b 13i8 0 rel 13i8 2 \
9trv9zrl @9,1 1 1f 3k 1 2v 74 1 2t 74 2 9vb8pufz @l,2 dz9 jr4 0 5jz 7wg 0 s55 @o,2 2ir0z9yh 36ujjmkg 2 18zo4ob5 1lf9rta8 2 50qd8mkr @1c,1 2 a62ust6n @x,2 \
r 1s 1 1h 3k 1 2x 74 1 2z 74 2 1x7stch5 @23,1 2 17n7vayt @o,1 1 1j 3k 1 31 74 1 33 74 2 9s8hu537 @u,1 2 zu75r6h 19xtf1ts 2 21iug4rt @2o,2 79l 9vk 0 2vb \
3y8 0 sif @2c,2 svp @3,2 ept jr4 0 t8z @6,2 5x9 7wg 0 1 2 3 4 5 6 7 8 9 -92npt 1hj @2,1 w 9 -92ob8 -1 @2,1 w 8 9 -942a9 -o @2,1 @b,5 x 7 8 a @l,1 -13 \
@2,1 x a @c,4 @b,3 -p @b,7 b 6 7 -92own -30 9 @3,1 14 @2,1 x 7 -91ac7 -6 a @3,1 14 @2,1 y 6 7 -91axn -33 @2,1 14 @5,2 r @2,1 15 5 6 c @1u,3 -3d @2,1 x 9 \
-942vo @1i,4 9 d @a,1 -p @2,1 k @5,2 @2,2 k @h,2 -l d @i,1 y @5,1 k c 8 a @d,1 -1o e @24,2 @i,2 @26,2 -l @h,2 8 a @s,2 -q @z,6 l a @x,2 -l @x,1 l @5,2 \
@2,2 l b 6 c @2r,2 -3n @2,1 y @5,2 @31,2 y c a @4,1 -7 @6,2 @5,2 @b,3 6 c f -92pi1 -34 -91bbv f @5,2 q -92pwb g c f -91axl b @b,1 g @b,3 @5,2 4 5 g 7 8 h \
-atv9t -4o @2,1 y h -ashas -1 @2,1 y @b,3 -r @b,3 -atvv8 -1 @2,1 y 7 8 i @a,1 -14 @c,2 i @l,1 0 @2,1 z @b,3 -s @b,7 b g 7 -ashw7 -34 h @3,1 15 @2,1 z \
@8,2 -7 @2,1 16 g 7 -asihn -27 @2,1 15 @5,2 t @2,1 16 5 g c 8 h e @13,1 -3l @2,1 l @5,2 d @5,2 @1x,2 -l @1x,2 8 h d -av9u9 -r @2,1 l @5,2 @2,2 l h d @i,3 \
l @5,2 e @5,2 c 8 i @10,2 -1r @10,2 @2,1 e i @d,1 0 @2,1 z 8 i @1c,2 -s @x,1 k @5,2 @l,2 l @h,2 -k @h,2 b g c h -atwgn -35 @2r,2 @5,2 7 @2,1 z c i @2x,3 \
10 i @b,2 @5,2 g c f -asihl -38 -asivv g @5,2 q @5,1 h c @36,1 @d,3 17 @8,2 j 3 4 k 6 7 -91bq6 -8x @2,1 15 7 -8zx5q r @5,1 16 6 7 -8zxr6 -29 @2,1 15 @5,2 \
s @2,1 16 k 6 c 9 @h,1 -1m @2,1 z @5,2 @v,2 z c @3,1 -8 a @3,1 17 @8,2 6 c -91cbm -39 l -91cbk 16 -91cpu f c @x,1 d @a,1 17 4 k g @1i,2 -2f -asja6 16 7 \
@3,1 t @2,1 17 g @i,1 -2b -asjvm 20 k g c @a,1 -j h @d,2 @2,1 10 @8,2 -6 @k,3 @13,2 -2c @l,1 17 c @3,1 u @2,1 18 3 4 m 6 -8zyjp -8q @2,1 1y 6 -8zz55 -17 \
@2,1 1z m 6 c @a,1 -e @2,1 16 @5,2 t @2,1 17 6 c @g,1 -2e @2,1 17 @5,2 t @2,1 18 4 m g @g,1 -2e @2,1 21 g @a,1 -18 @2,1 22 m g @u,2 -h @2,1 18 -asko5 u \
@e,4 24 2 3 n 5 6 o 8 9 p @by,1 -9s -95gup k @5,2 @d4,4 p @d5,2 @c5,2 @5,2 d @d7,2 8 9 q @l,1 -1a r -95gun l -95h1t h q @6,2 -4 -942hd h @5,2 3 @b,2 9 q \
@p,1 -11 s -942vm l -9432s g @8,2 -4 @8,4 h o 8 a @1l,2 -27 r -942a7 k @x,2 p @6,2 @13,2 i @5,2 3 @b,2 a @1u,2 -11 @1u,2 @5,2 e @24,2 8 a q @j,2 -1c \
@1r,4 4 @5,2 @b,3 @22,5 @b,2 i a q @1s,2 -13 @1s,2 @5,2 5 @5,2 @b,3 -4 @b,4 4 @5,1 i b 6 o 9 p @ey,1 -46 -943h3 k @5,2 d @2,1 l 9 q @9,1 -d @2,1 m @5,2 d \
@2,1 l o a @i,2 -t @i,2 @n,4 m a q @4,1 -e @n,3 @b,4 6 o f 9 @fo,1 -3s @2,1 z 9 @g2,1 -j @2,1 y @b,3 -7 @2,1 y @b,4 z o f a @a,1 -o @2,1 10 a @c,2 @gg,1 \
z @b,3 -9 @b,5 @2,1 10 5 6 t 8 9 u @3l,2 -4z @5n,2 @3q,3 @5,2 @b,3 -5 @6,1 i @63,4 i 9 u s -95hg2 -12 @61,2 @5,2 @41,3 u @41,6 @b,1 @41,2 h 8 9 v @v,2 \
-1s @1b,3 -96vf3 @1b,3 @b,3 -4 @1m,6 i 9 v @v,2 -13 -95hn8 @10,3 5 @5,2 @b,3 -5 @57,2 @1b,3 @b,2 t 8 a @2c,3 -2a @2c,7 @2n,4 @7n,3 @2y,4 a @2c,3 @2n,2 \
@6d,6 @2n,7 @b,4 8 a @2c,3 -1u @2c,7 @b,3 @3y,5 @b,3 a @2n,4 @2c,7 v @1b,4 @b,4 @7z,4 t 9 u w -943h1 -49 -943o7 g @5,2 5 @5,1 h @b,3 -4 @6,2 @b,5 9 v \
@7,2 -u @c,3 -95i1h @c,3 @b,3 @n,8 t a @10,3 -1c @d,7 @b,3 -3 -92p3r @b,3 4 @b,1 i a @10,3 -v @n,7 @b,3 -3 @b,6 i 6 t f 9 -9442h -4c @2,1 z 9 -944gr \
@90,3 @b,3 -8 v @3,1 10 @2,1 m @e,2 -15 @2,1 z t f a @a,1 -p @93,7 f a @o,2 -9 @2,1 n v @f,1 e @t,2 a @r,1 -16 @h,1 11 n 5 g o 8 h p r -av9u7 -61 -ava1d \
i @5,2 3 @5,2 p @mz,1 -4 @8,2 l @8,2 h p @my,1 -13 -avafo l @5,2 @o1,3 8 h q @j,2 -1d @w,7 @b,3 -4 @b,7 h q s -avafm -12 -atw2c h @5,2 4 -avams i q @18,1 \
-4 @8,2 l @d,1 i o 8 @1u,3 -2b @v,2 m @22,8 -atvgx i i @22,3 @2,1 m @22,4 m 8 @1r,4 -1f @1r,6 j @b,3 -5 @6,2 @b,5 i q @s,1 -14 @1r,2 m @1r,1 j @8,2 -4 \
@12,2 b g o h p @pu,1 -3t @2,1 l @5,2 e @2,1 m h q @4,1 -e @b,2 @5,2 @b,3 o @qg,2 -t @2,1 10 i @c,2 8 @c,2 @h,4 n g o f h -atx21 -3x @qh,1 10 @qh,1 -j \
@8,3 r @2,1 10 h -atxgb -j @b,1 11 o @qy,2 -p @qy,2 f i @h,2 @8,1 12 @8,1 -k 5 g t 8 h u r -awoen -49 @3a,3 @5,1 @51,3 u @5c,6 @b,3 j h u @38,2 -13 @57,2 \
@5,2 3 @5,2 @b,3 -4 @b,4 @5n,3 8 h v @v,2 -1w -awolt @10,3 4 @5,2 @b,3 @4l,4 @1b,2 @b,1 j h v @v,2 -14 @v,1 j @10,5 @b,3 -5 @b,7 t 8 @2c,4 -2e @5m,7 @b,3 \
@5x,9 @2c,3 -14 @5v,2 @2n,4 j @2n,4 @7x,2 @1c,3 @g,2 8 @2c,4 -1z @2c,5 @5,2 v @1b,6 @b,3 k @2c,4 @2n,2 @3n,5 j @2n,5 k @1m,5 b g t h u w -atwgl -4f \
-atwnr i w -avb11 4 @5,2 u @6t,1 -4 @d,2 n @8,2 h v @f,2 -w -avb87 h @5,2 5 @5,1 i @b,3 -4 @v,4 @b,3 t @x,3 -1d @7x,2 @5,2 f @7x,2 @o,4 -f @o,1 j @1j,4 j \
v @1j,3 @8,1 @1j,2 j g t @89,3 -4j @2,1 11 @89,3 @2,1 11 f h -avbmh -a @b,7 t @8f,3 -q @2,1 12 i @a,1 -k @8i,1 12 @b,3 @n,2 @b,4 @2,1 13 j 3 n k 6 o 9 \
-92qam -ae @2,1 z 9 q @4,1 8 @2,1 m @5,2 d @5,2 o @zg,2 -t @zg,2 a @g,3 10 6 o @zj,2 -3b @zj,2 l 9 @6,1 s @2,1 10 9 @9,1 -k @2,1 10 @h,3 -o @6,1 g l a \
@h,3 11 @8,1 -l k @l3,4 @13,1 -23 @1g,2 @5,2 @1l,3 9 v @4,1 -d x -944v0 m -92qhq h @8,2 -3 x -92qak @8,3 t a @o,2 -1c @2,1 n @5,2 e @t,2 a @l,2 -e @l,2 n \
@t,5 @j,2 6 t l 9 -92qw0 -41 @2,1 10 9 -92raa @2c,3 @b,3 -7 @2,1 11 @b,2 -l @2,1 11 t @2i,3 -p @2i,2 a @2j,2 @2,1 11 l a @l,1 -8 @2,1 12 a @n,2 @b,1 12 n \
k g o @12g,2 -44 @12g,2 @5,2 8 @2,1 11 o i @4,1 -8 @2,1 12 @5,2 @13d,2 12 g o -asjvm -3g l -asjvk 19 -ask9u @8,3 e @2,1 1a k @99,4 @l,1 -1s -atxum m @2,1 \
f h v @4,1 8 @2,1 n @5,2 f @5,2 t @16,2 -v @1b,3 @9,1 9 @2,1 12 g t @19,2 -3i @19,2 l h @6,1 u @2,1 12 h @9,1 -l @2,1 13 @h,3 -q @6,1 i @5,2 t @5,2 3 n m \
6 o 9 -91d45 -9m @2,1 10 @5,2 8 @5,2 o -8zyjp -8 a @6,1 19 @2,1 11 6 o -8zz55 -3h y -91dpj 19 -8zzjd e @8,2 e @2,1 1a m 6 t @u,2 -1o @m,2 9 v @4,1 9 \
-92rol n @5,2 e @2,1 n t @13,2 -w @2,1 12 @5,2 @1g,2 12 6 t @16,2 -3j -91e3t f y 9 @6,1 v @2,1 11 9 @9,1 -m @2,1 12 @h,3 -o @1n,1 f @5,2 v @b,1 g n m g o \
-asko5 -32 @2,1 1a @5,2 v @5,2 g @26,2 -2j @26,2 @5,2 v @2,1 1b m g t h @h,1 -1s @2,1 13 @5,2 8 @5,2 t @3,1 -8 i @3,1 1c @2,1 14 g t -asl9l -3p y -asl9j \
1b -aslnt h @8,2 f @2,1 1c 1 2 z 4 5 10 7 8 11 -cl2tt -db @2,1 z @1ga,2 @8,3 6 @8,2 11 @1gj,3 @k,3 @9,1 -16 -cl3f8 10 8 12 @6,1 5 @2,1 10 @8,1 1 b 10 \
@1dl,2 -27 @1gp,2 @5,2 u @2,1 17 10 @1gp,2 -29 @1gp,2 @2,1 v 5 10 c @1c,3 -2m @1c,3 @w,2 @16,3 11 d @a,1 -u @2,1 l @5,2 e @2,1 m @h,2 -l @2,1 11 c @1o,3 \
-18 @1o,2 12 @t,3 11 @b,3 -w @2,1 11 @b,4 12 b 10 c 11 @1w,1 -3a @2,1 11 @5,2 6 @5,2 c -cl40n -6 @2,1 18 10 @1fp,2 -2b @2,1 18 @5,2 v @2,1 19 4 5 13 \
@3c,3 -4m @1d,3 @5,1 4 @17,2 @b,3 -6 @6,1 13 @b,4 13 b 13 @3f,2 -29 @17,1 17 @2,1 x 13 @11,1 -14 @2,1 25 5 13 c 8 14 @n,1 -2v @2a,2 @p,1 2 @8,3 4 @2,1 \
@2h,3 c @13,2 -7 @6,1 14 8 15 @e,5 3 b 13 @2i,2 -2b @2i,2 @5,2 x @2,1 1a 13 @2i,2 -2e -cl4m3 1a @2,1 y j z 4 k 10 @bz,1 -7w @2,1 23 10 @cw,1 -16 @2,1 24 \
k @1ga,3 -m @2,1 18 @5,2 w @2,1 19 @h,2 -2f @2,1 25 4 k 13 @a,1 -1a @2,1 27 13 @a,1 -18 @2,1 28 @b,3 -q @2,1 29 @b,4 2a z 4 m 10 @c0,1 -87 @2,1 25 10 \
@9b,1 -1a @2,1 27 m 10 @8w,1 -l @2,1 27 @b,4 28 4 m 13 @a,1 -1a @2,1 2a @8y,1 -1c @8,3 1n @2,1 2c 13 @9,1 -1d @2,1 2e 2 z n 5 10 o 8 11 p @3n,1 -b9 \
-cmhe9 m @5,2 @7d,4 p @7e,3 m @2,1 f 8 11 q r -cmhe7 -v -cl30x j @5,2 3 -cmhld j q @t,1 -4 @8,2 m @d,2 11 q @p,1 -14 @t,2 @5,2 f @5,2 o 8 12 @1c,2 -1v \
@8u,2 @2,1 g @84,5 8 12 q @a,1 -x @12,1 n @5,2 f @1v,2 @h,2 -k @8l,4 o 11 @5m,1 -3c @2,1 11 @5,2 8 @5,2 o 12 @4,1 -7 @2,1 13 @5,2 7 @2,1 12 10 @xg,3 -3f \
@oq,1 i f -cl4m1 r @5,1 j o @6b,1 d @6f,2 5 10 t 8 11 u @2n,2 -42 @2v,2 @30,4 k @b,3 -5 @b,7 11 u @33,2 s -cmhzm m -cl3mc j @8,2 -4 @2,1 n 8 11 v @m,2 \
-1j @m,2 @r,5 @b,3 @12,2 @b,3 2 @5,1 l 11 v @10,2 -15 @10,2 @5,2 4 -cmi6s j v -cmhzo -4 @8,2 n @d,1 k t 8 12 u @3y,1 -2j @50,3 @v,2 @8,2 -5 @63,2 12 \
@1u,2 @44,2 n @5y,3 12 @1l,3 -x @l,2 @1l,5 v @o,1 -6 @8,2 n @8,1 m 12 v @p,1 -16 @1k,1 n @5,2 g @y,2 b 10 t 11 u @4l,1 -41 @2,1 n @2,1 f 11 v @56,3 n \
@5,2 f @2,1 o t @56,2 -v @5b,6 14 10 t @56,2 -3i -cl50b j f 11 @6,1 s @2,1 13 @8,1 -k @e,3 d @e,3 @d,2 @5,1 k n 5 13 o @d7,3 -5k @ct,2 14 @dg,2 @ec,3 14 \
@7g,2 -y @7g,2 -edoy9 g @e,5 o @dj,3 -1c @2,1 13 @dj,2 8 15 @i,1 4 @2,1 @8,3 b 13 o @25,1 -2c @dm,2 @5,2 @dr,2 1b 13 @7c,2 -2f @2,1 1b @dr,2 5 13 t 8 14 \
u @u,1 -32 @2,1 n @1i,6 14 8 14 v @a,1 -z @e,2 @5,2 g @2,1 o @h,2 -l -edpjo 15 t @1r,3 -1f @2,1 14 15 @1s,2 @2,1 15 @b,3 -11 @2,1 15 15 @l,1 3 @2,1 16 b \
13 t 14 @1z,1 -3k @4d,2 @5,2 @4y,2 15 t @3,1 -8 @2,1 1d 13 t @27,1 -2i @2,1 1d @5,2 z @2,1 1e j z n k 10 o @f0,1 -9o @2,1 1a @5,2 @fu,2 1b 10 @ta,2 -2i \
@2,1 1b @5,2 x @5,2 k @6l,3 @h,1 -1y @2,1 14 @5,2 8 -cl5em 14 t @3,1 -8 @2,1 1d 10 t @m,1 -2k @2,1 1c @5,2 @t,2 1e n k 13 @1c,2 -2u @j,1 1c @2,1 z @gl,2 \
-19 @2,1 2d k 13 @x,2 -q @x,2 @2,1 10 13 -cl602 -19 @2,1 2f z n m 10 @qj,2 -8o @2,1 1b @2,1 y 10 @g5,1 -1b @2,1 2a m 10 @q4,2 @h3,2 1d @5,2 y @2,1 1e 10 \
@py,2 -2p @2,1 1d @2,1 @z,3 @h3,2 -1f @2,1 2e @h3,4 2g @b,3 -p @2,1 2h @b,2 -1e @2,1 2j"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block090
