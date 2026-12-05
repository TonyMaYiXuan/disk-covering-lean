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

/-! Deterministic central-range partition subtree with 1401 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block029
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (3 / 8), (117857142857 / 200000000000)], ![(2653 / 3200), (7 / 16), (616071428571 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨4350, "1d 0 3wr 4xs 1 d w 2 1x7stch5 36ujjmkg 0 1iz 1z4 1 p 1s 2 y821pkh 1lf9rta8 0 f33 jr4 1 1d 3k 1 1f 3k 0 fgd jr4 0 v3d 13i8 2 3tnwwrm3 6dp3394w 2 \
7rxy539b cre66i9s 0 uct @9,2 1kanwzl5 2jvmu3nk 0 uq3 13i8 1 2p 74 2 7qekp8kx @f,1 1 2r 74 1 2t 74 1 2v 74 1 r 1s 1 1h 3k 1 1j 3k 1 2x 74 1 2z 74 1 31 74 \
1 33 74 0 805 9vk 0 ftn jr4 0 19b 1kw 2 r83w6l5 19xtf1ts 0 vtx 13i8 0 38l 3y8 0 w77 @6,2 wkh @1u,2 1j7wiaih @1u,1 2 7mk53lvz @1o,1 2 ywa6e8n @2r,2 crp \
fsw 2 3wctfiar @2f,2 1yk92pth @39,2 1s7r 270g 0 1sl1 @3,2 1syb 270g 1 5d e8 1 5f e8 0 1tbl @9,2 5h e8 0 1 2 3 4 5 6 -gjub9 13q @2,1 1b 6 -gjv3t -1 7 \
-gigjd 1d @5,1 u 5 6 -gl8vp -1u @2,1 1c @e,3 8 @3,1 @e,3 4 5 9 7 -ib1v9 -2h @2,1 t 7 a @4,1 k @2,1 o @5,2 5 @2,1 p 9 7 b -i9o3b -1j -i9ohl o b -ib2nr 6 \
@5,2 @b,3 -4 a @7,1 p @2,2 @e,2 -k @5,2 5 9 8 -icgfp -2m @2,1 u 8 @13,2 j @13,2 a @9,1 5 @2,1 p 9 8 @p,2 -1j -ib321 @u,3 6 @5,2 @b,3 -6 @6,1 q @5,2 5 \
@b,2 3 4 c 6 7 -gihbx -62 @2,1 u 7 d @4,1 k @2,1 p @5,2 5 @5,2 6 7 e -gh3jz -1n -gh3y9 n e -gii4f 8 @5,2 @b,3 -3 d @7,2 @2,1 q @e,2 -i @8,5 c 6 8 -gjvwd \
-38 @2,1 v 8 @16,2 j @1b,3 @9,1 6 @2,1 p 6 8 @s,2 -1n -giiip @1b,4 @5,1 o @b,3 -4 @6,2 @5,2 7 @5,1 p 4 c 9 7 f g @10,1 -37 @2,1 f g h -i9ovv b -i8app o \
@5,2 -9 @5,2 f i @f,1 -y @h,2 i @c,2 a -i9pa5 p @h,3 @5,1 o 7 a @u,3 -19 @p,1 @d,4 @u,2 @b,3 -e @b,4 -a @5,2 a @10,3 -z @10,4 -a @5,2 @b,3 -e @b,7 9 7 e \
f @41,1 -2s -i8b3z q f @3t,1 -2 -i8bi9 r e f @2w,1 -k -i9pof @b,3 -1 @b,1 q 7 e a @l,1 -t g @o,2 @2,1 f a g @e,1 -h @2,1 g @5,2 b @2,1 f e a @u,1 -z i \
@k,3 g a i @d,1 -i @k,2 @5,2 @k,2 g c 9 8 f @55,2 -3u @2,1 g j @3o,5 -i9ovx -9 f k @5e,1 -b @2,1 g k -ib3gd a @2,1 g 8 a @l,3 -l @2y,6 q @b,3 -f @b,7 a k \
@7,2 -10 @c,3 -ib3gb @4w,2 p @b,3 @n,4 @b,4 9 8 @3l,3 -2s @3l,3 @6k,1 -2 -i9q2p q @b,3 -j @b,4 -1 @b,2 8 @3c,3 -u @c,2 a @a,1 -1 j @4k,2 @5,1 g @e,3 -10 \
@e,5 k @3,1 @e,3 2 3 l 5 6 -gmng5 -9c @2,1 1c 6 -gl9o9 0 m @3,1 1d @2,1 v @e,3 -1v @e,3 -gmo8p 1 @2,1 1d l 5 9 m @bt,1 -1r @2,1 v m @c1,2 j @2,1 o @2,1 6 \
9 m b -ich87 -t @c3,3 @5,1 6 -ichmh p @b,3 @c3,4 @5,1 5 @b,1 q 5 9 -idv05 -2o n @3,1 1d @2,1 v 9 n -ich89 -t -idvsp w n @l,2 j @l,2 @q,4 r 3 l c 6 m \
@5p,1 -66 -glagt v m @bd,2 j @bd,2 @5,2 7 @bi,3 m e -gjwov @bi,2 o @5,2 8 -gjx35 o @b,3 -5 @bd,2 @5,2 7 @b,1 p c 6 @12,1 -2l n @3,1 1e @2,1 x 6 n @g,2 -y \
@g,2 -glb9d 8 @8,3 i @8,2 e -glb9b @14,2 p l c 9 m f @1n,1 -3c o @7n,1 p @7p,2 @8,2 -a @6,2 q @8,2 m a o @6u,2 -m -ib3ul @a,2 -a @8,3 a @8,2 @5,2 -a @5,2 \
a @r,2 -10 @r,2 @7j,3 @h,8 9 m @7d,3 -2t @7d,6 r e -ib48v -k f @25,2 @8,2 m @77,3 -v @77,5 @k,3 a @l,2 @2,1 r @b,5 c 9 n f @3k,1 -3h -ici0t q @5,2 7 @5,1 \
p n a @2i,2 -6 @7,1 g @1y,3 @23,2 r @8,1 -b a @3,1 -a @6,2 @2,2 g 9 n @1x,2 -23 @1x,3 -ib4n5 @25,4 @5,1 q n @1r,3 -6 @1r,3 @a,1 0 @h,3 @b,2 -l @b,7 1 2 s \
4 5 t 7 u g @ks,1 -ag @2,1 f g v -k29f7 a -k0v91 q @5,2 -b -k29th q u i @f,1 -10 @h,2 i -k29f9 a @2,1 f 7 w @o,3 -j @o,1 p @o,3 @t,2 @b,3 -f @z,5 @5,2 w \
i @7,2 -11 @16,2 @1b,5 @b,3 -f @b,7 t 7 b u @nk,1 -2o -k0vnb p u @nf,1 0 -k0w1l q b u @mi,1 -l -k2a7r q @b,2 -1 @b,2 7 b w @l,1 -u @2,1 q w @a,1 0 g @d,2 \
@2,1 f b w @o,1 -11 @q,2 @e,3 i @3,1 r @e,2 5 t 8 u @33,1 -3w j @31,1 p @33,2 u @ce,1 -a k -k3nzp p @2,1 f 8 w j @28,2 -k @28,1 r @5,2 -c @5,2 @b,3 -g \
@2o,6 r w k v -k3nzn -12 @7,2 @x,1 -b @8,3 a @v,3 @5,1 @v,3 t 8 @2x,3 -2p @2x,3 @dk,1 0 -k2am1 q b @8,1 -l @8,2 q @8,2 8 @2r,3 -v @2r,3 @a,1 @k,2 r @b,3 \
-m @b,7 4 5 x 7 y @5j,3 -41 @5j,4 -c @5,1 r @b,3 -g @6,2 @b,5 y @5j,3 @2j,3 @36,5 @b,3 @36,2 @b,6 7 z g v -ltgz7 -1a -ls2t1 r @5,2 -c @5,2 @b,3 -g @6,1 s \
@5,2 -d @5,2 z i @7,2 -13 -lthdh @n,4 @5,2 @b,3 -g @6,1 @n,4 @5,2 x 7 b y g @6h,1 -2q @2,1 f @5,2 c @5,2 y @6m,2 -f @68,2 g 10 -k0w1k b -k0w8p e @5,2 2 \
@5,1 d b y i @m,1 -1f @3w,1 f @5,2 b @t,3 @71,2 @t,2 g i @t,4 d @t,4 e 7 b z g 11 -ls37a -1o -ls3ef e @5,2 1 @5,2 @b,3 -2 @b,7 z g 10 -ls3lk -t -ls3sp e \
@5,2 2 @5,1 d @b,3 -2 @b,7 b z i -ls37b -1g @2,1 f i @10,2 b @15,4 2 @15,3 i @15,7 1 @5,2 @b,3 @15,8 5 x 8 y @91,3 -4g @5v,6 s @b,3 -h @b,7 y k @6t,6 \
@94,4 @b,3 @6t,4 @b,4 8 z j @5q,2 -1b @5v,7 @b,3 -h @b,4 @6h,2 s z k @6t,6 -luvjn @c,3 @b,3 @n,4 @b,1 @y,2 t x 8 b y @5x,1 -2r j @3,1 r @62,2 y j @5x,2 \
@9z,1 g @5,2 b @dh,3 @k,2 -12 @j,2 y k @ag,3 g @5,2 b @5,2 8 b z j -lthrr -1c @2,1 g @5,2 b @5,2 z j @4b,2 -f @4g,2 -ls3ll 2 @8,3 b @4o,6 e b z k @p,1 \
-1i @r,2 @5,2 @w,4 k -lti61 -f @2,1 g k 10 -lti60 @t,2 f @8,1 1 s 4 c @iw,4 @ud,2 -7h @yw,6 q g h -k0wfv -f -jzi9p q @5,2 -a @5,1 p u @yw,3 @vb,4 @vn,4 i \
@n,3 -k0wu5 @n,3 -b @5,2 7 w @10,3 -19 12 -jzi9o p -jzigt d @8,2 -n @8,2 q @8,2 g h 13 -jzhvf -s @2,1 e @c,2 c @k,a w @1f,3 -1f 12 -k0wu4 r @i,4 -o @1i,2 \
@1t,4 @e,2 @o,2 e @e,3 @8,3 -k0x19 d t 7 e u @10h,2 -37 @zx,2 g 14 -jziny b -jziv3 d @5,2 3 @5,2 u g 15 -i8bi8 -u -i8bpd c @5,2 3 @5,1 d g 15 -jzj28 -1 \
-jzj9d c @5,2 3 @5,1 d e u @112,2 -1d @11m,2 i @10,2 c @10,1 c @15,6 i @15,4 d @15,5 i @10,2 -2 @10,2 @15,5 7 e w @26,3 -1n @26,7 @b,3 -2 @b,7 w @26,3 -u \
@11,7 @b,3 @1c,2 e @5,2 2 @2h,3 w @2c,3 -1e @10,4 2 @5,2 @b,3 -1 @1b,8 @2c,3 @1b,5 @10,2 e @2n,b c t 8 u @13b,3 -4c @13m,9 @7o,6 -a @5,2 u @13b,3 -11 \
@i,2 @vn,3 @5,2 k @i,2 -g @i,1 r h -k2b0b @8b,2 r 8 w @10,3 -1b @8o,6 r @b,3 -g @7k,3 @6y,2 @7k,4 r w @13,3 -12 @q,3 @13,1 @1q,3 @b,3 @21,2 @1e,3 -c @5,1 \
s t 8 e u j @wr,1 -2v @2,1 g j 14 -k0x8e @7q,3 -k0x8f 3 u j @6d,2 -h @6d,2 -i8bi9 3 j @3n,2 b @3s,7 e u k @x,1 -1e @z,2 k @u,1 b @2,1 g u @152,2 -h \
@152,2 k 15 -k0xmo @t,4 @5,1 3 -k0xtt e 8 e w @1o,3 -1p @5m,3 @5,1 3 -k0xfj d @b,3 @78,2 e @5,2 2 @b,1 @n,3 @1p,2 -v @6x,4 @1u,3 @b,3 @5x,7 e e w k @v,2 \
-1g @16,2 @2z,2 @8,3 b @13,2 @1j,5 w @29,3 @75,4 @29,3 d @b,3 @8g,4 @b,4 4 c @rq,4 h 16 @dn,1 -4x @dp,6 e h 16 @56,1 -p @2,1 @b,3 d @ec,4 17 @ec,6 @c,3 h \
17 @n,8 e y i @10,3 -1g @2,1 d @d,2 e @o,3 @1b,6 @79,1 @o,3 i @10,3 -t @1n,7 @b,3 -o @y,3 @n,1 @y,3 7 z g h 18 19 -lqpff -1o @2,1 8 @5,2 6 @5,2 12 -lqpto \
5 -lqq0t e h 18 -ls3zv -p 1a @c,1 d @5,1 @e,3 6 @e,1 d g h 1b @r,2 -s @2,1 7 @w,7 @i,2 e h 1b @u,2 -q @u,2 @5,2 6 @z,7 z i @1f,3 -1h @2,1 e @d,2 e @d,2 \
@1q,4 @b,3 -ls4e4 d @15,2 i h 1b @a,1 -t 1c @3,1 @22,7 @1k,3 @9,1 @1j,2 @q,3 @11,2 e x 7 e y @fj,3 -39 @fu,b 17 @8n,2 @8p,3 @8,1 -c @5,2 y @fm,3 -v 16 \
-jy4ox d @2,1 @8s,3 -b 16 @7q,2 @7h,2 g 15 17 @a,1 -f @2,1 e 17 @i,1 0 @k,3 @b,2 -c @b,3 @l,1 @j1,2 f e y @g4,3 -1v @1i,4 @gf,2 e @b,3 @hq,8 y @gf,8 \
@ai,3 i @1c,3 -1 @1c,7 @h,2 -c @8,2 e @2,2 7 e z g 14 18 -lqq7y -23 @2,1 e 18 -lqqf3 0 @2,1 e 14 @8,1 -c @8,2 e @2,2 g 14 1b @a,1 -g @k,2 1b @k,5 @b,2 -c \
@b,7 z g 15 18 -lqqm8 -19 @2,1 e 18 -lpc8x 0 @2,1 e @b,3 -c @b,3 -lqqtd 0 @2,1 @45,3 1b @a,1 -f @c,2 1b @l,1 -1 @2,1 f @b,3 @n,3 1b @l,1 -1 @2,1 f e z i \
@29,2 -1w @2e,4 2 @5,2 @b,3 -2 @1x,2 @2k,3 @2s,3 @22,3 i @1r,3 -v @1r,7 @22,5 f @b,2 @1f,2 @kz,3 @22,6 @n,5 @22,7 @b,3 c @z2,4 @cj,3 -4y @cj,5 @js,1 \
@qy,3 -p @k0,5 j @cr,7 @k,5 @e2,6 @b,4 y @k7,3 -1g @kx,6 @ka,1 @15,3 s @i,2 k @u,3 -u @dl,5 @15,3 @k,4 @s,2 e 8 z j @bm,3 -1p @b9,2 @aw,3 -ls4l9 @dn,4 \
@b7,6 @b,2 j @bj,3 -u @c,7 @bu,9 @b,2 z k @10,3 -1i @o,8 @1b,a k @1b,m x 8 e y @lg,3 -3a @lg,7 j @b9,6 @kj,2 @d2,3 @lr,8 @ro,3 @lr,5 @b,6 e y @lj,3 -1h \
@lj,4 @1b,3 @b,3 -2 @b,7 y @lj,3 @1b,4 @lu,6 @wr,3 @m5,4 @g,2 8 e z j @98,2 -1q @9d,3 -ls4se @9r,3 @b,3 -2 @b,7 z j 15 @9n,2 @9a,2 e @ap,2 @8,2 -c @7,2 \
@e,3 -2 @91,2 @e,5 -d @7,2 e z k @11,2 -1i -ls4zj @16,4 @5,2 @b,3 -2 @6,1 f @b,5 z k @1h,3 @ac,3 -ls56o 2 @15,2 @b,3 -2 @b,7 2 s l 5 t m @1j7,2 -aj \
-k3nzp q @5,2 5 @1jb,2 m w o @5,1 -5 @1jg,2 o @1ij,3 -k3odx s @8,1 -c w @3,1 -a @1ju,2 @2,2 g t m b -k3os7 -1y @1id,5 @8,2 -l -k3p6h r m @1i7,3 -6 @1i7,4 \
1 @h,3 w @i,1 -m @2,1 @b,5 r 5 t n u -idv05 -3k -k52k5 p @5,2 6 @5,1 q n w @4,1 -6 q @1o,2 @5,1 g @8,2 -a @e,2 t n @1l,2 -1i @1l,2 @5,2 5 @5,2 @b,3 -7 w \
@7,2 @e,4 -m @5,1 s l 5 x m y @34,3 -3i @34,2 @1c8,3 @5,1 r @b,3 @1d6,2 @b,5 s y p @7,2 -13 @3r,4 @8,3 @3z,3 @k,5 m z o @1c0,2 -1d @1c5,4 -c -luvxx s \
@b,3 @1cg,6 @b,1 t z p @7,2 -14 @7,2 @c,5 @b,3 -i @t,2 @b,5 x m @1d3,4 @1cj,3 @4g,2 o @4h,2 @1cg,2 b y @38,1 -13 @4u,2 @e,2 2 @d,2 m b z -lthrr -x @2,1 r \
z o @1bf,2 @1bp,2 @5,2 b @5,2 b z -luwc7 -14 @2,1 r z @9,1 2 @2,1 r 5 x n y @5a,2 -3q @5a,2 q @3f,4 t @8,1 -d y @5i,2 r @5j,2 @g,2 n z q @2h,2 -l @2m,7 \
@b,3 @2x,2 @38,6 z r -lwa45 -14 @2,1 g r v -lwa43 b @c,2 @8,1 -d x n @2x,3 -1y @2x,3 @68,1 2 @6f,4 -n @8,2 s @6w,4 @2o,2 -y @2o,3 -luwqh 2 @2,1 s @b,3 -p \
@2,1 s @b,4 r s l c t m u @222,3 -76 -i9pa5 r @5,2 -b @1zn,2 o @jl,2 @15y,2 @14v,4 -k2bel r u @228,3 -12 @i,2 @n,5 p @n,3 @i,2 @16l,3 @5,2 m w @10,3 -1d \
@16y,5 @d,1 s @b,3 -h @15q,2 @15v,3 @b,2 w @10,3 -13 @7,2 @10,5 @b,3 -h @b,4 @n,3 t m e u @16h,2 o -k0x8f r @15g,3 o @15g,3 h o -k0xmp b @2,1 g e u \
-ib48v -12 -k2bsv s u @245,2 @23k,2 h p @f,1 a @2,1 h m e w @10,2 -1d @2,1 h o @14d,4 @14l,3 w o @i0,2 -h @16e,2 @ig,5 @b,3 -2 @b,7 e w p @s,1 -1g @1l,1 \
g @5,2 b @5,1 h w @1l,2 -h @1l,2 p @o,2 b @t,2 @8,1 3 c t n u @1bd,3 -44 @4x,3 -ici0r @275,2 r @5f,3 @3m,2 @4k,6 u @i,3 @5k,3 @25p,2 r h -k3pkr b @k,3 \
@5,1 @k,3 n w @x,3 -1e @x,7 @18,5 @5h,7 @v,3 @5h,4 @10,4 @b,3 -i @6,1 t @5,2 @5h,4 n @4x,3 -2w @37,1 r u @26e,2 q @2z,1 s -k2c75 @5b,8 @e,2 @b,1 r n e w \
@a,1 -x q @d,2 @45,2 w @r,2 -h @g,1 h @5,2 b @5,2 @k,3 -13 @j,2 w @9,1 0 r @3,1 @1a,2 h l c @h2,4 @2o,2 -4s @8a,7 @9w,4 @u1,4 @u9,9 y @8g,3 -1i @8r,6 s \
@8r,b m z o h -ltikb -1d @s0,2 s @sb,3 @8,1 -q @8,2 t @8,2 o h 1b @a,1 -v @2,1 @sk,5 f @k,2 -r @k,5 z p @a,2 -1j -ltiyl t @5,2 -c @5,1 s @b,3 -h 12 \
-ltiyk @l,2 @t,3 -s @e,1 u x m e y @9d,3 -2x @9d,2 @1dq,4 e @b,3 -3 @1e1,6 @n,3 @s7,3 @9g,6 e @b,3 -3 @b,7 e y @9m,2 -1i @9m,2 p @1f6,9 @h,3 @15,a @b,3 \
@aw,5 2 @5,1 f m e z o @rf,2 -1s @rv,7 @b,3 @rv,2 @b,3 3 @rv,3 o @rf,2 -v -ls5dt @rk,3 3 @5,2 @b,3 -2 @b,4 2 @5,1 f e z p @v,2 -1j @1b,6 f @b,3 -3 @t6,8 \
p @1b,4 f @10,5 @b,3 -3 @b,7 c @le,4 @78,2 -4p @7d,6 t @b,3 @ay,4 @7o,4 y @bl,8 @n,3 @bl,a t n z q @6q,2 -1f @79,4 -d @6v,2 @b,3 -i @b,7 z r @7,2 -15 \
@c,3 -lux4r @7w,2 t @b,3 @n,2 u @b,2 @n,3 x n e y @c4,2 -2z @6i,2 @5,2 c @c9,2 y @c4,2 -g @c9,3 @g9,4 f @a,1 2 e y @i,1 -14 r @cw,3 h y @cd,2 @n,3 @5,2 \
@cw,3 n e z q -ltjcv -1f @2,1 h @5,2 c @2,1 g z q @4k,2 -g @4k,2 -ls56p 2 @8,3 c @8,4 e z r @m,1 -15 @t,2 @5,2 b @5,2 z r -ltjr5 -g @2,1 h @5,2 c @2,1 i"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block029
