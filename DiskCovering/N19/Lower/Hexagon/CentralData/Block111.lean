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

/-! Deterministic central-range partition subtree with 361 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block111
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(481 / 400), 0, (428571428571 / 1000000000000)], ![(9 / 5), 1, (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨1230, "1d 1 1 2 2 87bojm15 cre66i9s 0 xd m8 1 1 4 2 3f1v866h 6dp3394w 0 1o3 18g 1 1 8 2 32qvpcrf @9,2 35j 2gw 1 1 g 0 183 zk 1 1 w 2 q5chhih 1lf9rta8 \
0 c27 9vk 1 1 1s 2 5n1a4he9 @16,1 2 5zc9natb @3,1 1 3 1s 0 cfh @f,2 3 w 1 5 1s 1 7 1s 0 6hp 4xs 2 1mg6qdqh 36ujjmkg 2 19j1u0uh 2jvmu3nk 2 6ny8oxnf @r,3 g \
1 5 w 1 7 w 0 pd hs 0 6uz @o,2 1i553lft @l,2 76epz5rz @1f,2 vj5iyvt @1r,1 2 3oa3va8r @29,1 2 7v0p0sm3 @u,3 8 1 5 g 1 9 w 1 b w 1 7 g 1 d w 1 f w 0 21d \
18g 1 3 4 1 5 8 1 9 g 1 h @o,3 8 0 1 2 3 4 5 6 7 8 9 a b c d e f -1g1v62 zj -1g1vd7 4e f -1huhai -3r @5,1 4f e @6,2 -2h -1huhhn 4j @5,2 -3w @5,1 4k g \
-1g1vkd 12 -1g1vyn 4k c d h @d,2 -c4 @o,1 4g @5,2 -3t @5,1 4i h f -1jn3ey -2l @o,1 4n -1jn3ez -40 g -1huhot 5t @q,1 4n b c i @a,1 -9p -1lfpjf 2o g \
-1jn3t9 6v -1hui33 4z c i @9,1 -d9 @b,4 72 @b,1 53 a j c d k @1a,2 -iq @1x,6 4l @z,1 -2o @19,2 6m @19,1 4r c d l @1o,2 -cn @1o,3 -3z @13,1 1w @h,2 6t \
@13,1 4v j c -1n8bnv -ac @1c,2 9x @9,1 57 @8,2 -dv g -1lfpxp a4 -1jn47j 5c 9 m b @b,2 -dr -1lfpxr ae c -1p0xsb -96 @5,1 al b c -1qtjwr -63 -1n8c27 be \
@5,2 -a7 -1p0y6n bn m j @i,2 -g4 @c,1 at @5,2 -9l @5,1 b1 j @i,2 -6l @i,1 bw c -1sm617 -ao @5,1 c4 8 9 n a b o d -1cgo41 -e2 -1e9a8h 3c d -1ao2dv 1g \
-1cgoib 3m o @8,1 -6r @5,1 4x b o -1g1wcx a -1e9amr 5c @5,2 -3o -1g1wr7 5i a b p d -1ao2s6 -49 @2,1 3x -1ao3dl 18 p -1cgowm -38 @5,1 5c b p -1e9b12 s \
-1cgpi1 5x @5,2 -3w @5,1 65 n a j @19,2 -mn @13,1 52 @13,2 -3d @5,1 57 j o -1huihd 0 @19,1 5o @5,2 -3y @5,1 5t a j @16,2 -41 @16,1 5i @5,2 -3g @10,1 5q j \
-1e9b15 f @2,1 26 9 n m -1jn4lv -9u -1lfqqb 86 -1huja1 4f n @5,1 -95 -1jn5eh dj 7 8 q a r c d @5d,1 -184 @5d,1 2j @54,2 70 @6r,3 d @9,1 -d8 @b,4 77 @6r,2 \
r @55,2 -az @50,1 ab @4i,2 -92 @5,1 aj a s c -1lh43v -eb @60,3 @5s,1 57 c -1liiob -dt @60,5 s @o,2 -bp @56,1 ar @5,2 -9h @5,1 az q m r @5d,2 -9g @8,1 b9 \
@5,2 -a0 @5,1 bi r @5j,2 -74 @5j,1 ce @5,2 -b5 -1qtkb3 cn m s @i,2 -h1 @c,1 br @c,2 -ah @5,1 c0 s @6,2 -7o @i,1 cy c -1ues5n -bo @5,1 d8 8 q n a r @4m,2 \
-df @4m,1 5g @5,2 -3q @4g,1 5r @3w,1 -k a r @5d,2 49 @4d,1 5y @5,2 -3q @5,1 66 -1g1x5l 1 n a s @54,2 -g3 @o,1 62 -1huihf -43 @q,1 51 a @f,1 57 @4n,1 8p q \
n -1n8cur -9w @4o,1 es @5,2 -b2 -1lfrix gg 6 7 t 9 u b @23,2 -110 @1y,1 co @5,2 -bh @5,1 cx -1w7ea7 -7m u j @2c,2 -44 @9,1 d7 @5,2 -c0 @5,1 dh @e,1 -87 \
-21l8nj 4p t 9 n -1p0yz7 dr -1n8dnd iz -1qtl3t -f4 -1uetcp lo 7 t q u @j,1 -1c2 -1y00en 6h @2,1 -40 @n,1 b1 -1w7fh5 h1 5 6 v @et,4 w d e x -172vq5 -jg \
-15aaea 5p @5,2 -4j -172wiq 5t e x -18vhul -29 @6,1 68 @5,2 -51 @5,1 6e y -15abe1 -k -15acs1 6m w d h @o,2 -g1 @d,1 5y @i,2 -4r @5,1 63 -18vhuq -2h y \
-172xih 7j @k,1 73 b w -1ao3z6 -by -172xip eq @5,2 -c7 -18vjn5 fs a j w d k @s,2 -nd @1f,2 @s,1 -4z @2,1 3o @l,1 84 w d @6,1 -ai @o,1 51 @8,1 8s j w \
-1cgq3m -63 @u,1 h4 @5,2 -ea @5,1 if 9 m b @8,2 -ep @8,1 jf @5,2 -gf -1ao5rl ja -1e9c8h -6t m j @4,1 -99 @2,1 3k -1g1ycx bn 8 9 z a -13hs8x -h7 -15aedd \
gs -13hvf5 -4 z -1730ht -80 -cpd -30a -9jl 0 v @ae,4 @2d,2 2br @1p,1 es @5,2 -bz @1b,1 fw r @1c,2 -7r @6,1 jb @5,2 -g2 @1h,1 jc a s @7,2 -rs @c,1 hd @5,2 \
-e8 @5,1 it s @1o,1 -a0 @2,1 3w -1hukhd 3n 8 -18vmmp 7j -9jl -38i -4sx 0 4 5 10 7 8 11 a 12 @aq,2 19v @b5,1 ac c -1ljx8r -91 @5,1 ak 12 c -1p2ccr -6u \
@aa,1 b7 @5,2 -9w @5,1 bg a 13 c -1llbt7 -f5 -1lh4i7 b0 @5,2 -9o @5,1 bj 13 c -1p3qx7 -7v @aa,1 bq c -1p55hn -af @5,1 cb 11 m 12 @89,2 -ay @8,1 c9 @5,2 \
-az @80,1 cj 12 @86,2 -88 @6,1 dk -1ues5r -ca m 13 c -1snkln -4a @9,1 ct @5,2 -bi @5,1 d9 @81,1 -90 8 11 n a @a2,1 3e @ej,1 71 @a1,1 67 @eo,2 -9d @a0,1 \
er 11 @8w,2 -3w @a1,1 io -1p0yzd -eg 7 8 14 a 15 c -1lmqdn -zc -1lij2n c0 c -1lo4y3 -ab -1ljxn3 ca 15 @27,2 -95 @1z,1 cw c -1p6k23 -bc -1p2cr3 db a 16 \
@i,2 -g9 @i,1 cl c -1lpjij -at -1llc7j cx 16 c -1p7ymj -a2 -1p3rbj do @5,2 -bx @5,1 e2 14 m 15 c -1soz63 -du @2a,1 dv -1soz67 -cj -1w8sun 49 -1wa7f3 -2w \
8 14 @c1,2 c3 @26,1 g7 @25,2 -b8 @25,1 i6 @b1,1 -7t 10 7 -23durz -nr @ar,1 yy 7 -256gwf -ts -1y01ll 14o 5 10 v @5h,4 @68,2 -hk @68,1 jd @5,2 -fp @6p,1 j0 \
@6a,1 -97 a @3,1 -5s @83,1 d3 -4s1 -38s @7q,3 -1lfsq9 34n -9jl -34n @6h,2 3 4 17 6 7 -1lb 2g7 -2s9 -2g7 -1ll 2l6 -1ll -2l6 @6w,3 -1ll 2qo -4sx -2qo -fym \
0 1 2 18 4 5 19 7 8 1a a 1b c -1lqy2z 1md -1lmqrz da @5,2 -be @5,1 do -1parrj -be a -1ltr7z -r -1pc6bz 4i -1wd0jz i 8 1a @4z,1 jt -1p2djt 64 -1sm789 b3 7 \
8 -1np6hb -145 -1wftov 8y @e5,1 pr 19 7 -26z30v -jy -2s9 -26e @1y,2 2c9 -2s9 -2c9 @8q,4 1c 7 -1uq0pb 1xm @3l,1 19n @5,2 -zk -2s9 -27p 1c @l,2 2in -2s9 \
-2in -1ll 2pv -4sx -2pv 18 @2i,2 33t -4sx -33t @5,2 3bx -4sx -3bx @2n,2"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block111
