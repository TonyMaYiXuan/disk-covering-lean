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

/-! Deterministic central-range partition subtree with 2433 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block083
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(5067 / 6400), (13 / 32), (642857142857 / 1000000000000)], ![(2653 / 3200), (7 / 16), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨7473, "1m 2 49tc17q3 6dp3394w 0 805 9vk 1 r 1s 2 8dh6b0qn cre66i9s 0 ftn jr4 1 1h 3k 2 22llutuh 36ujjmkg 0 19b 1kw 1 2x 74 2 44fizqcr @r,2 1qqn 270g 1 \
5t e8 2 883d9jdb @r,1 2 1niy52t5 2jvmu3nk 1 5v e8 0 1r3x 270g 2 8bxsv629 @c,2 tx0ex9t 19xtf1ts 2 11l6p4xb 1lf9rta8 1 2z 74 1 5x e8 1 5z e8 0 vtx 13i8 0 \
1rh7 270g 0 crp fsw 2 uge49t5 @o,2 23r4xpur @1o,1 2 8e8v0y2t @x,2 8fs8gsr7 @3,2 129ettlh @x,1 2 8hblwnfl @6,2 8iuzci3z @3,1 1 1j 3k 1 31 74 1 61 e8 1 63 \
e8 1 33 74 1 65 e8 1 67 e8 0 38l 3y8 0 w77 @1i,2 1s7r @1i,2 1sl1 @3,2 wkh @9,2 1syb @6,2 1tbl @2i,2 1qr8d615 @2r,1 2 8mpey4sx @1f,2 8l61ia4j @3,2 \
253l7373 @1x,2 uzrtmch @23,2 8o8sdzhb @9,2 12xmyi9n @1x,2 4ci8jyer @3o,1 2 13lv36xt @6,2 vj5iyvt @f,2 8s37zm69 @f,2 4f752p3f @40,2 1 2 3 4 5 6 7 8 9 a b \
c -i5lxu 1o5 -i5m4z d @5,2 -4 @5,2 @b,3 -7 @b,7 d a -i5mc4 -b @2,1 g a -i5mj9 -3 @2,1 g 9 a e @j,2 -11 @o,7 @b,3 @z,j 8 9 f @1o,3 -17 @k,1 @u,3 -5 @5,2 b \
c -jwthu -7 -jwtoz d @5,2 -4 @5,2 d f @10,2 -jwtw4 g f @10,2 -jwu39 g 9 f @u,3 -12 @z,7 e @z,i -2 @z,1 f 7 8 g a b h -i5mqe -1g -i48d3 e @5,2 -4 -i5mxj d \
@b,3 -7 @b,1 d @b,3 @5,2 i a -i48k8 -b @2,1 g a -i48rd -3 @2,1 g g a @u,3 -11 @u,2 @z,5 @b,3 -7 @6,1 @5,3 -5 @5,2 i a -i5n4o -c @z,7 8 g f @1o,3 -16 \
@1o,7 b h -jvfpy -7 -jvfx3 e h -jwuae -4 @5,1 d i f @y,1 -c -jvg48 g f @y,1 -2 -jvgbd g g f @1j,3 -12 @1z,6 e @u,3 @z,2 d @z,3 -jwuhj e @z,8 -3 @z,2 6 7 \
j 9 a k @4w,2 -3e @6p,3 -i70ia @6p,3 @b,3 @70,4 @b,4 @70,8 -2 @2,1 f 9 a l @j,2 @7z,4 @o,2 -i70pf d @b,3 @z,6 @b,1 e @z,3 -c @z,7 j 9 f @1o,3 @7z,8 k \
@70,k g 9 f @1o,3 -13 @z,3 @5,1 @z,3 l c -jy82a @z,2 e @5,2 -5 @5,2 @z,5 f @z,5 7 j g a k @7z,3 @70,7 @b,3 -6 @b,7 @70,3 -b @2,1 f a -i5nbt -2 @7z,4 l \
@60,4 @8y,6 @b,3 @7z,c @2,1 g @z,3 @2,1 g j g f @1o,3 -18 @10,7 k @70,3 @6v,2 @5,2 -5 @70,4 @10,2 -jwuoo @7z,8 @1z,5 @7z,6 l @z,4 @7z,8 @z,5 @1z,2 -jwuvt \
g 5 6 m 8 9 n @dp,3 -3r @4r,3 @5,1 @4r,3 @e0,c n @50,1 @61,3 n @50,1 @61,4 n @u,3 -13 @z,7 @e0,a e @z,3 -c @z,7 8 9 o @1o,3 -18 @1z,c @b,6 d o @1z,4 o \
@1z,5 o @j,3 -14 @1z,c @z,h m 8 g n @dp,3 -1h @dp,4 -5 @5,2 @e0,8 @b,3 i n @cz,1 @d1,2 h n @5z,1 @d1,3 g n @j,3 -12 @dp,7 @e0,9 @z,7 g @z,2 @70,3 8 g o \
@1o,3 -18 @1o,3 @5,1 @1z,a @5,1 @fz,4 o @y,1 -b @10,2 o @1z,3 h g o @1o,3 -13 @2n,7 @1z,5 @2y,7 @z,2 @2y,3 @z,5 6 m j 9 n @dp,3 -3j @4q,7 @e0,5 @51,7 \
@7z,4 f @7z,7 @dp,3 @7z,4 @5,1 @8n,3 l @z,6 @e0,5 @8y,a j 9 o @1o,3 @7z,2 @8o,6 @b,3 -8 @1z,6 f @70,3 @8z,3 @7z,7 @1o,3 @1z,5 @1o,3 @1z,7 @7z,g j g n \
@dp,3 -1h @dp,7 @e0,c n @cz,1 -b @d1,2 @7z,4 h g n @dp,3 -13 @o,7 @e0,5 @z,9 @e0,2 h n @dy,1 @z,3 j g o @1o,3 -19 @p,4 @8z,3 @b,3 -8 @6,1 f @10,6 @70,a g \
o @1o,3 -14 @1z,f @fz,4 o @1z,4 @z,5 p 4 5 7 8 q a b r -i48yi -4d -i495n d @5,2 -4 @5,2 @b,3 -6 @b,6 e s a -i49cs -d @2,1 g a -i49jx -3 @2,1 h q a e @j,2 \
-11 @z,7 @b,3 @z,7 d @z,3 -c @z,7 8 q f @1o,3 -17 @1o,7 b r -jvgii -7 -jvgpn e @5,2 -4 @5,1 d s f @10,2 -jvgws g f @10,2 -jvh3x h q f @1o,3 -12 @z,7 @u,3 \
@z,2 d @z,4 e @z,b 7 j q a k @w,2 -1z @w,2 @2p,5 @b,3 -7 @b,7 @30,b q a l @20,a @b,3 @z,j j q f @1o,3 -18 @1z,9 @2v,1 -6 @30,i q f @1o,3 -13 @z,6 e l \
@3z,l 5 m 8 q n @5p,3 -2a @5p,7 @b,3 @21,9 n @10,1 @12,3 n -ju2jh -3 @2,1 h q n @u,3 -13 @z,7 @6,3 @z,f @1z,1 @21,3 8 q o @1o,3 -18 @1z,c @b,3 -5 @10,3 o \
@10,3 h o @1z,3 g q o @1z,g @z,d @1z,4 m j q n @5p,3 -21 @11,7 @60,c @30,a q n @5p,3 @20,7 @60,6 @20,7 @z,4 h @z,5 j q o @1o,3 -19 @10,7 @b,3 @10,3 \
-jvgij -5 @2x,3 2 @x,2 @w,2 q o @1i,3 -n @1t,8 @o,1 -7 @2,1 a s @n,1 1 @n,1 e 4 5 t 7 8 u a -i2v6m -3z @2,1 g a -i2vdr -3 @2,1 g u a -i49r2 -b @2,1 h \
@b,5 8 u f @l,1 -g -ju2qm h f @c,2 -ju2xr g u f @n,2 -jvhb2 @b,5 h 7 8 v a -i2vkw -1k @2,1 g a -i2vs1 -3 @2,1 h @b,3 -b @2,1 h @b,2 -4 @b,2 8 v f @a,1 -g \
-ju34w h f @c,2 -ju3c1 h @b,3 -b @b,4 -3 @b,2 t 7 j @2c,3 -1z @2,1 g a -i49y7 -3 @2,1 @2n,4 -a @b,6 h j @2c,3 -g @2c,1 g f @c,2 @2c,2 @2n,7 @b,2 -jvhi7 g \
7 j @2n,5 @2c,3 @2n,2 g v a -i4a5c -a @2,1 @2y,6 j @2n,d @l,1 @2n,8 5 t m 8 u n @4m,1 -2a @2,1 g n @1z,1 @21,4 @b,2 -b @4z,2 @b,4 g 8 u o @a,1 @5b,3 @b,2 \
u @5,1 6 @5,1 d m 8 v n @1f,1 -13 @1h,2 @1e,1 -4 @8,3 6 @8,3 -3 8 v @6,1 1 @6,1 e @5,2 5 @5,2 t m j u n @3k,1 -1k @3m,2 @1w,7 @9,1 @3x,3 n @3v,1 -4 @2,1 \
i j u @9,1 -h @h,1 e @5,2 6 @b,1 e m j @17,2 -14 @17,1 d @5,2 6 @1c,2 @b,3 @1n,5 @b,3 3 4 w 6 7 x 9 a y @19c,2 -7y @1bb,2 @1bg,5 @b,3 -7 @1bb,2 @19s,3 \
@1bg,4 -i70wk -b @2,1 f @1bg,4 g 9 a z @j,2 -12 @o,7 @b,3 -8 @b,4 @1a,3 @z,5 g a -i713p -2 @2,1 g x 9 f @1o,3 -18 @1z,9 @1bg,2 -jy89f @vs,4 @5,2 @1cf,d \
@1o,3 -13 @1z,9 @u,1 -8 @z,4 -4 @z,4 @1z,2 -jy8gk @1cf,7 x g a y @1cf,9 e @b,3 @1bg,2 @b,6 @1bg,8 -3 @1bg,2 g a z @1cf,a @b,3 @1cf,5 @1de,8 @z,6 x g f \
@1o,3 @1cf,7 e y @wg,4 @vh,7 @1bg,a g f @1o,3 -13 @1z,9 @wg,a @z,a 6 7 10 9 a 11 @4w,2 -3i @4w,2 -i70ib -4 @8,3 6 @8,3 -5 @6u,3 3 @7t,3 @6u,4 9 a 12 @g,1 \
-12 @2,1 9 @5,2 6 @2,1 a @n,3 2 @7h,7 10 9 f @19,3 -19 @1h,6 @6a,1 6 @7e,9 @6f,3 g f @x,2 -jy8np g 9 f @1f,2 -13 @1k,3 -jy82b 7 @2,1 9 d @k,1 3 @k,2 e \
@k,2 7 10 g a 11 @3w,2 -1h @41,3 -i71au @41,3 @b,3 @1if,b @60,7 h g a 12 @u,2 @50,3 -i71av -4 @8,3 6 @17,4 @w,b @1jb,3 10 g f @1l,3 -19 @1l,7 11 @5x,l g \
f @1w,a @r,1 6 @r,2 -jy8uv -4 @t,3 2 @t,6 h w 6 m x 9 n @cg,3 -3v @188,5 @52,2 @b,3 @197,4 @bs,5 @1b6,c @cg,3 -13 @61,7 @b,3 @dq,9 n @5q,1 @6c,3 @z,5 x 9 \
o @1o,3 -19 @1z,6 f @1z,8 @1b6,8 h @1b6,7 @1o,3 -14 @1j,2 @7a,1 -5 @8,3 7 @8,4 d o @7j,2 @1b0,6 h m x g n @ca,3 -1i @5e,7 @b,3 @1a1,h @4w,2 g n @ca,3 \
@191,5 @z,3 @b,3 @1a0,9 @z,a x g o @1o,3 @1b0,5 @p,3 @1z,6 -jwuaf -4 @19y,3 @6s,2 h o @1w,5 o @1w,6 @l,1 -5 z @3,1 7 @2,1 a i @p,2 @k,1 f 6 m 10 9 n \
@cd,3 -35 @45,4 11 @3,1 6 @2,1 a @63,3 3 @63,3 @bt,1 @cf,4 n @ca,2 -14 @i,2 @5,2 @n,4 @m,2 @h,1 e 10 9 o @10,2 -u @d,2 @15,6 @i,4 9 o @u,2 -o @z,b f m 10 \
g n @b4,3 -12 @3g,4 11 @3,1 6 @2v,4 3 @2v,1 e g n 12 @a,1 -o @ap,1 a @5,2 7 @5,1 9 @h,5 10 g o @u,2 -t @2,1 9 @5,2 @3u,5 @z,4 o @z,3 @c,2 @5,2 @1g,7 f p \
4 w 7 x q a y r -i5niy -3z @19v,3 @5,1 @17w,3 @b,3 @19v,4 @b,3 @1au,e z @j,2 -12 -i5nq3 @o,3 -5 @5,2 @b,3 -7 @b,4 -4 @5,2 @1fs,5 h @z,4 g x q f y @1au,6 \
@1z,6 @13v,5 -jwv2y @13v,4 @19v,7 -2 -jvh3x g q f @1o,3 @1au,4 @1o,4 z @u,2 @z,5 -4 -jwva3 @z,4 -d @13x,2 @1et,6 10 q a 11 @w,2 -20 @2p,6 d @b,3 @30,a \
-i5nx8 -c @2,1 @3z,8 12 @20,3 @o,7 @b,3 @z,5 @4a,3 @z,5 h a -i5o4d -3 @2,1 h 10 q f @1o,3 -19 @p,7 11 @30,3 @2v,2 -jwv2z -4 s f @v,1 2 -jwvh8 @3w,5 h q f \
@1l,3 -14 @r,2 -i5niz -4 12 @o,1 7 @2,1 a @q,3 1 @q,1 h -jwvod -3 w m x q n @5a,3 -1v @17n,7 @5l,7 @19g,3 f @19g,3 @4m,3 @1af,7 @5a,3 -14 @j,2 @69,5 z \
@1q,1 -7 @1s,3 @19b,2 @18m,2 x q o y -jvgij -t @18z,2 @5,2 7 @194,4 @i,3 q o z @a,1 -n @u,2 @5,2 @2r,2 9 @h,4 @cc,3 q n 11 @c,1 -1l @j,2 @5,2 @j,4 @37,1 \
@10,4 n @3m,2 @10,3 @3r,6 @h,4 10 q o @u,2 -t @z,6 @1z,5 f q o @9,1 -o @2,1 h @t,2 c @b,2 4 w t 7 x @18g,3 -43 @1b3,3 @18r,7 @1be,4 @b,3 h x @18g,3 -h \
@18g,6 @18r,b h 7 x @18g,3 -1l @2,1 h a -i4ach -3 @2,1 h @b,3 -b @b,4 -4 @b,2 x @18g,3 -g -jvhpc @18g,6 v @8,1 -b -jvhwh e t 7 10 @26,3 -1k @26,7 @2h,b \
10 @2h,6 @23,1 -3 @16r,5 7 10 @1x,3 -14 @1x,7 v @1ay,2 @5,1 d 10 @1r,2 1 @1r,2 @5,2 6 @5,2 w t m x @12,2 -1w @12,2 @17,5 @b,3 0 @6,1 f @5,2 5 @b,2 m x \
@w,2 @189,2 @11,6 @b,3 @189,4 @b,4 t m 10 @v,2 -1l @1b,7 @b,3 @1b,7 @88,3 @v,2 -15 @2c,6 f @b,3 0 @6,2 @1b,5 2 3 13 5 6 14 8 9 15 @2bq,3 -8r @2c1,j 15 \
@233,4 15 @sw,5 15 @2c1,n @z,a 8 9 16 @2e0,n 16 @10,4 16 @1z,5 16 @1z,n @z,4 h @z,5 14 8 g 15 @2e0,5 d @2bq,4 @2c1,9 @2b2,4 15 @242,4 15 @242,5 15 @j,3 \
-14 @2bq,6 f @b,3 -8 @6,2 @2c1,6 @z,a 8 g 16 @1o,3 -19 @1o,6 f @1z,c 16 @2e0,4 @2ez,2 g 16 @g,3 -o @w,7 @1w,7 @w,7 @1w,3 @w,2 6 14 j 9 15 @2bk,3 -36 \
@2bk,7 @2bv,c @6u,2 @10p,3 @7t,7 @2bk,3 @5u,8 @2bv,c @7t,9 h j 9 16 @1o,3 -1a @1j,2 @5,2 -6 @1z,7 @b,3 @7t,d h 9 16 @1o,3 -15 @1z,d -jwthv -5 d @t,1 4 \
@q,1 e 14 j g 15 @2bb,3 -11 @6l,5 @2dl,6 @2zk,5 @b,2 @7k,d @2bm,h @110,2 i 15 @wl,2 @11l,2 @v,2 j g 16 @1i,3 -s @1i,2 @j,2 k @xp,5 @1h,1 2 @l,1 f g 16 l \
@xp,3 9 @5,2 @y6,6 @h,1 e 5 6 17 8 9 18 b c -lo11u -3g -lo18z e @5,2 -5 @5,2 @b,3 -7 @b,6 f d 18 -lo1g4 -c @2,1 h 18 -lmn2t -2 @2,1 g 9 18 @j,3 -15 @j,2 \
@5,2 -6 @5,2 @b,3 -8 @6,2 -lo11v -5 d @t,1 3 -lo1n9 e 8 9 19 @1f,3 -t @g,3 -6 b @3,1 8 @2,1 9 @l,3 @1b,1 f 9 19 e @a,1 -p @c,2 @5,2 7 @h,4 4 @12,1 f 17 8 \
g 18 b -lmn9z -12 @2,1 a @5,2 7 @2,1 9 i -lmno8 3 -lmnvd e g 18 e @a,1 -o @c,2 @5,2 8 @h,6 f 8 g 19 @u,2 -t @d,2 @y,2 @f,2 d @f,2 g 19 @9,1 -p @2,1 g \
@b,5 6 17 j 9 18 k @2u,2 -39 @49,2 @3a,2 k @2d,8 e 9 18 l @2u,4 @5,2 @h,2 a @3w,4 f j 9 19 @u,2 -u @d,2 @z,9 @3t,3 @u,2 -q @c,2 @g,2 @e,2 e @3q,3 j g 18 \
k -lo1uf -12 @2,1 9 k @39,2 @5,2 @39,5 g 18 l @a,1 -p @c,2 @2,1 8 @e,2 c @e,2 j g 19 @a,1 -t @2,1 h @c,5 @b,3 @p,2 @b,3 @3k,3 p 13 5 14 8 q 15 @2ae,3 -42 \
@ya,7 b @25x,7 -ju2jh e q 15 @i,3 @26k,3 @f,1 -4 @3,2 @xd,8 8 q 16 @x,2 -s @2,1 9 @5,2 8 @5,2 s -ju2cc 2 @12,1 f q 16 @u,2 -o @u,2 @z,8 @1j,2 14 j q 15 k \
@c,1 -1m @e,2 @5,2 @yv,9 15 @28b,2 -n @1c,2 @5,2 @1h,4 @xd,4 j q 16 @u,2 @zu,3 @y,2 @f,2 @xh,3 q 16 @1v,3 h @b,4 e 5 17 8 q 18 -lmo2j -1v @2,1 h s -ll9wc \
c -lla3h e @b,3 -o @b,3 -lmogs @b,2 f 8 q 19 @a,1 -t @2,1 i @n,6 @b,2 @n,3 -ll9wd c 17 j @x,3 -19 @l,3 @x,2 -lmonx f @b,3 -p @18,4 d @b,1 e j @18,6 \
-lmogt c q @5,1 -a @5,1 u 13 5 t 14 8 @25b,2 -3r @23n,3 @25g,3 e @b,3 1 @b,4 5 @5,1 f 14 @25a,3 -15 @23n,7 @25l,5 f @25l,4 f t 14 j @v,2 -1n @v,2 @ve,3 \
@15,2 @b,3 @1b,2 @b,5 f 14 @24y,3 @1b,8 @259,5 @1b,6 5 t 17 8 u -llaam -1w -llahr e @5,2 5 @5,1 f 8 -llaan 1 @2,1 k 17 8 -llaox -q @2,1 k @5,2 g @5,2 t \
17 j @g,1 -1a @i,2 @5,2 g @n,3 j @n,4 @m,2 3 13 w 6 14 x 9 15 @1pn,3 -7h @1pn,7 @1py,5 f -jy82b -6 @o7,3 4 @n7,2 @n6,2 9 15 z @1jq,3 9 @5,2 @1x4,4 @mv,4 \
x 9 16 y @nb,2 -u @10,3 -5 y @ne,1 @1kb,4 @l,1 3 @3oz,2 9 16 @x,2 -p @12,6 @h,6 14 x g 15 y @ld,1 -12 @lf,2 @5,2 @1nk,8 g 15 @1nw,2 @m1,3 @1o1,7 @1k7,3 x \
g 16 @u,2 @1kp,3 @z,7 @mj,3 g 16 @z,5 @2,1 8 @e,2 c @1ox,3 14 10 9 15 @1nk,2 -39 @1np,4 @20m,5 @3i,3 9 15 @1nk,2 @2x,2 a @g,2 @e,2 d @1ol,4 16 @1ol,4 9 \
@f,5 @3q,4 @s,3 g @b,2 @21n,2 f 14 10 g 15 @1n5,2 @3k,2 @1na,a @3k,3 @9,1 -p @2,1 h @b,2 d @1o3,4 16 @a,1 -u @c,6 @q8,3 @n,3 g @b,2 e @b,2 w 6 17 x 9 18 \
y @jv,1 -3l @jz,2 @5,2 @ky,8 9 18 z -lpfmb -p @2,1 9 @2,1 @kg,5 e x 9 19 @lb,3 g @ks,5 9 19 @l,1 -q @2,1 @b,6 17 x g 18 @l2,3 h i -lo28o @nr,4 @b,2 -q \
@b,5 -lo2ft f x @kj,3 -u @n,8 @b,2 @n,2 i -lo28p d 6 17 10 9 18 @1k,1 -2x @1m,7 @b,3 @1x,4 -lpg0k @b,3 10 @29,3 -v @2,1 h @n,2 d @c,1 g @b,3 -r @b,3 @n,4 \
17 10 @2k,9 @29,2 @2k,5 i @b,5 10 g @9,1 -v @26,1 v @5,2 -b @5,2 p 13 w 14 x q 15 @1jk,2 -3p @1jp,d 15 @1jp,3 @kp,2 @kt,2 @k1,5 x @kd,3 @kq,2 @kd,3 d \
@q,3 @ko,9 @89,3 q 15 -jwv2z -1n @1it,3 @o,5 @b,2 @1j4,4 @b,3 f 10 q 16 @a,1 -u @c,4 @lz,5 @n,9 w 17 x @kg,3 -1y @kg,2 @jz,1 d @8,3 -b @kc,3 d x @kd,2 -f \
@kd,2 @ki,5 17 10 q 18 -lo2mz -1a @l,4 q @7,1 @f,3 10 @q,4 v @b,2 -b @5,2 13 w t 14 @1gm,3 -3t @1gx,a 1 @1fm,7 14 x @jx,6 @1fb,2 @jm,2 x -ju34x 0 -jvhpd \
l t 14 @1gg,3 -19 @u,7 10 -jvhb3 0 @2,1 l @h,2 @u,2 -q @1g5,2 @r,1 6 10 @3,1 f @w,2 w t 17 x -lmov3 -1k @2,1 l @5,2 f @5,2 17 x @jq,1 -r @2,1 l @ju,2 t \
17 10 @d,1 -q @f,2 @2,1 g 17 -lmp9d -6 @2,1 11 1a 1 2 1b @3fc,4 1c a b 1d -i2vz6 -9f -i2w6b d @5,2 -3 @5,2 @b,3 -6 @b,7 1e a -i2wdg -e @2,1 h a -i1i05 -3 \
@2,1 h 1c a e @j,2 -12 @j,1 @5,3 -4 @o,2 @6,3 @z,2 @b,6 @z,3 -d @z,3 -i2wkl -4 @z,2 8 1c f @1o,3 -16 @k,2 -i2vz7 -3 b -ju3j7 7 @2,1 a 1e -ju3xg 0 -jspk5 \
d 1c f e @f,1 -l @2,1 a e @h,8 e 7 j 1c a k @13,2 -1j @2r,7 @b,3 @32,3 @1e,2 @20,3 0 @20,2 @1z,2 1c a l @i,2 -k @t,4 @2l,2 e l @o,1 -6 @2,1 9 @q,5 i @q,2 \
j 1c f k @e,1 -q @23,2 k @23,7 -ju44l e 1c f @x,2 @2k,3 l @h,9 5 m 8 1c n @3g,2 -1u @f,2 @3l,6 -jspd0 @34,3 1c n @3g,2 -l @2,1 9 @2,1 8 @y,2 a @e,2 8 1c \
o @a,1 -r @2,1 i @q,2 @c,3 @b,3 -m @b,7 m j 1c n @2g,2 -1l @1f,2 @13,5 @2i,3 n @2d,2 @s,2 @e,8 j @1h,7 @1t,4 @1h,7 @n,3 f 4 5 1f 7 8 1g -i1i7a -48 -i1ief \
d @5,2 6 @5,1 e 8 1g -jspra 1 -jspyf e @5,2 6 @5,2 7 8 1h -i1ilk -16 -i1isp d @5,2 7 @5,2 8 1h -jsq5k 2 -jsqcp d @5,2 7 @5,1 e 1f 7 j 1g -i2wrq -1k @16,2 \
@5,2 6 -i2wyv e j @1b,6 -ju4bq @1b,4 j @1b,9 e j @16,2 1 @16,2 @1b,4 d 5 1f m @2c,3 -1u @2c,7 8 -jsprb 2 @2,1 k m @26,3 -t @v,2 -jsq5l 7 8 @3,1 f @2,1 l \
1f m @1x,3 -18 @1x,4 7 @5,2 j @u,1 1 @2,1 l m j @m,1 -t @o,2 @5,2 @t,3 1b @2do,4 1c a y @95,2 -4p @95,2 @85,1 -4 y @3,1 7 @8a,2 1e @96,2 @94,1 e 1c a z \
@8m,2 -i4ajn @5,3 @h,8 x 1c f @u,2 -r @d,2 y @6n,2 @9l,9 @z,3 @h,2 z @9l,9 7 10 1c a 11 @1g,1 -1k @1i,2 @5,2 7 @2,1 b @1z,7 12 @a,1 -m @c,2 @5,2 @h,2 a \
1e -i4axw @h,3 @z,2 f @u,2 -r @d,2 -jvi3n 7 @1f,2 b @1w,4 @v,2 @b,1 @89,6 w m x 1c n @22,1 -1x @8n,6 @9o,3 @8y,6 @10,3 x @9a,3 -s @c,7 @9l,5 h -ju3xh b m \
10 1c n @1k,1 -17 @2,1 h @l,4 f @b,3 -n @1x,4 @w,3 @n,2 @18,5 @x,2 1c o @i,1 -8 @k,2 @8,2 4 w 1f 7 x @97,2 -3w @97,1 d @5,2 7 @9c,2 x @7a,2 1 -ju4iv \
@9c,4 @5,2 7 x 1h -i2x60 @9c,4 @5,1 @9c,3 x @9c,6 -ju4q0 @an,5 10 @16,2 -1l @16,2 @1b,5 @b,2 @1b,6 7 @1b,3 10 @16,2 -17 -i2xd5 e @1b,3 @5,2 @b,2 @16,1 1 \
-ju4x5 @1b,4 @5,2 w 1f m @2c,3 -1x @9r,5 @11,2 x -ju4br 1 @2,1 l m x @9r,4 @5,2 g @ak,4 10 @g,1 -18 @i,2 @5,2 f @2,1 m m 10 -ju4q1 -t @2,1 l @5,2 g @5,2 \
2 1b @1i9,4 1c 15 @4p,1 -5f @4r,2 -jspd1 b @8,3 -9 @8,4 8 1c @6,1 -d @6,1 s @5,2 -8 @5,1 t 14 j @l,3 -19 @5k,5 @8,2 -8 @6p,4 j @t,4 t @5,2 -9 @b,1 u 5 17 \
8 1c -ljwir -1i -ljwx1 t 1c -llb37 -9 @5,2 @b,3 -d @6,1 u @5,2 @b,3 17 j @i,2 -1a @c,3 @n,2 -llbhh u @b,3 -e @b,5 @5,2 13 5 1f 14 @ev,2 -3z @ev,2 @5,2 g \
@e4,2 14 @es,2 @4d,2 k @2,1 h @k,2 @ej,2 -o @k,2 @j,2 14 @c,1 -8 @2,1 12 5 1f 17 -ljxbb -y @2,1 12 17 -ljxpl -9 @2,1 12 @b,3 -p @b,6 13 1b @zu,4 @38,2 \
-4f @38,1 @3d,6 @b,3 -e @6,2 @b,5 14 10 @7,2 -1a @c,3 @9v,1 @c,3 @b,3 @n,8 @y9,3 @38,2 -1k @3j,2 @5,2 -a @5,1 v @b,3 -e @6,2 @b,5 17 10 @7,2 -1b @n,4 \
@4b,2 v @b,3 -f @n,4 @b,3 13 w 1f 14 x @3n,1 -43 @81,2 @2,1 @3r,6 @e,2 @9,1 -p @2,1 12 14 @81,1 -8 @2,1 12 w 1f 17 -llbvr -z @3r,4 -8 @3r,2 @b,3 -q @2,1 \
13 -llca1 -8 1 2 1i @w8,4 1j a -i1izv -8w @2,1 i 1k -i04to 8 -i050t e @b,3 -k @b,4 9 @b,1 d 8 1j f @a,1 -o -jrbzf i -jrcdp @8,4 -6 -jsqjv @8,2 9 7 j @u,3 \
-16 @u,3 -i1je4 @15,a @b,1 9 -i1jl9 e j @x,3 -p @x,2 -jsqy5 9 1j @5,1 -7 @5,1 s 5 m 8 1j @1i,1 -1h @1a,1 r @d,3 @5,1 s @b,3 -c @6,2 @b,5 m j @7,2 -18 \
@n,4 -6 @10,2 @b,3 @n,8 4 5 1l 7 8 -i057z -42 @2,1 k 8 -jrcrz g @2,1 l 7 8 -i05m9 -v @2,1 l -jrd69 g 1l 7 j @i,1 -m @2,1 l j @k,5 j @k,6 5 1l m @d,1 -w \
@2,1 11 m @a,1 -a @2,1 12 @b,3 -n @2,1 12 @b,5 1i @oh,4 @3y,3 -48 @3y,2 -i1je5 9 @8,3 -6 @8,4 x @2p,3 @2v,2 @40,5 7 10 @l,3 -17 @t,6 -i2xkb -6 @2,1 @8,2 \
a @h,2 @o,1 -d @t,3 -ju54b @3t,3 w m @16,3 -1j @16,7 @1h,5 t @5,2 -8 @5,2 m @10,3 -19 @c,4 @n,2 t @1b,5 @b,6 4 w 1l 7 x -i1jsf -46 @2,1 m x @3h,1 f \
-jsrcf m 7 x @47,1 -w @2,1 @3o,2 @4t,3 10 @i,1 -m @k,2 @h,1 g 7 10 -i1k6p -a @2,1 m -jsrqp g w 1l @d,2 -y @4f,6 13 @b,3 -n @2,1 13 @l,2 @b,3 2 1i @it,4 \
@7m,2 -4y @6z,3 @5,1 @7x,8 t @b,4 @in,3 @2o,2 -1a @c,3 @3g,2 @5,2 j @n,6 @b,3 @ih,4 -jrbzh -1j @2,1 l @5,2 h -ljy3x m 17 j @4,1 -i @6,2 @2,1 h 13 5 1l 14 \
@2k,1 -2t @2,1 13 @2l,2 @8,3 f @8,3 -b 5 1l @6,1 6 @6,1 u @5,2 e @5,2 1i @gw,4 @1n,2 -3f @5j,6 u @b,3 -d @1y,2 -jsqjx -8 14 @5g,3 -h @f,2 @k,5 10 @f,1 -d \
@2,1 m @gn,3 @22,1 -r @26,4 17 10 @4,1 5 @2,1 n @2e,3 w @1s,2 -2v @1x,3 @4r,1 f @5,2 w 1l -ljywf 5 @6,1 v @5,2 f -ljzap v"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block083
