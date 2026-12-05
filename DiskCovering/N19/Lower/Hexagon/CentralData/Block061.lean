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

/-! Deterministic central-range partition subtree with 3936 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block061
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), 0, (642857142857 / 1000000000000)], ![(723 / 800), (1 / 4), (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨12129, String.intercalate " " [
  "2z 2 3 4 0 xj 18g 1 1 8 2 27zewb7t 36ujjmkg 0 2f 3k 1 1 g 0 367 4xs 1 3 w 2 49tc17q3 6dp3394w 0 3jh @9,2 1 w 0 79l 9vk 2 1qr8d615 2jvmu3nk 1 7 1s 2 \
4m4bk155 @i,1 2 9235cnkr cre66i9s 2 9ee4vgzt @3,1 1 3 g 1 5 w 1 7 w 0 6j1 9vk 1 f 1s 0 6wb @6,2 b 1s 2 8dh6b0qn @o,2 9 1s 1 d 1s 2 uge49t5 19xtf1ts 2 \
8mpey4sx @13,2 13lv36xt 1lf9rta8 0 ept jr4 0 2vb 3y8 1 v 3k 1 t 3k 2 22llutuh @2l,1 2 8z0egy7z @l,2 4kky46gr @1u,2 1v29zybt @23,1 0 21p 2gw 0 3wr 4xs 0 \
1iz 1z4 1 3 1s 0 805 9vk 1 1 1s 1 5 1s 0 38l 3y8 0 ftn jr4 0 ut zk 0 8df 9vk 0 gxh @9,2 gk7 @3,2 8qp @9,2 har @6,2 ho1 jr4 1 1 3k 1 3 3k 1 5 3k 1 7 3k 1 \
9 3k 1 b 3k 1 d 3k 1 f 3k 0 zip 13i8 0 fgd @x,2 f33 @x,2 n 3k 1 j 3k 1 h 3k 1 l 3k 1 p 3k 1 r 3k 0 uq3 @r,2 v3d @3,2 w77 @3,2 wkh @3,2 19b 1kw 0 vtx 13i8 \
1 1r 74 2 129ettlh @43,1 1 1n 74 1 1p 74 2 44fizqcr @63,2 6nt 7wg 0 y1l @r,2 xob @3,2 ys5 @3,2 yev @3,2 713 7wg 1 1b 74 1 19 74 0 wxr @16,2 1j 74 1 1f 74 \
1 1h 74 1 1l 74 2 8bxsv629 @50,2 8o8sdzhb @60,2 1d 74 2 2dd7xsl5 @5c,2 a95loijf @c,2 1zdbmqmh @59,1 2 algl7byh @6,1 0 65r 9vk 2 2ir0z9yh @f,2 4vck757f \
@5o,2 57njpymh @3,2 r w 0 1 2 3 4 5 6 -5ea9d 3g -76wdt 17 6 -5ihyp 1 7 -8zii9 1u 8 -8ziht 14 -76zjl 1p 5 9 a @g,1 -2p @a,2 z @a,1 1q a 8 -as4m9 9 -8zlo1 \
1p @5,2 -7 @5,1 2c 9 7 @i,2 -43 @7,1 1o @c,2 -2 @c,2 7 8 b @7,1 -1 @2,1 2i c -as7s9 6 -8zn8x 1e @b,3 -1o d -ckqqp 2q @2,1 1e c b -8zlnt -13 @h,1 2z b \
@i,1 -1h -as9dd 31 4 5 e -5eglc -iv -5ejke l e 6 @6,1 19 -772ps 2u 6 -3lxfy -1w @b,1 39 5 e 9 @a,1 -18 a @3,1 47 -8zou8 2k 9 @d,1 -5f a @3,1 54 -775ou 2s \
e 9 7 @f,1 -5a @f,1 2m 7 f -8zou1 30 -8zqf4 1c f -asayh 1l @5,1 1f 9 7 @o,1 -7s @o,1 2x 7 g -775on 37 -7772m 19 g -8zrt3 1t @5,1 1d 3 4 h 6 i -5jwj5 -j3 \
-5lb3l 19 i 8 -92bmp 1i @3f,3 -93q75 4 c -91089 2a -911td 16 6 j 8 -5mpnl -4x -5le9d 1u 8 -5pish a -5mstt 2b j 8 k -7dx7l -l -954rl 2e c -93td5 c -92gdt \
1d 8 k -7fbs1 -1b l @c,1 2k -96jc1 1j c k -7e0dl -15 -957xl 2t k -7cne9 -1b -93uy9 2u h 9 i 8 m -90x29 -af -atj6p 2f @4s,2 8 @48,1 1d 8 m @1v,1 -1h n \
@c,1 2n o -atj6h 1g -atkrl 1o c m @24,1 -2r @k,1 2v m @4v,1 -1e @n,1 2y i 8 b p @5c,1 -4v @2,1 1f p o -ckqqh 1g -cksbl 1p @5,2 -a @5,1 1r c b @s,1 -2s \
-cktwp 30 b @s,1 -1g @2,1 34 8 b n @j,2 -52 @o,3 -cm5ax -9 @5,1 1s n o -edcux -d @6,1 1t @5,2 -c @5,1 1v c b @x,1 -2t n @3,1 32 @2,1 1j @12,2 -2y n @13,2 \
-ckvht 1l 9 j 8 m q @2p,1 -cb o -954rd 1i -93rs1 1n q o -auxqx -f @2s,1 1p o -awcbd -7 -auzc1 1r c m -92esp -2s q @26,1 2x -atmcp 1l m @57,1 -2y @13,1 30 \
8 m l @x,2 -4r @x,1 1p o -96jbt -6 -956ch 1r l @x,2 -j -awdwh 1t o -axqvt -8 r -awdwd 1t -aweox w c m l @5j,1 -3o @2,1 1m l -av0x5 1b s -av0x1 1n -av1pl \
v m l @5v,1 -3s @2,1 1n l -atnxt 1d t -atnxp 1n -atoq9 v j 8 b q @3m,2 -7z @3g,3 -cnjvd -a r -cm6vx 1u -ckt41 w q o u @3q,1 -1c @2,1 1g r -edefx f @c,1 x \
o u -eerfd -1a @2,1 1h @b,2 g -edf8h y c b q @42,1 -3q @2,1 1l q s -cktwl 1h -ckup5 w s -edg11 p @5,1 x b q @3a,1 -3u @4d,1 1m q @3,1 1i t -ckvhp 1n \
-ckwa9 w 8 b l o v @1v,1 -7u @2,1 1f @1x,2 f -cm7oh x o v -coyft -17 w @c,1 1g @5,1 s r -cnlgd -c -cnm8x x l o u x @1z,1 -1h @2,1 s @5,2 p @5,2 r u @27,1 \
-b @2,1 1i u @2a,1 -k @2,1 1j o u w @g,1 -2v y -eg5zp t -ees7t 10 w y -eerf9 -c @6,1 11 @b,2 -8 @5,2 r u -eet0d -1c @2,1 1j @w,4 1k c b l s -cm8h1 -5a \
@33,3 @5,1 r -cm99l w l @39,2 j -edgtl y s u @3f,2 @2,1 1k u @9,1 -m @2,1 1l b l @3d,2 -5g @3d,1 v @5,2 t @3i,2 @b,3 l @6,1 x t u @6,1 r @2,1 1m u @9,1 \
-o @2,1 1m 4 h e 6 -5ioao -ur i @ei,1 3y @ef,2 2r -774ao 18 6 -5hcpa -6m i @ea,1 4s @e9,2 31 @e4,1 17 e 6 j -5k2v4 -5w -5lhfk 31 j f k -79vuh 2a -913eh \
2x k -78iv4 -1k @f4,1 2y f k -7baex -12 -92hyx 2x k -79xfk -1j -914zk 31 6 j @16,1 -ar g -5ir9j 37 -5isni 18 j g k @1a,1 1b @1c,3 -1s g k -78k93 24 @fo,1 \
33 k -78ln2 -1r @b,1 34 h e 9 i @27,2 -au @1d,1 1d f m @6,1 1q @2,1 31 m @2g,1 -1m @b,1 34 i f b @a,1 -1j @h1,1 36 b @a,1 -1o @2,1 38 f b @9,1 -1l @2,1 \
37 @b,2 -1n -ascjk 39 9 i @31,2 -be @ha,3 m @6,1 1z @2,1 36 @8,1 -1u i g b @7,1 1u @1y,1 3b b @a,1 -1x @2,1 3e g b @9,1 -1j @2,1 3c @b,2 -1v -8zt72 3e e \
9 j f m @3p,1 -av @1g,1 32 m @1g,1 -1l @2,1 35 f m l @c,1 -1b @2,1 1o l @f,1 1e z -asayd 1p -asbqx u m l @j,1 -42 @41,1 1q l @24,1 1f @2,1 1q j f b q \
@m,1 -3i @2,1 1n @5,2 1k z -ckx2t 1o @r,1 v b q @r,1 -44 @m,1 1o q @3,1 1m @2,1 1p f b l @1a,2 -3a @j,2 @o,2 v @5,2 l @6,2 n -ckxvd w @5,2 u @5,1 x b \
@1l,2 -46 10 -ascjg 1r -asd4w u l @6,2 q @6,1 v 10 -ckynw w @5,1 w 9 j g m @3e,1 -e8 @2,1 37 m @3g,1 -1t @3g,1 39 @b,3 -18 l @c,2 @2,1 1s m @c,1 -3j l \
@3,1 3a @2,1 1s j @49,3 -3h q @3,1 3d -asdxj 1q b @d,1 -3k @2,1 3g g b l @a,1 -1i @2,1 1s @5,2 1m 11 -asdxf 1s -aseiv v b @10,2 -4g @2,1 1t @5,2 1o \
-asfbi 1u 2 3 12 5 13 a 8 14 @pr,1 -uz @2,1 2r @la,2 4 @kp,1 1d @b,3 -1u 15 @km,1 2v @2,1 1b c 14 @q2,1 -14 @h,1 34 @eu,1 -1l a 8 16 17 @e,1 -1c @g,2 17 \
@kg,2 1r @gp,3 @5,1 -h @5,2 c 16 @p,1 -2v @fy,1 39 16 @s,1 -1n @2,1 3d 8 16 15 @j,2 -5p @ln,2 @5,2 -g @o,2 15 @kz,2 -1 @kz,2 @5,2 -i @5,1 1w c 16 @x,1 \
@z,2 3a @z,2 -1l @gi,1 3d 13 7 8 14 18 @1s,1 -bu @2,1 1c 18 @11,2 1m @q,1 1q @5,2 @m4,2 1s c 14 @1u,1 -2t @v,1 34 14 @v,1 -1j @2,1 38 8 14 d @j,2 -5d \
@o,7 d @1p,2 -6 @my,4 -f @my,3 14 @my,2 @2,1 36 @z,2 -1i @1u,1 38 7 8 16 18 @k,2 @ny,2 1u @5,2 @2u,2 1v @b,3 -4 -edeg1 1x o 19 @6,1 -k @2,1 1m @8,1 d \
@2x,3 -2u 18 @3,1 3b @2,1 1g 16 @14,1 -30 18 @3,1 3e @2,1 1h 8 16 @1x,3 -7h @x,3 1a @3s,2 @2,1 1k @kv,2 e @kv,2 d @19,3 -16 -g5yzd 1l @li,3 @c,1 z @b,3 \
-1k @b,4 @li,2 10 c 16 d @1j,1 -3t @2,1 1h d @i4,2 1u @if,1 z @i9,4 z 16 d @1s,1 -3y @lf,2 @5,2 1w @hu,2 1j @hj,1 y 5 1b a 8 1c 17 @25,2 -da @5w,4 -k \
@5,1 1x @b,3 1 @2g,1 1y o 1d @6,1 -n @2,1 1o @1t,2 c @24,2 c 1c @1q,1 -3u 17 @3,1 3f -edg15 1e 1c @1e,1 -31 17 @3,1 3j @2,1 1f 8 1c @77,3 -7s @10,3 1e \
@6,1 -l @4d,4 15 @19,3 -2 @32,1 1n @3p,4 10 o 1d @9,1 -1p @2,1 @1k,3 @3o,2 10 c 1c 15 @1i,1 -3v @2,1 1f 15 @38,2 21 @3d,4 h @3d,1 10 @h,2 @1p,1 -41 @2,1 \
1g @5,2 23 @3d,2 1h @3d,1 z a 8 1f 17 o 1g @1m,1 -7q @1b,1 1p @1b,2 d @1m,3 1g @9,1 -1q @b,3 -g60kd @1x,2 11 17 o 1h 1i @b,1 -11 @2,1 o @5,2 12 @5,2 @i,2 \
-9 -g61cx 12 o 1h 1j @a,1 -1v @c,2 1j y -g5yz9 13 -g5zrt 14 @5,2 -g @5,1 15 r 1h @o,1 -1d @2,1 1s 1h @19,1 -q @t,1 1u c 1f 17 @2n,2 -5s @60,2 @5,2 f @5,1 \
11 @b,3 17 @6,1 12 s -g625h d @5,2 @n,2 @2y,1 -44 @2y,2 1g @2y,2 17 t -edhm5 1b @6,1 10 @5,2 g -ediep 12 8 1f 15 @2x,3 -9l 1k @2y,2 @2,1 p @2i,2 -a @1r,1 \
12 o 1g 1l @a,1 -1t @c,2 1l @2d,2 10 @2i,4 -f @2i,3 1g @2i,3 1r 1g @r,1 -p @2i,1 @dn,3 1h 1k @k,2 -2z @k,2 @37,5 @b,3 -3 @6,1 16 y -hyl3p -h @5,2 @3i,5 \
1t 1h @y,1 @3i,2 1v o 1h @1o,3 -3t @z,3 @o,1 @z,3 1l @6,2 @z,6 -hylw9 17 @z,8 @1z,2 1v c @79,4 -5u @4c,2 @5,2 e @46,2 15 s 1h @7,1 16 @4f,1 1v @9,1 -s \
@8,3 d @8,1 1w 1h @9,2 @2,1 1x @w,2 @4d,2 -63 @4i,4 i @4i,1 11 @b,3 18 @6,1 13 @5,2 f @5,1 14 1b 7 8 @gf,3 @9y,2 -gi @4g,1 1m @9p,6 1e @9,1 -1m @b,4 \
@9p,2 11 18 @a1,3 -16 1m @a2,2 @5i,8 1d 1n @a,1 -1r @c,2 @5,2 z @3w,2 p @5k,2 r 1d @10,1 -1c @n,1 1q @3d,1 -o c 1c 18 @38,2 -3w @am,4 i @7z,2 @b,3 11 \
@as,2 @ax,4 11 @n,2 @ax,2 @as,5 18 @2w,2 14 @3c,7 8 1c d @2o,3 -98 @2a,2 @1x,2 q @2c,4 11 o 1e @84,2 @cs,2 q @5,2 x @2c,2 q @2c,3 1e @2c,3 1p 1e @o,1 -n \
@2,1 1p d o 1d @13,2 -30 @2y,5 1o @6,2 -5 @8o,4 -e @8o,3 1d @8o,4 1d @v,1 -o @3c,1 1r o 1d 1p @j,2 -3l @o,7 1p @7j,2 -6 @7z,4 @9n,4 @z,2 @1w,2 @z,2 @x,1 \
-n @z,2 c 1c @ia,3 -5o @40,4 @4b,2 11 d s 1d @7,1 z @2,1 1s @9,1 -q @8,3 g @7o,1 1t 1d @9,2 @2,1 1u 1c d @47,2 -5x @4c,4 k @5,2 @b,3 12 @4i,2 @5,2 j \
@ch,2 7 8 1f 18 o 1g @6y,2 -8i @3j,5 1m @6,2 -4 @aj,6 16 @c7,5 1s @c7,5 o 1g 1n @o,2 -3p @c6,6 16 1n @u,2 @4i,2 @c6,7 @z,2 @3j,2 @z,2 @7s,2 @z,2 18 o 1h \
1m @k,2 -34 @p,7 @b,3 -4 @c2,2 @c7,9 -hymot 1u @c7,2 @10,2 1u o 1h @1o,3 -3w @j,1 @cv,6 @1z,4 @6,1 18 @5,2 -i @5,2 @z,3 -1c @z,6 @d6,3 18 s 1g @4z,1 -5w \
@nv,2 @4w,1 -r @8,3 f @57,1 1u 1g @9,2 @2,1 1v 18 s 1h @a,1 -r @df,2 @d7,2 -r -g62y1 1x @b,3 -1j @di,3 @9,1 @b,2 1y 1f @a6,3 -65 @5e,2 @5,2 h @dc,2 18 t \
1h @7,1 16 @2,1 1z @9,1 -v @8,3 g -g63ql @8,2 -u 8 1f d o 1g 1o @2o,2 -a6 @43,4 @53,3 @b,3 -6 @43,8 @53,7 @8m,2 @62,3 @9a,3 -3t @43,4 -g @o,2 @b,3 -7 \
@43,4 @z,7 @43,1 1t @z,5 d o 1h @1o,3 -3a @4s,7 @1z,5 19 @5,2 -j @5,1 1a r 1h @y,1 -1d 1o @54,2 @2,1 r @56,2 -1e -hynhd @jb,3 @1r,3 -40 @12,6 19 1p y 1q \
@23,2 -jr785 w @9,1 d @8,3 -j @8,1 x @8,1 e r @u,2 @19,2 @2,1 s @5,2 13 @1b,3 @19,1 @1b,2 1w c 1f d s 1g @5k,1 -5y @69,4 -q @5m,1 1w @b,3 -1h @68,2 1g \
@9,1 @b,3 d @69,3 -u @69,4 @c,2 1y @b,3 -1k -hyo9x 1x @b,5 1f d t 1g @61,1 -67 @2,1 1w @61,1 -t @8,3 i @2,1 1x 1g @9,2 @2,1 1y d @6l,3 -t @6l,2 1h @c,3 \
20 t 1h @9,1 -1k @2,1 20 @b,3 -g64j5 21 12 5 e 13 a @1ba,2 -10j -8zqf4 1e @1rw,2 1g @5,1 1g a f 16 @c,1 2a @9,1 3f 16 @a,1 -1w @2,1 3i f 16 @9,1 -25 @2,1 \
3g @b,2 -1u -ascjk 3i 13 a @1b4,2 -bu -7772m 1a @1se,2 1o @1se,2 a g 16 @c,1 2k @9,1 3k -8zt72 -24 g 16 @6,1 1k @2,1 3m 16 @i,1 -24 @b,1 3o e 13 7 f 14 \
@1l,1 -c0 @1a,1 3b 14 @1a,1 -1s @2,1 3d f 14 @9,1 -1w @2,1 3c @b,2 -1r @1l,1 3e 7 @1x,3 -1b 18 @1y,2 @2,1 1j 16 @d,1 -3b @2,1 3j f 16 d @2c,3 1k d -ckx2x \
1x @2,1 1k @h,3 d @3,1 3k @1at,2 13 7 g 14 @29,1 -dn @21,1 3g @1y,1 -21 g 14 @6,1 1q @2,1 3h 14 @29,1 -20 @b,1 3j 7 @2l,3 -16 -asdxj 3m 16 @a,1 -22 @2,1 \
3p g 16 @9,1 -23 @2,1 3o @b,2 -21 @2,1 3r 5 e 1b a f 1c @1t,1 -ar 17 @3,1 3l @2,1 1h 1c @1o,1 -3d @2,1 3o f 1c 15 @a,1 -2g @2,1 1i 15 @28,1 25 @2,1 1i \
@h,2 -3e 15 @3,1 3q @2,1 1k a f 1f 17 @e,1 -2n @2,1 1h @5,2 2d @1ct,2 1i -ckxvd 10 @e,2 @k,1 -4h @2,1 1j 17 -ckyo0 2f @2,1 1j f 1f @16,2 -4d @l,2 1j @l,2 \
15 z -edj79 1c @6,1 12 @5,2 i @5,1 13 @k,2 @p,1 -4j @2,1 1k @5,2 @w,2 1l 1b a g 1c @3d,1 -eh @32,1 3s 1c @30,1 -27 @2,1 3v g 1c @9,1 -2e @2,1 3t @b,2 -25 \
@2,1 3w a g 1f @a,1 -y 17 @3,1 41 @1cv,2 1f @d,1 -3v -asfbi 45 @e,3 -2s 15 @3,1 44 -cl01z 1n 1f @c,1 -3w @2,1 48 e 1b 7 f 1c 18 @2g,1 -eb @5w,2 @5,2 24 \
@2l,2 1k @2l,2 @e,2 @34,1 -4e @2,1 1l 18 @28,1 27 @2a,2 f 1c @6m,2 -43 @l,2 1l @l,1 z d @6,2 15 @r,2 @36,2 m @5,1 11 1c @6y,2 -4f @r,1 1m d @w,3 1n 7 f \
1f 18 @p,2 -31 @k,2 @p,2 k @40,2 18 @6,2 1a -edjzt 13 @5,2 j @5,1 14 @n,2 @t,1 -4l @10,2 18 @1hn,2 2f -ckz9c 12 10 -edksc l @5,1 14 f 1f d @p,2 -5n @p,1 \
@50,3 k @u,2 @b,3 18 @6,1 @5g,3 @15,2 16 1f d @10,2 -4o @10,3 @5,1 n @5,1 13 d @16,2 1c @16,2 @5,2 m -edlds 15 1b 7 @5c,3 -g3 18 @3,1 3v @2,1 1n @5f,2 \
-3s @4m,1 3y g 1c d @a,1 -2f @2,1 1o @5,2 29 @53,1 1p 1c @f,1 -3t @2,1 41 7 g 1f @u,2 -19 @d,2 18 @3,1 2h @2,1 1q @5l,2 -3y -cl1fy 4b g 1f d @a,1 -2v \
@c,2 @5,2 2i @2,1 1s @h,2 -3z @h,1 4e 3 12 h 13 i 8 14 p @19v,2 -zu @1f8,4 @1fj,2 1u @b,3 -a -edeg1 1w o 1r @1ev,2 @2,1 1j @108,4 z c 14 p -cktwp -3r \
@2,1 1i @5,2 1o @5,2 14 @yi,1 -2y p @3,1 39 @2,1 1k 8 14 @23k,3 -78 @13,3 1s @6,1 -e @2,1 1i @110,4 y n @1f,3 -1c @u1,1 @1f,3 @1ep,4 1r @9,1 -1g 1t @c,2 \
@2,1 s @e,2 -b @1bf,3 14 @24e,2 -3s @207,2 1k @202,2 n @wg,2 q @6,1 y @5,2 m @10w,2 14 n @1y,1 -3x @24q,2 n @10o,2 1p @1wn,3 @5,1 o @1ey,2 i 8 16 p \
@1gw,3 -86 @2,1 @1gk,7 1a @1q,1 -1i 1u @3,1 @18q,2 q @e,2 @10u,2 10 p o 19 @a,1 -1b 1v @1h0,2 @119,4 -9 @119,3 19 @r,2 -1n @c,2 1u @w3,2 w @r0,1 13 @5,2 \
-d @11c,3 19 @11c,3 1n 19 @r,1 -m @11c,2 c 16 p @2q,2 -5j @13r,4 k @2v,2 @b,3 @1zw,2 10 s 19 @1i2,2 @2,1 1q @8,1 -p 16 @59,2 -3z @31,2 1k @31,2 p @tj,2 x \
@140,2 @5,2 l @ma,1 10 8 16 n o 1a 1w @25,1 -8v @27,2 @5,2 u @24,2 r @24,1 12 r 1a @24,1 -1b @2,1 1m @23,2 o 1a @5g,2 -1l @i,4 13 1t @6,2 -9 @2x,4 -c \
@5,2 @t,4 @2x,1 1m 1a @u,1 -l @2,1 1n n o 19 1w @k,2 @yu,2 @p,6 @b,3 -8 @13o,4 @3x,5 @y,1 @10,2 @3x,3 -l @sr,1 1o o 19 @1o,3 -3e @o,7 1t @sv,2 @1z,2 \
@11s,3 @15b,4 @z,4 1o 19 @x,1 @z,2 @4w,3 @7r,3 -5k @4l,3 1a @6,1 l @2,1 1o 1a @9,1 -o @2,1 1p n @4x,3 -x @2,1 1p 19 @c,3 1q @b,3 -16 @s9,1 @b,3 -n @2,1 \
1r 16 n @4y,2 -5s @53,4 n @53,2 n t 19 @7,1 u @2,1 1r @9,1 -q @8,3 m @8,2 19 @9,2 @2,1 1t 13 j 8 14 q @b7,3 -h2 1x @b8,2 @56,1 r @ak,4 z o 1s 1y @c,1 -1e \
@c,2 1y @3,2 @3m,2 s @3b,1 11 r 1s @87,2 @2,1 1k 1s @28c,4 q o 1r 1x @m,1 -31 @o,2 1x @p,4 12 @5,2 -b @6x,3 1r @64,3 1l 1r @64,3 1m o 1r 1y @63,4 11 @5,2 \
-a @o,2 @b,3 @6,3 @5,4 13 r 1r @10u,3 1m @z,3 @54,1 1m c 14 q @54,2 -5e @cv,3 1s @6,1 n @2,1 1m @4g,2 q s 1r @9,3 1n @50,2 @8,6 1r @4y,3 1o 14 q @a7,2 \
-5m @dd,3 @4h,1 q @ac,2 q @6,2 p @59,3 1r @6,2 @2,1 1o 1r @9,1 -p @2,1 1q 8 14 l o 1s @1dr,3 -ab -eddnd @2v,3 @8s,2 10 @b,3 @2q,2 @b,3 @84,2 12 @4o,4 \
@2v,1 @4o,5 1l o 1s w @j,2 -31 @o,3 -g7djp @o,3 @b,3 @a3,2 12 @b,5 r 1s @8y,2 w @10,2 @2,1 u @12,2 -1d w @13,2 @40,1 t l o 1r @1u,3 -41 @b3,4 @4u,3 @b,3 \
@5u,2 13 @a4,2 @5,2 14 @50,3 -1b x @60,2 @2,1 t 1r @11,1 -1d x @54,2 @2,1 u o 1r @20,3 @15,4 1z @21,1 -a @x,1 @71,2 b w y 20 @7,1 -c @9,3 c @8,3 -b @8,2 \
20 @9,2 -hylw9 t r 1r @2l,2 -24 @1f,2 @5,2 s 20 @2r,2 @1n,3 w @1j,1 -26 @1l,2 @5,2 t @5,2 c 14 l @6r,3 -6a @2,1 1l @1g2,2 @2gl,2 1m @b,3 -y @72,2 @b,4 1n \
l @6x,3 -12 @bv,1 @6x,3 @c,3 s 1r w @c,1 -11 @c,1 v w @3,1 t @2,1 u @h,2 -1g w @7f,2 @2,1 v 14 l t 1s @7i,1 -6i @71,1 1n 1s @71,3 1o t 1s @9,1 -x @b,4 -o \
@c7,1 1o l @7o,3 -11 @2,1 1p @cs,2 -p @2,1 1q @b,5 1q @b,5 j 8 16 q o 1a @bj,3 -ao @bj,6 13 @b,3 @61,2 @ga,3 @76,2 14 r 1a @fz,3 1m 1a @fz,3 1o o 1a \
@bj,3 -3b @6j,7 1y @6,5 @5,2 @z,2 15 @z,3 -1c 1y @hy,2 @57,2 @12,2 -1d @12,2 q o 19 1x @1bs,3 @s,6 14 @b,3 -a @6b,1 @i1,3 -d @1d8,2 @i1,3 -1c 1x @i2,2 \
@13,2 @i4,2 -1d 1x @i5,2 @69,2 o 19 @1x,3 -4b @p,2 y 21 @v,2 @2,1 t @8,1 c 1y y 22 @7p,3 @9,2 d @8,3 -e @2,1 u 22 @9,2 @2,1 u r 19 @2i,2 -25 @7u,2 1y \
-hymot w 22 @1l,2 @5,1 v @e,2 @1j,1 -28 @1l,2 @5,2 @7z,2 u c 16 q @js,3 -6f @js,4 @e7,2 1p s 1a @72,1 -14 @jg,2 @b,4 1q q s 19 @a,1 @7l,2 1r @k3,3 -g62y1 \
1s s 19 1y @a,1 -18 @7s,2 @5,2 x @5,2 19 @f,1 -1h @h,2 16 q t 1a @6u,1 -5u @6w,2 1a @7j,1 @jq,2 1r @b,3 -13 @b,3 @77,3 1r q @kd,3 -z @2,1 1s @kd,4 1u \
@b,3 -17 -g63ql @b,3 @n,2 1t 8 16 l o 1a x @4m,2 -b9 @5r,3 23 @c2,4 @4m,2 x y 24 @cj,3 @4v,3 @8,6 24 @9,2 @cj,3 1a @dy,2 @cj,3 @5,2 u 24 @6,2 @5,2 1a \
@e4,2 -27 @4h,2 @5,2 u @e9,3 1a w @1l,3 -48 @14,2 23 @dn,4 @b,3 -15 @b,3 @1f,4 w @1r,3 -16 @1r,4 @6d,3 @b,3 -17 25 @c,2 @2,1 f @e,2 -1 @25,4 w 23 @26,4 \
@5,2 0 @23,2 w @29,2 0 @6v,1 u 24 @3,1 @5,3 1a @6t,2 -27 26 -g61cv u -g61r5 k w @6,2 a @6,1 l @5,2 9 @5,2 l o 19 x @8v,3 -4v @1p,2 21 @21,5 @b,2 -17 @b,7 \
x @91,3 @2o,3 @91,2 e @n,3 @b,2 -19 27 @9d,2 @2,1 e @e,2 0 @9f,4 x 21 @9g,3 u 21 @2b,1 -1 @2d,2 x 22 @4,1 1 @9j,2 @5,2 @b,2 v 19 @4x,2 -28 @2o,4 l x @6,2 \
b @2o,3 -hynhb @2o,3 o 19 w @2c,3 -51 28 @1p,4 @2f,2 @4d,2 @2q,3 @4p,2 -18 @4p,2 @5,2 f @h,4 0 25 @i,2 @2,1 f w y 22 @x,2 -1n @i,2 @5,2 f -jr785 f @2r,2 \
-1 28 @l,4 y 22 @10,2 -1o 29 -jr783 f -hylhx m 25 @6,2 -7 @6,1 n @5,2 -8 -jr7md n @k,2 @p,1 -n @r,2 @5,2 f @2,2 r 19 w @3l,2 -2k @3l,2 @5,2 @63,3 w @3q,b \
w @3d,2 -28 @3i,4 a -hynvl l @b,3 @6,2 m @3t,3 @5,2 c 16 l s 1a @cl,2 -74 @cn,2 @cq,3 @ku,2 @dl,2 -1h x @ct,1 1q @2,1 v s 1a @l4,2 -1z @h,2 @5,2 v 24 \
@3,2 @n,3 w @j,1 -2c @l,2 @5,2 @2,2 v l s 19 @16,2 @r,3 @5,2 @e3,4 @19,2 -1g @j,2 @5,2 @2,2 v s 19 @19,2 -23 21 @19,3 w w 22 @4,1 0 @6,2 @5,2 -1 -hyo9x w \
19 @1k,7 @w,2 w 16 l @eu,3 -6s @yv,2 @eu,4 1s t 1a w @a,1 -14 @2,1 v @5,2 w @eo,1 w @h,2 -1k @h,2 l t 19 @a,1 -13 @2,1 1t @f0,3 -g64j5 1v t 19 @m,2 -18 \
@o,2 @5,2 y @5,2 19 @f,1 -1l @h,2 h 1b i 8 1c p o 1e 1v @me,2 -hh @13c,6 13 @b,3 @27o,2 @27z,5 @29k,3 @y8,3 @29k,3 -m @9y,1 1q o 1e @18w,3 -3i @14b,7 1u \
@gu,2 @wi,2 @14b,7 @z,2 @oc,2 @z,2 @x,1 @z,3 p o 1d 1v @k,2 -37 @p,7 @b,3 @202,2 @20d,3 -f @na,3 @29n,7 @10,2 @2am,3 @1o,3 -3p @o,6 17 @b,3 -9 @220,4 \
@21c,2 18 @z,4 1u @10,2 @1yv,2 @12,2 -1e @2,1 1s c 1c p s 1e @me,1 -5q @2,1 1r 1e @1au,2 @2,1 1s @b,3 -1a @m4,2 @b,5 p s 1d @a,1 -v @2,1 1s @2at,2 -p \
@6u,1 1u @b,3 -1d @2b4,3 @9,1 @mr,2 1u 1c @1bm,3 -5z @2at,3 1e @1bn,2 @2,1 1t @8,1 -s p t 1d @7,1 10 @2,1 1v @9,2 @8,3 j @8,2 1d @9,1 -r @2,1 1w 8 1c n o \
1e 1w @30,2 -bo @rp,4 @5f,2 15 @b,3 @3g,2 @4f,7 @5f,7 @tr,2 @6e,3 @1ae,3 -3l @sd,4 -e @o,2 @1ap,4 @z,3 2a @10,2 @gb,2 @in,2 r @r,2 @13,3 s @5,2 x @4l,1 t \
@18,2 -1e 1t @5o,2 @r9,2 n o 1d @20,3 -46 @5g,4 @5r,3 1w y 2b @u1,2 @2,1 v @ss,3 @8,2 -g @8,4 r @u,2 @26z,3 t 1w @3,1 z @60,4 -1d 1w @61,2 -hynhd t o 1d \
1t y 2c @t,1 -4m @13,5 @8,2 @13,2 u 2c @ku,3 v 1t @1f,3 @l6,2 w 2b @li,3 w @b,3 -1d @ic,1 v @b,2 @n,2 w r 1d 1t @1m,1 -27 @1o,2 @5,2 10 2b @6,2 @2,1 x \
@e,2 @1u,1 -2a @1u,2 1t @3,1 10 @5,2 c 1c n s 1e @72,1 -6m @7f,2 @7r,2 @tv,4 @b,2 @82,2 @b,2 @7f,3 1t n @7r,3 -z @27f,2 @7r,5 @82,4 1t @c,2 @12e,2 @e,2 \
@uf,2 1v 1c n @80,3 -61 @80,2 1e @ts,5 @b,2",
  "-1a @eb,1 1u @b,4 1v n @86,3 -y @c,1 1w @86,4 1x t 1d @9,1 -1e @b,4 -q @ey,1 1x i 8 1f p o 1g @cm,3 -bb @2dn,6 18 @b,3 -8 @6,2 y 2d @c,2 @4p,2 @64,3 \
1g @40,1 -1c 1v @3,1 1s @47,2 @2d5,2 @2ar,2 1u o 1g @cs,3 -3x @u,3 2e @u,6 1u @13,3 -9 @9,4 @8,3 -i @2cd,2 2d @5p,5 1g @2dc,2 -28 @1c,2 @5,2 11 @1h,3 1u \
@1i,3 t 1u @3,1 12 @2,1 s p o 1h 1v y 2f @12,1 -49 @1a,5 @8,2 @1a,3 @19,2 1v y 1q @7,1 -9 @2do,2 1q @1j,3 x @b,3 -1h @b,5 -jr80p y r 1h @36,2 -2a @1p,2 \
@5,2 @2e2,2 s @b,2 @2e3,3 s @5,2 14 @9f,3 1h 1u y 2f @z,1 -4y @1l,2 2f @1c,5 @b,2 -1g @1c,2 @b,3 @1c,1 x 1u @1o,3 -16 @1o,3 @a,1 @1o,3 @b,3 -1i @b,4 f \
@1z,4 @3o,2 @1z,2 t @5,2 13 -jr8t9 s @b,2 @1z,3 @3t,3 @1z,3 c 1f p @2fw,3 -6u @2fw,4 @gu,2 @2g7,5 @o5,1 1w @b,4 1x p s 1h @a,1 -x @2fw,4 @c,2 1z @b,3 -1l \
@2,1 1y @b,3 -hyp2h 1z 1f p @2fz,3 -6a @8e,1 @2fz,3 -s @2,1 1z t 1g @9,1 -1h @2,1 1y @b,3 @8p,1 1z p @2fz,3 -w @2fz,3 @a,1 @c,2 21 @b,3 -1l @2,1 21 @b,4 \
22 8 1f n o 1g 1w @81,3 -cx @e4,2 2e @dk,5 @b,2 @dk,2 w @b,4 x 1w y 2d @4p,3 @87,6 @b,3 -1f @b,4 @4p,2 x r 1g @fv,2 -29 @g0,4 11 2d @e7,4 @e,2 @4l,1 -2b \
@4n,2 @5,2 @8l,2 t o 1g 1t y 2e @12,1 -4u @fb,2 @1r,2 @wo,2 @22,3 @9,1 -1e @b,5 @1f,1 w 1t @1r,3 -17 @1r,3 @6g,3 x @b,3 @7e,3 @b,5 r 1g 1t 2e @23,3 x \
@5,2 -4 @5,2 1t @26,2 4 @2,1 y @5,2 -5 @5,2 @n,2 @2b,4 @5,2 @2b,3 n o 1h 1w @8s,3 -4h @93,3 @1p,5 @93,4 @b,5 y 1w @8s,3 -18 @8s,4 g @n,3 @93,7 @b,2 @93,3 \
1w 2f @94,3 y @5,2 @21,3 1w 1q @4,1 5 @9a,1 z 1q @3,1 -6 @5,2 @n,2 @25,1 -2d @4n,4 @9f,2 u o 1h 1t @20,3 -54 @20,4 @1o,4 2f 2g @cr,3 e @5,2 j @5,2 @h,2 2 \
@h,2 1t @26,3 -19 2h @3,1 y @f,2 @29,2 @f,2 @bn,3 @r,2 -1j @w,6 f @h,5 r 1h 1t @2q,3 @2a,1 y 2f @3,1 -4 @5,2 1t @2l,2 @2q,2 y @5,2 -5 @2q,3 @4x,2 @2q,2 u \
1t -jr9lt 14 @2,1 u c 1f n s 1g @b5,1 -6x 1w @3,1 1v @2,1 u @bx,2 -1i @2rs,3 1g 1t @a,1 -1i @c,2 @5,2 12 @h,4 -1h @br,1 1x n s 1h @u,2 -10 @d,2 @5,2 14 \
@2,1 v 1h @g,1 -1j @2,1 20 s 1h @u,2 -1m @z,4 15 @h,6 21 1f n @cf,3 -6e @cf,3 @bq,1 -r @2,1 20 @b,3 -1i @2so,2 @b,4 21 n @cf,3 -10 -hypv1 22 @cf,4 23 t \
1h @9,1 -1m @b,4 @n,2 24 1b j 8 1c q o 1e @1lz,3 -k7 @tb,3 2i @1ko,4 2i @1bz,4 1x @tn,3 @1ez,2 u 2a @c,3 v @b,3 -1a @b,4 @rg,3 r 1e 1x @qt,3 t @5,2 x 2a \
@6,2 @1lg,2 @e,2 @l7,1 -29 @u2,2 @5,2 y @7z,3 1e 1y @1r,3 -4j @1r,6 v @b,3 @1f,3 @b,2 @1f,3 1y @1r,3 @1ed,2 v @22,7 @7i,1 -1a 2j @3,1 u @7s,2 @e,2 @1e1,2 \
@25,3 1y 2i @1w,1 -26 @19v,2 @5,2 -2 @23,2 1y @29,2 @1ab,2 w @5,2 @b,2 v @n,2 @1e1,2 @29,2 1y @3,1 x @1a2,2 u @1a2,2 q o 1d 1x @v2,3 -4z @v2,7 @b,3 -1b \
@f4,2 @b,5 1x y 2b @f4,4 @v2,5 @b,3 -1d 2k @o,2 @2i,2 @e,2 1 @fu,2 r 1d 1x 2c @ps,3 w @5,2 -3 @5,2 1x @vk,2 3 @4w,2 @5,2 @b,3 @n,2 @2d,1 @vp,2 u @5,2 z \
@4w,3 1d 1y y 2c @1b,1 -4r 2l @1g,4 @26,2 1 @2h,4 @4a,2 -1c @c,2 @5,2 h @h,5 @1x,1 @55,3 2b @u,2 @fg,2 f @5,2 @i,3 2b @g,1 @2f,3 y 2b @u,2 @il,2 @z,5 f \
@h,3 2j @i,2 @gj,2 r 1d 1y @2u,2 -2m @2z,6 x 1y @2u,2 2 @2z,6 x @n,2 @5a,2 -2a @1fh,4 8 @5,2 @b,3 d @6,1 n @b,4 n c 1c q @yp,3 -7c 1x @yq,2 @1ee,2 @ys,2 \
@y2,2 1t s 1e @1st,2 -1b @1sy,4 z @cm,2 @b,2 @i,3 v @5,2 z @5,2 q s 1d @10,2 -1x @o,2 1x @m,1 10 @d5,2 @z7,2 -1i 1x @qu,2 @l,2 s 1d 1y @d,1 -2a @f,2 @5,2 \
@k,4 @18,7 11 @dv,1 v 1c q t 1e @d8,1 -70 @2,1 1v @zm,5 @b,3 @zx,2 @b,4 @d8,1 1w q @zm,3 -11 @r8,2 1d @a,1 @c,2 1y @zx,5 @b,3 @1fc,2 1y 8 1c l o 1e x \
@bm,3 -cf 2m @9g,2 @5l,2 @bp,2 @1nb,2 @c0,3 @1pc,2 -1a @62,2 27 @3,1 g @h,5 27 @i,2 @ox,2 x y 2a 2m @e,1 -1n @g,2 @5,2 @l,2 @c1,3 1 2m @l,3 e y 2a @10,2 \
-1q @k,2 @15,3 @1ng,3 @1n5,2 @e,2 @1n5,4 @5,2 @lu,2 f r 1e x @cp,2 -2l @cu,4 @1mu,3 @f3,3 @7d,2 v @cu,4 w 1e @cn,3 -29 @1mu,7 @b,3 b @b,7 o 1e w y 2i 28 \
@1z,1 -5a @1pf,5 @8,2 -7 @27,5 @h,2 @27,4 @5,2 g @5,2 y 2i @1q0,3 -1q @j,2 @1q0,5 @1qb,4 @b,4 -9 @5,1 o @n,2 @1qb,5 @p0,2 2n -jr80n f -hymah n w y 2a 28 \
@n,2 -2b @s,7 @b,3 @19,2 o @b,5 @n,2 @y,1 -n @44,2 @5,2 @49,3 y 2a @1r,3 -1r @22,c @z,7 @1x,2 -n @1x,3 -jr8ex n 25 @6,2 -7 @6,1 o @5,2 -9 @5,2 r 1e w \
@5c,2 -39 @5h,3 25 @5i,3 f @5,2 g @2,2 @ic,3 -e 28 @5j,2 @e,2 2a @f,2 -h @f,2 @k,3 @qd,1 g 1e @1sq,3 -2p @5l,7 @b,3 @5w,2 @d9,5 o l o 1d x y 2c @8g,2 -59 \
@8g,2 @5,2 @g7,4 @8j,2 @fq,2 f 2m @3,1 h @3p,3 2c @8j,2 -1s @6c,5 27 @3m,a @k,2 @4l,4 @5,2 @4l,3 x y 2b @1f,2 @1ww,4 @m,2 @8,2 @7h,3 e @8,1 p @h,2 @u,4 \
@1q,6 2b @1i,3 -1u @1i,7 @1t,b @n,2 @z,3 g @5,2 @z,3 r 1d x @hv,2 -2n @i0,4 @ac,2 x @hv,3 2 @4m,1 x 2b @3,1 -3 @5,2 1d @ac,3 @i0,2 @hp,6 @b,3 c @4m,2 \
@5,2 7 @5,2 o 1d w y 2c @8g,3 -5l @22,7 @8r,b @n,2 @26,1 -m @8r,6 g y 2c @8g,3 -1t @o,7 @b,3 @z,2 p @5,2 -a @5,2 @n,2 @8e,2 -n @8j,7 @8u,b @m9,3 @20,3 \
-2e @2b,a @4o,9 @2b,7 @5n,5 @20,3 @5n,7 p @2b,7 -ljtcj @2b,3 @n,2 @2b,4 p @5,2 -a @5,2 @2b,a p r 1d w 2c @am,2 -3c @am,2 28 @5n,1 h @ag,2 2c 25 @4,1 -h \
@2,1 f @5,2 @b,3 w 2b @i,2 -e @7,2 @n,5 2b @i,2 -i @6,2 @n,5 1d @b3,3 -2q @b3,7 w 26 -jr9lr @be,2 p @5,2 7 -jra01 o c 1c l s 1e @22x,2 -7h 2i @24d,3 x x \
@n2,1 2 2a @n5,2 @2,1 x 1e @227,2 -2e @23a,4 @of,3 s @e0,3 @p,1 -27 @j,2 2i @3,1 @232,2 x w @u,2 1 @6,2 @5,2 -2 @2,1 y 1e @238,2 -2f 2o -g62xz w -g63c9 m \
w @o7,1 d @2,1 w l s 1d @1o,2 -21 2c @1o,3 y @1w,3 2b @248,2 @8,2 1d x @n,1 -2g @p,2 @5,2 @p3,2 w s @4r,3 @h,1 -2b @1l,2 @5,2 @1l,3 w @u,2 3 @6,2 @5,2 \
@b,3 1d @1o,2 @z,2 x @5,2 @z,3 1c l t 1e x @p3,1 -75 @240,2 @5,2 10 @5,2 1e @245,3 1w t 1e @24h,2 -1b @2,1 x @5,2 z @5,2 @h,4 1x l t 1d @u,2 -15 @d,2 \
@5,2 12 -hypv1 w @q9,2 -1m @152,3 1d @u,2 -1g @c,1 y w @3,1 11 @5,2 @h,3 -hyqnl 20 j 8 1f q o 1g 1x @1ez,3 -cg @1h1,3 @1cn,3 w y 2e @zh,2 @wq,3 @5,2 \
@wq,3 @h,2 @x7,3 1x y 2d 2p @xp,3 e @5,2 i @5,2 @1fb,2 @1b5,3 y 2d @u,2 @1bm,2 f @5,2 @h,8 r 1g 1x @1fs,7 @xb,3 1x @1fs,3 @fh,2 2d @1b1,4 @n,2 @1fs,2 \
@12y,4 n @8,2 e @8,2 v @fg,3 1g 1y y 2e @zq,2 -5p @zv,6 @2o,5 x y 2e @zq,2 @1g4,2 f @zv,5 @b,2 @27,3 e @5,2 i @3u,2 1y y 2d @10,2 -1p @15,4 @2u,2 f @3b,7 \
@10,2 -1h @k0,5 2j @eo,4 @g0,6 @k,2 @kb,4 @5,2 j @jc,3 1g 1y @3l,2 -2o @3f,2 2e @j1,4 1y @3l,2 3 @3l,2 @5,2 @b,2 y @n,2 @3g,2 -2c @j1,7 @b,2 @ck,1 @11c,2 \
@cp,3 6 @5,2 q o 1h 1x y 2f @5y,2 -5f @63,4 @1h8,7 y y 2f @5y,2 @1je,2 @72,3 @h,5 3 @39,2 1x y 1q @u,2 @y8,3 2p -ljtcl j @2,1 @1hb,3 @i,2 y y 1q 2k @a,1 \
-1k @c,2 @5,2 @h,2 @1i9,3 @h,2 z r 1h 1x @1hn,2 -2b @1hc,2 @5,2 @1hh,3 1x @1hn,2 @72,2 @1ki,3 @72,2 z @n,2 -jr9lt -2e @2y,2 @6u,2 p @8,2 f @2,1 v o 1h 1y \
y 2f @5p,2 -5b @1h,2 2l @23,4 @32,7 2j @a,1 -1j @j8,2 @q2,2 q @8,2 -8 @k,3 @5j,2 @27,2 @5o,6 1y y 1q @13,2 -1r @j,2 @18,5 @2u,3 -lju55 z y 1q @10,2 -1l \
@c,2 @5,2 @h,4 @f,1 4 @2,1 y r 1h 1y @36,2 @1l3,7 z 1y @3b,9 10 @n,2 @39,2 -2e @iw,1 @6c,4 @5,2 1y @3e,3 w c 1f q s 1g @16m,2 -73 @17a,2 @5,2 13 @he,2 \
@b,2 @16s,2 @162,2 1x @3,1 13 @h4,3 1g @16p,2 -2f @ho,2 @5,2 @1li,2 v @b,2 @g,1 @n,2 w @5,2 @n,3 q s 1h @16,2 -20 @j,2 @5,2 15 -jraed w @1l7,4 22 s 1h \
@10,2 -1o @c,2 1y @3,1 @h,4 @10,2 @i,2 @hw,2 16 1f q @1lg,3 -6j @g8,1 20 @1lg,2 @179,2 21 t 1g @9,1 -1j @2,1 21 @b,4 22 q @1lg,3 -13 @2,1 23 @1lg,3 @gv,1 \
25 @b,3 -1o @2,1 24 1h @9,1 @b,2 26 8 1f l o 1g @dp,3 2m @c7,2 -dw @cc,7 @b,3 @rb,5 @b,3 @n,2 @wy,6 @e1,3 y 2e @wn,3 -1v @z,7 @b,3 @rb,8 @n,2 @wy,8 g \
@ej,3 @1o,3 @13d,2 @1z,8 @v,1 @em,4 @10,4 @n,2 @1z,6 @8y,3 y 2d 27 @j,2 -1x @o,7 @b,3 -7 -ljtqt @b,4 @5,1 q @n,2 @10q,6 @2y,2 g r 1g @fg,3 -2p @8y,2 \
@fl,5 @j6,3 @fl,2 z @jb,4 z 1g x @8t,2 @fl,4 @rz,4 @b,3 d @99,4 @b,2 p o 1g @m5,3 @wb,3 -5w @2d,7 @b,2 @6,1 @4c,2 q @5,2 -b @5,2 @n,2 @17o,6 @5b,5 25 \
@j,2 -1w @z,7 @b,3 -8 @37,2 @3c,4 p @n,2 @wm,4 q @wm,a @wx,5 q w y 2d @20,3 -2i @11,4 -b @5,2 @2b,4 @b,7 @n,2 @6n,4 @2b,3 @dm,1 @5n,3 @20,3 -1y @o,6 r \
@b,3 -9 @6,2 @z,6 @19z,4 -lju53 g @1x,2 25 @10,1 -8 @2,1 @5q,3 w @5q,4 x 2e @xq,2 -2 @xv,4 i @yi,3 @5r,2 -d @lh,6 z 1g @xv,3 -2d @5l,7 @b,3 @5w,7 q l o \
1h x y 2f @8y,3 -5q @3b,7 @b,3 @3m,7 r @n,2 @99,7 @3m,3 2f @8y,3 -1z @z,7 @b,3 @z,2 @3m,3 -c @z,3 @99,3 @3e,2 27 @3,1 @4l,2 g x y 1q 2m @ii,1 -1t @ik,2 \
@5,2 @ip,4 2m @iq,3 g @2,1 j y 1q 27 @d,1 -1m @kh,3 @16,1 s @8,2 -9 @2,1 g @e,2 @n,6 r 1h x @mq,7 @a6,3 x @jf,4 10 @jf,3 -ljuxp 10 1h @a6,3 @jf,5 @4a,3 \
@ah,5 r @jq,4 r o 1h w y 2f @7v,3 -6a @3a,7 @86,5 @3l,7 28 @26,1 @3l,3 @5,2 @3l,3 y 2f @7v,3 -20 @86,c s @z,6 @7y,2 @z,3 @5,2 @5j,2 g w y 1q @1o,3 -1v \
@1o,6 s 28 @43,5 @1o,2 @4q,7 @1f,3 -1m @q,7 25 @q,5 @1f,2 5 @4t,6 w @4t,7 -3 @4i,1 z w 1q @4,1 4 @4o,2 @5,2 @4t,4 @93,3 @4t,2 q @4i,5 @9e,5 s @5,2 5 @5,2 \
c 1f l s 1g @15g,2 -80 2e @15g,3 z @8,2 3 @mp,2 1g @15g,2 @nu,2 x @5,2 @nu,2 x s @bo,3 @j,1 -2h @o,2 @5,2 -2 @o,1 z w @3,1 @t,2 x 1g @ne,2 @ni,2 y @5,2 \
@t,2 y l s 1h x @h,1 -26 @j,2 @5,2 @o6,2 x 1h @1c,2 -1k @j,2 -jrb6x 16 s 1h @13,2 -1p @f,2 @5,2 @k,2 y 1h w @g,1 -1k @2,1 @k,2 17 1f l @of,3 -6p @29j,2 \
@of,3 @ns,1 23 t 1g @15a,2 -1k @15a,2 @2,1 14 1g @c,1 -p @2,1 24 l @oi,3 -17 @2,1 25 @oi,2 @q,2 27 @b,3 -1q -jrbzh 26 @b,2 @n,2 28 12 h e 13 i @51d,3 \
-138 p @51p,2 @2,1 1m 14 -ascjk -3a @51g,2 f 14 n @a,1 -1v @2,1 1n n -ckx2x 1q @4tk,2 1n @6az,2 14 n @j,1 -47 @2,1 1n @5,2 1s @2,1 1o i f 16 p @m,1 -39 \
@2,1 1m p @p,2 1x @p,1 y @5,2 o @4v9,2 16 p @n,1 -4b @u,2 @5,2 1z -ckyo0 1o f 16 n @j,2 -3u @o,4 p @o,2 @b,3 x @4vx,4 @z,2 11 16 n @s,1 -4d @4tp,2 1p \
-asd4w y n @6,2 10 -ckz9c z @5,2 r @5,1 10 13 i @531,3 -ez -asdxj 3h 14 -8zt72 -1y @2,1 3l g 14 @9,1 -1t n @3,1 3j @2,1 1q @e,2 -3n -asfbi 3m i @534,3 \
-1h p @3,1 3q @2,1 1p @537,2 -3p @f,1 3s g 16 @r,2 -24 @2,1 1r @5,2 20 -cl01z @4he,3 @i,1 -3q @i,1 1s n @3,1 23 @2,1 1t e 13 j f 14 q @2t,2 -eo -asbqx w \
@5,2 s @4m,2 @b,3 @6,2 @3f,3 r @3f,2 14 q @3y,1 -49 10 -ascjg 1q @34,1 w q @2z,2 v @6,1 x @5,2 t @34,1 y f 14 l @s,2 -4k @x,3 1s @6,1 t @2,1 1p 1s @9,1 \
-r @2,1 1q l z 1r @a,1 -10 @2,1 1r 1r @a,1 -s @2,1 1s z 1r @4p,1 -10 @2,1 @b,3 @n,2 1s 14 l @1d,2 -63 @1i,4 v @1i,1 x @b,3 @1o,2 z 10 1r @6,1 u @2,1 1t \
@8,1 -u j f 16 q @5t,2 -4o @5y,3 1a @1j,1 q @8,1 1s 1a @1l,3 1u q z 19 @a,1 -z @2,1 1v -edjzt -t @8,3 p @2,1 1u 19 @k,2 @b,1 1w 16 @3c,3 -6b @6g,4 s \
@6g,2 @b,3 y @6,1 11 @50g,2 @6r,2 12 f 16 l z 1a @z,1 -52 @2,1 1t @1l,2 -r @11,1 1u @b,3 -14 @b,3 @9,1 @b,2 1v l @1o,3 -12 @1w,2 19 @c,3 1w @b,3 -17 @2,1 \
1w @b,2 @1z,2 1x 16 l 10 1a @1p,1 -6e @2,1 1u @3d,2 @8,3 t @1u,1 1v 1a @9,2 @2,1 1x l 10 19 @c,1 -10 @c,1 1x -edlds -v @8,2 @6,1 s @2,1 1y 19 @k,2 @b,1 \
1z 13 j g 14 q @7z,1 -hj @84,2 @5,2 1t @2,1 1s 14 q @91,2 @2,1 1s q @82,1 1v @84,2 g 14 l 11 -asdxf -3m -aseiv w @5,2 y @5,2 l 11 -cl01v w @6,1 x @5,2 x \
-cl0nb y 14 l @s,1 -4m @2,1 1u @5,2 1v 2q -asfbe 1v -asfwu y j g 16 @1l,2 -4l @p,2 1t @u,1 z q @6,2 11 @v,1 10 @5,2 u @5,1 11 16 @1u,2 -4t @x,2 @5,2 22 \
@2,1 1w g 16 @1o,3 -41 @o,4 v @o,2 @b,3 z @6,1 12 @b,4 13 16 @1u,2 -4w 2q -cl1fu 1x @1u,1 z l -cl1fy 13 @8,2 1z -cl21a @gb,3 1b i f 1c @f1,3 -fx @e2,4 n \
@e2,2 p @6,2 12 @59a,4 l @5,2 1c p @ed,1 -4h @7g,2 1o @7g,2 p @6,2 16 @7m,3 @5,1 o @58d,2 f 1c n @s,2 -5c @59d,3 1e @19,2 @6t,2 @90,2 n z 1d @7,1 10 @2,1 \
1y @9,1 -u @8,3 m @2,1 1z @8,2 1c @fm,3 -4k @8v,4 q @8v,2 n @6,2 14 @1f,2 @5,2 p @6p,1 14 i f 1f @2i,3 -4l @5an,3 1g @5az,2 @2,1 20 @8,1 -v p z -g65bp 17 \
@6,1 17 z 1h @5b2,2 @8,1 24 -g6649 -v 1f p @12,2 -4r @17,4 o @17,2 @b,3 1b @6,1 16 @5b4,4 18 f 1f n @1c,3 -60 @2,1 21 @1c,2 @8,3 l @16,1 22 1g @2p,2 @2,1 \
23 n z 1h @a,1 -y @1i,4 @8,3 k @2,1 25 @1q,3 @2x,3 -4u @1f,4 n @5,1 17 @b,3 19 @6,1 19 10 -g66ws @b,2 1a 1b i g 1c @id,2 -gv @5bh,2 p @3,1 @5cg,2 1r \
@5cg,3 p @3,1 43 @9u,3 1c n @d,1 -4b @5bw,2 @5,2 29 @7m,2 1u @7m,1 14 1c @ij,2 -4z @9l,2 @5,2 2c @7l,1 1w i g 1f @16,2 -3g @2,1 1t @5,2 2i -edm6f 1v 1f \
@19,2 -41 @j,1 1v p @3,1 2m @2,1 1x g 1f @19,2 -4w 11 -edm6b 1w @19,1 16 n @o,1 1d @2,1 1y 1f n @j,1 -43 @2,1 1y @5,2 2n @2,1 21 e 1b j f 1c q @7g,3 -hv \
@2,1 1x 1e @7h,2 @e9,2 @b,3 -1a @b,4 @ek,2 1y q @7m,3 -z @4e,1 1z 1d @n,3 20 z 1d @9,1 -1e @2,1 20 @b,4 22 1c q @4h,2 -6p @6i,3 1e @81,2 @2,1 20 @4k,1 -w \
@e,3 12 @56,4 @83,2 17 f 1c l @1r,3 -5o @14,1 1y @1r,4 1z z 1e @9,1 -1b @b,4 -r @67,1 1z l @1r,3 -13 @2,1 21 @1r,3 @c,1 23 @b,3 -1g @7b,2 1d @9,1 -s @b,2 \
1c l @1x,3 -6u @1x,3 -v @8,3 r @2,1 21 1e @9,2 @2,1 23 l 10 1d @a,1 -13 @2,1 24 @2h,2 @8,3 q @79,1 25 @8,2 j f 1f q z 1g @1f,1 -59 @2,1 23 @8s,3 @1h,1 24 \
@b,3 -1j @8r,2 1g @9,1 @b,2 25 q @8v,3 -12 @2,1 27 @93,7 28 @93,3 @3x,3 -4z @ad,2 @8s,2 @3x,2 19 q @6,2 18 @6,1 1b @93,3 -g67i8 1d f 1f l @1i,3 -6g @1i,4 \
@3l,2 26 @b,3 -1k -hyrg5 25 @b,2 @3l,2 27 l @1l,3 -16 @c,1 28 -hys8p -t z 1h @6,1 k @2,1 2a @8,2 1f l @1d,2 -55 @1d,1 @1i,3 p @5,1 @4d,3 @6,1 16 @6,1 1f \
@5,2 o @5,1 1g 1b j g 1c @iv,3 -hw @hw,4 @iv,2 13 @b,3 16 @ag,2 @9c,2 t @5,1 15 1c q @90,1 -53 @9s,2 @5,2 @al,2 20 g 1c l @j,2 -4l @j,2 @5,2 @z,2 15 @b,3 \
14 -edmrr 17 @b,3 @5,1 18 1c @iy,2 -59 @iy,2 21 @iy,1 14 @8,2 19 @2,1 23 j g 1f q @n,2 -41 @n,2 @5,2 r @5,1 19 q @b1,1 1c @2,1 22 1f @1r,2 -47 @2,1 22 q \
-ednke 2p @2,1 25 g 1f @1l,3 -5b @o,1 1b @2k,3 @5,2 l -g68av 1b @2,1 27 1f l @m,1 -4c @2,1 26 @5,2 2s @2,1 2a 1 2 2r 4 5 6 -rzd -268 -3m089 7x 6 @3,1 1 7 \
@3,1 3x @2,1 2k 5 9 a @5,1 -2f @2,1 2g a -5emcp 3b 2s -5emcb 30 -3m2sp 26 9 7 @9,1 -5j @9,2 33 @9,2 7 @6,2 17 -5eox5 2b 2s b @6,1 w @2,1 3f @8,1 -10 4 5 \
2t -3m5kn -mt -1tm8e i 2t 6 -xbr -75 @8,1 ew 6 -103y -ew -103y 0 5 2t 9 -1tjg7 f3 @c,1 6n 9 -103y -lq -3m8cu ne 2t 9 @9,1 -23 7 @3,1 6y @2,1 3e 9 @c,1 \
-8p @2,1 76 2r 4 h 6 i @2a,1 -i0 @1s,2 2q @1y,1 1w i @6,2 r @6,1 20 @5,2 18 @1v,1 25 6 j 2s -5g0wr -4u @7,1 21 2s 2u -3otcr 1d @8,1 31 2v -5g3he -w \
-5eqax 10 j 2s k @p,1 -h @2,1 36 2v -5eowy @c,2 12 2s k -778gr 5 l @3,1 37 @2,1 1t 2v k @f,1 -2m @2,1 3b k -3m46h -27 @k,1 3c h 9 i 2s @h,1 -ao @1f,1 2a \
2s m @11,1 12 @8,1 3b @13,2 -x @j,1 14 i @41,3 -7 @c,1 3f @1f,4 16 2s b @9,1 -c @2,1 3h 2v -77b1e -u -77cfd 19 9 j 2s m @b,1 -74 @10,3 m @p,1 -t @2,1 3g \
@r,1 -2b 2s m @24,2 -4 @24,2 @5,2 1j 2w -778gk 1u -779nf 1f @n,3 -3z @13,1 3h m @o,1 -2a @2,1 3k j 2s b q @m,1 -46 @2,1 1s @5,2 1q -8zul7 1t 2v b @m,1 \
-2k @2,1 3o b @m,1 -2d @2,1 3q 2s b l @g,1 -47 2w -8zul0 @19,2 1j l @6,2 7 @6,1 1k @5,2 b -8zvrv 1l @w,3 -44 @2,1 3q b @2o,1 -2d @2,1 3s 4 h 2t 6 @68,1 \
-xn i @6r,1 66 @5,1 3h 6 @7c,1 -87 @6d,1 6e 2t 6 j @a,1 -14 @2,1 3m @5,2 2w 2x -5erow 3o -5et2v 10 6 j @l,1 -9j @l,1 3p j @3,1 30 @2,1 3r h 2t 9 i @m,1 \
-5x -5erp3 3j i @3,1 3k @r,2 3m @r,1 14 9 i @r,1 -9y @m,1 3m i @3,1 3o @w,2 2t 9 j @j,2 -5o @j,1 12 2x m @6,1 2p @r,3 -2j j 2x -77dtc 2f @6,1 15 2x b \
@e,3 3v b @9,1 -2n @2,1 3x 9 @1u,2 -e7 2y -5eugv 3u -3m9xq z j -5euha 2o @8,2 3y -5ew26 13 2 2r 12 5 13 a @8w,2 -pb @7a,1 2d 2s 14 @6,1 q @2,1 3k @8,1 \
-14 a 2s 16 @7,1 1m @5a,1 3q @9,2 @8,2 @6,1 j @2,1 3r @74,2 -11 @5a,1 19 13 7 @u,3 -80 @d,1 3l @l,1 -11 @8,2 @6,1 p @2,1 3m @l,2 -y @l,2 7 @x,3 3 @5x,1 \
3s @c,3 @5b,1 1c @b,2 @9,1 -u d @e,1 3u @5,1 1q 2v 16 @9r,2 @h,1 41 @h,1 -2n 5 1b a 2s 1c @h,1 -6h @h,1 3y @v,2 -12 @e,1 1d @b,2 @9,1 -12 @2,1 40 2v 1c \
@s,1 -z @e,1 47 @e,1 -2s a 2s 1f @d,1 e 17 @3,1 4a @2,1 1o 2v 1f @g,1 -2p @2,1 4h @i,1 -2y @h,2 15 @d,1 -1g @2,1 1p @5,2 2m @2,1 1r @k,3 -2n @2,1 4k \
-8zyjt -2z 1b 7 @1i,3 -9v 18 @3,1 42 @2d,3 1c @h,1 @2d,2 4a @1l,2 @h,2 d @d,1 -19 @2,1 1s @5,2 2d @5,2 @k,3 -2l @2,1 4c 1c @l,1 -2r @2,1 4g 7 2s 1f @13,2 \
-4i @j,2 18 -asgpn 2n @2,1 1t @1r,3 -2m -8zx5u 4o @1r,2 @k,2 d @d,1 -1q @2,1 1u @5,2 2o @2,1 1w @k,2 @i,1 @k,2 4t @k,1 -30 12 5 2t 13 a @8s,1 -y6 @2,1 3a \
a @8s,1 4d @2,1 3d 13 @7g,1 -94 a @3,1 7u @2,1 3h @k,2 7 @d,1 -6j @2,1 3h @5,2 4b @8t,2 3l @84,1 @6k,3 @j,1 -ak @2,1 3l @5,2 4h @83,1 3p 5 2t 1b @16,2 \
-4q @m,2 3h @m,1 1a a @97,2 40 @6,1 1e @5,2 29 -77f7b 1g 1b @1i,2 -bh @s,1 3l a @3,1 5i @2,1 3s @w,2 7 @j,2 -86 @o,1 1d @5,2 2e @o,1 1f @b,3 3y @6,1 1k \
2x -8zzxs 2f @5,1 1n 1b 7 @s,1 -c4 @2,1 3w @5,2 5n @2,1 46 2r @6be,4 @8m,3 -uq @8n,2 3n @es,2 @7i,2 -2l @4w,1 1b @e,2 n @a,1 -n @2,1 1r n @4y,1 1x @f7,3 \
14 @f7,3 3v 14 @9a,1 -2i @2,1 3y i 2s 16 @10,2 -4a @75,2 p @3,1 25 @67,3 16 @o,3 42 16 @m,1 -2m @1b,1 46 @n,2 @16,2 -57 @2,1 1u @5,2 25 @g0,3 @fp,1 1u \
@q,3 -4d @5p,1 45 16 @o,1 @q,2 49 13 j 2s 14 q @n,1 -cz @gn,4 1l q @gi,3 @6,1 1o @gs,3 @y,1 1p @2c,3 -48 @2,1 3x 14 @w,1 -2h @2,1 40 @w,2 @hb,3 -4t @j,1 \
1n @5,2 9 @o,2 @hm,4 @6,1 1r 2w -asgpg @5,2 1s @z,2 @1v,1 -4a @2,1 3z @z,4 43 j 2s 16 @1o,3 -4w @p,4 5 @p,2 q @6,2 c @6,1 1w @5,2 2 @5,1 1x 2v 16 @y,1 \
-4g @2,1 49 @2x,4 4d @z,2 l @j,2 -5m @j,1 1v @5,2 4 @o,2 @b,3 8 @6,1 1z @z,3 -ashwb 21 @z,3 -4j @2,1 4d 16 @9m,1 -2n @2,1 4h h 1b i 2s 1c @57,2 -cy @5v,2 \
p @a9,1 2e @2,1 1v @bj,3 -2k @q,1 4g @bj,2 -2s @2,1 4k @n,2 n @19,2 -62 @2d,4 1 @1p,2 @b,3 h @6,1 21 @5,2 -3 @5,1 23 @z,2 @x,1 -4m @2,1 4k @z,2 -2t @1p,1 \
4p i 2s 1f @1i,2 -59",
  "@2,1 1y @5,2 2p @2,1 20 @by,5 4y 1f @o,1 -31 @o,1 54 @n,2 @1c,3 -75 @2w,1 26 @5,2 -6 @5,1 29 n -cl2u3 i @2,1 24 @t,4 -asjaa 56 1f @r,1 -34 @2,1 5c 1b j \
2s 1c @4v,3 -gm @3w,4 0 @v,1 22 @b,3 d @6,1 25 @2i,3 @5,1 28 @2i,3 -4r @2,1 4p 1c @z,1 -2u @2,1 4v @z,2 @4v,3 -6n @o,3 -cl2tw -1 @1z,2 l @6,2 a @6,1 2a \
@5,2 -4 @5,1 2d @z,2 @1y,1 -4w @2,1 4w @z,2 -2x @2,1 53 j 2s 1f q @k,2 -67 @k,1 2b @5,2 @2u,2 2e q @2s,1 f @2,1 29 2v 1f @s,1 @2u,2 5e -asko9 -37 @q,2 \
@1f,3 -2g @l,1 2h @5,2 -8 @5,1 2m l @o,1 b @2,1 2f @q,3 -2o @2,1 5p @q,1 -3b 12 h 2t 13 i @ey,2 -127 @e4,1 16 @dy,2 2j @fp,2 i @6,2 33 @6,1 1b @b,3 @e4,1 \
1e 13 @p7,2 -az @dz,1 3t i @3,1 4i @2,1 40 @z,2 j 2x 14 @10,1 -72 @2,1 43 @m,1 -2s @8,2 @s,1 2p @2,1 47 14 @10,1 -2t @2,1 49 j 2x 16 @a,1 -1a @2,1 4h @k,1 \
-30 @8,3 2q @2,1 4m 16 @i,1 -31 @b,1 4q 13 j @pb,2 -gc @pb,1 16 2y -77glb 2z @5,1 18 j @6,2 3c @6,1 1c @5,2 32 @5,1 1f h 2t 1b @2i,3 -7u @w,1 1i @gm,2 2k \
@5,1 1m i @6,2 @gx,2 1s @5,2 2n -901br 1x 1b @2o,2 -d1 -77glq 4a i @3,1 5v @2,1 4p @z,2 j 2x 1c @10,1 -9f @2,1 51 @r,1 -3b @8,3 2u @u,1 59 @u,1 -3f j \
@10,2 41 @6,1 22 2x -asm28 31 @5,1 29 1b j @y,1 -ee @23,2 4t -77i6m 1o @8,2 4n -902q6 5i"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block061
