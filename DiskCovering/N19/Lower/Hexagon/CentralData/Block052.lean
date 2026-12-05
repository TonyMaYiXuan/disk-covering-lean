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

/-! Deterministic central-range partition subtree with 1762 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block052
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(723 / 800), (1 / 4), (428571428571 / 1000000000000)], ![(481 / 400), (1 / 2), (267857142857 / 500000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨5496, String.intercalate " " [
  "1y 0 9d 8w 1 3 8 2 32qvpcrf 6dp3394w 0 2ez 2gw 1 5 g 0 4nb 4xs 1 9 w 2 q5chhih 1lf9rta8 0 93z 9vk 1 h 1s 2 5zc9natb cre66i9s 0 1w9 1z4 2 5n1a4he9 @6,1 \
2 luaup7t 19xtf1ts 1 j 1s 1 b w 1 l 1s 0 50l 4xs 0 9uj 9vk 0 a7t @x,2 n 1s 2 1mg6qdqh 36ujjmkg 2 19j1u0uh 2jvmu3nk 2 68kiaevl @x,2 su90875 @1f,2 iel jr4 \
0 irv @3,2 j55 jr4 2 6ny8oxnf @f,2 6kvht8an @1l,2 pz sg 1 x 3k 1 z 3k 2 3dihsbi3 @2l,2 1099 13i8 2 1p5394f5 @16,1 0 10mj 13i8 0 7ed 7wg 1 11 3k 1 13 3k 2 \
1boknezt @1i,1 0 11d3 13i8 1 1t 74 0 11qd @6,2 1v 74 0 123n @r,2 12gx @9,2 15 3k 1 17 3k 1 19 3k 0 jif jr4 0 3z5 3y8 0 k8z @6,2 7rn 7wg 0 137h @r,2 13kr \
@3,2 km9 jr4 1 7 g 1 d w 1 f w 1 p 1s 1 r 1s 1 t 1s 0 2s9 2gw 0 5dv 4xs 0 al3 9vk 0 ayd @3,2 5r5 @9,2 gb e8 0 box @9,2 1 2 3 4 5 6 7 8 -uxxxn cw 9 -wp5hn \
1r @2,1 w a 8 -uv571 3d -wmcr1 20 8 -utr0v 17 -wkykv 25 7 8 -uzci3 -9q -wqk23 1r a -wnrbh 4b 8 -uv5lb 3n -wmd5b 25 6 7 b 9 c -wp5hm -9x -wnr4b 39 @5,2 \
-2e @5,1 3d 9 c -ygd1m -2f -yeyob 3f c -yhrm2 -2k -ygd8r 3i a b @y,1 c -yeyvh 24 b 9 @1d,1 1g @11,1 12 9 d -yc64u 16 -yc6bz 1s d -ydkpa -r @5,1 1t 7 b e \
@1p,1 -dc -wrymj x e @10,2 x @10,1 3j c -yj66i -2m -yhrt7 3l a b -wp5vx f -ygdfx 23 b e @13,1 1k -wnrpr 12 e -yez9r 15 @2,1 12 5 f 7 8 -v0r2j -ff -wtd6z \
1o a -wqkgd 4k 8 -uwk5r 3r -wp6a7 24 7 8 -v25mz -a7 -wurrf 1r a -wrz0t 4r 8 -uxyq7 3u -wqkun 23 f 7 b @r,1 -av g -ykkqz 21 @2,1 y a b @x,1 46 -yhs0d 22 b \
@x,1 1l -ygdu7 26 7 b @x,1 -b0 -ylzbf 1t a -yj6kt 56 b @x,1 42 -yhsen 25 4 h 6 7 i 9 c -107klm -ev -107ksr 3k c -108z62 -2p @5,1 3n 9 c -1206q2 -2l \
-11yscr 3p @5,2 -2u -1206x7 3r a i -1066fh j -11ysjx 26 i 9 d -104s9a 1m -103dvz 1u @5,2 -t -104sgf 1v 9 d -11vzta -m -11w00f 1x d -11xedq -w @5,2 7 i e \
c -10adqi -ea -108zd7 3o @5,2 -2r @5,1 3q e c -121lai -2q @1c,1 3s c -122zuy -2v -121lhn 3u a i -107kzx l -12074d 25 i e d -1066tq 1q @1c,1 1w -1066tr -u \
e @19,2 18 -11xekv 1y -11ysy7 -x 6 7 j 9 c -13rea2 -cb -13pzwr 3t c -13ssui -2x -13reh7 3v 9 c -15k0ei -2q -15im17 3x @5,2 -32 @5,1 3z a j -13q03x p \
-15h7nx 29 j 9 d -13n7da 1r -13n7kf 1z d -13olxq -y @5,2 9 d -15fthq -m -15ef4f 21 @5,2 -11 -15ftov 22 7 j e @1c,2 -f8 @1c,1 3w c -13u7ey -30 -13st1n 3y \
e c -15leyy -2v -15k0ln 41 @5,2 -34 @5,2 a j -13reod s -15im8d 29 j e @1c,2 1v -13om4v 20 -13q0i7 -z e -15h827 1c @2,1 11 h f 7 i g c -10bsay -h8 -10adxn \
3r -10d6vf -2t g @3v,2 z @3v,2 c -124efe -2x -123023 3x a i -108zkd o -121lot 24 i g -107le7 1u @2,1 12 g @3s,1 17 -1207in 12 7 i k @x,1 -cr -10elfv z k \
-124eff x -125szv y a -123099 4d i -108zyn 4b -121m33 29 f 7 j g @2s,2 -bu -13u7m3 3z c -13vlze -32 @5,1 41 g c -15mtje -2z -15lf63 43 @5,2 -36 @5,1 45 a \
j -13st8t u -15k0st 28 j -13rf2n 1w -15immn 2d 7 j k -13x0jv -ch @2,1 y k -15o83v 10 -15pmob y a -15lfd9 4s j -13stn3 4l -15k173 2c 3 4 l 5 6 m 8 9 n \
-uqya8 -in -uqyhd 1n n -uscuo -j @5,2 9 n -wjkeo -i -wi61d 1p @5,2 -m -wjklt 1p 8 9 o -upk42 -1s -upkb7 1m o -uqyoi -h -uqyvn 1n 9 o -wi68i -f p @c,1 1o \
-wgrv7 18 @8,2 -1r -wi6fn 1o m 8 e -utrf5 -67 @2,1 15 e n -wkyz4 13 @13,1 1q @5,2 -m -wkz69 1r 8 e o -usd8y -1r @13,2 @5,2 -h -usdg3 1o e o -wjksy -i \
@10,1 1p @5,2 -j -wjl03 1q 6 m b @29,3 -69 @11,1 1r @11,2 -o @5,2 9 n -yaryo -i -yas5t 1t n -yc6j4 -q @5,2 b @29,3 -1r q @27,1 1q @14,1 19 @14,2 -1u q \
@6,1 @8,3 9 o -y9dsi -1o r -y9dzn 1s @2,1 1a o -yascy -1y @8,2 1t @8,2 m b @2o,3 -7x @2j,1 1s n -wmdjk -o @5,2 e @1i,2 -l -yc6q9 1u n -ydl3k -r @5,1 1v b \
@2o,3 -1p @1f,2 1r @2m,1 19 o -wkzde -1v @5,1 1s e @1c,2 -i r -yask3 1u @2,1 1a o -yc6xe -1z @5,1 1v 5 6 s 8 9 t u -swydw -9a -uo5xw 18 u -swyl2 c v \
-uo652 19 @2,1 m t u -sycyc -29 -upkic @e,3 d -upkpi 19 9 t p @a,1 -1j -wgs2c 19 p @o,2 d @2,1 l v -wfdp2 p @2,1 l @h,3 -2b @h,3 w @f,1 e @u,1 m w -wgs9i \
o @2,1 m 8 9 x u v -svkev -42 @2,1 m v y @4,1 o -umryv o @5,2 -2 @5,2 u v z -svkm0 -10 -su68p s @5,2 -5 -svkt5 s v z -ums60 -3 -uldsp s @5,2 -6 -umsd5 t \
x u w -swyzb -33 @2,1 m w y @4,1 o -uo6jb o @5,2 -1 @5,1 n u w @10,2 -z @10,1 t @5,2 -6 @5,2 w @10,2 -5 @10,1 u @5,2 -7 @15,2 9 x p v 10 @1z,1 -2z @21,2 \
10 @z,1 -2 @11,2 v 11 @9,1 2 -wdziv o 11 @b,2 -wfe3b o p @26,3 -z @11,7 v z -wdzq0 -3 -wdzx5 u @5,2 -8 @5,2 x p w @16,2 -37 @16,2 @5,2 @2c,2 o w @16,2 1 \
@16,2 @1b,6 @2c,3 -y @1b,3 -uo6qg @1b,2 u w @16,2 -4 @1b,3 -wfeag @1b,2 v s 8 e @6c,3 -91 -uqz2s 18 u -syd5i @5i,2 19 t @8,1 -1n u -szrpy 1n -uqz9y 19 e \
t p @a,2 -wi6ms 19 p @i,1 f 12 @5y,1 1a @60,2 @e,3 -2d @e,3 @o,1 g -wi6ty 1a 8 e x u 12 @4v,1 -3f -sydjr m 12 @56,4 n -upl3r 0 u 12 z -swz6g -b @53,3 \
@5,1 -6 -swzdl t 12 @2m,2 @53,2 t @5,2 -6 -uo6xl u x u 13 @10,1 -35 @2,1 n 13 @x,1 @z,2 n u 13 @u,2 -a @u,2 @z,4 @b,3 @u,4 z -uplaw -7 @5,1 v e x p 12 \
@4m,2 -34 @4r,3 @z,1 -1 @2,1 o 12 @4r,3 -wgsnr n 11 @b,2 @5,1 o p @20,3 -x @11,3 @4r,2 @5,2 12 @4m,2 -5 -wfehl v @4r,3 @5,2 x p 13 @16,2 -39 @29,3 0 13 \
@13,2 o @13,2 @18,4 n p @29,3 -w @29,7 13 @13,2 -6 @18,3 -wgsuw @18,2 w 6 s b 9 t q @bh,1 -90 v @3,1 1a @2,1 l q v 14 -wfdp1 -6 -wfdw6 u @5,2 -9 @5,2 \
@b,3 -4 @b,6 v @w,3 -3a @5y,1 1a q @ca,2 f @6a,2 w 14 -wgs9h q @i,2 @8,1 -a 9 t r v -y7zmc -27 @2,1 l @5,2 q @5,2 r v 14 -y6l91 -6 -y6lg6 w 14 -y7zth -a \
@5,1 v @b,3 -4 @b,4 -b @5,2 t r -y9e6s -3e @2,1 1b r @d,3 g -y800m w -y7zti -a @8,3 q @8,1 x @8,1 -b b 9 x q v 15 16 @bi,1 -43 @a4,1 b @5,2 d @5,2 15 \
@3,1 -d @ae,2 v 17 16 @5,1 2 @h,3 @3,1 e @5,2 17 18 @4,1 -e @6,2 @5,2 @b,2 a q @c1,3 -18 @c1,6 v @b,3 @b1,2 @5,3 @b,3 x q w @1i,2 -3c @1i,2 @5,2 @c1,3 w \
17 @1m,3 o @5,2 @b,2 p q w @62,2 -y @10,3 @7a,4 @b,3 @1b,2 @5,3 -9 @b,2 9 x r v 19 16 -y6lnb -34 @2,1 b @5,2 e @5,2 19 18 @4,1 -e @6,2 @a,2 v 1a @f,2 3 \
@k,7 1a @j,3 p r v z -y57a0 -y -y57h5 w @5,2 -9 @5,2 @b,3 -4 @6,1 x z -y6lug -b @5,2 x r w 19 @t,1 -3h @v,2 19 -y807r -3 @2,1 p w @16,2 2 @b,2 1a @9,1 -2 \
@b,2 r w @v,2 -x @1b,3 @5,1 -9 -y6m1l w @6,3 -4 @6,1 @1b,3 -a @5,2 s b e t q @8g,1 -9o @8i,3 @es,2 g @8i,2 @5,2 p @em,1 m t q -wjl78 -2g @2,1 1a q 13 \
@a,1 h @2,1 n @5,2 o @h,2 e @7x,3 -2b @7x,3 12 @7k,1 i -y9edy m 12 @3,1 q @5,2 t r -yasr8 -2k @2,1 1b r 13 @a,1 j @c,2 @g,2 b e x q 12 15 @c7,1 -3h @ce,2 \
@5,2 @dm,3 12 17 @4,1 2 @6,2 @5,2 -2 @5,2 q @dm,3 -w @dm,7 @dx,5 @6c,5 x x q 13 @16,2 -3f @1b,7 13 @1b,8 -wi787 p q 13 @dk,2 @1b,2 w @5,2 -9 -wgt21 w \
@b,3 @1b,4 @b,3 x e x r 12 @5s,2 -3a @5h,2 @5,2 @5m,3 12 @5s,2 2 @6,2 @5,2 @68,3 r 12 @5h,2 -v @5s,2 @5x,4 x @b,3 -6 @6,1 y z -y80ew -b @5,2 x r 13 @16,2 \
-3k @v,2 -y9es7 -2 13 @13,2 r @8,4 r 13 @p,2 @u,2 x @5,2 -a -y80m1 y @b,4 @6,2 @15,3 @5,2 l 5 f m 8 g -uv5zl -li @2,1 16 g @us,2 11 @us,2 -wns41 -m 8 g o \
-utrte 2 @xd,2 @5,2 -h -uts0j 1p g @um,2 -l @um,1 1r o -wmdxu -k -wkzkj 1s m 8 -uxz4h -6f k @u,1 28 -wp6oh 17 8 k o -uv6du 5 @r,1 1q @5,2 -i -uv6kz 1r k \
@r,2 -o -wme4z 1s o -wnsia -k @5,1 1t f m b @1u,3 -6q -wmdqp 1u n -wns40 -p @5,2 g @wm,2 -o -ydlap 1v n -yezo0 -r @5,1 1x b @1x,3 -1p @1s,1 1t @16,2 -m \
@5,1 1u g @wg,2 -m -yc74j 1w o -ydlhu -p @5,2 m b @26,2 -6u @26,1 16 k -yge8h 13 @2,1 16 b @20,3 b @1v,1 1v @20,2 -n @5,1 1w k @u,3 -ydloz 1x o -yf02a \
@5,2 1y 5 f s 8 g t -usdn8 -9c @qj,2 1o @qj,2 @8,2 -1o u -t16ae 1p -usdue 18 g t p @a,1 -1q @bg,1 @qd,3 @bf,2 1a t @8,1 -1r p @i,1 1q -wjlee 1a 8 g x u \
-szs47 -3e 1b @mw,1 1a -uqzo7 n u 1b z -sydqw -9 @pb,2 @5,2 -6 -sydy1 @b,3 @n2,2 -upli1 @n7,3 -6 @5,2 @w,3 -36 @t,1 1a u 1c -sydqx e -szsbd p 1c @i,2 n \
@i,1 v -uqzvd -7 g x p 1b @k,1 -2e @1f,2 1b @ae,1 o @2,1 n p @19,3 -8 @m,2 @5,4 w 1b @ab,2 -7 @am,2 @og,3 @5,2 x p @w,1 -3c 1c @u,1 @y,3 @1i,4 @r,3 @1i,1 \
-8 1c z -wi7fc o @b4,2 -wi7fd -8 s 8 k t -uts7o -8f @3i,1 1p @5,2 -f -utseu 1q k t -wkzro -l @3u,2 1s @3u,1 19 t -wmec4 -1r -wkzyu 1t 8 k x u -t16on -24 \
-use8n 1a u 1d @31,1 g @2,1 o 1d @1g,1 n @2,1 o @h,3 -2d @h,3 -t16vt h -useft 1b k x p @a,1 -1u -wjlsn 1b p @o,2 i @o,2 1d @21,1 o @2,2 @h,3 -2h @h,3 \
@r,1 j -wjlzt 1c f s b g @hp,3 -81 @hp,3 @25,1 i @2,1 1b @2f,2 -1u @8,2 @2f,2 1b g @ha,3 -1s @ha,3 -yasye j @2,1 1c t -yc7bo -1y @8,2 1w @8,2 b g x q \
@49,2 -3g @57,2 @5,2 p @4g,2 q @51,8 @fh,3 @b,5 x @b,5 x q @5a,2 @z,3 @2m,1 p q @54,3 h @54,3 -9 @8,3 q @8,1 y @8,1 -a g x r 1b @eu,1 -2h @2,1 n @5,2 r \
@5,2 r 1b @el,2 -5 @el,1 @f1,6 @b,3 -7 @6,1 z -y9ezd -b x r -yatcn -2n @2,1 1d r 1c @a,1 j @2,1 o @5,2 r @5,2 s b @6f,3 -91 q @68,1 1u @2,1 1b @6f,2 -1v \
@5,1 1v k @3u,2 -m r -yc7iu 1x @2,1 1c t -ydlw4 -1z @5,1 1y b k x q @2v,1 -23 @2,1 1c q @5v,2 j @5v,2 @5,2 p @2,2 x q -wl0d3 -2l @2,1 1c q @5y,1 k @2,1 \
1d k @26,3 -1w @2,1 1e r -yatjt k @2,1 1f x r -yc7x3 -21 @2,1 @b,3 l @b,2 4 l h 6 m i 9 n -103e34 -kj -101zpt 1v @5,2 -s -103ea9 1v 9 n -11uln4 -j \
-11t79t 1x @5,2 -v -11ulu9 1y i 9 o 1e -100lci -1o -101zwy 19 1e -100ljn k @2,1 1b o @8,1 -21 @8,2 1v -102043 1b 9 o -11t7gy -1q 1f -11rt3n 1x @2,1 1c \
@8,2 -25 1f -11t7o3 1x @2,1 1c m i e n -104snk -8h @1l,1 1w @5,2 -t -104sup 1x e n -11w07k -m @1l,1 1z @5,2 -w -11w0ep 20 i e o -103ehe -1o 1e @1d,1 1w \
@2,1 1a @8,2 -21 -103eoj 1x e o -11um1e -j @19,1 1z @5,2 -u -11um8j 20 6 m j 9 n -13lt74 -6r -13lte9 20 n -13n7rk -y @5,2 9 n -15efbk -j -15d0y9 22 @5,2 \
-11 @5,1 23 j 9 o -13kf0y -1n 1g -13j0nn 1z -13kf83 1d o -13ltle -29 @5,1 21 9 o -15bmky -g -15bms3 22 o -15d15e -z @5,1 24 m j e @19,2 -7r -13n7yp 22 n \
-13omc0 -z @5,2 e n -15ftw0 -n -15efip 25 @5,2 -12 @5,2 j e @16,2 -1n -13ltsj 22 o -13n85u -x @5,1 23 e @16,2 -k -15d1cj 25 o -15efpu -10 @5,1 26 h 6 s i \
9 t 1e v -zz76c -9p @2,1 l @5,2 r -100lqs l 1e v 14 -zz7dh -4 -zxt06 x @5,2 -b -zz7km x @b,3 -5 @b,2 -zz7di -c t 1e @o,1 -2m @2,1 1c 1e w @a,1 i @2,1 m \
@5,2 s @2,1 l 9 t 1f -11rtas -2a @2,1 1d 1f v -11qexi j @2,1 l @5,2 u @5,2 @h,3 -2q @h,3 w @a,1 k -11rthy l @2,1 t i 9 x 1e v 1h -zxt7b -3j @2,1 p @5,2 \
-3 @5,2 v 1i @4,1 4 @6,2 @5,2 -4 @2,1 q 1e v z -zweu0 -w -zwf15 x z -zxteg -b @5,2 @b,3 -3 @6,1 y @b,2 -c @5,2 x 1e w @16,2 -3m -zz7rr p 1h @3,1 -3 @5,2 \
w 1i @4,1 3 @2,1 q @5,2 @b,3 1e w @v,2 -w -zxtll @10,3 -b @5,2 @b,3 -4 @b,4 -c @5,1 z 9 x 1f v 1j -11p0rb -3a @2,1 q @5,2 -4 @5,2 v @3,1 4 -11qfbr m 1f v \
z -11p0yg -5 -11p15l y @5,2 -c @5,1 z @b,3 -3 @6,2 -11p0yh -d x 1f w @p,1 -2t @r,2 @5,2 u @w,3 w @l,2 -4 @l,2 @5,2 -d @5,1 10 w @r,1 -5 @2,1 n s i e \
@60,3 -9f -1020b8 1c 1e 12 -100lxy j @2,1 m @2,1 s t 1e @c,1 -22 @e,3 @9,1 l @2,1 1d e t 1f -11t7v8 -1s @2,1 1d 1f @5o,3 1f t @8,1 -26 1f -11t82e 1z @2,1 \
1f i e x 1e 12 @4g,2 -3j @45,2 @49,2 12 @3,1 t @2,1 m @e,2 @3w,2 -5 @41,3 -zz7yw @4c,3 @b,5 z @b,2 @4c,2 10 x 1e 13 -100mc7 -3q @2,1 n @5,2 s @5,2 @b,2 \
@j,2 -5 -zz861 z -zz7yx -b 13 @3,1 t @2,1 n e x 1f 12 @3t,1 -2g @2,1 n -11rtw7 u @8,2 -11qfix i @2,1 n @2,1 v x 1f @c,1 -28 @2,1 1h 1f 13 @a,1 k @e,4 6 s \
j 9 t 1g -13j0us -89 @2,1 1f 1g -13hmhi k @2,1 1g @b,3 -29 @b,3 -13j11y l @2,1 1g 9 t -15a8es -1s 1k -15a8ly 22 @2,1 1i t -15bmz8 -2e @5,1 @e5,3 x 1g v \
-13hmvr -25 @2,1 m @2,1 w 1g v @5l,1 i @5n,2 -13hn2x w x 1g @c,1 -2b @2,1 1i 1g @9,1 j @2,1 1k 9 x 1k @a,1 -1s -15a907 1j 1k @a,1 k @2,1 1l x @8,1 -2g \
@5,1 24 s j e t -13kff8 -7z @20,2 21 @20,2 @8,2 -2a -13kfme 22 e @1x,2 -f @1x,1 24 t -15d1jo -x -15bn6e 26 j e x 1g -13j1g7 -24 @2,1 @1l,3 @19,2 1k x \
@8,1 -2d @8,2 24 @2,1 1j e @1i,2 -1w -15a97d 26 @5,2 -w @5,1 27 l h f m i g n -106780 -lc @j4,1 1y @5,2 -u -1067f5 1z g n -11xes0 -p @j4,2 @5,2 -w \
-11xez5 21 i g o -104t1u -1n @j1,1 1y @5,2 -r -104t8z 1z g o -11w0lu -n @j1,1 21 @5,2 -v -11w0sz 22 m i k -107lsh -7e @2,1 15 k -11ytch 18 -1207wx 16 i k \
o -1067ma h @u,1 20 @5,2 -s -1067tf 21 k o -11xf6a -q @u,1 23 @5,2 -w -11xfdf 24 f m j g @im,2 -7a -13omj5 24 n -13q0wg -10 @5,2 g @im,2 -q -15fu35 26 \
-15h8gh -12 j g @ij,2 m @ij,2 o -13omqa -y -13n8cz 25 g @ij,2 -n -15efwz 27 o -15fuaa -11 @5,1 28 m j k -13q0wh -80 -13rfgx 15 -15in0x 1a j k @r,2 1w \
@r,1 26 -13q1ar -z k -15fuab 1h -15h8ur 17 h f s i g @c1,3 -7h -103evo 1c 1e -1020ie l @2,1 1e t @8,1 -23 @8,2 1z @2,1 1d g t -11umfo -1v @by,2 20 @2,1 \
1e @8,2 -26 -11ummu @4k,3 x 1e @at,1 -23 @2,1 1f 1e 1b @al,1 j -100mjd o @2,1 t x 1e -1020wn -25 @2,1 @e,2 @9,1 l @2,1 1g g @aj,3 -1w @aj,3 -11ru3d l \
@2,1 1i x -11t8gn -29 @8,2 23 @8,2 s i k t -104tg4 -94 -103f2u 20 @5,2 -q @5,1 21 k t -11w104 -m @1u,1 22 @5,2 -t -11w17a 24 i k @1l,3 -22 @1l,3 -10213t \
l @2,1 1h x -103fh3 -25 @5,1 22 k @1f,2 -k -11t8nt 25 x -11un13 -s @5,2 f s j g t -13ltzo -7d @9j,1 23 @5,2 -v -13lu6u 24 g @9j,2 -i @9j,2 @5,2 -y \
-15d1qu 28 j g x -13kg0n -23 -13j1nd 25 @5,2 -u @5,1 26 g x -15bnkn -g @9a,1 29 @5,2 -y @5,1 2b s j k t -13n8k4 -8d @16,1 26 @5,2 -w -13n8ra 27 k t \
-15eg44 -n @16,1 2a -15eg46 -10 j k x -13lul3 9 -13kg7t 27 @5,2 -v @5,1 29 k x -15d253 -k -15bnrt 2c @5,2 -z @5,1 2e 2 3 1l 5 1m 7 -ww6bv -19z a -wtdl9 \
78 -wrzf3 3p 7 -wxkwb -8t a -wus5p 7f -wtdzj 3r 1m 7 b @i,1 -9a -yndvv 1t a -ykl59 5c b @l,1 46 -yj6z3 24 7 -yq70r -bw a -ylzpp 7v -ykljj 3z 5 1n 7 \
-wyzgr -d3 a -ww6q5 7l -wusjz 3v 7 -x0e17 -97 -wxlan 7r 1n 7 -yrll7 -6n a -ynea5 81 -ym03z 43 7 -yt05n -9x a -yq7f1 87 -yneof 47 1l h 1m 7 i -10g00b -em \
-1277kb 1v a -124etp 5q i -10bt3j 4e -1230nj 28 7 i -10hekr -c6 -128m4r 1t a -125te5 5x -124f7z 49 1m 7 j -13yf4b -a9 -15r18r 1w a -15mtxp 65 -15lfrj 4f \
7 j -13ztor -ai -15sft7 1w a -15o8i5 6c -15mubz 4i h 1n 7 -12a0p7 -ex a -1277yl 8i -125tsf 4c 7 -12bf9n -ap a -128mj1 8o -1278cv 4g 1n 7 -15tudn -bn a \
-15pn2l 90 -15o8wf 4n 7 -15v8y3 -bl a -15r1n1 97 -15pngv 4r 3 1l l 5 1m m 8 -uzdox -fz -wql8x 26 8 1o -uwkyb 1h -uxzir 1a 1o @1eh,2 11 -wnspf 1u -wp72r \
-l m 8 -v0s9d -4q -wrztd 25 8 -uze37 1l -wqln7 2a 1m m b @u,1 -43 -yhssx 29 b @r,3 1n @r,1 1x @r,1 -o 1o @1f5,2 15 -yf09f 1z -ygemr -q m b @x,1 -54 \
-yj7dd 28 b @x,1 1r -yht77 2e 5 1m s 8 1o t -uv6s4 -60 -utseu 1r t -uwlck -f -uv6za 1s 1o @14k,2 -p -wmeja 1t t -wnswk -i @5,1 1v 8 1o x -utst3 -23 \
@1ak,2 1s @1ak,2 @8,2 -1p u -t2lg9 1s -utt09 1c 1o x -wl0d3 -1y @1a8,2 1u @148,2 x -wmexj -1t p @f,1 1v -wl0k9 1d s 8 1p @1i,2 -80 -uwljq 1t -uxzx2 -g 1p \
@1f,2 12 -wnt3q 1v t -wp7h0 -i @5,1 1w 8 1p x -uv7dj -22 @u,1 1u x -uwlxz -f -uv7kp 1v 1p @16,2 -q -wmf4p 1x x -wnthz -i @5,1 1y 1m s b @2l,3 -7b @2g,1 \
1w @16,2 -l @5,1 1y 1o @172,2 -p -ydm3a 1y t -yf0gk -n @5,1 20 b @2f,3 -22 @16n,2 1x @27,2 @19,2 -1x @5,1 1z 1o x -yc7x3 -n r -yc849 20 @2,1 1f x -ydmhj \
-22 @5,1 22 s b @2i,3 -79 @2d,1 1y @2i,2 -m @5,1 20 1p @1c,2 -t -yf0nq 21 -ygf12 -o b @2f,3 1 @2a,1 1z @2f,2 -k @5,1 21 1p @13,2 -r -ydmop 23 x -yf11z -o \
@5,1 25 l 5 1n m -wtedt -k1 8 -v0snn 3z -ws07n 29 m -wusy9 -3m -wtes3 41 1n m -yklxt -2d b @c,1 49 -yj7rn 2e m -ym0i9 -42 -ykmc3 4c 5 1n s 8 -uzehi -3h \
-wqm1i 2e 8 1q @4a,2 1d -uwm55 1w x -uy0if -f @5,1 1x 1q @1v,2 -u -wntp5 1z x -wp82f -i @5,1 20 s 8 -v0t1y -6y -ws0ly 2e 8 -uzf2x 1i -wqmmx 2k 1n s b \
@13,1 -4f -yhtli 2j b @u,3 1j @p,1 23 -wp82h -m 1q @2m,2 19 -yf195 26 -ygfmh -p s b @x,1 -5f -yj85y 2j b @x,1 1p -yhu6x 2q 1l l h 1m m i -1090cx -ia \
-121mhd 2d i 1o o -107m6q 1t @o5,1 22 -107m6r -t 1o -11ytqr 19 @2,2 m i -10aexd -5j -12311t 2c i -1090r7 1y -1208b7 2i 1m m j -13su1d -4f -15k1ld 2h j \
@mv,1 21 -15inf7 2n m -15lg5t -4x j -13rfv7 4s -15k1zn 2n h 1m s i 1o @kk,2 -65 -104tna 22 t -10680k -q @5,1 23 1o t -11xfkk -q @kk,1 25 @5,2 -u @5,1 26 \
i 1o @ke,2 -21 -103fo9 23 x -104u1j -p @5,1 24 1o @ke,2 -n -11un89 27 x -11w1lj -t @5,1 28 s i 1p @16,2 -7y -10687q 24 -107ml2 -s 1p -11yu52 1c @2,1 1d i \
1p @x,2 8 -104u8p 27 x -1068lz -r @5,1 28 1p @x,2 -s -11w1sp 2a -11xg61 -u 1m s j 1o t -13on4k -5t @k2,1 29 -13on4m -x -15fuom 1j j 1o @jt,2 1o -13lus9 \
2b -13n95l -x -15egpl 1o s j -13q1p2 -4x -15h992 2v j -13onq1 1t -15fva1 34 l h 1n m -124fm9 -jg -121mvn 4j @5,2 -20 -1231g3 4o 1n m -15muq9 -2h @3u,1 4v \
m -15o9ap -2d -15lgk3 52 h 1n s i -10915i -3c -1208pi 2p i 1q -1068m1 1r -107n6h 1h -11yuqh 1f s -121n9y -4i i -1091qx 4m -1209ax 2x 1n s -15inti -4w \
-15h9uh 4v s -15k2dy -20 -15ioex 53 1 2 1r 4 1s 6 7 1t 9 c -17b7yi -16i -179tl7 42 c -17cmiy -37 -17b85n 43 9 c -193u2y -2v -192fpn 47 @5,2 -3c @5,2 a 1t \
-179tsd w -1911cd 2d 1t 9 d -17711q 1y -175mof 23 -178fm7 -14 9 -18y8lr 1i -18zn67 z 7 1t e @13,2 -e2 @13,1 45 c -17e13e -39 -17cmq3 46 e c -1958ne -30 \
-193ua3 4a @5,2 -3e @5,2 a 1t -17b8ct z -192fwt 2c 1t -179u6n 1z -1911qn 2h 6 7 1u 9 c -1av1my -ci -1atn9n 4b @5,2 -3h @5,1 4d 9 c -1cm96y -31 -1ckutn 4g \
c -1cnnre -3n -1cm9e3 4i a 1u -1as8wd 13 -1ckv0t 2g 1u -1aquq7 22 -1ci2a7 2m 7 1u e c -1awg7e -dz -1av1u3 4e @5,2 -3k @5,1 4g e @u,2 -36 @u,1 4j c \
-1cp2bu -3o -1cnnyj 4k a -1cm9l9 s 1u -1as9an 51 -1cjgun",
  "2l 1s f 7 1t g @2s,2 -ib @2s,1 48 c -17ffnu -3c -17e1aj 49 g c -196n7u -34 @2s,1 4c @5,2 -3g -1958uj 4e a -193uh9 o @2u,2 4s -192gb3 2g 7 1t k -17ffnv \
-de -17gu8b x k -1981sb 13 @2,1 x a -19591p 59 -193uvj 4l f 7 1u g c -1axuru -ah -1awgej 4i -1az9cb -3m g -1cp2bv 18 -1cqgwb v @23,2 5k -1ckvf3 4t 7 1u \
-1b0nwr -br -1crvgr 23 a -1cno5p 6t -1cm9zj 4y 4 1v 6 7 1w 9 c -1eevbe -eg -1edgy3 4l @5,2 -3s @5,1 4n 9 c -1g62ve -38 -1g4oi3 4r -1g7hfv -3y a -1g3a4t 5q \
-1g1vyn 4x 7 1w e -1eg9vv -c2 @2,1 u -1g8w0b 17 a -1g4op9 6w -1g3aj3 52 6 7 1x -1hyozv -b5 -1jrb4b 2d a -1jn3t9 78 -1hui33 56 7 @8,1 -df a -1joidp 9v @8,1 \
5i 1v f 7 1w -1ehogb -i2 -1gaakr 27 a -1g639p 74 @x,1 57 7 1w -1ej30r -cs @b,1 26 a -1g7hu5 7c -1g4p3j 5c f 7 -1jspor -cj @x,2 ae -1jn47j 5m 7 -1ju497 -em \
-1jpwy7 aw 1r 4 l 1s 6 m 1t 9 n -175mvk -be -1748i9 25 @5,2 -14 -175n2p 26 9 n -18wufk -k -18vg29 28 -18y901 -17 1t 9 o -1748pe m -172uc3 26 @5,2 -12 @5,2 \
9 o -18vg9e -g -18vggj 28 @5,2 -15 @5,1 2a m 1t e n -1771g0 -8e @13,1 27 -1771g1 -15 e @10,1 1l -18znkh 12 1t e o -175n9u q -1748wj 27 @5,2 -13 @5,1 29 e \
-18wutv -k @2,1 15 6 m 1u 9 -1ao1zl -54 -1apgk1 11 -1cgo41 1p 1u 9 -1ao2dv 1y @2,1 13 @2,1 1w m 1u -1aqv4h -5m -1ci2oh 2s 1u @9,1 22 -1cgoib 2z 1s 6 s 1t \
9 t -172uj8 -6m @19x,1 25 @5,2 -z -172uqe 26 @b,3 -c @6,1 29 t -18vgno -13 @5,1 2a 1t 9 @19j,2 -25 @19j,2 @5,2 @109,2 28 9 x -172v4n -9 @10f,2 @5,2 -12 \
-172vbt 2c s 1t e @10,2 -8s @v,1 28 t -17493o -11 @15,2 e @16,2 -f @6,1 2b -18vgnq -14 1t e @s,2 9 @x,1 2a @5,2 -10 @12,2 @b,3 -d @13,1 2f -172v4p -15 6 s \
1u 9 @q,1 -57 @2,1 16 -1ao2s6 22 1u 9 @e,1 1j @2,1 19 -18vh95 28 s 1u @c,1 -5v @2,1 38 1u @9,1 1p @2,1 3j l 1s f m 1t -178g0h -lb @4u,1 2n 1t g -1771ub 1z \
@2,1 15 -18y9eb 1n m 1t -179ukx -56 -19124x 2m 1t -178ger 23 -18znyr 2u f m -1cjh8x -4l @49,1 53 m -1ckvtd -2w -1ci32r 59 1s f s 1t g @2y,2 -3h @2s,2 \
-175no6 -12 -18wv86 1s 1t g @2j,2 1l @2j,1 2d @23,1 -11 @1s,1 1y s 1t -17728m -5e -18y9sm 31 1t -1749p5 1r @b,1 3b f s @2c,1 -4f -1ao3dl 54 s -1cgowm -2l \
@5,1 5c 4 l 1v 6 m -1e9a8h -gl @1p,1 59 m -1g1wcx -37 -1e9amr 5f 6 @6,2 -1h -1g1wr7 5s m -1huihd -3p @5,1 5z 1v 6 @w,2 -3l @w,2 @5,2 -2x @5,1 5j 6 s \
-1e9b12 -t -1cgpi1 62 -1e9b15 -3k l 1v f @x,2 -fx @13,1 5l m -1g3axd -3e @12,2 f -1huihf -1y @2,1 27 1v f @x,2 2y @r,1 5s @w,2 -36 @5,1 61 -1g1x5l -1b 2 \
1r 1l 1s 1m 7 1t -17i8sr -172 -199gcr 20 a -196nm5 6k @f1,1 4q 7 1t -17jnd7 -bd -19aux7 1y a -19826l 6s -1959fz 4u 1m @es,3 -bh -1cta17 22 a -1cp2q5 72 \
-1cnojz 52 7 -1cuoln -cy a -1cqhal 9y -1cp34f 57 1s 1n 7 -19c9hn -h4 @u,2 9k -196o0f 4y 7 -19do23 -ci -19avbj 9r 1n @o,2 -7w -1crvv3 a6 7 -1cw363 -88 \
-1ctafj af 1l 1v 1m 7 -1gbp57 -bz @dm,2 ae -1g63nz 5h 7 -1gd3pn -e2 -1g8wen am 1m 7 -1jvitn -84 -1jrbin b5 @5,2 -9e -1jsq33 be 1v 1n 7 -1geia3 -dt -1gaaz3 \
av 7 -1gfwuj -8z -1gbpjj b4 1n 7 -1jwxe3 -8t @i,1 bo 7 -1jybyj -9u -1ju4nj bz 1r 1l l 1s 1m m -192gpd -b1 -1912j7 4z m -193v9t -2n -192h3n 55 1m @7g,2 -27 \
-1cjhn7 5f m -1cmadt -33 -1ckw7n 5m @n,2 s @6v,1 -3c -18wvtl 4z s -18zod2 -2b -18yae1 57 1m s -1ci3h2 -1n @5r,1 5l @5,2 -2u @4u,1 5u l 1s 1n m -1959u9 -jy \
@16,1 5b m -196oep -2s -193vo3 5h 1n m -1cnoy9 -2p -1cmas3 5s -1cp3ir -3a @k,2 s -1912xi 2t -18zoyh 5f s -192hhy -2j @5,1 5p 1n -1cji1l -28 -1ckwm1 30 1l \
l 1v 1m m -1g4pht -dt @6m,1 5y -1g4phv -3l -1jn4lv 3l 1v @6a,1 62 @2,1 7l l 1v -1g7imr -ex -1jpxqr 65 -1huja1 71"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block052
