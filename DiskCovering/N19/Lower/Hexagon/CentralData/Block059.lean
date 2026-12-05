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

/-! Deterministic central-range partition subtree with 1387 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block059
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(723 / 800), (3 / 8), (267857142857 / 500000000000)], ![(337 / 320), (1 / 2), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨4347, "1q 2 1i553lft 2jvmu3nk 0 2ez 2gw 1 7 g 0 4nb 4xs 1 d w 2 76epz5rz cre66i9s 0 93z 9vk 1 p 1s 2 vj5iyvt 1lf9rta8 0 pz sg 1 1d 3k 2 1du3gt55 @x,2 \
zvz 13i8 0 1099 13i8 2 73bz3gf7 @r,1 2 74vcjb3l @3,1 1 1f 3k 0 iel jr4 0 10mj @i,2 7ed 7wg 2 3oa3va8r 6dp3394w 2 q5chhih 19xtf1ts 1 2p 74 2 1sziur43 \
36ujjmkg 1 2r 74 2 wvlsc85 @1f,1 1 2t 74 2 7fmym9u9 @13,2 7e3l6f5v @3,2 7h6c24in @16,2 2v 74 1 r 1s 1 1h 3k 1 1j 3k 1 2x 74 0 1w9 1z4 0 irv jr4 0 11d3 \
@1l,2 j55 jr4 1 f w 1 t 1s 1 1l 3k 1 1n 3k 1 v 1s 0 50l 4xs 0 9uj 9vk 0 jif @u,2 3z5 3y8 0 a7t @9,2 k8z jr4 2 7v0p0sm3 @1u,2 1x7stch5 @2c,1 2 y821pkh \
@29,1 2 r83w6l5 @2o,1 2 3tnwwrm3 @2u,2 7rxy539b @f,2 7qekp8kx @3,2 1kanwzl5 @3u,1 2 40l3e3nt @c,2 3z1py8zf @3,2 1zwpc35t @r,2 1mg6qdqh @46,2 1 2 3 4 5 6 \
7 8 9 a b -szspn 1cs c -szt3x 1s @2,1 p b -t17a3 -1s @5,1 1t a b -useu3 -16 d @7,1 1u -ur0nx p @8,2 -1t @5,1 1u e 9 a c -syexr -b @2,1 p c -szti7 2 @2,1 \
p a d @9,1 -1 -upmhr q d @9,1 1 -ur127 q 9 a f -syfc0 -13 -sx0yq w @5,2 -5 -syfj6 x a f -upmw0 -8 -uo8iq y @5,2 -6 -upn36 y 8 9 g @1x,2 -74 @1x,2 @5,2 \
-13 -t17od 1u g @1u,2 -18 @1u,1 1v @5,2 -15 -usf8d 1w e 9 g @1u,2 -b @1u,2 @1y,2 g @1r,2 o @1r,2 @2,1 2 9 g @1o,2 -d @1o,2 @1t,4 y g @1o,2 -9 @1o,2 @1t,4 \
z 7 8 h @3l,3 -7g i @1k,2 @2,1 q @8,2 -1v @5,1 1w a b -wjme3 -18 -wi87x 1w @5,2 -16 @5,1 1x e h a i @3j,1 -a @3l,2 i @1q,1 @3l,3 a j @9,1 0 -wgu1r q \
-wi8m7 1 h @3i,3 -c @3i,7 a f -wgug0 -8 -wfg2q z @5,2 -7 -wgun6 10 8 h @3i,3 -7h @1r,2 @5p,3 @3i,1 1x g @1r,2 -19 @1r,1 1y @21,3 -wjmsd 1z e h g @1o,1 -a \
@2,1 s g @1l,1 p @2,1 s h @3c,3 -b @37,2 -ur1gi -7 g @1f,2 q @1f,2 -wi90i -7 k 6 7 l 9 a c m n -sx1cz -50 -sx1k5 x @5,2 -j @5,2 @b,3 -k @b,6 y c o @7,2 \
-1b @7,2 @n,5 @b,3 -l @b,7 a d @10,3 -1d @d,4 @15,2 y m n -uo8wz -k -uo945 y @5,5 d @1b,6 -sx1d1 -k o -uo8x1 d @2,1 f 9 a p c -svndz -1n @2,1 s c -svns9 \
5 @2,1 s p -sx1yf -w @5,1 x a p -umuxz -6 -umvc9 y p -uo9if -5 @5,2 l 9 g c q @15,1 -3k -syfxh e @5,2 d @5,2 c @3,1 -c @2,1 r g d @c,2 -2 @7,1 f -upnhh d \
@h,2 1 @5,1 s 9 g @1f,2 -18 -sx2cp y @5,2 -4 @5,2 g @1f,2 -8 -uo9wp z @1k,3 @5,2 7 l h a i @37,3 -3r @32,2 @2q,1 -k m @2v,4 i @31,2 -e @2,1 e @2,2 a j \
@f,2 0 @7,2 -wfgh1 e j @7,2 @5,1 t h @30,3 -18 @2v,1 @1g,3 @35,2 z a p -we2hz -6 -we2w9 10 p -wfh2f -7 @5,1 11 l h g i @2k,1 -3s @2m,2 @5,2 @2r,3 g j \
@4,1 -1 -wgv1h t @2,1 1 h @2o,3 -f @2o,6 10 g @13,2 -8 -wfhgp 11 -wfh2h -7 6 7 r @7q,4 s -svo6j -5e -sua0d y @5,2 -j @5,2 @b,3 -k @b,7 c o @7,2 -1c \
-svokt @c,4 @5,2 @b,3 -k @b,7 a d @10,3 -1e @1b,9 -umvqj -k -ulhkd z @5,5 d @10,3 -1d @10,6 z o @i,2 -l -umw4t @n,4 @5,1 10 9 a t c -suaen -2t @2,1 u c \
-suasx 4 @2,1 u @b,3 -x @2,1 t @b,2 5 @b,2 a t d @a,1 -z -ulhyn u d @n,2 -ulicx v t @8,1 -z @5,1 z r @8b,4 @1q,2 -3o @2v,7 @b,3 @36,7 z c u @2i,4 z s \
-sx2qz @n,3 @b,3 -l @b,2 -sx2r1 -j g d @x,3 -h @l,3 @12,3 10 q -umvql -m @2,1 g d u -svo6l -e @o,1 f -uoab1 e 9 g t -svoz3 -1e @2e,1 z @5,2 -3 -svpdd y g \
t -umwj3 -6 @2i,1 10 @5,2 -4 -umwxd 10 7 r @9e,4 @43,2 -3v @4v,7 @b,3 -l @6,1 10 @1j,1 -k i @4s,3 -f @4s,2 @9,2 o @3,1 f @2,2 a j m @5,1 -f @7,2 -we3al f \
j @5,1 0 @5,1 u h a @4a,2 -1e @1s,3 @5,1 -5 @5,2 a t -wcpin -5 -wcpwx 11 @5,2 -6 @5,1 12 r h g i @37,2 -3x @37,2 @2,1 e i @34,1 1 @2,1 u g @19,5 -wfhv1 1 \
h @33,3 -j @33,4 -5 @33,1 11 g t -we433 @16,3 -we435 -6 5 6 v 8 9 w b -t2luj -hj @ms,1 1v @5,2 -14 @5,2 w b -uttej -19 @ms,2 @5,2 @jf,3 e 9 w @mo,1 -a \
-t182n s -usfmn o 9 w f -sztwg g @mj,2 -sztwi -6 w @j4,1 p @2,1 t 8 9 x @16,2 -6e -t2m8t 1w @5,2 -15 @5,1 1x x @16,2 -1c -uttst 1y @1b,3 @5,2 e 9 @18,1 \
-a @18,1 1g 9 -t18gy h -usg0y 1i v 8 h @20,3 -5z @1v,1 @p,3 -17 @5,2 w b -wl0yj -1b @la,2 @5,2 @lf,2 20 e h @y,1 -9 -wjn6n 1h h @20,2 i @20,2 @l0,1 q 8 h \
@1r,3 -5w @1m,1 1z @5,2 -18 @5,1 20 x @x,2 -1d -wl1ct 20 @5,2 -19 @5,1 22 @12,3 -8 @12,3 @20,1 j -wjnky 1j k 6 v l 9 w @ig,2 -48 @ig,2 @5,2 2 @2,1 s w \
@id,2 -2 @fi,1 r @2,1 2 9 w p -sygiv -f @if,3 @5,1 @if,2 z w @fm,2 -9 @fm,2 p -upo2v @fr,3 l 9 x -szuhx -3p @2,1 u x -ur21x p @2,1 u 9 x @z,3 -sygx5 10 \
-sygix -5 x -upo2x q @2,1 w v l h w @1j,1 -30 @2,1 u w @h4,1 r @2,1 u h @1f,3 -e @1a,2 @m,1 -5 w @gy,1 s -wgvmx @q,3 @19,1 -2v -wi9lx 1m h @e,1 h @b,1 1n \
6 v r 9 w c y @br,1 -4m @2,1 g @5,2 d @5,2 c @3,1 @c3,2 t w @9,2 -1 @91,1 t @5,2 2 @96,2 9 w @cc,3 @c7,1 z t -sx3jj @cc,2 10 w @94,2 -7 @c7,2 @cc,4 11 r \
9 x @16,2 -3t @16,2 -syhbh 2 x @10,1 s -upovh w 9 x @x,2 -k @x,1 11 -sx3jl -4 x -uob3l s @2,1 y v r h w @av,2 -33 @2,1 v @az,2 w @as,1 t @2,1 w h @1l,3 \
-j @1g,1 12 -umwj5 -5 w @am,1 v @2,1 x r h @1c,1 -2z -wgwfh 1p h @13,1 f -wfinl 1s 4 5 z 7 8 10 @vp,3 -hp @tt,5 @5,1 1z @b,3 @u4,2 1z @5,4 20 e 10 a 11 \
@vn,1 -9 @2,1 r @vp,2 a @5,3 r 10 @vj,3 -a @vj,1 10 -wgug2 -8 a @3,1 s @2,2 8 10 @va,3 -6t @9q,2 @16,3 @5,2 @b,3 @a6,2 21 @5,4 22 e 10 @16,1 -8 @2,1 1j \
10 g @y,1 i @a4,1 @a6,2 s 7 8 12 a b -yaty3 -66 -y9frx 21 @5,2 -1b @5,1 22 @b,3 @6,2 23 @5,2 -1d @5,1 24 e 12 -y9g67 -8 @2,1 1l 12 -y8202 j @2,1 1m 8 12 \
g @j,2 -6d -yaucd @o,3 -1c @5,2 @b,3 -1d @6,1 25 @5,2 -1e @5,2 @z,3 -6 @z,3 -y9gki k @z,1 1n k z 7 l @3x,3 @rf,1 -4e @rh,2 @5,2 @rm,3 a @5,4 10 @rg,3 -e \
@rb,2 @rg,5 a -we2i1 -7 @9i,1 u l 10 g @9z,1 -2x @a1,2 @rb,2 10 g @d,1 @2,2 u @2,1 v 7 l 12 -y6o11 -24 @2,1 1p 12 -y6omh g @2,1 1r l 12 -y82lh -29 @2,1 \
@b,3 i @2,1 1s z 7 @5o,3 11 @il,1 -4t @2,1 v @5,2 -1 @2,1 w a @3,1 @ix,2 v @jv,4 -j @ik,2 -wcpip -6 a @3,1 x @2,1 w r 10 g @j,1 -32 @8m,2 @2,2 10 g @8e,1 \
d @8g,2 @2,2 7 r 12 -y5aul -26 @2,1 1u 12 -y3x2p e @2,1 1w @b,3 -2d @2,1 1v -y5bn5 f 5 z v 8 10 @h4,3 -gm @6y,3 @5,1 -1a @6y,2 @b,3 -1d @6,1 23 @5,2 -1c \
@5,1 24 e 10 @gb,1 @gd,2 1j @12a,2 k @2,1 1l 8 10 @h1,3 -68 @gw,2 @i8,3 @5,1 23 @b,3 -1f @6,1 25 @hh,4 25 e @w,1 -7 @h6,1 25 v 8 12 w b -yc8ij -4x @6p,3 \
@5,1 @6p,2 26 @b,3 -1f @6,2 @5,4 27 e -yauqn -5 @6w,1 26 8 12 x @d,2 -4y -yc8wt 26 -yc8il -1f x @3,1 q @2,1 s @k,2 24 -yav4y 29 k z v l 10 @6a,1 -2s @2,1 \
1o 10 @ft,1 @fv,2 1p l 10 @g4,1 -25 @2,1 @b,3 j @2,1 1q v l @66,1 -2a -y836x 29 l -y9h5x -j @5,1 2b z v r 10 @57,1 @5b,2 1r 10 @54,1 f @2,1 1v r @dl,1 \
-29 @di,1 29 v r -y6pf1 -g @4x,1 2c @5,2 -i -y6q7l 2f 3 13 5 6 14 8 9 15 b -t40ez -mw @ne,1 1y @5,2 -16 @5,2 15 b -uv7yz -1d @ls,3 @5,1 -17 @5,2 e 9 \
-t2mn3 -8 -utu73 @nj,3 i @nj,2 8 9 16 -t40f1 -5s -t5ezh s 16 -uv7z1 l @2,1 s e @k,1 1t -utule 20 14 8 h @16,3 -4r @mt,2 @5,2 -19 @5,1 22 15 b -wmfiz \
@5m,2 22 -wmfj1 -1a e -wl1r3 1v @5j,1 23 8 h @13,2 -4l @2,1 t @e,1 m @e,2 2q -wl25e 24 k 6 14 l 9 -t192d -2p @kg,1 1j 9 -szv3d h -ur2nd 1l @b,3 -1w \
-usgmd 1k @b,2 i @b,1 1m 14 @l1,3 -29 @4v,1 1l @l,2 j -wia7d 1o l -wjo6d -22 @5,1 26 6 14 r 9 15 @jk,1 -2z @2,1 w @i7,1 @8,3 @je,1 e -syi41 y -uppo1 s r \
9 -szvvx -1y -ur3fx 1o 9 @b,1 g @b,1 1q 14 @iv,3 -2b @5a,1 1q @iv,2 g @5d,1 1t r -wiazx -24 -wgx81 28 5 6 17 8 9 @43,1 -g5 -uwmjh 1d e -uv8rj 2o @40,1 22 \
8 -uy13x -4h @8,2 44 -uv95u 24 17 8 h @i,1 -54 -wnu3h 1f e -wmgbj 2u @3f,1 26 8 -wp8nx -4s @8,2 4c -wmgpu 27 k 6 17 l -utv6t -2q -ush7t 23 @5,2 -a @5,1 \
25 17 @30,2 -s -wjort 28 l -wl2qt -f @5,1 2b 6 17 r @2l,1 -32 -ur48h 26 r -usi0d -9 @5,1 29 17 @2c,2 -r @2c,1 2c r -wjpkd -d -wibsh 2e 13 5 z 14 8 10 \
@5v,3 -hr @5v,1 24 @5h,1 -1c 15 @3,1 o @2,1 s @5m,2 21 @60,1 26 8 10 @9,1 -4v @2,1 1g @b,2 2x @2i,1 28 14 8 12 -ydn31 -59 @2,1 1i e -yc9b3 30 @as,1 2a \
@b,3 -57 @b,4 33 @b,1 2d k z 14 l @5u,1 -2t @5m,1 29 @2r,2 -h @5,1 2b 14 @am,2 -p -y9hrd 2e l -yavqd -l @5,1 2h z 14 @ag,2 -35 @53,1 2c @2r,2 -g @2r,1 2f \
14 r -y83zh -m @ag,1 2h -y83zl -j 5 z 17 8 @4o,1 -fn @4g,2 4h @26,1 2a @8,2 -54 -wmgbm 4k 17 8 -yf1nh -39 -ydnvm 4p @5,2 -32 @5,1 4u k z @4l,3 -d @4g,1 \
2e -wl2qx -i 17 -yavqh 1l -ycaax 1x z @4c,3 -l @1l,1 2h -wib01 -g -y9ik1 1s 2 18 4 5 19 7 8 1a a b -1021i3 -ky -100nbx 26 @5,2 -1f @5,2 @b,3 -1e @6,1 27 \
@5,2 -1g @5,1 28 e -100nq7 -6 -zz9k2 27 8 1a g @d,2 -52 -1021wd @i,4 @5,1 28 @b,3 @6,2 29 @5,2 -1i @5,1 2a @t,2 -5 -100o4i 29 7 8 1b a b -11t923 -52 \
-11ruvx 29 @5,2 -1j @5,1 2b a -11t925 -1g @2,1 r e -11rva7 28 -11qh42 2c 8 1b g @a,1 -5f -11unml r @2,1 u @e,2 33 @e,1 2e k 19 7 l -zxvl1 -2u -zxw6h 2a l \
-zza5h -m @5,1 2c 7 l -11p351 -g -11p3qh 2g l -11qhph -q @5,1 2i 19 7 r -zwiel -37 -zwj75 2d @5,2 -k @5,1 2f 7 r -11p4j1 -c @6,1 2k -11p4j5 -p 5 19 v 8 \
1a w b -103g2j -g5 @2v,2 -103g2l -1i w @3,1 s @2,2 e -1022an 27 @2x,1 2c 8 1a @9,1 -5b @2,1 1k @b,2 32 @b,1 2d v 8 1b @2g,1 -5e @2,1 1l e -11t9un 36 \
-11rvoi 2h 8 @8,1 -5p -11t9uq 4w k 19 v @2i,2 -d -zzaqx 2f l -100opx -o @5,1 2h v -11qhpl -k -11rwa1 1t 19 v r -zxwz1 -m @26,1 2j -zxwz5 -m @28,1 24 4 5 \
1c 7 8 1d -13kgm5 -er @2,1 1n e -13j2u7 36 -13hoo2 2i 8 -13lv6l -5t -13j2ua 4x 7 8 -15bo65 -33 -15aaea 54 8 -15d2ql -3m @5,1 59 k 1c 7 -13hp9l -9 @2,1 1r \
@2,1 29 1c @17,1 1a -13hqnl 4g 5 1c v @x,2 -gj -13kheq 52 @5,2 -3i @5,1 57 v @x,2 -3e -15boyq 5f @5,2 -3t @5,1 5j k 1c -13j3u1 -5 -15abe1 45 @w,1 1i 18 \
13 5 19 14 8 -104un1 -j9 e -103gv3 4q -1022oy 2g @8,2 -5l -103gv6 4v 14 8 -11w271 -3b -11uof6 50 @5,2 -3e @5,1 55 k @r,2 -100oq1 -9 -1023ah 1v -11tauh 1x \
19 -zzbjl 1e -11qj3l 46 5 19 17 8 -10697h -fr -104vfm 4z @5,2 -3b @5,1 54 17 8 -11xgrh -3l @x,1 5a @5,3 -11w2zm 5g k 19 -103hux -5 @z,1 3w -11rxo1 1n 13 \
5 1c 14 8 -13n9r1 -cj @2v,1 5c @5,2 -3p -13lvz6 5i 14 8 -15ehb1 -3p @2v,1 5p @5,2 -41 -15d3j6 5w k @2x,1 0 -15acs1 63 5 1c 17 8 -13oobh -dr @o,1 5o @5,2 \
-3x -13najm 5u 17 8 -15fvvh -42 @o,1 63 -15fvvm -4b k -15bpyh 6f @q,1 6n 1 2 1e 3 4 1f 6 7 1g @1ms,4 1h -sswmr -uw -ssx11 y 1h -sub77 -i @5,2 @b,3 -j \
@b,3 @5,1 @b,3 c o @i,2 -1d @n,7 @b,3 -k @6,1 z @5,2 @s,2 z a d @10,3 -1f @d,3 @15,3 z m 1h -uk46r -k -uk4l1 z @5,2 -j @5,2 d @10,3 @n,2 10 @15,4 10 o 1h \
-ulir7 @n,2 10 -ulir9 -k 9 a 1i c -ssxfb -21 @2,1 w c -ssxtl 3 @2,1 w @b,3 -y @2,1 v @b,5 a 1i -uk4zb -z -uk5dl z @5,2 -3 @5,1 10 1g @1mj,4 @1h,2 -3t \
-sublh @2m,4 @5,2 @b,3 -k @6,1 @1x,4 @5,2 c u @7,2 -1e @n,7 @b,3 -l @i,2 -sub79 @1mj,4 @40,3 @a,4 q @2m,1 f @2,1 g d u @9,1 -f @2,1 g @a,2 9 g 1i @2i,1 \
-1k @2f,1 z 1i -subzr -2 @5,1 10 g @2f,2 -5 @2f,2 1i -uljjr -2 @5,2 7 1g @1mg,4 @4e,2 -3z @3w,2 -uk46t -k m @3,1 g @2,2 i o @19,1 -g @1j,2 @2,2 a j @c,1 \
1 -wbbqt w j @9,1 0 -wcqb9 x h @3x,3 -1l -uiqt5 10 @5,2 -4 @1d,1 11 a 1i -wbcjb -3 @b,1 11 -wbcjd -4 1g h g i @s,1 -2z @2,1 w @5,2 0 @2,1 x g @10,1 @12,4 \
@2f,3 -o @x,2 -uljjt -3 g @u,1 x -wcr3t y 6 7 1j @8n,4 1k -srjnf -6b -srk1p y @5,2 -i @5,1 z @b,3 -j @6,2 @b,5 c o @7,2 -1f @c,7 @b,3 @n,8 a d @10,3 -1h \
@8,1 10 @i,4 10 m -uir7h -j @2,1 h d o -srjnh -h @2,1 h @8,1 g 9 a 1l -srkfz -1r -sq69t z @5,2 -1 -srku9 10 a 1l -uirzz -2 @b,1 10 @5,3 -uise9 11 1j \
@7t,4 1k -ssy7v -3x @1s,3 @5,1 @1f,3 q -ssy7x -k @2,1 i c u @4,1 -g @2,1 h @2,1 g g d @4,1 -1 -uk5rx y @5,2 0 @5,2 9 g @1q,3 @1l,2 @1q,5 g @1l,2 -3 @1l,1 \
12 -uis01 -2 7 1j h a i @2h,1 -32 @2,1 z @5,2 -1 @5,2 a @3,1 0 @5,2 h @2i,3 -u @s,3 -3 @2,1 11 1j h g @1j,1 -25 @2,1 z -wbdbx z h g @d,1 6 @2,1 10 @h,2 \
1f 6 v 1g @1jv,4 @96,1 -9z -svprp g @5,2 f @5,1 h c @3,1 -f @2,1 v w d @4,1 -1 -umxbp v @5,2 2 @5,1 w 9 w @9m,2 -1k -suce1 10 @5,2 -3 @5,1 11 w @9m,2 -6 \
-uljy1 12 @7c,2 1g 9 x @13,2 -2x @2,1 w @w,2 x @x,1 t @2,1 z 9 x @u,2 -o @u,2 -svqk9 -2 x @r,1 u -umy49 10 v 1g h w @k,1 -36 @2,1 x -we4vp w h w @g,1 b \
@2,1 z @8i,1 x 1g h @e,1 -25 @e,1 1v h @r,1 c -we5o9 1x 6 v 1j 9 w c @58,1 -5i @2,1 x @5,2 2 @2,1 y w @5j,2 -2 @5j,2 @2,1 2 9 w 1l -ssz0f -u @5g,1 11 \
@5,2 @5l,2 12 w -uk6kh -4 @2,1 @75,3 x c -sucsd -32 @2,1 y @2,1 2 -ulkcd x 9 x -ssz0h 7 @2,1 11 @k,1 y v 1j h @16,1 -29 @56,1 1z h @a,1 8 -wbe4h 22 1j h \
@o,1 -28 -wcrwd 20 @8,1 9 4 1f z 7 1g 10 a @cv,1 -8k @bq,2 @2,1 y 10 a @bk,1 @2,2 y @2,1 10 @h,2 @c,1 -29 @2,1 1w 10 @9,1 b @2,1 1z 7 1g -y3xv9 -27 \
-y3ynt 2a @5,2 -f @5,1 2d z 7 1j 10 @1q,1 -3q @2,1 21 @6t,2 6 @1k,1 24 @b,3 -2c @2,1 22 @8,1 8 7 1j @6,1 -5 @6,1 2e 1j -y3zgd -d @5,1 2h 1f z v 1g 10 \
@4n,1 -97 @2,1 1x @4x,1 c 1g @5,1 -c @5,1 2c v 1g -y5cfp -d @1i,1 2g @5,2 -g @5,1 2j z v @13,2 -3v @y,1 2d 1j @36,1 -9 @5,1 2g v @19,2 -a @6,1 2l -y3zgh \
-e 3 4 1m 6 7 1n @ei,4 -sq6o5 -e5 @2,1 h @2,1 i c o @4,1 0 @6,2 @a,2 a d @8,3 10 @5,5 9 a 1o -sq7gn -1z -sq7ux z @5,2 1 @5,1 10 a -sq7gp 0 @2,1 11 1n 9 g \
c @n,1 -31 @2,1 z c -srl8l 1 @2,1 10 g @8,1 -1 -uissl 11 9 g @u,2 -z @u,1 11 @t,4 7 1n h a @j,1 -24 @j,1 10 @2,1 12 h @d,1 2 @2,1 25 1n h @9,1 -28 @2,1 \
24 @b,2 3 -uitl5 27 6 7 1p 9 a c -qxm4t -6f @2,1 12 @2,1 0 -sq899 12 9 a -qxmxd -3 @2,1 12 @2,1 14 1p 9 g @d,1 -23 @f,2 @2,1 13 9 @c,1 -2 -sq91t 28 7 1p \
h @a,1 -26 @2,1 29 @9,1 -2 1p @5,1 0 @5,1 2a 1m 6 v 1n 9 w @2s,1 -8o @2,1 11 @1v,1 z 9 w @1w,2 @2,1 13 @1y,1 @3h,3 -sszt1 -24 -uk7d1 22 9 -srm15 4 @b,1 \
25 v @2l,3 -2b @2,1 25 @9,1 5 1n -wbex1 -4 @5,1 2d 6 v 1p 9 @1h,1 -4e @2,1 27 9 @1k,1 -1 @1m,2 @b,3 -27 @1z,3 0 v 1p -uiudp @2e,2 2e @5,2 @j,2 2i 4 1m z \
7 1n @1a,1 -9e @15,1 2a @5,2 -6 @5,1 2e 7 @1g,2 0 @6,1 2i -wbex5 -a z 7 @t,2 -23 @y,4 -3 @y,2 -uiudt 5 1m z v @o,2 -5a @o,3 -8 @2,1 2g z v @g,1 b @2,1 2j \
-wbgi9 2s 1e 3 13 1f 6 14 1g 9 15 -sx4c5 -n6 @2,1 z -uobw5 t 9 15 @f5,1 c @2,1 10 @ed,1 u 1g 9 @e,1 -20 @e,1 1t 9 -sx54p d -uocop 1w @t,2 h @a,1 -2e \
-wfjg5 1v @ev,1 e 1g @5,1 -9 -wfk8p 2b 6 14 1j 9 -svrct -3o @d4,1 1x 9 -sudkx 9 -ull4x 20 @b,3 -23 -umywt 1y @8,1 b @k,2 @ad,1 -f -wcsox 2c 1j -we6gt -7 \
@5,1 2g 1f 6 17 1g -upqgl -8t @1i,1 29 @5,2 -7 -upr95 2c @b,2 -wgy0l -o @1f,1 2e @5,2 -a -wgyt5 2i 6 17 1j -uodh9 -3t -umzpd 2c @5,2 -4 @5,1 2g @b,2 \
@16,1 -l -we79d 2j -wfl1d -8 13 1f z 14 @2d,2 -7g @2i,1 2f @5,2 -d @5,1 2i 14 -y5cft -j -y6r09 26 z @23,3 -1a @ca,1 2j -we6gx -a -y5e0x 28 1f z 17 -wgy0p \
-57 @2,1 27 -y85kp 21 z @16,1 13 @e,1 4r 3 13 1m 6 14 @7y,3 -d1 @7y,1 23 -uk85l 6 1n -ullxh -1 @5,1 2d @e,2 @5o,1 -c @5o,1 2h @7x,3 -wbfpl 2l 6 14 @6a,2 \
-4n @6a,1 2d @5,2 3 -uiv69 2h 14 @5y,1 -8 @2,1 2m 1m 6 17 @10,2 -7b @10,1 @u,2 -un0hx -1 -ulmq1 2k 17 -wcthl -i @2,1 2l 6 17 1p -uk8y5 -23 @u,1 2m -uk8y9 \
2 @6r,1 2e 13 1m z 14 @75,1 -5r @2,1 2i -y411l 2k z @d,1 i @2,1 5t 1m @8,1 -68 -y42mp 69 2 1e 18 4 1f 19 @i1,3 -lb @g9,1 2h 1g -zwjzp -j @5,1 2k -zwjzt \
-8 19 7 @g0,1 q @2,1 25 @2,1 2l @n,2 v @d,1 -5s @2,1 23 -11p649 2e 19 @c,1 y -zwlkx 50 4 1f @9,1 -5i @6,1 62 @5,2 -1o -11p7pd 6q 18 4 1m 19 @1y,1 -9p \
@1q,1 5d @1v,1 c @1v,2 -t @5,1 6e 4 @6,2 3 @21,1 7r -zwn69 -1p 1e 18 13 1f 19 -zxyk9 -ji @y,1 4q @13,1 17 1f -11qkop -1a @13,1 6j 13 -13hs8x -1a @2,1 5g \
@k,2 1m -zwn61 -2y @u,1 7f @u,1 -15 -11p9ap 7d"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block059
