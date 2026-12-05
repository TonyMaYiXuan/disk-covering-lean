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

/-! Deterministic central-range partition subtree with 1896 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block028
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (3 / 8), (267857142857 / 500000000000)], ![(723 / 800), (1 / 2), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨5865, String.intercalate " " [
  "1n 0 21p 2gw 1 7 g 0 3wr 4xs 1 d w 2 76epz5rz cre66i9s 0 1iz 1z4 1 p 1s 2 vj5iyvt 1lf9rta8 2 73bz3gf7 @c,1 2 3oa3va8r 6dp3394w 2 q5chhih 19xtf1ts 0 \
fgd jr4 2 7fmym9u9 @o,2 f33 jr4 1 1d 3k 1 1f 3k 1 r 1s 0 805 9vk 0 38l 3y8 0 ftn @o,2 wvlsc85 @13,1 0 vtx 13i8 2 7h6c24in @u,2 w77 13i8 1 2p 74 1 2r 74 0 \
wkh @f,2 7e3l6f5v @f,1 1 2t 74 1 2v 74 1 1h 3k 1 1j 3k 1 f w 1 t 1s 1 v 1s 1 1l 3k 1 1n 3k 0 ut zk 0 8df 9vk 0 gk7 jr4 2 1du3gt55 2jvmu3nk 0 gxh @6,2 \
74vcjb3l @1o,2 wxr 13i8 0 6nt 7wg 0 xob @1l,2 1sziur43 36ujjmkg 0 y1l @6,2 3qz0e0xf @39,1 1 2x 74 1 2z 74 1 31 74 0 8qp 9vk 0 har jr4 0 yev @x,2 ys5 @3,2 \
ho1 @9,2 zip @6,2 713 7wg 0 1 2 3 4 5 6 7 -gpbtp tb -gny1u 2m 7 -gqqe5 -15 -gpcma 2o 6 7 -igjdp -1w 8 -if5lr 2q -if602 1d 7 -ihxy5 -2m -igk6a 2r 9 5 6 a \
-gmkh1 -19 -gml2h 1b a -gnz1h 9 @5,1 1c 6 a -ids11 -f b -idsmh 1c @2,1 1a a -if6lh -13 @5,1 1e 5 6 c -gl7al -2s d -gl835 1a @2,1 1b c -gmlv1 -10 @8,2 1b \
@2,2 6 c b -iceul -1n @2,1 1b b -icfn5 1 e -ib12p 1c @5,1 t c b -idtf1 -1w @2,1 @e,3 3 f @3,1 @e,3 4 5 g @2o,2 -cj -gqr6q 2p 7 -gs4yl -17 @5,1 2r g 7 \
-ijcil -21 -ihyqq 2t @5,2 -1a @5,1 2u 9 5 g -gpdm1 -17 @2,1 1l g a -igl5x v -if76x 1e @5,2 8 -iglrd 1f 5 g c -go0fh -2s -gmmnl 1c @5,2 b -go181 1d g c b \
-if7zh -g @2,1 1b b -idu7l 3 @2,1 1c @b,3 -13 @b,3 -if8s1 5 @2,1 1c 3 4 h 6 7 -k7qxp -dh 8 -k6d5r 2u -k6dk2 1e 7 -k95i5 -2r 8 -k7rq7 2v @8,1 1f 6 7 i \
@i,1 -3e e -lyyhp 17 @2,1 q 8 -lxkpr 10 i @g,1 1h -lxl42 1a 7 i @r,1 -48 -m0d25 17 8 -lyza7 1s @e,2 1i @e,2 9 h 6 a j -k4zl1 -3x @2,1 1a j -k506h 5 e \
-k3lm1 1b @5,1 s a j -k6e5h -1y @2,1 @e,4 @2,1 1b 6 a i @o,1 -1p e -lw751 1b @2,1 r i e k -k3llz -m -k3m09 r @j,1 2 e k -lut5z j -lutk9 r k -lw7qf 2 @5,2 \
a i @13,1 -2t f -lxlph 1b @2,1 t i f @o,1 -m @2,1 t f @l,2 j -lw84p s @5,2 1 @5,2 h 6 c j e -k3mel -5q @2,1 t e l @4,1 j @2,1 p @5,2 4 @2,1 o j e m \
-k28mn -1e -k290x p m -k3n73 4 @5,2 @b,3 -5 @6,1 q @b,2 3 @5,2 c j f -k50z1 -2p @2,1 t f @15,4 o @8,1 5 j f @m,2 -q -k3nld @r,3 4 @5,2 @b,3 -6 @b,4 3 \
@5,1 r 6 c i e n @w,1 -3a o @24,2 @2,1 @8,3 -a @6,2 @a,2 f e q o r -lutyj -j -ltfsd r -lutyl -c @8,3 a @8,2 @5,2 -c -luuct r q p @f,1 -12 @2,1 f p @h,3 \
@c,1 s @5,2 -d @h,2 i @30,3 -2k n @2w,2 @33,4 -n @8,2 r @3h,4 q -ltg6n -v @2,1 q q -ltgkx 1 @2,1 q m q -luur3 -n @2,1 p @b,2 2 @b,2 c i f @2i,2 -3k @2h,2 \
n @3p,2 @2,1 p f q s @1y,1 -5 @20,2 @5,2 a @5,2 q -lw8j1 -b t @3,1 p @2,1 f i @40,3 -1t n @3w,2 @43,4 -n @7,2 f @1o,3 -6 @2,1 q q -luv5d 2 @2,1 q m @8,1 \
-o @8,2 s @8,2 4 h g 7 -kak2l -f1 8 -k96an 2x -k7s4i 1g @8,2 -2v @8,2 2y -k96oy 1i g 7 i @a,1 -3m -m1rml 17 8 -m0dun 1u i @l,1 1i -lyzoi 1a 7 @b,1 -4b \
@b,2 32 -m0e8y 1k 9 h g a -k7spx -2n j -k6eqx 1h @2,1 1b @8,2 -16 j -k7tbd 1h @2,1 1c g a i @a,1 -1u -lz09x 1b i u @j,1 8 @2,1 t u -lxmax j @2,1 t @h,3 \
-22 @h,3 @r,1 8 v @c,1 1d -lz0vd u h g c j -k6fjh -50 u @4d,1 1d @8e,2 j u -k51rl -p @2,1 u u m -k51rj j @3s,2 @5,2 3 -k525t s @q,3 -2s @2,1 1c j v @l,1 \
6 -k6gc1 u v @n,3 @i,1 r @8,1 4 g c i u @5p,2 @9o,2 p @5u,5 u @5j,2 -5 @5i,2 @5,2 5 @5,2 i @1l,3 -1e @1l,1 s @1l,4 r u m -lw9bj -7 @56,2 @5,2 2 -lw9pt t \
c i v @1v,1 -2x @2,1 v v q -lxn3h j @2,1 p @2,1 5 i @20,3 -o @2i,2 @2n,5 v @x,2 -8 @x,2 @12,5 2 w 4 5 x 7 -gtjj1 -j8 -gs5r6 2t @5,2 -19 @5,1 2u x 7 \
-ikr31 -26 -ijdb6 2x @5,2 -1d -ikrvm 2y 9 5 x -gqs6h -15 -gs6qx 1o x a -ihzqd s @j1,1 1g @5,2 8 -ii0bt 1h 5 x c -gpezx -2t @j1,1 1e c -gqtkd c -gpfsh 1f \
x c -igmjx -k @is,2 1g @is,2 @8,2 -13 -ignch 1i 4 5 y -guy3m -b0 -gwco2 1m y 7 -im5nh m @1l,1 30 7 -ink7x -1e -im6g2 32 9 5 -gtlbd -14 y -ijeax 2g -iksvd \
1q 5 y @1c,2 -1a -gqucx 1h -gs84x b y c -ii14d t -ii1wx 1j c -ijfot 9 @5,1 1k w 4 h x 7 -kbyn1 -d8 8 -kakv3 31 @9d,2 @8,2 -2z -kbzfm 32 x 7 -m3671 -2a 8 \
-m1sf3 35 @94,1 1l 7 -m4krh -36 @8,2 37 -m1ste 1l 9 h x a -k97ad -2m @8a,1 1i @5,2 5 -k97vt 1k x a -m0eud -n @8m,2 1l @8j,1 1d @8,2 -1a i @f,1 1m -m0fft \
1d h x c j -k7u3x -46 @2,1 1c j @7q,1 6 z @3,1 1e @2,1 v @e,3 -22 @2,1 1d j -k7uwh 7 @2,1 1e x c i @a,1 -1y z @6n,1 1e -lz1nx v i z m -k6gbz @6p,2 t @u,1 \
3 z m -lxnvz j @6h,1 u @5,2 2 -lxoa9 u @t,3 -30 @q,1 1e i 10 @l,1 9 @16,1 w 10 -lxnw1 j -lz2gh w 4 h y 7 -kdd7h -eb @3l,1 34 7 -kerrx -1j -kde02 37 y \
@3i,2 -2h 8 -m36zj 39 @3i,1 1n 7 -m5zbx -3a -m4lk2 3b 9 h y a -kalut -z -kamg9 1l a -kc0f9 5 @5,1 1m y a -m1tet -r @3c,1 1n a -m37z9 3 -m1u09 1o h y c \
-k98od -2u @30,2 1l @2,1 1f c -kan8t -17 -k99gx 1m y c i @f,1 -o -m0g8d 1e i @f,1 9 @26,1 1g c @8,1 -1b i @i,1 1p -m0h0x 1g 1 11 3 4 12 6 7 13 e 14 \
-lyyhn -le -lyyvx 1j @5,2 -t @5,2 e 14 -nq61n -11 -nq6fx 1k @5,2 -u @5,2 8 13 @qh,1 -g -nos9r 1a 13 e @q4,1 8 @2,1 s e -noso2 k @2,1 r 7 13 f @qo,1 -57 \
@2,1 q f 14 -nrkm3 i @u,1 1l @5,2 -v -nrl0d 1l 8 13 @r2,1 -g -nq6u7 @z,2 @w,1 a f @u,1 1b @2,1 s 6 7 15 @1r,3 -5q @s,3 @5,1 -v @5,2 e 14 -phdln -12 \
-phdzx 1m 14 -pis63 -w @5,2 8 15 e @21,1 -f @2,1 r e -pfztr k @2,1 r 15 e 16 -noso0 -h -nneaq t @5,2 -1 -nosv6 s e 16 -pg080 -7 -peluq t @5,2 -2 -pg0f6 t \
7 15 @2f,3 -68 @1i,1 1m @5,2 -w @2f,1 1n f @1i,2 -14 @1i,1 1n @5,2 -x -piskd 1o 8 15 @2o,1 -f f -phee7 1b @2,1 r 15 @2r,2 -g @2r,2 f @19,2 k @19,1 u \
@1e,4 u 9 12 6 a 13 e 17 @tg,1 -5l @2,1 o @5,2 4 @5,2 e 18 -nnep1 -3 @2,1 o @5,2 3 @2,1 p 13 @tq,3 -1a @tl,1 @t0,4 @tq,2 e k -nm0pz -6 18 -nm149 s @2,1 p \
k -nnfaf -p @7,2 a 13 f 17 @u1,1 -2x @2,1 o @2,1 4 f 18 -not9h k @2,1 p @5,2 4 @2,1 o 13 @ub,3 -19 @ub,7 f @13,2 -7 -nnfop s @5,2 1 @5,2 6 a 15 e 19 o \
@26,1 -3e @2,1 e o 1a -nneoz b -nnew5 t @8,1 -f 19 @3,1 -b p @2m,2 @g,2 e 1b o 1a -pem8z -h -pemg5 t @5,2 -f @5,2 @b,3 -i @6,1 u @5,2 -g @5,2 1b p -pem91 \
-15 @2,1 e p @c,2 b @c,2 @8,1 -g 15 e k 19 @3g,1 -1n @2,1 p 19 @3b,1 4 @3i,4 -q @8,2 t @2,1 q e k 1b -pd89z -w @2,1 p 1b -pd8o9 4 @2,1 q k 1b -pemuf -r \
@2,1 q @b,5 a 15 f 19 @3t,1 -3t @40,2 @5,2 @40,2 p f 1b s @1q,1 -4 -pg0th e @5,2 b @5,2 1b @3,1 -b @2,1 q 15 @46,3 -19 @41,1 t @5,2 0 @5,2 f k @1f,1 -7 \
1b -pen8p u @2,1 q @8,2 -r @7,2 12 6 c @78,3 @w9,3 -5w @w9,1 @vs,6 @b,3 -g @wk,4 @b,2 s 17 @wf,3 -13 @wf,6 s @b,3 -i @6,1 t @5,2 -e @b,2 e 18 o r -nm1ij \
-1a -nkncd s @5,2 -e -nm1wt t @b,3 -h @b,7 18 p @7,2 -14 @7,1 @c,6 @b,3 -h @b,7 13 e m 17 @xi,1 -2m @xk,2 17 @x9,2 o @xa,2 @2,1 f m 17 @vp,1 -13 @vz,2 \
@e,3 p @e,4 e m 18 o -nknqn -1b @2,1 f @5,2 c @2,1 @2h,3 -nko4x -c @2,1 e @5,2 c @2,1 f m 18 -nm2b3 -14 @2,1 q 18 p @a,1 2 @c,2 @5,2 @h,3 c @ah,3 @3v,3 \
-45 @40,7 @6,3 -h @b,4 @40,2 t 17 @yu,2 -13 @2,1 e t r -lw8iz b @4h,3 @5,1 @h,3 f 18 @3e,3 -1c @3e,2 @3j,5 @b,3 -i @b,4 -f @5,1 u 18 t r -nng2z -15 @7,2 \
@5,2 @c,2 t @b,3 @n,2 @b,5 u 13 @43,4 -2n @43,3 @uo,1 3 @102,3 @b,2 -p @b,7 @3o,4 -w @3o,3 -nm2pd 2 s @3j,1 r @5,1 @42,8 @9,1 3 @2,1 q 6 c @d5,4 @2c,2 \
-46 @6y,1 @2s,6 @b,3 -i @b,1 u @2s,4 t 19 @6y,3 @2s,2 @n,6 @b,3 @2s,4 @3f,4 @dt,3 r -pd92j -1b -pbuwd t @5,2 -f -pd9gt u @b,3 -i @b,1 u @5,2 -g @b,2 1b p \
@7,2 -15 @7,1 @n,6 @b,3 -i @6,2 @b,5 15 e m 19 @7m,2 -2n @7r,7 19 o 1c -nko4w -c -nkoc1 e @3p,1 1 @8,3 c @8,1 f @5,2 0 @5,2 m 19 p @p,1 -1k @3z,1 f @5,2 \
b @5,2 19 @81,2 @8n,2 @86,6 e m 1b o -pbvan -1b @2,1 e @5,2 d @2,1 f 1b o 1c -pbvow -d -pbvw1 f @5,2 0 @5,2 @b,3 -2 @b,7 m 1b p @s,1 -1m -pd9v3 f @5,2 c \
@5,2 1b p -pbvox -c @2,1 f @5,2 d @5,2 c @g2,3 @8d,3 -4b @8d,7 @8o,b 19 @8o,a u @b,3 -j @b,7 @h2,3 @4t,2 -1c @4y,7 @b,3 -j @6,1 v @5w,4 v 1b t r -penmz \
-16 @n,3 @5,1 @c,3 @b,3 @n,4 @b,4 15 @50,3 @4s,1 -2o @2,1 r 19 @9a,2 @8z,2 f @5,2 c @9f,3 @h,2 -15 @9f,2 19 @9f,3 s @46,3 @3y,1 -y @2,1 r 1b s @3t,1 3 \
-pda9d g @5,2 c @5,1 @h,4 -16 @h,3 @9,1 @g,2 s 4 12 g 7 13 -m1rml -ga u -nrkm5 18 -nsz6l q 8 13 -m0dun 17 -nrlen 1a 13 -lyzoi b -nq78i 1b @k,3 -4k @h,1 \
18 8 @e,1 20 13 -m0e8y 1m -nrlsy 1b g 7 15 u @sd,2 -56 @sd,2 14 -nsz6j -x @5,1 1o u @sd,2 -15 @sd,2 14 -pk6qj -y @5,1 1p 8 15 @y,1 -e -pisyn 1b 15 u \
@1d,1 c @2,1 s u -phesi k @2,1 @tn,3 v @1j,1 -5l @2,1 r v @u,2 i @u,2 -pk6ql -y @w,3 1c @w,1 1c 15 @1u,1 d -pitcy 1c 9 12 g a 13 u @rg,1 -3z -lz09x t u \
@na,1 j -nq7tx t 13 u k -lxmav -k @r7,1 t @5,2 0 -lxmp5 t u k -notuv -8 @n6,3 @5,1 0 -nou95 u a 13 @w,1 -30 @t,1 1c 13 @1ct,2 a @1ct,2 v @i,2 k @i,2 \
-nq8fd 0 g a 15 u @os,2 -2r @os,2 @p,1 4 u @oj,2 l @2,1 p @5,2 4 @5,2 15 @1i,3 -18 @1i,1 @5,3 -1 @10,1 v u k -pg1ev -9 @og,1 v @5,2 -1 -pg1t5 v a 15 v \
@13,1 -36 @2,1 u v -phfdx k @2,1 u 15 @1u,3 -j @u,2 @z,5 @u,3 -9 @u,2 @z,5 12 g c 13 u 17 1d @k8,1 -5z @1j4,2 @5,2 b @5,2 17 @1jh,2 1e @3,1 @1dy,2 f u 18 \
1d @al,2 -k -nngh9 u -nng31 -f @8,3 b @8,2 @ay,3 @5,2 18 1e @f,1 -15 @2,1 f @5,2 b @5,2 13 @1eh,3 -1s @jj,2 @1jo,2 r @8,2 -p @8,2 t @8,2 u @jd,3 -y @jd,6 \
r m -nngvj -p @8,2 t @8,2 c 13 v 17 -lxn3h -3t @2,1 q @5,2 5 @1f7,2 v 18 -nounh -5 @2,1 q @5,2 5 @5,2 13 @1f5,3 -1d @1f5,6 u v @19,2 -9 -nnh9t @5,3 1 \
@5,1 u g c @65,3 @34,3 -3m @34,7 @b,3 -j @b,6 v 19 1e @7,2 -16 @3z,4 @8,3 @3z,2 v @8,1 -g u 1b 1d @dw,3 -peo19 @dw,3 -f @5,1 @15,3 @b,6 -g @5,2 1b 1e \
@eu,3 @c,7 @b,3 -k @6,1 w @b,5 15 u @eu,7 @4f,5 19 @32,1 -q @2,1 @b,5 s u @e7,3 -z @e7,4 4 @e7,2 m 1b -peofj -s @2,1 @b,6 c 15 v 19 1f @2t,1 -40 @4q,1 g \
@5,2 b @5,1 f 19 @3,1 -b @50,2 v 1b 1f -penn1 -4 -pg27h g @5,2 b @5,1 f 1b @3,1 -b @2,1 r 15 @51,3 -1d @56,4 0 @5,2 v m @1l,1 -8 -peott w @5,2 0 @5,2 3 4 \
1g 6 7 1h @191,3 -gz -phdzx 1o @f1,2 -y @5,2 e 14 -r8l5n -14 -r8ljx 1p 14 -r9zq3 -z @5,2 8 1h e 1i -pfztr -e @2,1 o @5,2 3 @5,2 e 1j -r77dr -3 @2,1 p \
@5,2 2 @5,2 1h @19d,3 -14 @19d,6 u e 16 -r77s0 -8 -r5teq v @5,2 -3 -r77z6 u 7 1h @19d,3 -6i @1z,5 @g1,2 f @1u,2 -15 @1u,1 1q @5,2 -10 -ra04d 1q 8 1h \
@19m,2 -d @19m,2 f -r8ly7 l @2,1 s 1h @19m,3 -f @19m,4 -3 @5,1 v f @1i,2 -9 @1i,1 @1n,5 w 6 7 1k @3c,3 -6y @1d,5 @5,2 e 14 -szspn -15 1l @7,1 1r -szt3x o \
14 -t17a3 -1p @5,1 1r 8 1k e 1m @38,1 -d @3a,2 1m @1q,1 2 @2,1 p e 1l @9,1 -2 -syexr p 1l @b,2 -szti7 p 1k @3f,3 -13 @3f,4 -4 @1s,2 e 16 -syfc0 -8 -sx0yq \
w @5,2 -5 -syfj6 w 7 1k @3f,3 -6s @3f,6 1r f @1u,2 -16 @1u,1 1s @5,2 -12 -t17od 1t 8 1k f @1u,2 -d @1u,2 @2,1 3 f @1r,2 m @1r,2 @2,1 3 1k @3l,3 -e @1o,2 \
@1t,5 f @1o,2 -9 @1o,1 x @1t,4 x 9 1g 6 a @6x,3 @1a8,3 -5s @1a8,7 @1aj,b 1i @1ae,3 -16 @7,1 v @1bb,4 v @b,3 -j @n,6 v e 1j o 1a -r5tsz -1c -r5u05 v @5,2 \
-h @5,2 @b,3 -j @b,7 1j p @7,2 -17 @c,6 w @b,3 -k @b,7 1h e k 1i -pd89z -2j @2,1 q 1i @1b8,3 r k 1i -pemuf -s @1bj,2 @b,5 e k 1j -r4ftz -x @2,1 q 1j \
-r4g89 4 @2,1 r k 1j -r5uef -t @2,1 r @b,5 a 1h f 1i @1bq,2 -3z @mx,1 f s @1dv,4 v @8,1 -h 1i @1by,2 t @nb,2 @g,2 f 1j s @2v,5 -r78dh -h @8,3 b @2g,2 \
@8,2 1j t @4,1 -c @2,1 f @5,2 b @2,1 e 1h @1cj,3 -1m 1i @1cj,3 r @8,2 -s @o3,2 f k @26,1 -8 1j -r5usp w @2,1 r @8,2 -u @7,2 6 a @9i,3 @4p,3 -3k @42,7 \
@b,3 @4d,2 w @5,2 -i @5,2 1m @4p,3 -18 @c,7 @50,5 @b,3 @y,3 e 1l @6b,5 @o,6 o 1a -sx1cz -k -sx1k5 x @5,2 -j @5,2 1l @10,3 -19 @n,6 x p @i,2 -l @n,4 -i \
@5,2 1k e k 1m @5m,1 -2k @2,1 r 1m @5d,3 s k 1m @38,2 @5o,2 @b,5 e k 1l @l,1 -y -svndz r 1l @a,1 5 -svns9 s k 1l @l,1 -v -sx1yf @b,6 a @bi,3 @5g,3 -45 \
@5g,3 -i @8,3 c @8,4 1m @5o,9 f f 1l @6h,5 x @t,4 @2m,1 c @2m,2 -syfxh -j 1l @t,4 e t @9,1 d @2,1 e 1k @63,3 -1m 1m @63,9 f k @2c,1 -7 -sx2cp x @5,2 -4 \
@5,1 y 1g 6 c @cq,4 @134,2 -64 @195,7 @19g,5 @13k,6 1i @195,3 -17 @147,4 @c,3 @19g,8 @b,3 @cq,3 r -r4gmj -1c -r32gd v @5,2 -g -r4h0t v @b,3 -i @b,4 -h \
@b,1 w 1j p @7,2 -18 @i,2 @c,5 @b,3 -j @6,2 @b,4 v 1h e m 1i @192,2 -2o @192,2 @5,2 c @5,2 1i @18w,3 -c @18w,6 g @b,3 -3 @6,2 @5,2 -1 @5,2 m 1i @192,2 \
-1n @197,7 1i @197,4 g @5,2 c @5,2 e m 1j o -r32un -1d @2,1 f @5,2 d @5,2 1j o 1c -r338w -c -r33g1 g @5,2 -1 @5,2 o -r338x -2 @2,1 f m 1j p @m,1 -19 \
-r4hf3 f @5,2 @t,4 p @g,1 -b @i,2 @5,2 d @5,2 c @ek,4 @4q,2 -4i @192,7 @19d,b 1i @192,3 @5t,2 @192,6 @19d,a w @f8,3 @4q,2 -1e @4v,6 w @b,3 @56,5 -i @5,1 \
x 1j t r -r5v6z -19 @c,3 @5,1 @n,3 @b,3 -k @i,2 @b,5 1h f m 1i @4m,1 -2p @2,1 s 1i @19v,3 @1dq,2 @5,2 @1dv,3 @h,3 -18 @h,3 @vd,4 @46,3 @43,1 -z @2,1 t 1j \
s @3t,1 3 @2,1 g @3z,2 @e,3 -u @2,1 s 1j -r4htd 4 @2,1 t 6 c @gh,4 @2i,2 -4f @8g,1 @2y,6 @b,3 -j @b,4 @2y,3 1m @8g,3 -1a @3l,7 @8r,5 x @n,5 @gh,3 @8,2 \
-1d @10,7 o r -svo6j -j -sua0d x @5,2 -i @5,2 1l @10,3 -1b @10,7 p @i,2 -k -svokt y @s,3 @5,2 1k e m 1m @8a,2 -2r @2,1 g @8f,5 1m @84,2 -c @3m,2 @5,2 \
@7m,2 g m 1m @3n,1 -1a @h,1 s 1m @7y,2 4 @7y,2 @2,1 e e m 1l @d,1 -y -suaen t 1l @r,2 @4i,3 -suasx @e,4 -w @e,3 @s,2 @b,1 u c @gz,4 @2e,2 -4b @2j,7 @b,3 \
@6s,4 @4h,5 t @4h,4 @74,3 @c,3 @b,3 @7f,5 @b,2 y @hh,3 @d,2 -1f @10,6 y s @3p,2 -l @3u,7 1l @10,3 @4h,2 y @10,2 @5m,2 y t @4h,6 -sx2qz @4h,4 f @3u,3 -2r \
@7x,2 1m @3t,3 t @b,3 -v @b,3 @7u,4 f m 1l @8k,2 -svoz3 @3o,6 m @8,1 -w 1l @i,1 y -svpdd t 4 1g g 7 1h @1hp,3 -hq @10p,2 @1hp,5 u @xa,2 -16 @10p,2 14 \
-rbeaj @xf,2 1s 8 1h -pisyn -d -ra0in 1c 1h @1hv,2 e @2,1 s u 16 -r8mcg l @ws,2 -r8mci -3 7 1h @1hy,3 -5u @13,1 1r @5,2 -z -pk74t 1q v @13,2 -18 @13,2 \
@5,2 -11 -rbeot 1t @18,5 1d 1h -pitcy f -ra0wy 1e g 7 1k @1x,3 -5k @p,5 @5,2 u 14 -t2luj -18 @z7,1 1u @5,2 -13 @5,2 8 1k u @z3,1 -c @11,1 s u @z4,1 m \
-t182n s 1k @29,3 -d @29,4 u 16 -sztwg m @yy,1 y -sztwi -5 7 1k @26,3 -63 @1c,1 1t @5,2 -12 @26,1 1u v @1c,2 -1a @1h,5 -t2m8t 1v 8 1k @1e,1 -b @1b,1 1e \
1k v @16,1 g @2i,1 t -t18gy n 9 1g g a 1h u @vp,2 -43 @vo,2 @5,2 @1j4,3 u 1j @oq,1 -3 @2,1 q @5,2 3 @5,2 1h @1j4,3 -18 @1j4,7 u k -r78yv -8 @ov,2 @5,2 -2 \
-r79d5 w a 1h v 1i -phfdx -3b @2,1 q @2,1 4 v 1j -r8mxx l @2,1 q @2,1 4 1h @10,3 -h @10,1 w @5,2 -2 @5,2 v @10,2 -9 @10,1 x @5,2 -3 @5,2 g a 1k u 1m \
@1z,1 -3r @21,2 @5,2 @26,2 r u 1l @2h,2 @r4,1 r @5,2 2 @5,2 1k @26,3 -17 @26,4 @11,2 y u k -sygiv -9 @r1,2 @5,2 @r6,3 a 1k v 1m @25,1 -3h @29,4 v -szuhx \
n @2,1 u 1k @23,3 -g @23,6 y v @12,3 -sygx5 y -sygix -4 1g g c @4t,3 @1gk,3 -59 @1g8,6 w @b,3 -k @lk,2 @5,2 -h @b,2 1i @1gk,3 -18 @1gk,6 w @b,3 -l @6,1 x \
@n,5 u 1j 1d @cu,2 @dm,4 @dz,2 -r5vl9 x @b,3 @ea,2 @m0,4 @b,2 1j 1e @mc,3 @7,1 @c,6 @b,3 -l @6,2 -r5v71 -h 1h u @ls,3 -1t @ls,7 m 1i -peofj -t @2,1 @b,5 \
t u @lp,3 -10 @lp,7 m -r5vzj -u @8,2 x @8,2 c @7b,3 @1he,2 -47 @1he,2 @5,2 c @1ho,2 1i @3,1 -c @1hj,2 v 1j 1f @1w,1 -3 @2,1 f @5,2 c @2,1 g 1j -r79rh -c \
@2,1 r 1h @1hp,3 -1d -peott x @5,2 -1 @5,2 v @1l,2 -8 -r5wdt x @5,2 -1 @5,2 g c @7t,3 @3v,3 -3u @h5,4 @46,6 -l @b,6 y 1m @3v,3 -1b @7,2 @1s,1 -i 1e @1x,4 \
u 1l @r,3 @ip,3 @i7,3 @k,2 1d @i2,2 @iu,2 z -sx2r1 -j 1l @r,2 -d @2t,2 1e @9,1 d @2,1 g 1k u m @46,1 -1t @i1,2 @3y,2 u @2g,2 -w @ho,2 @hv,3 -7 @hs,1 y m \
-sx3jj -2 @5,2 c @98,3 @3s,2 -3l @1v,2 @1z,2 1m @3s,1 3 @2,1 t v 1l @4a,2 @1c,1 t 1l @9,1 2 -syhbh t 1k @3u,3 -1d @3p,1 y @5,2 -2 @5,1 z v @19,2 -8 @19,1 \
z @5,2 -3 -sx3xt 10 11 w 4 12 x 7 13 -m3671 -mg -nudr1 18 8 -nszz3 21 -nrlsy 1n 7 -nvsbh -3d @8,2 3c -nt0de 1o x 7 15 @i,1 -43 z -pllb1 19 @2,1 r 8 \
-pk7j3 1e @20j,2 1q @20j,2 7 15 @r,1 -4x -pmzvh 19 @e,2 28 -pk7xe 1r 9 12 x a 13 -m0eud -2o -nrmed 1d 13 -lz0vd b z -nq8fd 1e @2,1 u @e,3 -28 @e,3 -m0fft \
c -nrmzt 1e x a 15 @a,1 -21 -pityd 1e 15 @o,2 d @o,2 z -phfzd l @2,1 v @h,3 -2c @h,3 @r,1 d -piujt 1g 12 x c 13 @34b,2 -4a @34b,2 z @1vq,2 k @1qq,2 \
-nq97x 5 13 @34b,3 -n @34b,6 v z m -novfz -a @1qm,3 @5,1 1 -novu9 v c 13 @z,1 -35 10 @u,1 1g @2,1 w 13 @34k,2 -n -lz2gh x 10 @l,2 k @l,1 w -novg1 1 x c \
15 z @1sb,2 -2y @2,1 r @5,2 4 @5,2 z @1s5,2 -5 @am,2 @5,2 5 @1sa,3 @1o,3 @1sa,2 w @5,2 0 @13,2 z m -pg2zz -9 @1sa,3 @5,1 0 -pg3e9 @1b,3 @1x,2 -3c @1x,2 \
10 -phgrx m @2,1 w @b,2 @u,2 -l @1x,3 0 10 @r,2 n @r,2 -pg301 0 4 12 y @6l,2 -fm 8 -nuejj 3e @6l,1 1p 7 -nx6vx -3i 8 -nvt3z 3g -nuexu 1r y 7 @69,1 -4c 8 \
-plm3j 3j @69,1 1s 7 -poefx -3q 8 -pn0nz 3l -plmhu 1u 9 12 y a -nt0yt -2n @60,2 1q @60,2 @8,2 -1e -nt1k9 1r y a -pk8it -r @5l,2 1t @5l,2 @8,2 -1i -pk949 \
1u 12 y c 13 -m0g8d -2v -nrnsd 1g 13 @4i,1 b -nqa0h 1h @b,3 -1f @b,3 -m0h0x c -nrokx 1i y c 15 @a,1 -26 -pivcd 1h 15 @l,1 d -phhkh 1j @b,3 -1k @b,1 1j 15 \
@l,1 d -piw4x 1k w 4 1g x 7 1h @9g,2 -gl @9g,2 z 14 -rcsuz j @rw,2 -rcsv1 -12 8 1h @9b,1 1i -rbf33 @ry,3 @pg,2 1e 7 1h @3g,1 -57 -re7fh 1a 8 @e,1 2c 1h \
@3j,1 1u -rbfhe 1e x 7 1k @10,3 -5t @10,1 1v @5,2 -13 @5,2 z 14 -t40ez -1b @qq,2 @5,2 -14 @5,1 1x 8 1k @y,1 -b -t2mn3 1f 1k @1c,1 h @qs,1 1g 7 1k 10 \
@1u,1 -5h @1f,1 s 10 -t40f1 j -t5ezh s 8 @k,1 1p 1k @1i,1 1w -t2n1e 1g 9 1g x a 1h @a5,1 -44 -ra1id 1g 1h @aj,2 e @2,1 u z -r8njd n @2,1 v @h,3 -2h @h,3 \
@51,1 f -ra23t 1h x a 1k @a,1 -24 -t192d 1h 1k @o,2 f @o,2 z -szv3d o @2,1 w @h,3 -2m @h,1 1i 1k @e,1 g @b,1 1k 1g x c 1h z @k2,2 -4h @2,1 s @5,2 4 @9g,2 \
z @jw,2 -4 @2,1 s @2,1 4 1h z @jt,2 -l @9d,1 y @8m,2 @jy,3 z",
  "@fz,2 -9 @g4,3 -r7ajz @jy,2 y c 1h @9j,2 -3i @9j,2 10 -r8obx n @2,1 x @b,2 @u,2 -k @9g,1 y @9g,1 -1 10 -r7ak1 o @2,1 x x c 1k z @hq,2 -33 @hq,2 @hu,2 z \
@hk,1 p @2,1 x 1k @1i,3 -k @hh,2 @p,1 -2 @he,3 q @he,2 -syi41 -3 c 1k @1f,1 -2p -szvvx 1l 1k @19,2 e @2,1 y @e,1 q 4 1g y @70,3 -g6 @70,3 -rctnj 2e @5f,1 \
1v 7 -rflzx -3y @8,2 3r -rcu1u 1x y 7 1k @i,1 -4p @60,1 1c 8 -t417j 2j @5x,1 1y 7 -t6tjx -47 @8,2 3y -t41lu 20 9 1g y a -rbg2t -2p @5l,2 1w @5l,1 1i @8,2 \
-1n -rbgo9 1y y a -t2nmt -s 1k @c,1 20 -t19nt 1k @8,2 -1s -t2o89 22 1g @43,3 @a2,1 -2y @2i,1 1k 1h @ad,1 e -r8p4h 1l c -ra2wd -1o @8,2 1z @8,1 1n @lu,3 \
@i,1 -2c @30,1 1m 1k @a,1 f -szwoh 1p c -t1agd -1u @5,1 23"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block028
