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

/-! Deterministic central-range partition subtree with 1058 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block009
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), (1 / 4), (267857142857 / 500000000000)], ![(1207 / 1600), (1 / 2), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨3393, "21 1 3 8 2 1i553lft 2jvmu3nk 0 2f 3k 1 5 g 0 367 4xs 1 9 w 2 76epz5rz cre66i9s 1 b w 0 3jh 4xs 2 3oa3va8r 6dp3394w 0 79l 9vk 1 h 1s 1 j 1s 2 \
vj5iyvt 1lf9rta8 2 7fmym9u9 @o,2 l 1s 1 n 1s 2 7v0p0sm3 @9,1 2 40l3e3nt @r,2 6j1 9vk 2 1x7stch5 36ujjmkg 0 6wb @6,2 y821pkh @r,2 7rxy539b @i,1 0 ept jr4 \
2 1mg6qdqh @20,1 2 3z1py8zf @o,2 2vb 3y8 1 z 3k 1 11 3k 1 13 3k 2 1zwpc35t @x,1 2 85sb3rcr @r,2 5x9 7wg 1 15 3k 1 17 3k 1 19 3k 1 1b 3k 0 dz9 jr4 0 t8z \
13i8 1 2b 74 1 2d 74 1 2f 74 1 2h 74 2 82pk81zz @2i,2 2j 74 1 2l 74 1 2n 74 1 7 g 1 d w 1 f w 1 p 1s 1 r 1s 1 t 1s 1 1d 3k 1 1f 3k 1 1h 3k 1 2p 74 1 2r \
74 1 2t 74 1 2v 74 1 1j 3k 1 2x 74 1 2z 74 1 31 74 1 33 74 1 v 1s 1 1l 3k 1 1n 3k 1 35 74 1 37 74 1 1p 3k 1 1r 3k 0 1 2 3 4 -60g8h 66 5 -9hgs1 1w 6 \
-9ivc2 1o -9hik1 2q 4 -64nxt -3f 7 6 -9k9wi 2l -9ix4h 3b 6 -9n31e -y -9lq9d 3s 3 8 5 6 -b8obm -72 9 -b5wyx 33 -b5ycx 1r 6 -ba2w2 -2t 9 -b8q3t 3o -b7cxd \
1w 5 6 a -czvvm -46 b -er3fm 23 @2,1 19 9 a -cx4ix p -epqnd 2d a -cx5wx -b b -emywh 2g -eodgx 1f 6 a -d2p0i -7f c -esi02 23 d -etwkd 1c -esisi 2b 9 a \
-czxnt -1h -er57t 2d a -cykhd -8 c @o,1 2h e -eps19 1h -epstt 15 8 7 6 -bcw0y -cz 9 -ba4o9 40 -ba629 23 6 -beale -3e 9 -bcxt5 4b -bbkmp 24 7 6 a -d43ky \
-51 f @1a,2 27 @1a,1 2c d -evb4t -z -etxcy 2f 9 a -d1c89 -1g -esjs9 2d a -czz1t -4 f e -er6lp 2h @1d,2 @5,2 d -er7e9 16 6 a -d5i5e -94 g d -ewpp9 26 \
-evbxe 2g @5,2 -10 @5,1 2h 9 a -d45d5 -1e -evcx5 2d a -d2s6p -2 g e -esl65 2h -eslyp 17 e -etzql d @5,1 18 2 3 h 4 -5wda9 -ol 5 -9ddtt 3b -9ese9 2n 4 \
-5v1w1 -3s 5 i -9anux 49 -9apg1 1m i -9dgzt 1c -9c40h 1s h 4 -60kzl -6n 7 -9hlj5 4c -9j03l 34 4 -5z9ld -48 7 i -9evk9 4s j -7mb0x 1u -9dikx 2l i -9hop5 \
-15 j -7npld 1w -9ex5d 2m 3 h 8 5 k -b4ldl -cm l -9c0u9 1u -b38e9 2j k l -9ese1 -1h -b5zy1 2f l -9dfep -i c -b4myp 2k @2,1 1k 5 k a b -cued5 -41 -cvsxl \
1g b m -ellx1 14 -elmpl 13 m -en0hh e @5,2 a b -ct1dt -32 n -cufy5 1i -ct269 11 b n -ek8xp 4 -ek9q9 12 n -elni5 g o @6,1 13 @2,1 1d k a c -cx7i1 -5p @2,1 \
1i c m -eof1x 12 -en1a1 14 @5,2 e -eofuh 15 a c n -cvuil -32 -cugqp 12 @5,2 h -cvvb5 13 c n o @14,1 1 @2,1 1c o -eloap -9 @2,1 1e n o -en22l -y @2,1 1d o \
-en2v5 -8 @2,1 1d 8 5 i l @4j,1 -cy b -b0guh 2l -b1vex 1k l -99avl -2c b -b0ifl 2q p -b0ifh 1k -b0j81 z i l @4y,1 -40 c -b39zd 2n q -b39z9 1l -b3art 10 l \
c @5d,1 -3b @5a,1 1m c p -b1wzx 13 @o,1 10 @5,2 m -b1xsh 10 5 i a b q -croed -50 -crp6x 10 q -ct2yt j -ct3rd 11 b q o -eivyd 6 @2,1 1e o -eiwqx -c @2,1 \
1f q o -ekait -x @2,1 @b,6 a b p -crpzh -4r -cqc7l 10 p r @6,1 k @2,1 1f r @9,1 -e @2,1 1f b p o -ehiz1 -17 @2,1 1g o -ehjrl -f @2,1 1h p o -eixjh -x s \
@3,1 1g @2,1 s @e,2 -16 s @3,1 1g @2,1 t i a c q -cuhj9 -6m r @27,1 12 @2,1 1d @8,2 -u r -cuibt 12 @2,1 1e c q o -elp39 -1a @2,1 1e o -ekbbd -b t @3,1 1f \
@2,1 s @e,3 -1p u @f,2 @2,1 s o u @d,1 -13 -elpvt t @5,2 m v -elpvr t -ekbpl l a c p r -ct4jx -65 @2,1 1e r -crqs1 -d @2,1 1f @b,3 -u @2,1 1f r -ct5ch -e \
u @c,1 1g @5,1 u c p o -ekc3x -24 t @2u,3 t o t -eiyc1 -16 @2,1 t @5,2 n w -eiybz u -eiyq9 k p o u @o,1 -2a @2,1 t u x @4,1 m @2,1 r @5,2 3 @2,1 q o u \
@r,1 -1w w -ekcwf @r,2 j u @x,2 3 @x,2 @b,2 a @5,1 l h 8 7 k l -9g6yh -gn -b8t2x 2h l -9g8jl -g f -b61j5 2k -b7g3l 1l k l -9j03d -31 -ba7nd 2g l -9hn41 \
-c g @c,1 2j -b8uo1 1n 7 k a f -cym2h -4g m -cym2d 1k -cymux 14 f m -eptmd -4 o @a5,2 @2,1 1c @8,2 -x o -epuex 16 @2,1 1b a f n -cx931 -4e @aa,1 14 n \
-cynnh h -cx9vl 14 f n o -eogn1 -1 @2,1 1c @a4,2 -7 y @a5,2 @2,1 t @e,3 -1q @e,3 -eohfl -7 z @3,1 1e @2,1 t k a g m -d00mt -6o -d01fd 15 m -d1f79 h @5,2 \
g m -er86t -7 o -er8zd 17 @2,1 1c m -esmr9 -y @8,2 18 @8,2 a g @1u,2 -4f -cyog1 15 n -d027x i r @6,1 16 @2,1 1c g n o -epv7h -1h @2,1 1c o -epw01 -6 10 \
@1m,1 1d @2,1 u n o -er9rx -1q @2,1 @e,3 -5 11 @3,1 1d @2,1 u 8 7 i l @gj,1 -e0 f q -b4ojp 2m -b4pc9 11 q -b6345 m @5,1 12 l f @c4,1 -3c @gv,1 1o f p \
-b3bkd 11 12 @c2,1 11 @2,1 1e p -b4q4t -r 12 -b3ccx @2,2 1e i l g @13,1 -5i -9ga4p 1o g @10,2 y -b63wp 13 q -b7hol l -b7ih5 14 l g p -9dikt -3d -9djdd 11 \
p -9ex59 p -9exxt 11 g p 12 @14,1 -1 @2,1 1e 12 -b4qxd -c @2,1 1e p 12 -b64p9 -q @2,1 1d @b,2 -b @2,1 1f 7 i a f q r -cvw3p -6x @2,1 1d @bd,2 -b @bd,2 \
@b,3 -u @b,3 -cvww9 -9 @2,1 1e f q o -en3np -1e y @ba,2 @5,1 u o y @b8,1 @ba,3 y @b8,2 m -elqa1 k @5,2 9 @5,1 l q o z @m,1 -2b @2,1 t z x @4,1 l @2,1 p \
@5,2 5 @5,2 o z -en4g9 -1s @2,1 u z v -en4g7 l @u,2 @5,2 9 -en4uh l a f p r -cuj4d -67 @2,1 @c1,3 -d y @3,1 @c1,3 p r -cvxot -1o z @f,2 @2,1 u r -cujwx \
-16 z @3,1 1f w -cujwv v -cukb5 k f p o y @bl,1 -2r 13 -elqod u @2,1 q y @bw,2 -4 @bw,2 x @9,1 4 14 @6,2 @5,1 f o y @br,2 -2b -ekdap @bw,4 @5,2 @b,3 3 \
@b,5 x @6,2 @2,1 r p o z @1c,2 -32 @1c,2 @5,2 4 @5,2 z @1c,2 -4 15 @7,2 @1c,2 @8,2 -b 16 @3,1 r @1k,3 z w -elrgv @1k,4 @5,1 b -elrv5 k z w x @1g,1 2 @2,1 \
q @1i,2 -6 @1i,2 w x @i,1 -g @2,1 @b,6 i a g q r -cxao5 -85 @2,1 1d r -cxbgp -9 @2,1 @6n,3 -cyp8l -u @2,1 @b,3 -8 11 @c,2 @2,1 v g q o 10 -eoi85 -2c @2,1 \
u 10 x @4,1 l @2,1 p @5,2 5 @5,2 o 10 @60,2 @5s,2 v @5s,2 10 @6,2 0 @6,2 @63,4 m q o 11 @p,1 -2d -epwsl u 11 @x,2 k @2,1 q x @9,1 5 @2,1 p o 11 v -eoj0n \
-1r -eojex l @5,2 a @5,2 @b,3 -1 @6,1 m @5,2 9 @5,2 a g @6u,3 -6a 10 @3,1 1f @2,1 u r 10 @6s,1 -15 -cvyhd v 10 @6v,2 k @6v,2 w -cvyhb c @5,2 p r -cxc99 \
-29 11 @q,2 @5,1 v r 11 @o,1 -16 @2,1 w 11 @l,2 k -cvyvl l @5,2 b @5,2 g @39,3 13 -en58t -2x @2,1 q @5,2 5 @5,2 10 x 17 @60,1 -5 @7,1 g @5,2 b 18 -elqob \
f -elr2l m x 19 @c,1 -x @e,2 19 18 -en58r b @c,1 l @5,2 -6 -en5n1 m o 10 @6m,2 -2x @6m,2 @6r,4 l 10 @6g,3 1 @2,1 r x @a,1 -6 @2,1 @6r,4 -h @b,4 -5 @b,2 \
@4f,3 @23,2 -35 @28,3 -eojt9 6 @2,1 q 11 x 1a @a,1 @28,2 f 1a @1u,3 @1p,2 @1u,5 x 1b @2b,4 1b @h,7 -7 @5,1 n o 11 w -en61b -2y 13 @27,2 @1x,3 @8,1 -g 13 \
-en6fl l @2,1 r 11 w x @a,1 -r @2,1 @2h,5 s @b,3 -h @b,3 @l,1 -5 @n,2 1 2 1c 4 -68vn5 -ye 1d 6 -9ohlu 3k -9n4tt 42 -9rar5 -14 4 -6d3ch -q 1e -9u3w1 3u \
-9vigh 39 1c 8 1d 6 -bh3qa -5c 9 -becdl 4h -bcz75 28 6 -biiaq -3q 9 -bfqy1 4o -bfsc1 2a 1d 6 a -d8baa -5q 1f -ey49u 26 -eziua 1i 9 a -d5jxl 17 -ewrhl 2d \
a -d46r5 1 1f @11t,2 2g -eu0j5 19 e -eveb1 d -evf3l 19 6 a -d9puq -9k 1g -f0xeq 25 @2,1 1j 9 a -d6yi1 1c -ey621 2c a -d5lbl 5 1g e -ewsvh 2g @o,1 1b \
-ewsvl d 8 1e 6 -blbfm -co 9 -bik2x 4s -bh6wh 2e 6 -bmq02 -3z -bjynl 4y 1e 6 a -dcizm -3z -f3qjm 25 9 a -d9rmx 31 -f0z6x 2c a -d8egh 8 1h -ey7g1 2g \
-ezm0h 1q 6 -f5542 -8q 9 -f2drd 5c a -d9t0x 2o -f10kx 2g 2 1c h 4 -64sox -oa 1d -9lt8h 4j -9n7sx 3c 4 -63hap -48 1d i -9j39l 4w j -7qiq9 1y -9hqa9 2m i \
-9khu1 -13 j -7rxap 21 -9j4up 2m h 4 -690e9 -9w 1e -9omdd 4j -9rfi9 3k 4 -67p01 -45 1e i -9nayx 4w j -7uqfl 24 -9lxzl 2m i -9opjd -11 -9nck1 27 1c h 8 1d \
k l -9kent -c7 -bbm7t 2g l -9j1oh -a 1f -ba98h 2k @2,1 1o k l -9n7sp -33 -befcp 2g l -9lutd -6 1g -bbnsx 2j -bd2dd 1r 1d k a 1f @qw,2 -4x -d1fzt 16 m \
-d2trp h -d2uk9 17 1f @qt,2 -a o -esnjt 18 @2,1 1c m -eu1bp -x @8,2 19 @8,2 a 1f n -d1gsd -4f r -d030h 16 @2,1 1c @8,2 -t -d1hkx @w,2 @qn,3 -9 @2,1 1d o \
-erakh -5 1i @ql,1 1e @5,1 v n o -esocd -1s @2,1 1d o -esp4x -4 1j @c,1 @e,3 k a 1g -d48c9 -6w @2,1 1p 1g m -evfw5 v -eu249 1a @5,2 f -evgop 1b a 1g n \
-d2vct -34 @1i,1 18 @5,2 j -d2w5d 19 1g n o -eu2wt -c @2,1 @19,3 -3 1k @3,1 1e @2,1 v @e,3 -1s @e,3 -eu3pd -2 @2,1 1e 8 1d i l 1f -9hop5 -dh @2,1 1q 1f q \
-b8w91 w @re,2 @5,2 n -b8x1l 14 l 1f p -9gbpp -3d @re,1 12 @5,2 q -9gci9 13 1f p 12 -b7j9p -5 @2,1 1e 12 -b65ht -a @2,1 @b,4 -r @b,3 -b7k29 -a @2,1 1f i \
l @71,1 -5o 1g q -baath 2n -babm1 15 q -bbpdx n @5,1 17 l 1g p -9hqa5 -3e -9hr2p 13 p -9j4ul q @5,1 14 1g p 12 -b8xu5 -7 @2,1 @13,3 -9 @13,2 p 12 -bacel \
-q @2,1 @b,2 -b8ymp -8 @2,1 1f 1d i a 1f @lz,3 -7j @lz,3 -cyq15 -7 1i @3,1 1e @2,1 w q r -d03t1 -1q @2,1 1e r -d04ll -7 1j @e,4 1f q o 1i @ky,1 -2g @2,1 \
v 1i @l6,2 k @l6,2 @5,2 6 @lb,3 1i @lb,4 m v -epxl3 a -epxzd m @b,3 -3 @b,1 n @b,2 @lb,2 n q o 1j -erbd1 -2f @2,1 v 1j x @4,1 j @10,1 q @5,2 6 @2,1 @h,3 \
@p,2 -1s @10,1 @u,3 @15,3 @b,3 -3 @b,4 9 @5,2 a 1f @lq,3 -6d 1i @3,1 @lq,2 w r 1i -cxd1t -16 @2,1 w 1i @lq,6 -cxd1r b -cxdg1 m p r -cyqtp -2b 1j @3,1 1f \
@2,1 w r 1j @o,1 -15 -cyrm9 x 1j @l,2 j @l,2 @q,5 1f @3c,3 @k3,2 -33 1l @3,1 r @2,1 g @8,2 -b 1m @8,4 1i x @f,2 -m @7,2 1l 18 -eojt7 a @js,2 @5,2 @jx,3 x \
@o,2 -x @h,2 1m @c,2 b -eok7h m @5,2 -6 @5,1 n o 1i @k6,2 -2z @k6,5 w -eoklr @ke,3 m @8,2 1i @k3,3 -s @k3,5 1l @3,1 s @2,1 g w x @o,1 -x @2,1 @e,4 1m \
@e,4 p o 1j 13 -epydp -3n 1n @mx,2 @2t,3 @8,1 -a 1o @3,1 r @2,1 g 1j x @f,2 -n @2,1 h 1n @2t,3 @27,2 @2t,3 @5,1 o x @o,2 -y @2,1 h 1o 18 -epydn @h,4 @5,1 \
@h,3 o 1j @2l,2 -30 13 -eol01 m @2,1 @2t,5 @8,4 1j @2f,3 -s @2f,3 @a,1 -5 1n @2f,2 @5,1 h @e,3 -y @e,4 -4 1o @r,2 @e,2 i a 1g q r -d1idh -8z @2,1 1d \
@9x,2 -6 1k @3,1 1f @2,1 w @e,3 -1q @2,1 1e r -d1j61 -5 @2,1 1e 1g q o 1k @8q,1 -1o -espxh x 1k @8y,2 i @8y,2 @5,2 7 @2,1 p o 1k v -erc5j -1r @8s,3 @5,1 \
a -ercjt n @b,3 -4 @b,7 q o @12,1 -2h 1p x @4,1 1f @2,1 q @2,1 7 o 1p -erc5l -11 -esqq1 x 1p @o,2 j @o,1 o v -esqpz 9 @5,2 a 1g p r -d05e5 -6h 1k @96,2 \
@5,1 x r 1k @94,1 @96,3 1k w -cyrm7 j -cys0h m @5,2 c @5,2 @q,3 -2d 1p @3,1 1g @q,3 1p -d066p -15 @2,1 y 1p @q,6 -d066n @q,2 n 1g @30,3 @6v,2 -39 @6u,2 \
@5,2 7 @2,1 q 1k x 1q @5,1 -7 @6g,2 1q @6g,3 -epyrx @6g,3 -6 @5,2 x 1r @f,1 -x @7l,2 1r @h,4 o @6x,3 @5,2 o 1k w -epz67 @6x,7 @8,1 -g 13 -epzkh n @2,1 r \
1k w x @a,1 -t @2,1 @6j,4 1q @6j,4 @e,3 -y @2,1 s x @o,1 -4 @2,1 s p o 1p 13 -ercy5 -3a @2,1 r @5,2 7 @5,2 1p x 1s @5,1 -8 @2,1 h 1s @23,6 -ercy3 @23,3 x \
1t @f,1 -y @2,1 i @5,2 9 @5,2 o 1p @26,2 -2e @26,4 s w -erdqn -g @7,2 1p @1x,3 -3 @2b,3 @1x,4 @b,3 -h @28,7 h 8 1e k l -9omd5 -iq -bftx5 2f l -9n9dt -3 \
-begxt 2j k -bin21 -1c l -9q2ip 2f -bfvi9 2k 1e k a 1h -d5mwp -3l -d71h5 1r 1h m -ewugl t -ewv95 1c m -ey911 f @5,1 1d a 1h n -d49x9 -34 -d4apt 1a n \
-d5ohp j @5,2 1h n o -evhh9 -f @2,1 @o4,3 -1 @o4,2 n -eww1p -x o -evi9t 1d @2,1 @1e,3 -d8g1l -68 1u @16,2 2k -ey9tl 1e -eznll g a 1u @13,2 -1r -d5pa9 1c \
-d7329 k 1u @u,2 t o -ewwu9 1e @2,2 n -eyam5 -w @5,1 1f 8 1e i l -9lweh -ch 1h @np,2 2n -bbq6h 18 q -bd3yd n @5,2 l 1h -9kjf5 -3f @2,1 1w 1h p @na,1 v 12 \
-bad75 17 @2,1 1f p -bbqz1 -q @8,2 18 @2,1 1g i l @v4,1 -5w 1u -beiix 2o @2,1 1x l 1u @vg,1 -26 @vd,1 1y 1u p -bd5jh t -bbrrl 19 @5,2 r -bd6c1 1a 1e i a \
1h q r -d2wxx -6t @2,1 1e r -d2xqh @dj,2 1f q -d4bid -t @8,2 1a @2,1 1f 1h q o -eu4hx -1s 1v @ch,1 1g @5,1 x o 1v @ch,1 @cj,2 y 1v @ce,2 i -esr49 p @cj,3 \
@5,2 q o -evj2d -2j @n,1 1f o -eu5ah -3 1w v -eu5af 1h @f,2 @8,1 a a 1h p r -d1jyl -5x 1v @3,1 1g @2,1 y r 1v @ca,3 z 1v @c5,2 i -d06kx n @ca,3 @5,2 p r \
-d2yj1 -2f @2,1 1g r -d1kr5 -6 1w @3,1 1h @2,1 10 1h p o 1v @9z,2 -2s @a4,3 -esril 8 @2,1 r 1v x @a3,2 1x @c,2 @a6,2 x @c,1 -9 1y @8,2 @5,1 h o 1v @9k,2 \
-2d -ere4x n @5,2 c @5,1 @b,3 x @7,1 -5 @2,1 s x @a,1 -3 @9p,4 @9,1 -h @b,4 -4 @2,1 s p o 1w @14,1 -3c @2,1 z 1w @1f,2 j @1t,2 @5,2 @1y,2 s o 1w w -essb3 \
-1x @p,1 p @5,2 b -esspd p 1w @1n,2 -5 @13,2 o @2,1 t @e,2 -h @j,2 i a 1u @5r,2 -87 r -d4cax 1c @2,1 1f q -d5q2t -t -d5qvd 1d 1u @56,3 -i @2,1 1g o \
-evjux -2 1z @51,1 1h @2,1 10 q o -ewxmt -1w @2,1 @e,3 -1 @2,1 1h a 1u @4o,3 -51 @2,1 1h r -d2zbl -6 1z @4m,1 1i @5,1 11 p r -d4d3h -1u @2,1 @e,3 -5 @2,1 \
1j 1u p o 1z -eu631 -1x @2,1 10 1z x @4,1 i @2,1 s @2,1 9 o 1z @2k,2 -15 @2y,2 -eu6vl c @8,3 i @8,1 q @3b,4 q p o -evknh -2n 20 @r,1 1j @5,1 11 o 20 @o,1 \
-15 @2,1 12 20 w -eu6vj @q,3 @y,2"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block009
