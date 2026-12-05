module

public import DiskCovering.N26.Lower.B16.K9.Radial.Cells
meta import DiskCovering.N26.Lower.B16.K9.Radial.Cells

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineRadial.Data

open B16Ring.AttachmentCosts
open _root_.DiskCovering.N26.Residual.Star.Envelope (Q)

noncomputable section

def row0 : Row := ⟨B16Ring.AttachmentCosts.edge*0/8, B16Ring.AttachmentCosts.edge*1/8, ⟨1692870, 718506, 0, (-3)/2, (1)/1, [(102, 18315), (104, 5619), (105, 26505), (106, 24283), (107, 15311), (108, 18475), (109, 7911), (110, 43538), (111, 11270)]⟩, 1043693, 806022, 401636⟩
def code0 : CompactData.Payload := ⟨227, "0 @1,5 n468 kjo4 0 0 jjzw ipe4 0 hy0j 0 hkzh h98a @h,4 gxrc 0 grwt gmhh 0 0 ghio gcer 0 g7ak g20d @w,4 fzxe fxgw 0 fv1l fson 0 0 fqfd fo14 0 flqj fjib 0 0 0 fha2 fepi 0 fcvb fao9 0 0 f8h8 f6bd 0 f47u f24c @1r,5 f020 ey0v 0 ev60 et2r 0 0 eqrj eojk 0 emcq ek92 0 0 0 ei5y eg4h 0 ee4i ec4v 0 0 ea6x e87q 0 e68r e4b3 @2n,4 e2if e0jr 0 dysk dwrr 0 dszi dpav 0 0 dloq di6x 0 dddz d9gf @36,6 d5nu d20s 0 cxeq cteb 0 0 cpmr cly6 0 0 ck6q chwi 0 cfxu ce23 @3b,4 cc7w cag1 0 c8q5 c710 0 0 c5bk c380 0 c15i bza0 0 0 0 bxfn bvp3 0 btzk bsax 0 0 bqng bp02 0 bn75 blh4 @2w,5 bjss bi6m bf0a 0 bbuo 0 b9h5 b71o 0 0 0 b4z8 b31n 0 b16u aze5 0 0 axo0 avz5 0 aucf ascy @3n,4 aql5 aouk aljp 0 aiet afdp 0 0 acfu a9m0 a42r @37,4 9yui 9tuh 9kf2 93sn 8dah 0 0 7h8y 1 0 1 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked0 : row0.ok code0=true := by native_decide
attribute [irreducible] code0

def row1 : Row := ⟨B16Ring.AttachmentCosts.edge*1/8, B16Ring.AttachmentCosts.edge*2/8, ⟨1575176, 697738, 0, (-3)/2, (1)/1, [(102, 21012), (103, 11158), (104, 6491), (106, 21598), (107, 13566), (108, 19210), (109, 14125), (110, 11580), (111, 8687), (112, 8552)]⟩, 1005663, 766136, 373657⟩
def code1 : CompactData.Payload := ⟨281, "0 @1,5 n2wt kirb 0 0 jjmi iop3 0 0 iahm hwv3 0 hke4 0 hea7 h7zo @l,5 h289 gwue 0 grci gluc 0 0 0 gj6c ggkt 0 ge0g gb1m 0 0 g8v7 g6av 0 g3rr g1b2 @1a,4 fyy5 fwg4 0 fu1u frq0 0 0 fpe6 0 fnuy fmp3 0 0 flxp fkr6 0 fjlv figk @1w,4 fhb9 fg5y 0 ff1v fdxr 0 0 fcxg fbtd 0 famp f9jt 0 0 0 f8gy f7e2 0 f6b7 f59j 0 f367 0 f25r f0oy @2p,5 ez0q ewxe 0 0 evvr eucf 0 et19 ert3 0 0 0 eqma epgb 0 eoc4 en75 0 0 em3q el0l 0 ejyv eiw6 @3h,4 ehuu egtm 0 efdg eeql 0 0 edoi ecnr 0 ebda ea5v 0 0 0 e92j e7yq 0 e6vh e5ts 0 0 e4sd e3r7 0 e2q6 e1pd @3s,5 e0pw dzpc 0 dyq4 dxr0 0 dvua dtre 0 0 drna dpnu 0 dnpd dlsq 0 0 0 djwk di1y 0 dg8w deg5 0 0 dcot daxm d7er @2l,5 0 d3yz d0m7 0 cwdf csmo 0 0 cp15 cljy 0 chqs ce44 0 0 0 canp c7bh 0 c3n5 bzt4 0 0 bwcn bt2e 0 bpu9 blzs @3i,4 bimw bfgo 0 bcd3 b8u9 0 0 b5pk b2ny 0 azm8 awhy 0 0 0 athb aqk8 0 anrz akwc 0 0 ahx4 af4y 0 ackb a9yp @4c,4 a4xm a06w 0 9vml 9rac 0 9j2e 9bh7 0 0 94fd 8xxy 8mfi 0 0 0 84c7 7seh 1 0 1 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked1 : row1.ok code1=true := by native_decide
attribute [irreducible] code1

def row2 : Row := ⟨B16Ring.AttachmentCosts.edge*2/8, B16Ring.AttachmentCosts.edge*3/8, ⟨1488449, 673892, 0, (-3)/2, (1)/1, [(102, 20931), (103, 11179), (104, 13645), (106, 5971), (107, 12020), (108, 16827), (109, 12388), (110, 9081), (111, 8679), (113, 3436)]⟩, 972239, 739301, 353375⟩
def code2 : CompactData.Payload := ⟨237, "0 @1,5 n681 0 lqep kkcz 0 0 jk12 0 j42q iooo 0 0 iaii hwx6 0 0 hq21 hjqv 0 hduu h7rz @r,5 h1vd gw6c 0 gq6k gl0y 0 0 0 gi9l gfon 0 gd11 gac1 0 0 g7qy g58d 0 g2ps fzu3 @1g,4 fxc4 fvah 0 fst6 fqed 0 0 fo3h flr7 0 fjc9 fh18 0 0 0 fesq fck8 0 fabx f83f 0 0 f5ux f3no 0 f1ll ezgv @2b,5 exde ev79 0 eslk eq1l 0 0 enpm elfc 0 ej61 egyx 0 0 0 eetr ecp7 0 eani e84y 0 0 e5xj e3se 0 e1a0 dzlz @37,4 dxjf dvim 0 dtjh dr8h 0 0 dp1p dmu9 0 dksj dit7 0 0 0 dguo dewj 0 dcz5 db26 0 0 d96t d7bs d3t1 @3z,5 0 d075 cws3 0 ct2k cpkh 0 0 cm78 cixq 0 cfa9 cbr5 0 0 0 c8eo c55s 0 c1n4 bxyp 0 0 bujn braz 0 bo5w bki0 @45,4 bha5 be55 0 bb3e b7s7 0 0 b4oi b1qz 0 ayul avuv 0 0 0 asv6 apye 0 an90 akmg 0 0 ai05 afh1 aalo @4a,4 a5pz a10h 0 9wmw 9sea 0 0 9ocq 9kf1 9d2o 0 0 967m 8zy4 0 8u0i 8olz @40,4 8f0a 8705 7vfp 7hry 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked2 : row2.ok code2=true := by native_decide
attribute [irreducible] code2

def row3 : Row := ⟨B16Ring.AttachmentCosts.edge*3/8, B16Ring.AttachmentCosts.edge*4/8, ⟨1488313, 696177, 0, (-3)/2, (1)/1, [(101, 19431), (102, 19016), (103, 15126), (104, 17410), (105, 17913), (108, 11692), (109, 12116), (110, 9087), (111, 8224), (112, 1119)]⟩, 989779, 747011, 353864⟩
def code3 : CompactData.Payload := ⟨165, "0 @1,5 mv70 0 lh1e kcfw 0 0 jddm 0 ixxp ij1d 0 0 i5fg hs9s 0 0 hm1q hfmp 0 h9xh h41l @r,5 gybt gstc 0 gn30 ghpt 0 0 gcv0 g7sd 0 g2uk fy1o 0 0 0 fsxa folz 0 fk45 ffnf 0 0 fb7s f5gb 0 f12u ewnc @1n,4 es7f en1d 0 eifn ee0f 0 0 e9pf e4z6 0 e0hj dwap 0 0 0 ds6i dnr9 0 dj6h df12 0 0 db2c d78i 0 d2ft cyes @2i,6 cuf3 cqoo 0 cn2y cjir 0 0 cg1f ccnp c65i 0 0 bzw2 bt6x 0 bmzb bgfk 0 0 0 bac5 b49j 0 aye1 aspr 0 0 an3f ahza 0 acy1 a876 @3j,4 a3on 9zb8 0 9v76 9r7b 0 0 9nai 9jjz 9ckz 0 0 963q 9045 0 8uma 8pjf @3e,5 8kxq 8gqd 89id 0 83rg 7z2p 0 7s0x 7m9k 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked3 : row3.ok code3=true := by native_decide
attribute [irreducible] code3

def row4 : Row := ⟨B16Ring.AttachmentCosts.edge*4/8, B16Ring.AttachmentCosts.edge*5/8, ⟨1543414, 730539, 0, (-3)/2, (1)/1, [(100, 18653), (101, 22782), (102, 24648), (103, 19292), (104, 21474), (105, 21671), (106, 7385), (110, 9869), (111, 8517), (112, 2851)]⟩, 1023739, 770879, 367607⟩
def code4 : CompactData.Payload := ⟨161, "0 @1,5 mjmh 0 l7ts k4l8 0 0 j75c 0 is14 idoo 0 0 i0im hnz7 0 0 hhn9 hbn5 0 h67k h0ln @r,5 gv5j gphy 0 gkn1 gfhe 0 0 gajz g5mb 0 g0ww fvw6 0 0 0 fr6v fly5 0 fh52 fck1 0 0 f7r1 f2gk 0 exos et3s @1n,4 eomx ej8a 0 eef4 e9u9 0 0 e5gz e0kg 0 dvxo drks 0 0 0 dnc6 dis5 0 de18 d9rq 0 0 d5ps d1q1 0 cwpm csk3 @2i,5 ckni ccri 0 c5jm byrm 0 0 bs8p bm20 badd 0 0 az8w aobq 0 0 aj02 ae34 0 a96g a4ne @38,4 a0aa 9w4c 0 9s2r 9obc 0 0 9kk9 9h1p 0 9dm3 9ad6 0 0 948k 8ym0 0 8tfw 8oqb @3u,5 8kh7 8gni 0 8d6w 8a35 0 84pn 80f6 0 0 7wym 7tv0 7n0g 0 7hnk 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked4 : row4.ok code4=true := by native_decide
attribute [irreducible] code4

def row5 : Row := ⟨B16Ring.AttachmentCosts.edge*5/8, B16Ring.AttachmentCosts.edge*6/8, ⟨1618513, 769790, 0, (-3)/2, (1)/1, [(64, 230), (99, 20444), (100, 23317), (101, 29481), (102, 31547), (103, 23533), (104, 26032), (105, 26800), (106, 3541), (112, 4079)]⟩, 1064773, 801231, 386325⟩
def code5 : CompactData.Payload := ⟨119, "0 @1,5 m96v 0 kybt jxhz 0 0 0 jh0r j1l5 0 imuz i9k0 0 0 hwoe hkdt 0 h92v gy7x @p,4 gnu5 gdv5 0 g2qo ft9i 0 0 fimo f8pe 0 eygi eosf 0 0 0 ee7e e4ru 0 dv7d dls4 0 0 dcq8 d306 0 cv0p clb3 @1k,5 cd8a c5da 0 by4a brah 0 begs b2pu 0 0 arzv ai0b 0 a8tg 9zxd 0 0 0 9ryl 9kmo 0 9dw5 97mk 0 0 91y5 8wq4 0 8s19 8nsx @2j,5 8jy1 8gbp 0 8d4g 8a67 0 0 87q0 858v 81eq 0 0 7y2z 7tgn 0 7pcx 7m4a 0 0 7hef 7ffj 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked5 : row5.ok code5=true := by native_decide
attribute [irreducible] code5

def row6 : Row := ⟨B16Ring.AttachmentCosts.edge*6/8, B16Ring.AttachmentCosts.edge*7/8, ⟨1756593, 824973, 0, (-3)/2, (1)/1, [(98, 22111), (99, 29091), (100, 32232), (101, 37628), (102, 39198), (103, 29357), (104, 32316), (105, 16302)]⟩, 1128587, 852633, 419943⟩
def code6 : CompactData.Payload := ⟨121, "0 @1,5 m0qi 0 kqtv jqju 0 0 0 jbwx iwsw 0 iixo i65t 0 0 htse hibi 0 h7ez gwz9 @p,4 gljk gb2n 0 fzwc fpvw 0 0 fer4 f4pk 0 etq9 ejoc 0 0 0 e8w3 dyft 0 donn deva 0 0 d55t cvkf 0 cmym cdww @1k,5 c5ua byd7 bkke 0 b7pf awia 0 0 am0z ac9p 0 a3d5 9v6e 0 0 0 9nky 9gp9 0 9abx 94k6 0 0 8z01 8ucz 0 8puf 8lgw @2h,5 8hrd 8eo3 0 8bln 88s1 0 0 86ga 843k 0 81tr 7zko 0 0 7tlq 7om0 0 7kbr 7gwy 0 0 0 7e9e 7c6i 79jh 79rh 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked6 : row6.ok code6=true := by native_decide
attribute [irreducible] code6

def row7 : Row := ⟨B16Ring.AttachmentCosts.edge*7/8, B16Ring.AttachmentCosts.edge*8/8, ⟨1707862, 829035, 0, (-3)/2, (1)/1, [(97, 16553), (98, 21946), (99, 50495), (100, 27856), (101, 46868), (102, 43551), (103, 32880), (104, 21202)]⟩, 1130627, 851832, 409077⟩
def code7 : CompactData.Payload := ⟨129, "0 @1,6 nl77 lwgr 0 kovp 0 k7ce jq6c 0 0 0 jah6 iw5a 0 iigz i5ug 0 0 htvz hiap 0 h6k4 gvls @t,4 gkbi ga12 0 fx0j fmi3 0 0 fb28 f0lf 0 ep5j eejw 0 0 0 e2z1 dsmi 0 di3h d7jw 0 0 cy9y cood 0 cg5h c83f @1o,4 bteh bg2a asto 0 a983 0 a0lz 9sfm 0 0 0 9li4 9evp 0 98sn 9340 0 0 8xwn 8t81 0 8p0y 8l8s @2f,5 8hnq 8ejj 0 8bsv 893r 0 0 879u 856m 0 82rf 7zjm 0 0 0 7wlb 7ts6 0 7r97 7ozp 0 0 7mvx 7l2q 7hqo 0 0 0 7f9b 7di2 0 7cgr 7c3k 0 7bzz 7eny 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked7 : row7.ok code7=true := by native_decide
attribute [irreducible] code7

def row : Fin 8 → Row := ![row0, row1, row2, row3, row4, row5, row6, row7]

theorem accepted (j : Fin 8) : Accepted (row j) := by
  fin_cases j
  · change Accepted row0
    exact Row.accepted checked0
  · change Accepted row1
    exact Row.accepted checked1
  · change Accepted row2
    exact Row.accepted checked2
  · change Accepted row3
    exact Row.accepted checked3
  · change Accepted row4
    exact Row.accepted checked4
  · change Accepted row5
    exact Row.accepted checked5
  · change Accepted row6
    exact Row.accepted checked6
  · change Accepted row7
    exact Row.accepted checked7

theorem slice {x : ℝ} (lo : 0≤x) (hi : x≤(B16Ring.AttachmentCosts.edge:ℝ)) :
    ∃ j : Fin 8,x∈Set.Icc ((row j).lo:ℝ) ((row j).hi:ℝ) := by
  by_cases h1 : x≤(B16Ring.AttachmentCosts.edge:ℝ)*1/8
  · refine ⟨0,?_⟩
    norm_num [row,row0,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h2 : x≤(B16Ring.AttachmentCosts.edge:ℝ)*2/8
  · refine ⟨1,?_⟩
    norm_num [row,row1,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h3 : x≤(B16Ring.AttachmentCosts.edge:ℝ)*3/8
  · refine ⟨2,?_⟩
    norm_num [row,row2,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h4 : x≤(B16Ring.AttachmentCosts.edge:ℝ)*4/8
  · refine ⟨3,?_⟩
    norm_num [row,row3,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h5 : x≤(B16Ring.AttachmentCosts.edge:ℝ)*5/8
  · refine ⟨4,?_⟩
    norm_num [row,row4,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h6 : x≤(B16Ring.AttachmentCosts.edge:ℝ)*6/8
  · refine ⟨5,?_⟩
    norm_num [row,row5,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h7 : x≤(B16Ring.AttachmentCosts.edge:ℝ)*7/8
  · refine ⟨6,?_⟩
    norm_num [row,row6,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
    constructor <;> linarith
  refine ⟨7,?_⟩
  norm_num [row,row7,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
  constructor <;> linarith

end
end DiskCovering.N26.Residual.B16NineRadial.Data
