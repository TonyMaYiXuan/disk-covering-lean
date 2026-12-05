module

public import DiskCovering.N26.Lower.B16.K9.Radial.SharedCells
meta import DiskCovering.N26.Lower.B16.K9.Radial.SharedCells

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineRadial.SharedData

open B16Ring.AttachmentCosts
open _root_.DiskCovering.N26.Residual.Star.Envelope (Q)

noncomputable section

def row0 : Shared := ⟨⟨B16Ring.AttachmentCosts.edge*0/8, B16Ring.AttachmentCosts.edge*1/8, ⟨1417665, 582638, 0, (-3)/2, (1)/1, [(106, 13273), (107, 17154), (108, 6286), (110, 39273), (111, 785)]⟩, 897650, 712105, 336377⟩, 1216406, 1030861, 32501⟩
def code0 : CompactData.Payload := ⟨145, "0 @1,5 lv5o jv5z 0 0 j3if if06 0 0 i3qr ht1j 0 hity h91v @j,4 gzov gqnx 0 ghza g9km 0 0 g0gg fptd 0 0 fkj5 ffjj 0 fah9 f5o1 @13,4 f0rn ew5y 0 erk1 en0l 0 0 eik5 ee2n 0 e9sm e5ol 0 0 0 e1gi dxcx 0 dtgs dpjn 0 0 dlkw dhsq 0 de5z dahr @1y,6 d6wa d38n 0 cz0o cv5f 0 0 cri1 cnx9 0 cjpd cfnj 0 0 0 cby0 c8ch 0 c4o0 c0zv 0 0 bxlv bu60 0 bqyq bno9 @2v,4 bkjo bhk6 0 begh b9je 0 0 b5b9 b1mb 0 ay4y auql 0 0 0 arl5 aobz 0 alal aiba 0 acjr a72q @3l,4 a1vr 9wtc 9n5l 960a 8ebg 0 0 7ej7 1 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked0 : row0.ok code0=true := by native_decide
attribute [irreducible] code0

def row1 : Shared := ⟨⟨B16Ring.AttachmentCosts.edge*1/8, B16Ring.AttachmentCosts.edge*2/8, ⟨1309707, 557495, 0, (-3)/2, (1)/1, [(106, 1728), (107, 14029), (108, 8227), (109, 8556), (110, 1623), (111, 3036), (112, 8180)]⟩, 859511, 675502, 310742⟩, 1179465, 995456, 20117⟩
def code1 : CompactData.Payload := ⟨175, "0 @1,5 lzw1 0 kw12 jzcy 0 0 j78e 0 iuh8 iigl 0 0 i71s hw6q 0 hltn hbup @n,4 h2as gt7p 0 gk8w gb2s 0 0 fzu3 0 fucf foy7 0 0 fjl9 feiu 0 f9by f4cu @19,4 ezhz euqj 0 0 esdl eq14 0 enp3 eler 0 0 0 ej83 egzh 0 eeqw ecju 0 0 eacy e83u 0 e5xg e3t2 @21,4 e1sy dzlc 0 dxju dvh4 0 0 dtft drfc 0 dpfw dngc 0 0 djiq dfoy 0 dbw4 d89s @2o,6 d4ij d0xl 0 cxaz ctqy 0 0 cqaj cmwx 0 ciy4 cf8n 0 0 0 cbjw c87a 0 c4im c0yn 0 0 bxg2 bu47 0 bqvv bn5w @3k,4 bjvi bgm2 0 bdil baek 0 0 b7dp b4g5 0 b1np aylc 0 0 asxj anca 0 ahlc acbs @46,4 a7b2 a2hz 0 9xyc 9ths 0 9kxo 9d21 0 8yth 8mgb 0 0 0 82hv 7nxd 1 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked1 : row1.ok code1=true := by native_decide
attribute [irreducible] code1

def row2 : Shared := ⟨⟨B16Ring.AttachmentCosts.edge*2/8, B16Ring.AttachmentCosts.edge*3/8, ⟨1289176, 554406, 0, (-3)/2, (1)/1, [(107, 9342), (108, 12288), (109, 6379), (110, 5589), (113, 2890)]⟩, 850951, 667666, 305934⟩, 1176399, 993114, 17258⟩
def code2 : CompactData.Payload := ⟨157, "0 @1,5 m526 0 l19p k4lt 0 0 jchk 0 izuv inq5 0 0 icbu i1fd 0 hr1t hh3b @n,4 h7j7 gwol 0 gk9q g8fw 0 0 fx2s 0 fror fmal 0 0 fgxf fbuu 0 f6sj f1p7 @19,4 ewtd es23 0 encx eiqt 0 0 eebw e9vc 0 e5em e158 0 0 0 dwxs dste 0 doqx dksm 0 0 dguv dd1p 0 d98h d5lo @24,6 d1ub cy99 0 cuq6 crcy 0 ckgm cd89 0 0 c6g0 bz2x 0 bs78 0 bozj ble3 @2r,4 bi5x bezq 0 bbxh b8m7 0 0 b5im b2iq 0 azkt awqm 0 0 0 au27 ar7j 0 aonc alx0 0 agx1 abv4 @3h,4 a6uz a261 0 9xre 9te3 0 0 9p3q 9l1f 9dbv 0 0 964b 8zej 0 8t53 8n9f @41,4 8ctv 83mp 7p8g 79kg 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked2 : row2.ok code2=true := by native_decide
attribute [irreducible] code2

def row3 : Shared := ⟨⟨B16Ring.AttachmentCosts.edge*3/8, B16Ring.AttachmentCosts.edge*4/8, ⟨1272659, 560457, 0, (-3)/2, (1)/1, [(104, 13178), (105, 6646), (109, 7606), (110, 5232)]⟩, 848603, 663417, 302127⟩, 1184394, 999208, 16959⟩
def code3 : CompactData.Payload := ⟨149, "0 @1,5 maqb 0 l7lx kbhs 0 0 jjt2 ivhe 0 i9ie hh0m @h,4 h3of gqy5 0 geu9 g338 0 0 0 fxft frx4 0 fml7 fhaa 0 0 fc03 f70e 0 f20y ex17 @15,4 esbz enit 0 eiwa eehj 0 0 e9xc e5n9 0 e1cz dx62 0 0 0 dt10 dokv 0 djue dfjy 0 0 dbfk d7ep 0 d2zk cyxq @20,6 cv0m cr77 0 cnht cjte 0 0 cg8y ccq1 c60m 0 0 bzfc bt35 0 bmv4 bgkd 0 0 0 bacr b4e1 0 ayfv asy1 0 0 anlv aijm 0 adlb a8xr @32,4 a49u 9zuh 0 9vkc 9rim 0 0 9nf0 9jjo 0 9fwx 9caj 0 0 95by 8yw7 0 8t04 8nba @3o,5 8i6r 8dcr 84ma 0 7xeq 7rb3 0 7ip1 7cik 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked3 : row3.ok code3=true := by native_decide
attribute [irreducible] code3

def row4 : Shared := ⟨⟨B16Ring.AttachmentCosts.edge*4/8, B16Ring.AttachmentCosts.edge*5/8, ⟨1297386, 583530, 0, (-3)/2, (1)/1, [(103, 20177), (104, 6987), (105, 10413), (110, 2303)]⟩, 864172, 672817, 308107⟩, 1214767, 1023412, 21114⟩
def code4 : CompactData.Payload := ⟨151, "0 @1,5 mfir kikw 0 0 jrud iv2z 0 i05t 0 hlvt h8bu @h,4 gvey gj4x 0 0 gd97 g7c9 0 g1o8 fw3j 0 0 0 fqn7 flf8 0 fg6d fb1v 0 0 f5yc f14u 0 ewbn erhg @19,4 emue eibp 0 edv0 e9h7 0 0 e5ad e04f 0 dv3t dqjm 0 0 0 dm50 dhoa 0 dd6h d8yj 0 0 d4tl d0uf 0 cw7k cs5f @24,6 co2e ck7k ccqg 0 c5ly byvb 0 0 bs9n blxh b9xc 0 0 ayh8 0 at1u anuk 0 0 ais4 adym 0 a97t a4s1 @2y,4 a0at 9w25 0 9ryd 9o2k 0 0 9k50 9gfc 0 9cxz 99gw 0 0 92sm 8wmq 0 8r02 8llh @3k,5 8gpz 8c0s 0 87sl 8414 0 7x64 7rp3 0 0 7nkb 7jw1 7d2b 0 77lx 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked4 : row4.ok code4=true := by native_decide
attribute [irreducible] code4

def row5 : Shared := ⟨⟨B16Ring.AttachmentCosts.edge*5/8, B16Ring.AttachmentCosts.edge*6/8, ⟨1292408, 601699, 0, (-3)/2, (1)/1, [(101, 9996), (102, 2013), (103, 32272), (104, 6560)]⟩, 874320, 677223, 307058⟩, 1239528, 1042431, 26811⟩
def code5 : CompactData.Payload := ⟨143, "0 @1,5 mkce klp4 0 0 jj0d ilam 0 0 i5wk hrd7 0 hdkx h0gr @j,4 go09 0 ghzj gc5b 0 0 g6gh g0uk 0 fv9l fpvp 0 0 0 fkm1 ffgo 0 fahw f5jw 0 0 f0mm evao 0 eqcq elh5 @1d,4 egwu ec5l 0 e7mw e386 0 0 dyxz dtdd 0 do1j dj7s 0 0 0 delu d9zt 0 d5aw d0y9 0 0 cwrb cso5 ckrb @26,5 cd8f c60w 0 bz3f bsf1 0 bfx1 b47c 0 0 at9z aj08 0 a9hf a0oe 0 0 0 9sbt 9kkg 0 9de3 96js 0 0 909t 8ufy 0 8ozo 8k2w @35,5 8fd2 8b55 0 8780 83pq 0 0 80mi 7xp9 0 7v3g 7spt 0 0 7os1 7kms 0 7gv5 7dsg 0 0 79xy 78gg 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked5 : row5.ok code5=true := by native_decide
attribute [irreducible] code5

def row6 : Shared := ⟨⟨B16Ring.AttachmentCosts.edge*6/8, B16Ring.AttachmentCosts.edge*7/8, ⟨1355932, 629813, 0, (-3)/2, (1)/1, [(100, 12528), (101, 12397), (102, 23646), (103, 11965)]⟩, 898485, 695944, 322221⟩, 1278649, 1076108, 31910⟩
def code6 : CompactData.Payload := ⟨145, "0 @1,5 mpho 0 ljig kbdi 0 0 j9xc 0 it68 idcb 0 0 hyft hk8i 0 h6z2 0 h0g5 gu6s @p,5 go2s gi3c 0 gc99 g6ju 0 0 g0yp fvjj 0 fq8d fkzq 0 0 0 ffid f9xj 0 f4px ezo8 0 0 eusa ep8j 0 ek3w ef9y @1l,4 eako e4p1 0 dzh0 duk3 0 0 dpyb dks1 0 dfxq dbbi 0 0 d2kh cuai 0 cmd4 cevf @28,4 c0ie bnau azmt 0 0 aozu af28 0 a5t1 9x7a 0 0 0 9p1y 9hlx 0 9aha 9423 0 0 8xwh 8sbq 0 8n46 8idm @31,5 8e5a 8a8u 0 86j4 8366 0 0 8050 7xae 0 7umg 7rh9 0 0 0 7olh 7lww 0 7jk8 7h9f 0 7dhv 7ab3 0 0 0 780w 76ap 74gu 74ub 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked6 : row6.ok code6=true := by native_decide
attribute [irreducible] code6

def row7 : Shared := ⟨⟨B16Ring.AttachmentCosts.edge*7/8, B16Ring.AttachmentCosts.edge*8/8, ⟨1389270, 680835, 0, (-3)/2, (1)/1, [(99, 23835), (100, 26382), (101, 19194), (102, 37550), (103, 8680)]⟩, 947238, 725628, 330187⟩, 1345785, 1124175, 55124⟩
def code7 : CompactData.Payload := ⟨159, "0 @1,5 mf9f 0 l10i jw2x 0 0 0 je30 ixdc 0 ihun i36x 0 0 0 hw78 hped 0 his3 hc9b 0 0 h601 gzzr 0 gtyi go68 @x,5 giix gczv 0 g7ls g2cb 0 0 fwa6 fqcl 0 fkwm ffnj 0 0 0 f9uz f3wb 0 eycq et9b 0 0 eo6t ei5z 0 ecyl e7zq @1t,4 e381 dwpm 0 dr44 dlxs 0 0 dh3g dc0s 0 d737 d2hg 0 0 ctp0 clet 0 cdjc c5y2 @2g,4 bru7 beto aroz 0 a7ss 0 9yy2 9qnu 0 0 0 9j3p 9c0i 0 95ea 8zcl 0 0 8tse 8opt 0 8k3x 8fx8 @37,5 8c66 88hr 0 85w2 833s 0 0 80oy 7ybz 0 7w0w 7sz6 0 0 0 7q3e 7ni9 0 7l94 7j0h 0 0 7h61 7fca 0 7dt2 7cfq 0 0 0 7a8k 78li 0 77pz 77jv 0 77vh 79ga 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked7 : row7.ok code7=true := by native_decide
attribute [irreducible] code7

def row : Fin 8 → Shared := ![row0, row1, row2, row3, row4, row5, row6, row7]

theorem accepted (j : Fin 8) : SharedBounds (row j) := by
  fin_cases j
  · change SharedBounds row0
    exact Shared.accepted checked0
  · change SharedBounds row1
    exact Shared.accepted checked1
  · change SharedBounds row2
    exact Shared.accepted checked2
  · change SharedBounds row3
    exact Shared.accepted checked3
  · change SharedBounds row4
    exact Shared.accepted checked4
  · change SharedBounds row5
    exact Shared.accepted checked5
  · change SharedBounds row6
    exact Shared.accepted checked6
  · change SharedBounds row7
    exact Shared.accepted checked7

theorem slice {x : ℝ} (lo : 0≤x) (hi : x≤(B16Ring.AttachmentCosts.edge:ℝ)) :
    ∃ j : Fin 8,x∈Set.Icc ((row j).base.lo:ℝ) ((row j).base.hi:ℝ) := by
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
end DiskCovering.N26.Residual.B16NineRadial.SharedData
