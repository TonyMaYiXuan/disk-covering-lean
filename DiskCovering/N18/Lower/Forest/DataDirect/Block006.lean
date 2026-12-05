module

public import DiskCovering.N18.Lower.Forest.DataDirectDomains
meta import DiskCovering.N18.Lower.Forest.DataDirectDomains
public import DiskCovering.N18.Lower.Forest.DataForce.Block010
meta import DiskCovering.N18.Lower.Forest.DataForce.Block010
public import DiskCovering.N18.Lower.Forest.DataForce.Block011
meta import DiskCovering.N18.Lower.Forest.DataForce.Block011
public import DiskCovering.N18.Lower.Forest.DataForce.Block012
meta import DiskCovering.N18.Lower.Forest.DataForce.Block012

@[expose] public section

namespace DiskCovering.N18.Forest.Data
set_option maxRecDepth 1000000

def directData006Payload : CompactData.Payload := ⟨8231, "28 jg b m 3 0 1 2 3 0 2 c 3 0 b d 3 0 c d 3 2 3 c 3 3 4 e 3 3 c e 3 4 5 e 3 5 6 h 3 5 e h 3 6 7 h 3 7 8 f 3 7 f g 3 7 g h 3 8 9 f 3 9 a f 3 a b d 3 a d f 3 c d e 3 d e f 3 e f g 3 e g h 9 r 1 0 r 1 ei jh @2q,11 g 3 5 e g 3 6 7 g @2q,9 @2m,6 h 3 9 f h @2q,7 h @2q,9 d f h @2u,4 a s 3 1 s 1 9 f2h jag 0 y a ej 0 f b ek ji @30,1l h 3 8 f h @34,5 @30,p 5 1 s 1 3 47z jag 0 11 i el 1 12 j 5 81p jag 0 13 k em 0 14 f en jj @6a,1d h @8w,9 @3a,6 @90,m f g h @3a,6 2 av 2et 0 15 6 eo 1 16 7 7 2bz 3uw 0 17 l ep 0 18 m eq jk @9k,19 h 3 6 g @ce,4 @3a,13 @9k,4 5 7u5 jag 0 t e er 0 u f es jm @fa,1d @f6,a 8 f g @fa,s @6a,c et 1 16 7 9 fa1 jag 0 19 n eu 0 x b ev jn @ik,15 g 3 5 g @io,8 @9k,11 8 q 1 0 q 1 ew jo @la,1d @5w,a 8 g @ca,q e @2q,8 ex jp @la,1d @l6,6 @8m,6 @la,t @5g,6 ey jr @hq,1l @hm,6 @o0,a @hq,t ez 1 16 7 @l0,4 1a o f0 0 14 f f1 js @hq,1l @3a,x b v 1 0 v 1 f2 ju @hg,1l @hc,6 9 f g @hg,10 f3 @hg,9 f4 0 x b f5 jv @eq,1h @em,a @3a,r @hg,6 f6 jw @eq,1h h @hc,7 @bw,a a f @100,a @k6,d f7 jx @eq,1p @2q,t 9 r 3 1 r 1 a 3o11 4abk 0 1b 4 f8 0 1c 5 f9 jy @bq,1p @bm,a a f g @n6,g @18g,6 fa jz @b6,1p @2q,t @sm,6 fb k1 @n6,15 f 3 5 f @ba,s @1b6,e @vc,5 3 1 q 1 4 1f7v 4abk 0 1d p fc 0 1e q fd k2 @30,1h @bk,k @1e6,c g 3 d @1gw,8 fe k3 @2q,2d @5q,5 @e6,c ff 0 1c 5 fg k4 @jw,1k @1k0,4 @1gw,u @142,6 fh k6 @jw,1g @1pc,4 f @5q,u e f g @jw,c fi 0 1c 5 fj k9 @mw,x f 3 4 @ec,4 6 f 3 6 7 f @1d2,6 @1pm,5 @14c,7 g @bg,p c 1f 1 0 1f 1 fk ka @2q,2d @h6,5 @2q,6 fl kb @5g,1l @jw,s @5g,b fm kd @86,1d @b6,7 @jm,y d 1g 1 0 1g 1 fn kf @aw,19 g 3 6 @234,4 @1fc,5 @86,x @198,6 fo kg @2q,1l @86,x @208,c fp @208,9 fq 0 14 f fr kh @3a,2d @vc,5 @23i,c fs 1 12 j @1ty,4 1h r ft 0 x b fu ki @9a,1h @vm,17 fv kk @mw,15 g @11c,17 @yc,5 @1wo,6 fw kl @2q,2d @142,h fx 0 1e q fy km @5q,1h @142,17 fz kn @2q,2d @142,7 @2no,4 g0 ko @n6,x g 3 4 @27q,4 6 @1ci,8 @y6,4 f @kg,6 @13s,10 g1 kp @2q,1h @13w,4 @13s,z @2t4,4 g2 kq @5g,15 @5c,6 @sm,6 @5g,4 @2t4,x @21u,6 g3 kr @2q,1l @2su,13 @2pk,6 g4 1 16 7 4 34b 9n8 0 1i s g5 0 1j q g6 ks @60,1h @8q,13 @1we,a g7 0 1c 5 g8 ku @eg,15 h @2ma,b @34y,4 @1l8,4 @34u,q @h6,9 g9 kv @mm,x h 3 4 e h @1ic,6 @2p0,5 @bq,6 @34y,a @37k,v ga kw @2q,15 @2m,6 @2y0,6 @2q,17 gb kx @5g,11 g 3 4 g @2u,8 @86,15 @1ci,6 gc ky @5g,19 @5c,a @2ae,6 @3fq,t @1f8,6 gd kz @mm,19 @as,g @3fq,t @1q4,6 ge l0 @2q,1l @3fg,x c 1f 3 1 1f 1 3 7cn uv4 0 1k i gf 0 1l j gg l1 @5q,1d @3f6,15 @1vu,6 gh l2 @8g,19 @3em,1b @3hw,a gi @sc,9 gj 0 1j q gk l3 @bq,15 @pc,c @60,11 @38w,6 gl l5 @mm,1h @p8,6 @3hm,17 gm @yc,9 gn 0 1j q go l6 @kg,1d @3kw,15 @f0,c gp 0 1l j gq l7 @f0,1l @ew,6 @3cg,r @i0,c gr 0 1l j gs l8 @fa,1l @30,x b v 3 1 v 1 9 nih uv4 0 1m a gt 0 h b gu l9 @ca,1l @3cg,x @30,c gv 0 h b gw la @c0,1l @3fg,x @r0,c gx 0 1l j gy lb @c0,1p @bw,a @3cg,j @2eo,6 gz ld @nq,11 f 3 4 f @2u,w @1ri,c @2he,b h0 le @2q,2d @36q,5 @2k4,6 h1 lf @k6,1g @2k8,4 @2y0,y d 1g 3 1 1g 1 b 42hp 4abk 0 1n 8 h2 0 1o 9 h3 lh @n6,p g 3 3 c h 3 3 g h @3l0,5 @15a,6 e 3 6 7 e @1li,6 e @1um,8 @1g2,e c e h @na,6 @2pu,8 h4 li @mw,p h @2q,5 @2m,8 @1g2,6 @2q,10 g 3 c g @2u,5 @2sk,6 h5 lk @2q,11 @2m,k @396,4 @3ng,c @3nc,6 @5g,8 d @1dc,8 h6 lm @2q,1d g 3 7 e @pc,q @86,9 @1g2,8 h7 ln @2q,1p @3ss,i @2q,b @30q,6 h8 lo @5g,1h @4yc,8 @86,t @1qy,6 h9 lq @aw,19 f 3 6 @2m,4 @2ga,5 @aw,x @53y,6 6 1 2 0 1p t ha 0 1q u hb lr @30,1h @3hg,c @dw,p @3ss,6 hc lt @gm,19 g 3 6 e @1u2,4 @1fi,q @dw,b @36g,c hd @336,9 he 0 x b hf lu @3a,1l @h6,x @4lo,6 hg lv @mm,15 f @44m,5 @2s0,a @mm,x @4ue,6 hh lw @2q,1h @bg,17 hi lx @mm,15 @4l8,c @2ga,q @mm,b @32w,6 hj ly @2q,1h @e6,11 @4co,c hk 0 1e q hl lz @mw,p @138,c @134,6 @52y,6 @138,4 e @1ze,6 e @138,t @4tk,6 hm m0 @mm,x @134,a @2q,12 @138,9 @4tk,6 hn m2 @mm,x @2m,a @5gg,6 @2q,1b ho m3 @2q,15 @2m,k g @550,b @jc,n hp m5 @2q,1h g 3 8 e @10e,c @138,l @3p8,6 hq m6 @2q,1l @5ja,8 @os,v hr m7 @gc,1h @1jk,11 @3m8,6 hs"⟩

def directData006Forces : Array RawForce := forceData010 ++ forceData011 ++ forceData012

def directData006Force (i : Nat) : Option RawForce :=
  if i < 500 then none else directData006Forces[i - 500]?

def directData006 := materializeDirects directDomains directData006Force (decodeDirects directData006Payload)

theorem directData006_check : directBlockCheck directData006 80 = true := by native_decide

opaque checkedDirect006 : CheckedDirectBlock 80 :=
  checkedDirectBlock directData006 directData006_check

def records006 : List (Nat × DirectRecord) := checkedDirect006.rows.toList

theorem records006_check : records006.all (fun p => p.2.check) = true :=
  by simpa only [records006, Array.all_toList] using checkedDirect006.checked

theorem records006_length : records006.length = 80 :=
  by simpa only [records006, Array.length_toList] using checkedDirect006.count

def direct00700 : DirectRecord := (checkedDirect006.get ⟨0, by decide⟩).2
theorem direct00700_check : direct00700.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨0, by decide⟩
def direct00701 : DirectRecord := (checkedDirect006.get ⟨1, by decide⟩).2
theorem direct00701_check : direct00701.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨1, by decide⟩
def direct00702 : DirectRecord := (checkedDirect006.get ⟨2, by decide⟩).2
theorem direct00702_check : direct00702.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨2, by decide⟩
def direct00703 : DirectRecord := (checkedDirect006.get ⟨3, by decide⟩).2
theorem direct00703_check : direct00703.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨3, by decide⟩
def direct00704 : DirectRecord := (checkedDirect006.get ⟨4, by decide⟩).2
theorem direct00704_check : direct00704.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨4, by decide⟩
def direct00706 : DirectRecord := (checkedDirect006.get ⟨5, by decide⟩).2
theorem direct00706_check : direct00706.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨5, by decide⟩
def direct00707 : DirectRecord := (checkedDirect006.get ⟨6, by decide⟩).2
theorem direct00707_check : direct00707.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨6, by decide⟩
def direct00708 : DirectRecord := (checkedDirect006.get ⟨7, by decide⟩).2
theorem direct00708_check : direct00708.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨7, by decide⟩
def direct00709 : DirectRecord := (checkedDirect006.get ⟨8, by decide⟩).2
theorem direct00709_check : direct00709.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨8, by decide⟩
def direct00711 : DirectRecord := (checkedDirect006.get ⟨9, by decide⟩).2
theorem direct00711_check : direct00711.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨9, by decide⟩
def direct00712 : DirectRecord := (checkedDirect006.get ⟨10, by decide⟩).2
theorem direct00712_check : direct00712.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨10, by decide⟩
def direct00714 : DirectRecord := (checkedDirect006.get ⟨11, by decide⟩).2
theorem direct00714_check : direct00714.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨11, by decide⟩
def direct00715 : DirectRecord := (checkedDirect006.get ⟨12, by decide⟩).2
theorem direct00715_check : direct00715.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨12, by decide⟩
def direct00716 : DirectRecord := (checkedDirect006.get ⟨13, by decide⟩).2
theorem direct00716_check : direct00716.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨13, by decide⟩
def direct00717 : DirectRecord := (checkedDirect006.get ⟨14, by decide⟩).2
theorem direct00717_check : direct00717.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨14, by decide⟩
def direct00718 : DirectRecord := (checkedDirect006.get ⟨15, by decide⟩).2
theorem direct00718_check : direct00718.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨15, by decide⟩
def direct00719 : DirectRecord := (checkedDirect006.get ⟨16, by decide⟩).2
theorem direct00719_check : direct00719.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨16, by decide⟩
def direct00721 : DirectRecord := (checkedDirect006.get ⟨17, by decide⟩).2
theorem direct00721_check : direct00721.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨17, by decide⟩
def direct00722 : DirectRecord := (checkedDirect006.get ⟨18, by decide⟩).2
theorem direct00722_check : direct00722.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨18, by decide⟩
def direct00723 : DirectRecord := (checkedDirect006.get ⟨19, by decide⟩).2
theorem direct00723_check : direct00723.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨19, by decide⟩
def direct00724 : DirectRecord := (checkedDirect006.get ⟨20, by decide⟩).2
theorem direct00724_check : direct00724.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨20, by decide⟩
def direct00726 : DirectRecord := (checkedDirect006.get ⟨21, by decide⟩).2
theorem direct00726_check : direct00726.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨21, by decide⟩
def direct00729 : DirectRecord := (checkedDirect006.get ⟨22, by decide⟩).2
theorem direct00729_check : direct00729.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨22, by decide⟩
def direct00730 : DirectRecord := (checkedDirect006.get ⟨23, by decide⟩).2
theorem direct00730_check : direct00730.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨23, by decide⟩
def direct00731 : DirectRecord := (checkedDirect006.get ⟨24, by decide⟩).2
theorem direct00731_check : direct00731.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨24, by decide⟩
def direct00733 : DirectRecord := (checkedDirect006.get ⟨25, by decide⟩).2
theorem direct00733_check : direct00733.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨25, by decide⟩
def direct00735 : DirectRecord := (checkedDirect006.get ⟨26, by decide⟩).2
theorem direct00735_check : direct00735.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨26, by decide⟩
def direct00736 : DirectRecord := (checkedDirect006.get ⟨27, by decide⟩).2
theorem direct00736_check : direct00736.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨27, by decide⟩
def direct00737 : DirectRecord := (checkedDirect006.get ⟨28, by decide⟩).2
theorem direct00737_check : direct00737.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨28, by decide⟩
def direct00738 : DirectRecord := (checkedDirect006.get ⟨29, by decide⟩).2
theorem direct00738_check : direct00738.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨29, by decide⟩
def direct00740 : DirectRecord := (checkedDirect006.get ⟨30, by decide⟩).2
theorem direct00740_check : direct00740.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨30, by decide⟩
def direct00741 : DirectRecord := (checkedDirect006.get ⟨31, by decide⟩).2
theorem direct00741_check : direct00741.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨31, by decide⟩
def direct00742 : DirectRecord := (checkedDirect006.get ⟨32, by decide⟩).2
theorem direct00742_check : direct00742.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨32, by decide⟩
def direct00743 : DirectRecord := (checkedDirect006.get ⟨33, by decide⟩).2
theorem direct00743_check : direct00743.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨33, by decide⟩
def direct00744 : DirectRecord := (checkedDirect006.get ⟨34, by decide⟩).2
theorem direct00744_check : direct00744.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨34, by decide⟩
def direct00745 : DirectRecord := (checkedDirect006.get ⟨35, by decide⟩).2
theorem direct00745_check : direct00745.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨35, by decide⟩
def direct00746 : DirectRecord := (checkedDirect006.get ⟨36, by decide⟩).2
theorem direct00746_check : direct00746.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨36, by decide⟩
def direct00747 : DirectRecord := (checkedDirect006.get ⟨37, by decide⟩).2
theorem direct00747_check : direct00747.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨37, by decide⟩
def direct00748 : DirectRecord := (checkedDirect006.get ⟨38, by decide⟩).2
theorem direct00748_check : direct00748.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨38, by decide⟩
def direct00750 : DirectRecord := (checkedDirect006.get ⟨39, by decide⟩).2
theorem direct00750_check : direct00750.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨39, by decide⟩
def direct00751 : DirectRecord := (checkedDirect006.get ⟨40, by decide⟩).2
theorem direct00751_check : direct00751.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨40, by decide⟩
def direct00752 : DirectRecord := (checkedDirect006.get ⟨41, by decide⟩).2
theorem direct00752_check : direct00752.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨41, by decide⟩
def direct00753 : DirectRecord := (checkedDirect006.get ⟨42, by decide⟩).2
theorem direct00753_check : direct00753.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨42, by decide⟩
def direct00754 : DirectRecord := (checkedDirect006.get ⟨43, by decide⟩).2
theorem direct00754_check : direct00754.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨43, by decide⟩
def direct00755 : DirectRecord := (checkedDirect006.get ⟨44, by decide⟩).2
theorem direct00755_check : direct00755.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨44, by decide⟩
def direct00756 : DirectRecord := (checkedDirect006.get ⟨45, by decide⟩).2
theorem direct00756_check : direct00756.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨45, by decide⟩
def direct00757 : DirectRecord := (checkedDirect006.get ⟨46, by decide⟩).2
theorem direct00757_check : direct00757.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨46, by decide⟩
def direct00758 : DirectRecord := (checkedDirect006.get ⟨47, by decide⟩).2
theorem direct00758_check : direct00758.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨47, by decide⟩
def direct00759 : DirectRecord := (checkedDirect006.get ⟨48, by decide⟩).2
theorem direct00759_check : direct00759.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨48, by decide⟩
def direct00761 : DirectRecord := (checkedDirect006.get ⟨49, by decide⟩).2
theorem direct00761_check : direct00761.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨49, by decide⟩
def direct00762 : DirectRecord := (checkedDirect006.get ⟨50, by decide⟩).2
theorem direct00762_check : direct00762.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨50, by decide⟩
def direct00763 : DirectRecord := (checkedDirect006.get ⟨51, by decide⟩).2
theorem direct00763_check : direct00763.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨51, by decide⟩
def direct00764 : DirectRecord := (checkedDirect006.get ⟨52, by decide⟩).2
theorem direct00764_check : direct00764.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨52, by decide⟩
def direct00765 : DirectRecord := (checkedDirect006.get ⟨53, by decide⟩).2
theorem direct00765_check : direct00765.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨53, by decide⟩
def direct00766 : DirectRecord := (checkedDirect006.get ⟨54, by decide⟩).2
theorem direct00766_check : direct00766.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨54, by decide⟩
def direct00767 : DirectRecord := (checkedDirect006.get ⟨55, by decide⟩).2
theorem direct00767_check : direct00767.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨55, by decide⟩
def direct00769 : DirectRecord := (checkedDirect006.get ⟨56, by decide⟩).2
theorem direct00769_check : direct00769.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨56, by decide⟩
def direct00770 : DirectRecord := (checkedDirect006.get ⟨57, by decide⟩).2
theorem direct00770_check : direct00770.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨57, by decide⟩
def direct00771 : DirectRecord := (checkedDirect006.get ⟨58, by decide⟩).2
theorem direct00771_check : direct00771.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨58, by decide⟩
def direct00773 : DirectRecord := (checkedDirect006.get ⟨59, by decide⟩).2
theorem direct00773_check : direct00773.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨59, by decide⟩
def direct00774 : DirectRecord := (checkedDirect006.get ⟨60, by decide⟩).2
theorem direct00774_check : direct00774.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨60, by decide⟩
def direct00776 : DirectRecord := (checkedDirect006.get ⟨61, by decide⟩).2
theorem direct00776_check : direct00776.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨61, by decide⟩
def direct00778 : DirectRecord := (checkedDirect006.get ⟨62, by decide⟩).2
theorem direct00778_check : direct00778.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨62, by decide⟩
def direct00779 : DirectRecord := (checkedDirect006.get ⟨63, by decide⟩).2
theorem direct00779_check : direct00779.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨63, by decide⟩
def direct00780 : DirectRecord := (checkedDirect006.get ⟨64, by decide⟩).2
theorem direct00780_check : direct00780.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨64, by decide⟩
def direct00782 : DirectRecord := (checkedDirect006.get ⟨65, by decide⟩).2
theorem direct00782_check : direct00782.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨65, by decide⟩
def direct00783 : DirectRecord := (checkedDirect006.get ⟨66, by decide⟩).2
theorem direct00783_check : direct00783.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨66, by decide⟩
def direct00785 : DirectRecord := (checkedDirect006.get ⟨67, by decide⟩).2
theorem direct00785_check : direct00785.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨67, by decide⟩
def direct00786 : DirectRecord := (checkedDirect006.get ⟨68, by decide⟩).2
theorem direct00786_check : direct00786.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨68, by decide⟩
def direct00787 : DirectRecord := (checkedDirect006.get ⟨69, by decide⟩).2
theorem direct00787_check : direct00787.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨69, by decide⟩
def direct00788 : DirectRecord := (checkedDirect006.get ⟨70, by decide⟩).2
theorem direct00788_check : direct00788.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨70, by decide⟩
def direct00789 : DirectRecord := (checkedDirect006.get ⟨71, by decide⟩).2
theorem direct00789_check : direct00789.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨71, by decide⟩
def direct00790 : DirectRecord := (checkedDirect006.get ⟨72, by decide⟩).2
theorem direct00790_check : direct00790.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨72, by decide⟩
def direct00791 : DirectRecord := (checkedDirect006.get ⟨73, by decide⟩).2
theorem direct00791_check : direct00791.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨73, by decide⟩
def direct00792 : DirectRecord := (checkedDirect006.get ⟨74, by decide⟩).2
theorem direct00792_check : direct00792.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨74, by decide⟩
def direct00794 : DirectRecord := (checkedDirect006.get ⟨75, by decide⟩).2
theorem direct00794_check : direct00794.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨75, by decide⟩
def direct00795 : DirectRecord := (checkedDirect006.get ⟨76, by decide⟩).2
theorem direct00795_check : direct00795.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨76, by decide⟩
def direct00797 : DirectRecord := (checkedDirect006.get ⟨77, by decide⟩).2
theorem direct00797_check : direct00797.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨77, by decide⟩
def direct00798 : DirectRecord := (checkedDirect006.get ⟨78, by decide⟩).2
theorem direct00798_check : direct00798.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨78, by decide⟩
def direct00799 : DirectRecord := (checkedDirect006.get ⟨79, by decide⟩).2
theorem direct00799_check : direct00799.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨79, by decide⟩

end DiskCovering.N18.Forest.Data
