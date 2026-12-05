module

public import DiskCovering.N18.Lower.Forest.DataDirectDomains
meta import DiskCovering.N18.Lower.Forest.DataDirectDomains
public import DiskCovering.N18.Lower.Forest.DataForce.Block008
meta import DiskCovering.N18.Lower.Forest.DataForce.Block008
public import DiskCovering.N18.Lower.Forest.DataForce.Block009
meta import DiskCovering.N18.Lower.Forest.DataForce.Block009
public import DiskCovering.N18.Lower.Forest.DataForce.Block010
meta import DiskCovering.N18.Lower.Forest.DataForce.Block010

@[expose] public section

namespace DiskCovering.N18.Forest.Data
set_option maxRecDepth 1000000

def directData005Payload : CompactData.Payload := ⟨8011, "28 fv b m 3 0 1 2 3 0 2 c 3 0 b d 3 0 c d 3 2 3 c 3 3 4 h 3 3 c h 3 4 5 h 3 5 6 g 3 5 g h 3 6 7 g 3 7 8 f 3 7 f g 3 8 9 f 3 9 a d 3 9 d e 3 9 e f 3 a b d 3 c d e 3 c e g 3 c g h 3 e f g 3 3 3 1 3 1 b 10rt 12kw 0 c 8 bt 0 d 9 bu fw @30,29 @2w,6 e g h 3 3 5 1 3 1 8 ltb uv4 1 5 2 2 187l 8kn4 0 k 6 bv 0 l c bw 0 6 3 bx fx @3a,2d h 3 f @3a,4 @6a,4 8 ltb uv4 0 5 2 by 0 6 3 bz fy @9a,11 @96,6 6 g h @9a,18 1 1 1 0 1 1 c0 fz @2q,29 @90,9 @2q,6 c1 g1 @eq,1d @em,6 8 f g @eq,n f 3 c f @eu,5 2 2 1 0 2 1 c2 g2 @2q,2d @b6,5 @2q,6 c3 g3 @aw,1d @5g,15 @aw,6 c4 g4 @2q,2d @gm,5 @dm,6 c5 g5 @aw,29 @pm,9 @aw,6 c6 g7 @dm,29 @m2,9 @dm,6 c7 g8 @aw,29 @ls,f c8 ga @dm,29 @ri,9 @oi,6 c9 gh @ls,11 f 3 5 e @4,4 @lw,4 f @lw,5 @10m,6 @lw,8 g @86,d d e f 3 d @10i,8 @u8,6 ca 0 6 3 cb gj @30,1d g 3 6 f @p0,8 @30,t 4 4 1 0 4 1 cc gm @m2,x g 3 4 g @gq,6 @5m,4 6 e @4,4 @16g,6 @rq,4 @m6,6 @dw,e @5q,4 e g h @2q,6 cd gn @jc,19 @2q,10 @18y,6 d e f @5g,6 ce gr @5g,10 e @4,4 @5k,b @86,5 @5g,v @86,8 cf gt @86,1c @2m,12 @86,a cg gw @86,1c @2q,1c ch gz @m2,15 @di,8 @zs,6 @jc,z @1ak,6 ci h2 @gc,19 @g4,6 7 e @4,4 @zw,6 @gc,r 5 7 1 0 7 1 cj h3 @gc,19 @2q,10 @gc,9 @1pa,6 2 maj 4abk 0 a 6 ck 0 b 7 cl h4 @30,29 @m2,9 @30,c cm 0 b 7 cn h5 @bg,15 @1m0,b @60,12 @1m0,6 co ha @mc,1d @bk,7 @1y4,d @mc,l @bg,6 cp hc @e6,1g @2m,y @e6,a cq hd @mc,14 e @4,4 @ea,b @2u,z @1x6,b cr 0 6 3 cs hf @h6,1g @5q,12 @23g,c b 84bf 8kn4 0 m 8 ct 0 n d cu 0 6 3 cv hi @eg,1g @90,12 @20g,6 cw hk @n6,1d @my,6 8 e @4,4 @1po,8 @k6,l @1xq,6 cx hl @jw,1d @2q,w @jw,f cy hm @2q,29 @5g,9 @1xq,6 cz hp @h6,1h @8a,7 @260,9 @mm,l @25w,6 d0 hr @aw,1k @2m,u @aw,a d1 hs @gc,18 e @4,4 @23a,k @mm,l @236,6 d2 hu @dm,1k @5g,y @1xq,6 d3 hv @ls,p e 3 3 c e 3 4 5 e 3 5 6 e @1p6,9 @168,4 @lo,6 g 3 9 f @1us,6 a d h 3 a g h @lw,5 @p2,4 d @2p8,6 6 o 1 0 o 1 d4 hw @2q,1l h @2q,5 9 g h @2u,9 @2q,a g 3 d @2q,8 d5 hx @5g,1h g @2bc,7 @5g,t 7 p 1 0 p 1 d6 hy @2q,1p h @5g,s @2q,6 d7 i0 @aw,1h h @2bc,5 8 g h @8e,5 @2q,t d8 i2 @dm,1d @28i,c @5g,o @86,b d9 i3 @2q,1l h @5g,12 da i4 @2q,2d @dm,b db i5 @ls,15 @r8,6 @1dq,e @j6,4 @86,m e f g @gc,6 dc i6 @2q,1l @dq,4 @5g,q @2q,9 dd i7 @5g,1d h 3 7 g h @124,7 @gc,4 @1d0,6 a d f @ls,9 @28c,4 @ls,9 de i9 @ls,15 h @ze,6 @32o,5 @2q,17 df ia @2q,19 @2m,c @ls,8 @5g,m e @r8,8 dg ib @dm,1d @17k,c @dm,z dh ic @2q,1h @lo,8 f @gc,b @aw,n di id @dm,1l @2q,13 dj if @aw,1h @as,a @17o,a @aw,n dk ig @gc,1l @86,x @1aa,6 dl ih @gc,1h @5c,a @1aa,a @gc,h @1d0,6 dm ii @gc,1h @17g,g f 3 a f @17k,a @5g,d dn ij @gc,1p @2q,t @ty,6 do ik @dm,1p @di,a a @41m,4 @dm,k dp in @ls,19 @37m,8 @8a,k @1aa,h @1nw,6 dq io @2q,1l @1aa,13 dr ip @2q,2d @1nw,b ds iq @gc,1o @24c,4 @1aa,q @1w2,6 dt is @gc,1k @2ko,4 @1aa,10 du iu @ls,11 @3wi,6 @21m,4 @1w2,17 8 q 1 0 q 1 dv iv @2q,1p @1w2,t @2q,6 dw ix @5g,1h @1w2,11 @5g,6 dx iy @86,1d @44k,c @29o,t 9 r 1 0 r 1 dy j0 @2q,1p @1ys,t a s 3 1 s 1 5 7u5 jag 0 t e dz 0 u f e0 j1 @5q,1l @1z2,x @30,c e1 0 u f e2 j3 @gw,1d h @24s,5 @1do,a @rs,p @8q,6 e3 j5 @jm,19 @4d0,g @27i,t b v 1 0 v 1 e4 j6 @2q,1l @8g,z 5 @bg,9 e5 1 u f 9 fa1 jag 0 w g e6 0 x b e7 j7 @3a,2d @eq,7 @3a,4 9 f2h jag 1 y a 5 1ix 3uw 0 z e e8 0 10 h e9 0 f b ea j8 @9a,1h @1po,c @c0,v eb ja @ng,11 @3p6,6 @2e6,5 @198,5 @2ui,c @kq,m e f g @c0,6 ec jb @2q,1l @2bc,x @ng,c ed 0 u f ee jc @5q,1h @kk,4 @kg,s @2h2,5 @t6,6 ef jd @8g,19 h @3rg,b @20u,4 @40g,4 @2ec,p @vw,6 eg jf @n6,11 h @40c,6 @5bk,5 @2q,1b eh"⟩

def directData005Forces : Array RawForce := forceData008 ++ forceData009 ++ forceData010

def directData005Force (i : Nat) : Option RawForce :=
  if i < 400 then none else directData005Forces[i - 400]?

def directData005 := materializeDirects directDomains directData005Force (decodeDirects directData005Payload)

theorem directData005_check : directBlockCheck directData005 80 = true := by native_decide

opaque checkedDirect005 : CheckedDirectBlock 80 :=
  checkedDirectBlock directData005 directData005_check

def records005 : List (Nat × DirectRecord) := checkedDirect005.rows.toList

theorem records005_check : records005.all (fun p => p.2.check) = true :=
  by simpa only [records005, Array.all_toList] using checkedDirect005.checked

theorem records005_length : records005.length = 80 :=
  by simpa only [records005, Array.length_toList] using checkedDirect005.count

def direct00571 : DirectRecord := (checkedDirect005.get ⟨0, by decide⟩).2
theorem direct00571_check : direct00571.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨0, by decide⟩
def direct00572 : DirectRecord := (checkedDirect005.get ⟨1, by decide⟩).2
theorem direct00572_check : direct00572.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨1, by decide⟩
def direct00573 : DirectRecord := (checkedDirect005.get ⟨2, by decide⟩).2
theorem direct00573_check : direct00573.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨2, by decide⟩
def direct00574 : DirectRecord := (checkedDirect005.get ⟨3, by decide⟩).2
theorem direct00574_check : direct00574.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨3, by decide⟩
def direct00575 : DirectRecord := (checkedDirect005.get ⟨4, by decide⟩).2
theorem direct00575_check : direct00575.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨4, by decide⟩
def direct00577 : DirectRecord := (checkedDirect005.get ⟨5, by decide⟩).2
theorem direct00577_check : direct00577.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨5, by decide⟩
def direct00578 : DirectRecord := (checkedDirect005.get ⟨6, by decide⟩).2
theorem direct00578_check : direct00578.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨6, by decide⟩
def direct00579 : DirectRecord := (checkedDirect005.get ⟨7, by decide⟩).2
theorem direct00579_check : direct00579.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨7, by decide⟩
def direct00580 : DirectRecord := (checkedDirect005.get ⟨8, by decide⟩).2
theorem direct00580_check : direct00580.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨8, by decide⟩
def direct00581 : DirectRecord := (checkedDirect005.get ⟨9, by decide⟩).2
theorem direct00581_check : direct00581.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨9, by decide⟩
def direct00583 : DirectRecord := (checkedDirect005.get ⟨10, by decide⟩).2
theorem direct00583_check : direct00583.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨10, by decide⟩
def direct00584 : DirectRecord := (checkedDirect005.get ⟨11, by decide⟩).2
theorem direct00584_check : direct00584.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨11, by decide⟩
def direct00586 : DirectRecord := (checkedDirect005.get ⟨12, by decide⟩).2
theorem direct00586_check : direct00586.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨12, by decide⟩
def direct00593 : DirectRecord := (checkedDirect005.get ⟨13, by decide⟩).2
theorem direct00593_check : direct00593.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨13, by decide⟩
def direct00595 : DirectRecord := (checkedDirect005.get ⟨14, by decide⟩).2
theorem direct00595_check : direct00595.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨14, by decide⟩
def direct00598 : DirectRecord := (checkedDirect005.get ⟨15, by decide⟩).2
theorem direct00598_check : direct00598.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨15, by decide⟩
def direct00599 : DirectRecord := (checkedDirect005.get ⟨16, by decide⟩).2
theorem direct00599_check : direct00599.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨16, by decide⟩
def direct00603 : DirectRecord := (checkedDirect005.get ⟨17, by decide⟩).2
theorem direct00603_check : direct00603.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨17, by decide⟩
def direct00605 : DirectRecord := (checkedDirect005.get ⟨18, by decide⟩).2
theorem direct00605_check : direct00605.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨18, by decide⟩
def direct00608 : DirectRecord := (checkedDirect005.get ⟨19, by decide⟩).2
theorem direct00608_check : direct00608.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨19, by decide⟩
def direct00611 : DirectRecord := (checkedDirect005.get ⟨20, by decide⟩).2
theorem direct00611_check : direct00611.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨20, by decide⟩
def direct00614 : DirectRecord := (checkedDirect005.get ⟨21, by decide⟩).2
theorem direct00614_check : direct00614.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨21, by decide⟩
def direct00615 : DirectRecord := (checkedDirect005.get ⟨22, by decide⟩).2
theorem direct00615_check : direct00615.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨22, by decide⟩
def direct00616 : DirectRecord := (checkedDirect005.get ⟨23, by decide⟩).2
theorem direct00616_check : direct00616.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨23, by decide⟩
def direct00617 : DirectRecord := (checkedDirect005.get ⟨24, by decide⟩).2
theorem direct00617_check : direct00617.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨24, by decide⟩
def direct00622 : DirectRecord := (checkedDirect005.get ⟨25, by decide⟩).2
theorem direct00622_check : direct00622.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨25, by decide⟩
def direct00624 : DirectRecord := (checkedDirect005.get ⟨26, by decide⟩).2
theorem direct00624_check : direct00624.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨26, by decide⟩
def direct00625 : DirectRecord := (checkedDirect005.get ⟨27, by decide⟩).2
theorem direct00625_check : direct00625.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨27, by decide⟩
def direct00627 : DirectRecord := (checkedDirect005.get ⟨28, by decide⟩).2
theorem direct00627_check : direct00627.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨28, by decide⟩
def direct00630 : DirectRecord := (checkedDirect005.get ⟨29, by decide⟩).2
theorem direct00630_check : direct00630.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨29, by decide⟩
def direct00632 : DirectRecord := (checkedDirect005.get ⟨30, by decide⟩).2
theorem direct00632_check : direct00632.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨30, by decide⟩
def direct00633 : DirectRecord := (checkedDirect005.get ⟨31, by decide⟩).2
theorem direct00633_check : direct00633.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨31, by decide⟩
def direct00634 : DirectRecord := (checkedDirect005.get ⟨32, by decide⟩).2
theorem direct00634_check : direct00634.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨32, by decide⟩
def direct00637 : DirectRecord := (checkedDirect005.get ⟨33, by decide⟩).2
theorem direct00637_check : direct00637.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨33, by decide⟩
def direct00639 : DirectRecord := (checkedDirect005.get ⟨34, by decide⟩).2
theorem direct00639_check : direct00639.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨34, by decide⟩
def direct00640 : DirectRecord := (checkedDirect005.get ⟨35, by decide⟩).2
theorem direct00640_check : direct00640.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨35, by decide⟩
def direct00642 : DirectRecord := (checkedDirect005.get ⟨36, by decide⟩).2
theorem direct00642_check : direct00642.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨36, by decide⟩
def direct00643 : DirectRecord := (checkedDirect005.get ⟨37, by decide⟩).2
theorem direct00643_check : direct00643.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨37, by decide⟩
def direct00644 : DirectRecord := (checkedDirect005.get ⟨38, by decide⟩).2
theorem direct00644_check : direct00644.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨38, by decide⟩
def direct00645 : DirectRecord := (checkedDirect005.get ⟨39, by decide⟩).2
theorem direct00645_check : direct00645.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨39, by decide⟩
def direct00646 : DirectRecord := (checkedDirect005.get ⟨40, by decide⟩).2
theorem direct00646_check : direct00646.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨40, by decide⟩
def direct00648 : DirectRecord := (checkedDirect005.get ⟨41, by decide⟩).2
theorem direct00648_check : direct00648.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨41, by decide⟩
def direct00650 : DirectRecord := (checkedDirect005.get ⟨42, by decide⟩).2
theorem direct00650_check : direct00650.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨42, by decide⟩
def direct00651 : DirectRecord := (checkedDirect005.get ⟨43, by decide⟩).2
theorem direct00651_check : direct00651.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨43, by decide⟩
def direct00652 : DirectRecord := (checkedDirect005.get ⟨44, by decide⟩).2
theorem direct00652_check : direct00652.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨44, by decide⟩
def direct00653 : DirectRecord := (checkedDirect005.get ⟨45, by decide⟩).2
theorem direct00653_check : direct00653.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨45, by decide⟩
def direct00654 : DirectRecord := (checkedDirect005.get ⟨46, by decide⟩).2
theorem direct00654_check : direct00654.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨46, by decide⟩
def direct00655 : DirectRecord := (checkedDirect005.get ⟨47, by decide⟩).2
theorem direct00655_check : direct00655.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨47, by decide⟩
def direct00657 : DirectRecord := (checkedDirect005.get ⟨48, by decide⟩).2
theorem direct00657_check : direct00657.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨48, by decide⟩
def direct00658 : DirectRecord := (checkedDirect005.get ⟨49, by decide⟩).2
theorem direct00658_check : direct00658.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨49, by decide⟩
def direct00659 : DirectRecord := (checkedDirect005.get ⟨50, by decide⟩).2
theorem direct00659_check : direct00659.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨50, by decide⟩
def direct00660 : DirectRecord := (checkedDirect005.get ⟨51, by decide⟩).2
theorem direct00660_check : direct00660.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨51, by decide⟩
def direct00661 : DirectRecord := (checkedDirect005.get ⟨52, by decide⟩).2
theorem direct00661_check : direct00661.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨52, by decide⟩
def direct00663 : DirectRecord := (checkedDirect005.get ⟨53, by decide⟩).2
theorem direct00663_check : direct00663.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨53, by decide⟩
def direct00664 : DirectRecord := (checkedDirect005.get ⟨54, by decide⟩).2
theorem direct00664_check : direct00664.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨54, by decide⟩
def direct00665 : DirectRecord := (checkedDirect005.get ⟨55, by decide⟩).2
theorem direct00665_check : direct00665.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨55, by decide⟩
def direct00666 : DirectRecord := (checkedDirect005.get ⟨56, by decide⟩).2
theorem direct00666_check : direct00666.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨56, by decide⟩
def direct00667 : DirectRecord := (checkedDirect005.get ⟨57, by decide⟩).2
theorem direct00667_check : direct00667.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨57, by decide⟩
def direct00668 : DirectRecord := (checkedDirect005.get ⟨58, by decide⟩).2
theorem direct00668_check : direct00668.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨58, by decide⟩
def direct00671 : DirectRecord := (checkedDirect005.get ⟨59, by decide⟩).2
theorem direct00671_check : direct00671.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨59, by decide⟩
def direct00672 : DirectRecord := (checkedDirect005.get ⟨60, by decide⟩).2
theorem direct00672_check : direct00672.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨60, by decide⟩
def direct00673 : DirectRecord := (checkedDirect005.get ⟨61, by decide⟩).2
theorem direct00673_check : direct00673.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨61, by decide⟩
def direct00674 : DirectRecord := (checkedDirect005.get ⟨62, by decide⟩).2
theorem direct00674_check : direct00674.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨62, by decide⟩
def direct00676 : DirectRecord := (checkedDirect005.get ⟨63, by decide⟩).2
theorem direct00676_check : direct00676.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨63, by decide⟩
def direct00678 : DirectRecord := (checkedDirect005.get ⟨64, by decide⟩).2
theorem direct00678_check : direct00678.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨64, by decide⟩
def direct00679 : DirectRecord := (checkedDirect005.get ⟨65, by decide⟩).2
theorem direct00679_check : direct00679.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨65, by decide⟩
def direct00681 : DirectRecord := (checkedDirect005.get ⟨66, by decide⟩).2
theorem direct00681_check : direct00681.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨66, by decide⟩
def direct00682 : DirectRecord := (checkedDirect005.get ⟨67, by decide⟩).2
theorem direct00682_check : direct00682.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨67, by decide⟩
def direct00684 : DirectRecord := (checkedDirect005.get ⟨68, by decide⟩).2
theorem direct00684_check : direct00684.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨68, by decide⟩
def direct00685 : DirectRecord := (checkedDirect005.get ⟨69, by decide⟩).2
theorem direct00685_check : direct00685.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨69, by decide⟩
def direct00687 : DirectRecord := (checkedDirect005.get ⟨70, by decide⟩).2
theorem direct00687_check : direct00687.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨70, by decide⟩
def direct00689 : DirectRecord := (checkedDirect005.get ⟨71, by decide⟩).2
theorem direct00689_check : direct00689.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨71, by decide⟩
def direct00690 : DirectRecord := (checkedDirect005.get ⟨72, by decide⟩).2
theorem direct00690_check : direct00690.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨72, by decide⟩
def direct00691 : DirectRecord := (checkedDirect005.get ⟨73, by decide⟩).2
theorem direct00691_check : direct00691.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨73, by decide⟩
def direct00692 : DirectRecord := (checkedDirect005.get ⟨74, by decide⟩).2
theorem direct00692_check : direct00692.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨74, by decide⟩
def direct00694 : DirectRecord := (checkedDirect005.get ⟨75, by decide⟩).2
theorem direct00694_check : direct00694.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨75, by decide⟩
def direct00695 : DirectRecord := (checkedDirect005.get ⟨76, by decide⟩).2
theorem direct00695_check : direct00695.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨76, by decide⟩
def direct00696 : DirectRecord := (checkedDirect005.get ⟨77, by decide⟩).2
theorem direct00696_check : direct00696.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨77, by decide⟩
def direct00697 : DirectRecord := (checkedDirect005.get ⟨78, by decide⟩).2
theorem direct00697_check : direct00697.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨78, by decide⟩
def direct00699 : DirectRecord := (checkedDirect005.get ⟨79, by decide⟩).2
theorem direct00699_check : direct00699.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect005 ⟨79, by decide⟩

end DiskCovering.N18.Forest.Data
