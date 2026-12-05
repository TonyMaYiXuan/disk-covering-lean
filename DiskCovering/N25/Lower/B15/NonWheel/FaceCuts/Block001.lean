module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block001

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨9275,
    "1b 1c b 0 0 2 8 0 0 6 7 1 6 1 1 2 4 e 6 @b,3 0 0 7 @j,3 8 9 0 0 9 a 0 0 a e 2 8 @t,4 3 @t,r 2 3 4 0 @t,j @2j,4 2 3 5 @x,3 3 4 5 @c,3 @p,d 0 1 \
      @3,3 2 0 0 3 4 6 @x,3 4 5 6 4 b 0 b @p,c 2 3 @t,4 0 @t,5 7 @t,n 0 5 7 8 1d h 1 4 1 0 1 3 e 5 1 5 6 7 5 c 0 c d 0 0 d e 0 @m,4 2 @m,m 8 b 3 @1q,5 \
      4 5 0 0 5 b 3 5 6 @76,4 @4,3 8 @u,3 1 @1g,j @7w,d b 2 6 0 b c 0 @t,c @7w,a @t,g 4 @7w,c @t,5 @7p,7 @6w,4 0 3 5 @70,u 0 4 5 7 0 5 6 8 @6f,4 0 6 7 \
      8 1e e @5b,6 c @5b,5 @1l,8 c 0 @5b,d @3w,9 d 3 @7,3 @3p,6 @4i,b @m,8 @3p,5 2 4 @3t,9 @30,5 4 @s,3 5 @4,5 @34,5 1g a 0 0 1 @ez,4 @8j,f 9 2 5 \
      @cp,6 b @2l,5 @fs,e e 3 7 @3t,5 @fl,e @m,7 @fe,f 0 @m,3 @f7,5 4 @f7,5 9 0 9 @i,5 @7b,7 @m,5 6 @m,g @4l,7 8 1h b @49,4 @e0,4 @e,3 @76,6 @2c,5 d 2 \
      @68,6 @56,8 @x,o @d2,5 @t,p 5 @5z,g @p,8 @5g,25 1i k @jg,n @62,4 7 9 @5,3 @el,d @aj,6 @k9,n @bq,t 5 @b4,e 1 @da,4 0 0 e 0 1 @25,4 @c,4 @5y,e \
      @1c,j 8 @1c,b @c,3 @1c,f @mw,m @91,8 5 6 1 @q,i @2o,d 6 7 @2o,a @c,5 @9y,f @j1,7 @9w,m @jn,5 @jj,a @mn,5 1j f @9m,8 @7d,7 @dy,a @9m,y @1f,f \
      @83,m @6r,7 @2n,h @11j,j @21,a @64,1s @68,5 1k i @yk,18 @e4,5l @18n,6 9 @k4,8 @10y,e @18n,w @11n,c 1l s 1 d @u2,i @7s,7 @1a7,g @12d,a @5c,8 \
      @1o,m @5g,4 @1o,1i @74,6 @1o,10 @1ia,l @k0,4 a @k0,d @1o,m @1j5,k @1o,11 @nc,4 @12,7 @aq,a @5m,4 @11a,g @7a,18 @1o,h @7a,14 @1dt,l @7w,5 @cw,1k \
      @m8,1d 0 8 9 1 @2m,e @7s,6 @3q,n @60,12 @om,q @34,8 @20,b @34,r @94,14 @p2,1k @3y,6 @2u,d @eu,7 @1mx,n 1m d @13e,a c @w,4 @1wg,f @m,j @xw,i \
      @137,v @1u,f @mg,7 @m,c @ue,15 0 4 @5f,7 5 7 8 1n j @57,1e @ij,6 @57,6 @u,4 @g5,1d @12d,m @ed,q @79,17 @d7,1v @7w,7 @d7,6 1o c @1vn,a a 2 5 \
      @9c,6 @26z,d @1gs,r @1wc,9 @1m,n @97,e @11,b @1x5,a @1m,m @1hd,q @25w,b @260,6 @1m9,7 1p e @5k,z @10o,e @46,9 @5k,2p @t,j @5k,i @oj,e 1q @bc,5 \
      @nb,e @tf,4 a 2 6 @23,5 @2en,7 0 1 2 4 @de,4 @250,7 7 @8g,a @1oi,4 @m,5 5 @m,g @rm,9 @2hj,b 1r f @299,4 @2tm,8 @2i,d 3 @2i,c @27e,f 8 @i,7 @h7,8 \
      5 @27e,8 @2sj,f @2rm,t @t,4 6 @2sf,q @4l,a 1s e @4l,6 @4h,1n @2bv,n @22h,e @30,4 1t g @2hn,1q @2q8,9 @2hv,s @5f,4 @5b,2e 1u @gy,4 @cs,i 5 @fa,g \
      @350,1f a @p,e @350,12 @4a,a 1v @2c6,6 @us,7 @37,a @186,c @2w,8 @ko,14 @32m,c @7i,k 1w @38g,9 @av,4 @24s,4 6 d @1so,a @3u,l @18,h @38g,g @u,f \
      @4g,1p 1x @3ic,9 @bu,25 @3gu,1j 1y @11n,5 @vv,i @3cw,8 @ow,p @3dp,1t 1z @bs,r @ac,i @3ex,z @bs,z @3f1,9 @df,4 @bs,v 20 d @t1,i c 2 @1i4,a @sx,h \
      @t,g @9g,s @tm,i @1q,b @tm,5 @es,9 @p,c @53,i @1rw,9 21 @xw,j @4v,1a @1dj,c @11,c @yl,p @4z,1q @a2,a 22 @3p3,5 @ly,5 @15z,u @19u,4 @1zg,9 @19u,c \
      @1aj,s @19q,t 23 9 @3f,5 @19a,10 @3l5,19 24 @3ql,2k @18q,x @4r,19 25 @wg,6 @wc,11 @ap,o @182,1y 26 b @17c,n @12o,x @3mw,16 27 c @v4,p @162,1h \
      @3e,16 28 a @a0,25 @168,1j 29 a @3m,9 @4qw,6 @3m,f @2n6,8 @1a2,a @3i9,1v 2a v @3i9,51 @1b3,m d @yb,4 @8r,i @3h7,53 @68,n @u3,9 @ea,f c @o,3 \
      @17u,g @1id,w @3jh,1p 3 @32m,b @a8,5 @3in,2g @3hx,2d @ut,u 5 @ga,b 6 7 @48n,5 @94,7 3 @35k,b @h2,6 @3in,1g @os,5 2b i @471,53 @lw,3a @j0,1o \
      @hs,1o @h2,1n @1b9,m e @25n,4 @1vh,7 @156,e e 2 @p,6 @4vm,r 2c 9 @17q,22 @23p,c 2d @2d0,1a @wb,1o @tj,q @3vf,z @q7,l @7e,d @25f,j @3v4,19 @po,5 \
      2e d @4n,1g @ds,z @3yy,1d 2f @43s,5 @2ib,a a @3oq,4 @1vf,11 @3vg,g 2g @1xh,d @22,j @gh,w @29,8 @1ni,15 2h h @1hw,1s @2un,14 @4d8,6 @ap,4 @2y,c \
      @15y,1l @4bi,5 @26,g @3zg,r @6m,5 2i a @9s,1z @pk,c 2j @3hk,5 @7b,m @6p,37 @md,d 2k @2b6,5 @3q,i @ij,b @2e,1a @2i,5 2l @4x2,6 @4j2,9 8 3 3 4 \
      @64,5 @33u,d 8 2 @l,5 @90,9 @3da,f 0 @37,4 @9f,5 @2xh,i 2m @53,5 @2p,i @1w,18 2n @4d4,n @3h9,n @23,s"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block001
