module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block008

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨8835,
    "1a ao d 0 0 1 7 0 0 2 8 0 0 6 @8,3 6 8 1 6 1 1 3 4 e 6 @f,5 7 @n,3 8 9 0 0 9 a 0 0 a e 2 8 1 5 1 2 3 5 1 8 @l,a @1m,5 1 0 @p,3 3 4 6 3 a @h,9 0 1 \
      2 0 0 2 3 @p,5 5 @p,n 4 @p,l 0 4 5 7 0 5 6 8 0 5 7 8 0 6 7 8 ap @4j,i 5 @4j,7 5 6 1 1 5 6 7 5 c 0 c d 0 0 d e 0 1 4 @4g,c 0 3 @5c,4 1 0 1 6 \
      @4d,8 b 0 0 b @3s,g @t,3 @3s,6 @t,m @4l,7 @t,j @4p,g aq @4p,5 1 5 1 0 2 8 c 4 0 3 4 @4m,4 @1p,9 c @6q,4 @q,b @2f,a @q,f @35,b c 0 @6r,9 @25,5 \
      @ba,8 d 3 @7,3 @6n,p @48,5 4 @y,3 5 @4,5 @4c,5 ar @x,3 @8x,6 @dc,1i 0 3 4 6 0 3 5 6 0 4 @4,5 7 @6s,4 as c @fs,q b 2 6 @5b,5 @bc,8 6 @2g,g @9c,c \
      @2k,h @9g,a at c @7w,4 1 7 a 2 0 1 2 1 @1x,e 1 4 @8m,7 4 5 0 0 5 b @1u,4 @8i,x @30,j @84,9 au 6 @h5,8 @1o,e @84,4 e @9o,4 2 3 5 @9k,7 8 av @18,5 \
      1 6 @3m,c @j,3 @1c,9 c 2 @eh,4 @1x,f d 2 @3o,6 @20,b aw @kd,9 @1b,g 1 @43,4 0 0 e 0 1 @q,j 8 @q,f @ll,i @1g,g 6 7 @1g,7 @3i,4 @lt,2r ax @q,4 \
      @81,f 9 2 5 @e5,a c @24,4 @i2,j @85,d @jt,e ay d @dv,4 @el,5 @32,4 3 9 3 4 @29,6 @8v,33 @j5,o az a @x6,g 0 1 3 4 @9c,t @kw,g b0 @z1,h @1v,5 \
      @yf,3g b1 @ir,a 6 @9i,7 @1a,c 3 7 2 4 @83,6 @9l,7 @t,k @5h,4 @hl,2v 1 6 @bx,7 @3s,k b2 g @g2,5 3 e 5 @ds,e @j0,5 @un,4 @q,j @yr,b 4 @w2,4 @y,g \
      @m,5 @fg,5 c @v9,4 @m,b @g2,6 @m,d @74,1l @lo,b @be,9 b3 @5q,2l @zf,c @101,m 1 3 @if,8 @ib,9 @i,3 4 @i,d @54,k b4 f @1o5,k @3a,e @1at,c @1oy,1k \
      @3v,7 @1pn,1u @ho,5 4 @p,i 0 3 4 @t,6 7 4 b @c2,i @t,3 @6u,c b5 h @by,2b 5 @8o,7 @1sa,14 @m,3 @7p,a @uh,1u @da,k b6 e @1s7,i @1rh,d @1iv,7 @9g,8 \
      @1rd,i @ei,a @1rd,b @1rz,15 @6c,m @1sl,k b7 b @1sl,c @hs,2w @18e,8 @gm,7 @ft,m @gm,v 7 8 b8 @ge,n @ga,1l @76,d @1xb,i @1y4,1j @t,4 @7a,e @1yx,j \
      @7e,t @1an,g b9 f @1zm,r @q,d @3c,c 1 5 0 a b 1 @1ml,c 4 0 @39,6 @212,y @i7,14 @1lj,b @h7,h ba @1q3,6 3 e 5 0 5 c @10,4 @bz,f @m,e @if,9 @bv,7 \
      @1g,f @s5,8 @3i,5 c 2 @p,a @ay,1t @2cf,c bb @q,4 @26n,9 @178,14 @1sw,5 2 4 @25d,9 bc a @1ll,4 @6x,6 @275,c @1yf,8 @205,8 @x,o @28z,u @j9,4 @1m,p \
      @87,d @29s,g @4j,b bd k @13t,1g @2n,g @229,t @q,b @1g,f @22z,g @q,i @16h,1c @2s,g @24b,9 @251,v @f2,4 @16x,21 be c @kw,a @2d3,5 @ds,c @l0,9 @q,c \
      @2ej,u @ll,9 @1f,f @14m,j @di,h @pa,e bf @dq,n @iv,5 @ta,b @3s,d @ef,6m @13s,1d bg o 1 d @rp,i @2el,k @12u,8 @18h,d @1o,m @2bo,h @1o,15 @2dc,j \
      @1o,l @du,t d @wl,i @45,18 @1o,h @45,14 @1an,l 1 d @yx,i @9r,15 @iq,1g @34,m @5e,12 @ke,1g @34,k @8i,14 @kq,1v @th,g bh @xr,b @1in,12 @1ij,n \
      @2sc,b @1c,b @3i,i @1h2,9 bi @1f4,b a 2 @1py,4 @273,6 @1as,c @1f4,9 @x,j @29k,9 @g0,5 @x,b @1f0,a @1i,k @11m,12 @7x,6 bj e @4j,t @1vp,9 @nr,d a \
      2 @19a,4 @54,2i @8c,k @dh,v bk @3fw,j 2 4 @3g0,9 4 @s,3 @7f,5 @2xp,c @2y7,e @2kf,k bm @2xp,h @2e,9 @1wf,4 @2e,9 @2en,j @4m2,20 @2wf,1x bn @5k,q \
      @2u3,3d bo i @pj,a 6 0 @1dd,4 6 d @1na,i @q,c @2vb,1c 1 5 0 c d 1 @22b,e @26,7 @2m7,f @3m,f @7w,1f @6a,k bp @2vn,9 @fq,1q @2ud,1y bq @n9,4 @m6,r \
      @2ru,5 @2g0,b @4pv,x @2qy,19 br j @dq,m 1 d 0 @dv,4 @38,4 @7u,h @vv,k @eo,g @2t8,27 @4g,i @2ib,l @306,8 @g7,11 @xf,j @7r,9 bs d @2mq,i @2rp,e \
      @1od,f @t,b @3cg,d @11,p 1 2 @hi,b @p,c @af,8 @53i,1a 7 8 bu @2tn,9 @12a,u @4yi,c bv c @1g,h @lm,s @4f2,9 5 3 9 @p,e @10v,b @11k,m @10v,1t bw \
      @10r,9 @ep,4 @1w6,8 @4t,a @m,5 @1qk,7 @5f,b @7f,a @1re,9 @u,b @2oj,29 bx s @27h,12 @5o5,e @1ru,c @12x,n @25q,11 @2e,n @1o,13 @5qr,d @1vw,h @t9,e \
      @374,m @42,l @fg,9 @16l,7 c @1o,17 @5w9,12 @2a,17 @1b1,1o @2e8,12 @as,p @1o,11 @as,o @kw,j @2f2,11 @2a,n @2dm,11 @5m,17 @ge,16 @1jr,u @pw,r \
      @oa,g by a @xj,22 @11r,4 @1j9,1q bz f @5rq,c @2z,b @xc,2d @1ka,1d"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block008
