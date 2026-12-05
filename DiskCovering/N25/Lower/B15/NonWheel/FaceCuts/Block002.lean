module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block002

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨8739,
    "1b 2o b 0 0 6 7 @4,3 8 0 1 2 4 0 1 3 4 0 2 @4,5 5 0 3 5 6 0 4 5 7 0 5 @s,3 5 7 8 0 6 7 8 2p b 1 6 1 0 1 3 e 5 @m,3 @1l,6 7 c 2 6 0 c d 0 0 d e 0 \
      @t,4 2 @t,t 8 b 3 0 3 4 0 0 4 5 0 @11,a b 2 @a,5 @x,3 1 @1q,p @4e,5 @4a,h 7 8 2q e @42,1s c @42,j @11,4 @7r,7 @46,1f @8g,a 2r f 1 4 1 0 1 7 9 \
      @5,3 2 0 0 2 8 3 3 4 0 8 9 @7g,f 8 2 @l,5 0 9 a 0 0 a b 0 @1f,4 6 7 8 0 0 0 1 @2p,4 @1j,7 @m,5 8 @m,g @c5,g 1 4 @d,3 5 2 9 0 9 0 3 @1v,4 @18,7 3 \
      4 @4b,6 4 6 @4f,9 1 4 1 6 7 @28,h 2s e @4x,n @44,3f 2t @df,5 @8f,2e 6 @4b,8 @24,6 0 b 0 2 @4i,d @x,3 4 5 6 4 b @p,e 2 3 @t,4 @fo,4 @57,v 2u \
      @e8,7 a @9b,5 @30,a @m,4 @hm,8 @2p,8 c @5m,1p @9b,5 @hu,8 @9f,x 2v @qw,5 @9f,1b @8t,1d 0 4 @q0,a 2w @gp,5 @oe,a @36,5 c 2 6 @6s,1z @oq,d @6s,m \
      2x a @kb,q @7e,a a 3 4 5 @5p,5 @30,i @34,6 @9o,7 2y 9 @26,m @1k,w 2z b @34,1a @ht,15 30 @2h,7 @gl,g @41,q @fd,e 31 @7z,5 @7d,18 @d9,a 32 a @12,y \
      @2u,6 33 k 1 5 @14f,5 6 @i,3 1 1 5 6 7 5 c @13j,c @9d,a 6 2 3 @12n,6 8 0 @bq,5 5 @155,5 @1j,6 4 5 @1j,c @q,d @29,d @q,c @2z,e 5 0 b c 1 @1ao,e \
      @2e,6 @q,m @1o,4 @q,l @2e,6 @17v,8 5 @17v,5 @4k,m @q,b @4k,f @q,a @4k,f @q,3 4 @26,p @q,8 @1g,d 0 2 @af,7 @1ac,b 34 @15f,6 @2s,4 @9c,5 d 3 @7,3 \
      @a7,x @ek,4 @1f,h @6h,9 4 @51,7 @29,e @m,4 @47,4 @1g,e @43,8 @hc,a @em,6 6 7 8 35 d @4b,n @3i,2t 36 i @i4,14 @oe,9 0 0 5 9 2 5 @i4,27 @1so,h 9 2 \
      5 @13e,i 6 3 @bm,a @10f,a @m,d @hr,41 @13d,a @4o,c 37 @1wz,8 @bw,7 @he,6 0 9 d 2 @ig,j @aj,g @1xs,6 @1m,n @8d,18 @1xz,6 @3n,p @gc,b @t,f @gj,o \
      @6l,m 38 f @fi,27 @145,d @7q,4 b 3 5 @1fq,b @fb,1c @el,3k 39 @1fs,6 @ay,5 c @1jg,4 @6g,c @m,m @72,16 @de,7 @1u,f @d7,7 @m,c @4s,a 7 8 3a @10w,b \
      @42,14 @2f8,c @u,4 @b4,19 @4o,1g @ho,11 3b a @o9,2g @2m1,h a 2 @1m5,6 @24m,4 @nu,1v @5y,6 3c c @5c,a @2p,b @144,e @28r,6 @5c,e a @5c,c @1m,n \
      @5c,z @1m,m @5c,7 @t,j @bi,o 3e @1rp,e @ok,e @h8,7 @n0,4 6 @1sb,1g @t9,h @25,i @1rh,1f @1qr,m @30,f @q,5 @30,e @1zc,8 @u,3 @1ze,4 7 @dg,a @2rg,5 \
      @2b9,c @1pf,b 3f g @1pf,2v @4f,4 @4b,z @cg,7 1 4 @65,5 d @1m,5 @2j,4 @ny,6 @1mn,7 3g @2qk,6 @1q5,1x @48,e @m,9 @1j,4 @48,1d 3h @ha,4y @1bz,1z \
      @ia,1j @3a8,r @1bv,t 3i g @127,17 @9i,g @1qg,2t @kv,u @3h4,y @h5,q @7m,m 3j h @fi,1d @1jl,f @2wo,4 5 b @g4,r @fe,2s 6 @8i,g @3c0,c @3cp,11 @fs,t \
      3k @3tw,7 @3kl,k @64,14 @31s,b 5 @19z,9 @tf,11 @44,m 3l @9m,5 @1rp,15 @bk,m 6 @ro,o @ca,t @1rx,j @jc,5 @au,1v 7 8 3m @196,b @1xp,1e @5w,7 \
      @1xp,1t @5s,i @4ec,c @15y,1d @cj,m 3n @4nw,8 @wf,29 @v7,1m @3r2,g 3o f @1xu,u @m0,b @4k,7 @1xn,x @bh,5 9 0 @3m,e @1xg,t @4z,7 6 7 @15,4 @55,e \
      @ni,a @1xl,d @az,q 3p @gw,21 @5f,h @gw,5 @m,j @gw,o @5u,1z 3q @2wh,5 @1mn,a @2r1,d @475,m @2xt,r @su,o @3sj,y @58v,l @20k,b 3r @3pz,o @4bp,q \
      @1w5,1f @53x,s 3s @3pa,23 @30,w 3t @1xx,f @37r,g @1yn,r @c0,19 @39t,q @1xy,1o @4pn,y @3p8,1g @57s,17 @4rd,t 3u @1xk,v @5he,q @1xd,y @6y,z @126,w \
      @5dz,20 3v @44v,e @e1,r @er,13 @1x7,1l @en,2v @1wm,1e @3n,c 3w h @ri,c @10u,4 7 @10u,5 @1x8,q @cm,8 @18,e @6r,15 @t4,b @1u,a @5if,1q 3x @3ep,b \
      @gu,8 @659,i @t,n @1yc,1p @ki,u @66a,n @1xu,11 3y @q6,j @5w,15 @1y8,v @q6,1g @6by,p @bt,18 3z c @151,1q @14b,y @5aa,6 @n0,14 @1m7,9 5 6 8"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block002
