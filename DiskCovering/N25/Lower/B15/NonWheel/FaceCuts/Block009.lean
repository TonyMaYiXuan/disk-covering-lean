module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block009

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨10122,
    "1c c0 t 1 d 1 0 1 3 e 5 0 5 6 0 0 6 7 0 0 7 8 0 1 @9,3 8 0 0 @8,3 0 1 2 0 0 2 3 0 0 3 4 0 1 4 5 6 4 b 0 b c 0 0 c d 0 0 d e 0 @1o,n 8 @1o,1l 6 7 \
      @1o,12 4 @1o,a 1 5 6 7 6 d @2a,6 0 e 0 @1q,5 1 2 3 4 1 7 @2a,4 0 8 9 0 0 9 a @k,4 7 a 2 @2a,8 0 4 5 0 @1o,f @2a,4 @y,7 1 3 4 5 3 9 @1i,5 5 0 a b \
      1 @1o,e @3y,6 @5a,4 2 @6y,1n @1o,h @6y,17 @1o,8 @6y,c @m,3 8 c 4 @60,8 @2e,q @64,a 0 a b 0 @2i,4 1 3 @1o,6 @30,a 1 5 0 c d 1 @2a,e @30,6 1 @n,3 \
      @6u,j @fg,12 4 @16,a @bk,a @2a,n @94,14 @1o,i @94,16 @1o,9 @94,a 0 1 2 4 @83,4 @u,3 @20,9 @gc,b 2 3 5 0 2 4 5 0 3 4 6 0 3 5 6 0 4 5 7 0 4 6 7 0 \
      5 6 8 0 5 7 8 c1 b @z,3 8 @6g,m @2i,8 @1w,j @20,6 5 7 8 c2 a 0 0 1 7 @1w,4 @1a,g 1 6 @c8,5 a @c4,6 @x,4 @cz,c @t,4 6 @t,n @4g,8 c3 @m,4 7 @fy,5 \
      @d2,5 a 3 4 @kc,4 @ea,5 @4c,h @1g,7 c4 c @ly,c @mw,6 @1k,5 @4i,1c @6l,4 @x,3 @at,7 @t,i @pc,4 @92,9 c5 f @ri,n @3w,l @ls,n @6g,l @dw,u @da,w c6 \
      a @6w,1h @dd,c c7 d @dd,9 @j4,5 6 @27,9 1 4 @ff,5 8 @xb,6 0 3 @fm,5 @4x,4 2 3 5 @m,h 6 1 3 5 @ds,q @96,a @hz,4 c8 @db,4 7 1 6 @7k,8 8 2 4 @103,8 \
      @e7,9 @3w,1n @33,g c9 d @2z,4 @br,e @37,c @6z,k 6 @33,c @47,8 @5z,7 @t,5 @3a,9 @t,f @bq,9 @3l,b ca b @3l,t @7d,a @10p,c b 2 6 @7d,k @2o,k cb \
      @2o,6 @vq,d c 2 6 @uv,9 @2o,4 @t,o @72,8 1 6 @xk,g @11,c 1 2 @7n,1x 7 8 cc f @ha,8 @46,4 @145,k @7v,5 @t,5 @110,j @8o,6 @es,t @lh,4 @vy,t @iz,y \
      @o1,b 1 6 @14t,m @3t,5 cd @mz,5 @js,t @6e,2k @4s,19 ce f @lh,x @4s,1v @f8,s @4z,5 @y0,7 @12x,15 @5w,t cf @5w,u @bd,2n @13w,w @57,t cg @1hz,6 \
      @3p,s @9h,1d @15i,c ch @1iv,h @mm,v @1jd,1p ci @1jd,z @js,s @1y,6 cj @1jv,z @7h,x @1kk,22 ck @1gc,d @3d,1u @bj,c cl d 1 5 @6j,g 9 2 4 @2cf,6 \
      @92,8 @h,7 @j6,25 @ja,6 @j2,7 1 6 1 5 @1h,p @t,4 @jj,p @kc,t cm i @65,5 3 e 6 0 5 6 1 @1qt,4 5 c @19r,a 1 7 @6a,5 @u,8 4 5 @u,b @q,e @1k,c @q,d \
      @2a,f @1j3,a 1 5 @1c5,5 @2i,m @q,b @2i,f @q,a @2i,d @q,5 4 @26,p @q,8 @1g,e 4 @p,3 @1su,l @n9,q @1je,b cn e @220,7 6 @1hg,6 d 3 @7,3 @8n,8 \
      @21i,6 @q,f @fj,9 3 4 1 @2t,c @1mi,a @21u,7 @1k,g @m,4 @5f,4 @m,g @5b,j @yi,b @m6,6 6 7 8 co 9 @1o4,7 @1u,7 @2xi,a 0 a e @yi,6 @39,a @t,f @1o4,f \
      @1u,p @4h,b @t,g 5 @4o,c @l,4 @1nw,9 4 6 @99,4 cp c @4f,e @1u6,8 @1sj,e @t,m @gi,d @4j,d @1y,i @4j,b @t,i @4j,f @1sj,d @4n,4 @e0,a cq 9 @mr,9 \
      @1xa,h @l6,8 @1x6,p @jl,8 @1m,j @4f,b @1zl,e @4b,w 7 8 cr @2t1,5 @dd,e e @ep,6 @i3,f @q,a @2uh,5 @cz,f @q,4 @h9,e @1c,9 @1fh,4 5 6 8 cs p @71,e \
      @33z,9 e 0 1 @q,j @vr,4 @q,c @v8,u @1k,l @vy,22 @2w,h @107,6 @p,3 @7i,5 @bf,d @60,f @7m,d @q,f @56,o @1g,g @q,c @zc,26 @5w,l @102,1h @52,g @82,a \
      @2wb,8 @10a,w ct @326,8 @i3,19 @zk,m @y,9 @2j7,4 @1oz,6 @3v8,7 @14d,9 3 @2j0,8 @14v,f @3oi,7 @2fj,m @t,m @ro,c cu d @5i,3i @3w,c cv f @nt,g 0 8 \
      d 2 @19n,a @k6,f @t,9 @2wb,m @x,4 c @x,3 @1hi,g @2j,h @4u,18 @28e,f @52,4 cw @2cw,6 @193,q @2od,7 @1a0,w @15l,i @15,g @2y8,a @4a9,d @dc,9 @1a8,4 \
      @2y8,e @p,a @k0,7 @fb,g @p,3 @2uu,6 @f7,r cx j @ye,d @q8,e @fx,7 @3l1,5 @1u8,r @1g,g @q,4 @1g,g @1te,o @1o,f @q,5 @1o,f @2by,c @1rc,i @1ry,1e \
      @32m,u @7w,b cy h @1sr,22 @q,e @3j,a @4fb,s @1u7,u @kb,9 @7o,13 @kf,k cz @3if,8 @1ub,2g @k7,1m @2ub,9 5 7 8 d0 e @1uj,2r @tn,e @t,5 @3mz,12 \
      @4o,8 @9j,a d1 @ft,n @522,1p @2pq,8 1 2 @5h,4 @3z,b @q,e @1uu,c @it,n @3y5,10 @hg,q @399,o @6x,4 d2 b @21h,2b @g4,e @p,c @99,8 @bk,12 7 8 d3 \
      @2ar,f @15a,1g @kv,1q @33r,b @1jw,n @15a,o @9z,8 d4 r @24b,1t @15x,z @22,h @21x,b @25n,16 @17d,y @24t,1l @5dy,m @24p,q @1c,4 @5ai,h @1aj,1c \
      @23r,q @5de,12 @1av,1u d5 j @jm,m @1u2,c @jm,l @x,7 @5r6,1p @1ct,q c @2e,17 @1ed,12 @2a,17 @1fx,12 @fm,n @r2,l @20t,e @5qb,s @zo,f d6 u @pp,3i \
      @5xn,7 @wt,h @199,i @42a,4 5 @5xn,e c @1o,16 @4k,d @1cl,19 @68,j @6en,j @v3,8m @1or,g d7 t @i6,1h 3 @hg,b @1ob,a @hc,2a @6uf,2b @fs,p @6ot,4 \
      @5w,h @38y,n @10j,1o @4uo,9 @6q,c @wl,r @hu,22 3 @gi,b @6a,8 @ge,1y @ys,f d8 b @259,a c @w,4 @oy,f @m,e @6q3,q @21u,a @1c,d @4c,4 @k0,h 7 8 d9 \
      @2i2,b a 2 @54b,a @2vp,c @1dl,9 @x,l @1x7,c @x,k @3d,b @59b,1n 5 6 8 da a @1ic,1r @2ao,h @4v,b @1bl,x @1az,a @c3,6 db @25w,b @6v,j @5ov,i @39,b \
      @9e,2v @4gr,c"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block009
