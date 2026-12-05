module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.CoreRoutes.Block010

private def payload : CompactData.Payload := ⟨8094,
    "3k 0 2 1 1 3 3 1 2 2 3f 9 i h g f n m l k j o f 0 @1,d 2 8 2 7 2 6 @8,3 5 2 4 2 3 5 6 8 8 6 1c 1u 2n 3h 3p 42 0 1 2 2 1 3 3 0 3 3f o m n f g h i \
      j k l @1p,h 1 2 2 2 3 @8,3 4 2 5 2 6 5 2 4 4 6 29 2x 32 3g 3s 3y @1p,7 1 2 @1p,19 4 29 32 @1n,6 2 1 3 2 2 3g 0 @1l,7 m n o e @1j,b 2 2 3 2 4 \
      @4x,5 6 2 7 2 8 5 5 6 7 a 21 2a 2g 2t 2w 35 37 3n 3q 41 @2f,5 @1r,1m 1 1 @1r,1e g 2a 2e 2g 2l 2m 2s 2t 2w 2x 35 37 3f 3g @3o,4 1 2 2 @af,4 2 3g \
      3 @ae,7 i h @1x,d 7 2 6 2 5 @6y,5 3 @6l,4 5 3 4 5 d p 10 21 2g 2i 2p 2t 33 35 3c 3i 3m 3z @5i,5 @1v,4 3g 7 @c9,8 i @1u,d @c6,d 2 2 5 4 5 6 d u \
      11 20 2d 2j 2q 2u 34 36 3d 3e 3l 40 0 @5j,6 0 3 3g @aq,b @1u,c @2r,5 @8,3 3 @ao,7 3 4 5 6 2g 2i 35 3c @3h,3 @57,4 @1q,4 3h @78,s @5d,5 @78,7 7 \
      @aq,h @1r,1m @aq,5 @1r,1b @aq,k @ap,5 2 3h @aq,s @cp,5 @aq,7 5 @aq,j @1v,5 3h @aq,s @cm,a 5 4 6 @aq,i @5j,4 0 3 3h @aq,s @le,b 3 5 @aq,c 3 1 2 1 \
      3 3i @78,b @n3,b @hy,c @5p,5 8 @3j,4 9 u 11 2j 2u @3f,7 @59,5 @1s,1l @as,4 @1s,1e b 2h 2j 2k 2u 2v @1t,4 3o 40 0 1 @1s,5 2 2 3i @ap,b @1u,c \
      @8t,b @28,5 1 @1u,4 a @8w,5 34 @5f,5 @3m,7 2 3i @ao,b @1t,c @le,b @cm,6 @eh,4 8 @g8,4 35 37 @hx,5 @1r,1f @jq,d @1s,5 0 3 3i @xu,m @n4,c @7d,6 \
      @zj,e @3i,7 q @1o,8 m @1p,d @e1,b @js,6 @e5,4 5 10 2i @ou,8 1 2 1 4 3j @ak,s 3 5 @ak,b @ow,j @1t,1o @zo,6 @1t,1c @p0,j 4 1 @6h,5 3j @eb,s 3 \
      @xu,5 @eb,7 @p2,k @1x,6 3j @cn,s 3 @r0,b @g7,4 c @p4,a @zt,6 2 1 4 0 3 3j @cp,s 3 3 @cp,b @p5,e @ng,4 2 3k @wd,s @7f,6 @1al,p @1r,1l @ax,7 \
      @1r,19 @zv,l @av,5 3k @zv,s @av,6 @1al,8 c @at,a @zu,7 @1u,4 3k @zu,s @as,6 @1ak,q @q,3 0 3 3k @zu,s @ar,6 @1ak,o 3l @172,13 6 7 8 b u @1qa,3 2u \
      36 3h 3i 3p 3r 42 @1al,9 @1s,1j @1am,9 @1s,17 g 2c 2f 2h 2n 2o 2u 2v 2y 2z 36 38 @3p,6 @1am,8 3l @1am,13 2 3 4 a 20 29 2d 2n 2q 32 34 3p @um,3 \
      @1aj,8 3l @1aj,13 @1n3,j @1aj,7 3l @1aj,13 4 5 6 5 11 2j @n2,4 @54,5 2 1 3 3m @74,u @sq,9 6 8 @ao,j @1s,1m @ao,6 @1s,1a @ao,j @an,6 2 3m @ao,u \
      @w8,9 2 4 @ao,f @1s,6 3m @ao,u @w3,9 @xz,j @5g,5 0 3 3m @ao,u @w2,9 4 6 @ao,a 3 @77,4 3 3n @13g,q 3 4 0 j @236,b @1fs,f @59,4 @1t,1p 3 0 @1t,1f \
      6 2d 2j 34 @5b,3 1 1 @3i,1g b 2d 2j 2k 2q 2r @3i,4 @1mx,5 2 @2iv,4 2 3n @18m,q 3 6 0 l @28e,b @1sb,e @vu,4 @1t,4 3n @18i,q 3 7 0 m @28c,b 5 7 7 \
      6 2a 2w @14w,7 @1p,1n @6z,7 2 3n @1l1,q 3 3 0 i @ol,8 @1l1,6 8 p 10 2i 2p 33 @ze,3 @8r,9 3o @8r,c 3 @8r,d @a,7 @8r,8 0 7 8 9 29 2a 2w 2x 30 37 \
      3j 3s 3v @8p,5 @i8,4 3o @8p,c 3 1 @8p,c @a,7 @8p,8 1 2 3 7 2e 2p 2w 33 3j 3n 3w @af,9 @1q,19 8 p 17 1p 2p 33 3j 3r @1r,6 2 0 @1r,1b 6 2v 3a 3e \
      @1p,4 @2ii,6 @6y,3 @ae,c 3 2 @ae,c @6y,9 @ae,6 2 3 4 8 29 2d 2f @q7,9 @58,5 @1r,1a @s0,3 @rz,3 @1r,4 @oi,4 @6y,4 e @ac,5 @al,4 o f 3 4 @1r,9 6 \
      @1r,9 @qe,7 @14f,h @1u,7 3o i @1s,8 j o f 3 5 @70,b 8 @a,7 @s5,7 @14h,4 a @ts,4 2t @tq,6 @2v7,7 2 3p @z8,q @fp,a @mr,4 5 @s2,f @1r,1o @12q,4 \
      @1r,1c @q9,e @74,5 @1s,3 @12l,q @aj,a @q7,4 5 @q7,e @1r,6 3p @12k,q @as,5 @og,9 6 7 4 2a @2cx,6 @1l,1d @rq,d 2 0 3 3p @13y,q @19m,c @ds,4 @2cp,a \
      @1o,5 2 3p @ro,b @1n,c @31g,d @rm,4 4 @rm,a @2qu,6 1 2 3 3q @294,u @c,5 @31m,o @1t,1p @2qw,6 @1t,1c d @21v,4 @21u,3 @21t,3 @yv,6 @tl,5 2 3q \
      @2cn,u @c,5 @31p,9 @21u,g @1w,6 3q @2cm,u @c,5 @31q,p @5l,5 0 3 3q @2cn,u @1w,7 @2cn,j 3 1 1 3 3r @7c,s @1uq,4 0 0 3 7 @7c,8 @fz,a @1p,1m @1r4,5 \
      @1p,1d 8 2a 2l 2w @al,8 @ak,5 2 3r @al,s @1nb,4 0 0 3 @al,9 @hu,c @1s,6 3r @ah,s @3i,7 @ah,9 @1ni,h @1t,1p @3m,5 0 3 3r @c7,s @1d6,6 @2jt,6 \
      @3dz,h 1 3 2 3r @31j,s @72,7 6 @ow,5 4 6 6 8 @vh,6 @2hj,7 2 0 2 4 3s @ak,i @qh,c @97,9 8 @1zt,4 @19k,b @2qm,5 1 @1r,1b @19k,b @4f,4 0 @1r,1a \
      @vs,7 @144,4 @3g,1e c 29 2d 2m 2q 2r 2x 32 34 3g 3k @3k,7 1 1 4 2 3s j @fr,5 @cf,4 @1v,9 @26j,9 @1fa,8 @cn,4 @5b,g @1s,6 3s @hj,7 g f @3m,a \
      @2j0,b @i,7 8 @1r2,6 @44m,j @3n,5 @cg,i @12t,c @i,7 @cg,4 1 3 3 4 17 1p 3j @1lw,4 @8t,5 @1n,1a 3 @1p7,5 @p,4 1 1 3 3t @oi,x m @rw,l @1p,1l \
      @12m,5 @1p,1d @rw,e @9h,4 3t @rw,x i @rw,p 2 3 2 3t @q3,x j @q3,a 9 @q3,7 @2fd,9 @1s,1b @rv,d @71,5 0 3 3t @rv,x k @rv,k @17n,6 3t @rv,x l @rv,k \
      @346,6 1 3 3u @441,15 @15t,f @1p,1k @4sx,7 @1p,1b b 2a 2l 2m 2w 2x @3i9,8 3 @2v4,6 3u @47f,15 3 5 5 9 @e0,6 @21b,6 @1t,6 3u @45n,15 @2pt,4 \
      @2v3,3 @15t,8 @1p,1d @15t,e @1u,4 0 3 3u @47c,15 @15t,e @1q,4 2 3u @47c,15 @57,a @1r1,9 3v @2m9,q @td,c @2m9,5 7 6 2i 2p 30 3j 3m @2m6,5 @5r,5 \
      3v @2ip,q @127,9 @2ip,7 3 3 4 @2io,3 @2kc,5 @1ec,5 @1n,19 6 17 1p 2w @2ns,8 0 @1p,1c @2pi,9 @3ja,5 @o,3 3v @2kb,q @2nt,e @15g,4 7 29 2m @24t,6 \
      @1vr,8 @1q,19 6 29 2n 32 @2nq,9 0 @1p,1b @1fx,b @2lv,4 @56,4 a @bu,6 f g @6w,4 @by,9 @27z,6 @fn,c @6w,4 @2uo,6 @ac,4 @2nn,6 @do,3 @2ph,q @2nq,e \
      @1cd,e @4og,6 2 3 3w @px,q @h2,c @tb,g @1p,1n @3fi,4 @1p,1f 2m 37 3g @v0,5 @1p,1f @v0,f @2su,6 3w @v0,q @1jk,e @v0,i @1t,5 3w @tb,q @2nq,6 \
      @2be,c @v0,b @1p,1e @55w,d @73,6 2 3w @tb,q @uy,c @tb,d @5es,9 3x @13t,15 @6z,e @5es,8 @1s,1j"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NineExterior.CoreRoutes.Block010
