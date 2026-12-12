module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N12.Lower.Energy.CatalogInput
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N12.Lower.Energy.CatalogInput

@[expose] public section
namespace DiskCovering.N12.Lower.Energy.Inputs.Metric
open DiskCovering.N12.Lower.Energy.Metric (CatalogEntry)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def catalog9_1_0_input : Exact.Certificate.CompactData.Payload :=
  ⟨7000, "0 1 2 0 2 3 0 3 4 0 4 5 0 5 6 0 6 7 0 7 9 0 8 9 7 8 9 1 @s,h 8 6 7 9 6 @s,n 9 0 7 8 0 7 9 6 7 @s,l 8 9 6 7 8 6 @1k,m @s,4 @34,j 7 0 7 8 5 6 9 5 @2c,5 2 @s,h @4l,4 5 6 7 7 8 @s,g 8 5 6 7 5 7 9 5 @5g,5 3 @s,h @5g,a @s,i 9 5 7 8 @34,6 @s,k @5g,8 @s,o @34,j 9 @9c,4 @7v,5 5 6 @9c,g 9 0 6 8 0 6 9 5 6 @7v,4 @s,h @99,5 @5m,6 @70,f @s,9 @a4,j @7p,7 @5j,4 @3w,j @s,7 @4o,l @99,4 @1h,4 6 7 8 @1k,l @cg,7 4 @s,n @fk,4 @s,c @g9,6 8 4 5 9 4 @6b,5 5 @s,h @es,4 4 5 6 7 8 @s,g 8 4 5 6 @h4,9 @s,i @29,7 6 7 8 @2c,f @ht,7 @1q,6 @s,h @31,5 @hw,6 @s,o @34,g @5d,6 6 4 6 9 4 @k8,5 6 @s,h 7 @io,9 @s,i 9 4 6 7 @4r,7 @s,j @d8,8 @s,o @34,j @8h,7 4 @l0,5 @s,l 7 @ls,6 @4o,c @5d,6 7 4 7 9 4 @r8,5 7 @s,h @r8,a 8 @1k,h 9 4 7 8 @70,6 @1k,i @29,4 @r8,6 @1k,k @r8,8 @34,f 7 4 @r8,b @s,i @4l,4 @r8,6 @4o,f @r8,d 9 @s,h @wo,a @s,i @r8,a @s,k @wo,8 @s,o @34,j @d5,7 @5m,6 @9c,f 9 4 6 8 @io,9 @9c,f @99,7 @oz,7 @s,n @a4,j @7p,7 @r8,6 @3w,h @r8,b a @1k,k @r8,7 @1k,l @70,m @s,9 @2c,g 9 @17k,4 @yb,6 @re,5 @17k,c @s,9 @6h,4 @y8,f 9 @158,4 @yb,5 4 5 @yb,4 @158,c 9 0 5 8 0 5 9 @p,6 5 @vw,e @s,c 8 @wo,f @121,a @pu,6 @v4,c @s,c @vw,4 @4o,e @12t,5 @rb,6 @uc,f @s,9 @v4,7 @68,e @v1,8 @ni,6 @ss,c @s,c @qg,4 b @1k,k @oz,4 5 6 7 @1k,l @ss,7 c @s,n @ow,4 d @68,d @sp,8 4 @o4,h @th,9 8 @pr,6 @r8,c @u9,9 @l0,7 e @s,n @ss,4 f @34,h @qj,4 @pr,7 @s,k @p,5 @3w,k @1h,7 5 @hw,e @s,c @d8,4 @s,i @ep,7 5 8 9 g @s,n @v4,4 h @1k,k @1c8,7 @1k,l @l0,7 i @s,n @v4,4 j @68,8 @1sh,d 3 4 @5f,4 k @s,e 8 3 @1c3,4 @1sk,7 @s,i 9 3 @kb,5 6 7 8 @1k,f @gf,7 @1q,6 @s,h @31,5 @1nw,6 @s,o @34,g @1t9,4 3 4 5 @1ao,9 l @s,h @3w,7 5 6 7 @s,f @65,7 @1u4,6 @1k,c @29,6 @12w,a m @s,h @1zk,a @s,i @1u4,a @s,k @18c,8 @s,o @34,j @5d,9 @ss,4 @3w,c @1ut,a @76,6 @bo,c @1ut,7 @7v,6 @aw,f @at,a @11f,6 @8k,c @s,c @zv,4 @2c,e @8h,8 @1uw,6 @3w,e @s,a @8k,g @a1,9 @1uw,7 @1k,l @po,7 n @s,n @l0,4 @s,9 @1ut,7 3 4 5 3 5 9 3 @217,5 o @s,h 6 @1au,5 @s,m @1h,4 @v7,6 @1k,f @hw,7 3 @1wg,5 @s,l 6 @1x8,6 @34,c @3t,6 @1x8,a @s,i @4l,7 6 7 8 @1k,f @3t,6 @13o,7 @s,l @1k,j @n9,9 @3w,4 6 7 @70,d @4l,a @1j8,6 @68,9 @8h,9 6 3 6 9 3 @2cs,5 p @s,h @1y0,a q @1k,h 9 3 6 7 @a4,6 @1k,i @29,4 @158,6 @1k,k @2b8,8 @34,f 6 3 6 7 @bo,9 @s,i @4l,4 @26q,6 @4o,f 7 @1c5,6 @23g,6 r @s,h @23g,a @s,i @23g,a @s,k @23g,8 @s,o @34,j 9 @9c,4 @7v,5 4 5 @9c,g 9 3 5 7 @vw,9 @9c,f @99,7 @1ff,6 @1k,h @s,7 @a4,j @7p,7 @256,6 @3w,h @1ho,b s @1k,k @1ho,7 @1k,l @70,m @s,9 @2c,g @mh,9 @29o,7 @fk,c @mh,7 @db,5 @2js,4 @h4,c @ss,6 @cj,6 @2x0,4 @cg,9 @il,c 8 @io,6 t @s,j @248,8 u @s,n @17k,4 @1k,f 7 3 @30w,b v @s,h @2c,4 @30w,6 @s,f @30w,d w @s,h @36c,a @s,i @30w,a @s,k @16s,8 @s,o @34,j @ot,7 @5m,6 @7s,f 9 3 6 8 @v4,9 @7s,f @99,7 @1ce,6 @70,f @s,9 @a4,j @7p,7 @30w,6 @3w,h @1qx,7 @160,4 x @1k,k @30w,7 @1k,l @160,7 y @s,n @160,4 z @68,b @th,4 3 @2tz,7 @qg,4 @es,c @s,6 @es,4 @30w,6 @s,f @1h,a @7s,f @h1,a @31u,6 @2c,f @29,7 @h4,i @s,c @h4,g @4l,6 @wo,a 10 @s,h @304,a @s,i @304,a @s,k @124,8 @s,o @34,j @7p,7 @304,6 @3w,c @2zc,g 11 @s,h @3qk,a 12 @1k,h @2zc,a @1k,i @2yk,6 @21w,4 @1k,k @1r0,8 @34,f @2zc,d @s,i @2rn,7 @4o,i @3qk,d 13 @s,h @3w0,a @s,i @3qk,a @s,k @v4,8 @s,o @34,j @2zc,d @9c,f @2zc,d @9c,f @2zc,d @1k,h @2zc,b @2c,h @po,b @3w,h @po,b 14 @1k,k @2zc,7 @1k,l @70,m @s,9 @2c,g @1dp,a @pu,6 @14g,c @1eh,9 @6h,4 @wo,f @1eh,7 @rb,6 5 6 7 @13o,c @yx,a @ni,6 @2c,e @s,a @ss,g @zp,7 @oz,6 @34,h @s,7 @ss,j @sp,a @2xs,6 @qg,c @s,c @o4,4 15 @1k,k @2xs,7 @1k,l @qg,j @s,c @2c,i @qd,8 @2xs,6 16 @s,k @2xs,7 @po,c @rx,9 @jg,7 17 @s,n @r8,4 18 @34,h @2xs,a @ss,c @s,9 @ow,7 @3w,i @hw,m @s,c @s0,4 19 @1k,k @hw,j @2c,9 @hw,7 1a @s,n @s0,4 1b @68,8 9 @4eo,4 @3fr,6 @1v5,5 @3fo,c 9 0 4 8 0 4 9 3 4 @8n,7 @3o8,c @3h5,a @1fl,6 @2sc,c @s,c @cj,7 @2c,b @2nl,b @28a,6 @2ec,9 @s,f @qj,4 1c @1k,k @e3,7 1d @2c,b @2p5,7 @2aj,6 @2ec,c @s,c @jg,7 @2c,c @2qp,6 @l0,a 1e @s,k @l0,7 @34,b @32a,8 @1ry,6 @23g,c @s,c @cj,7 1f @s,n @11c,4 1g @2c,h @1xb,4 @4er,6 1h @34,h @kb,a 1i @s,n @127,4 1j @1k,k @248,7 @1k,l @h7,7 1k @s,n @11c,4 1l @68,a @245,8 @1sn,4 @197,5 @1zk,9 @s,c @g9,4 @1zk,c @2s6,9 @7p,7 7 8 9 1m @s,k @2xs,7 1n @1k,k @po,7 1o @s,n @194,4 1p @4o,e @99,a 7 8 9 1q @5g,e @5a,4 @k8,9 @1ig,9 @68,6 @a1,a 7 8 9 1r @s,k @3s4,7 1s @1k,k @ow,7 1t @s,n @wo,4 1u @34,h @tk,a 1r"⟩

def catalog9_1_1_input : Exact.Certificate.CompactData.Payload :=
  ⟨1148, "0 1 2 0 2 3 0 3 9 0 8 9 3 4 9 4 5 9 5 6 7 5 7 9 7 8 9 1v @s,k 8 5 8 9 6 7 8 1w @1k,k @p,4 6 8 9 1x @s,n @2c,4 1y @34,5 4 0 4 5 0 5 6 0 6 7 0 7 @3d,4 2 3 4 7 8 9 1z @s,e 8 2 3 4 6 7 9 6 8 @3w,4 @s,f 9 0 7 8 0 7 @1k,4 6 7 @s,i @29,5 @3w,6 @s,o @2c,g 7 0 7 @34,4 5 6 9 5 7 @4r,4 20 @s,e @4l,7 5 6 7 7 8 @s,d @1h,6 @8h,4 5 @4o,5 21 @s,h 8 @5g,9 @s,i 9 5 7 8 @34,6 @s,k @a1,5 6 @1k,m @at,4 @34,g @7p,a @cj,6 @5g,c @s,c @az,4 @a4,c @65,a @e0,6 @2c,e @6x,7 @d8,7 22 @s,n @fk,4 @s,9 @d5,d @8l,4 8 9 23 @s,b @d5,4 4 5 6 @d8,9 @s,c @d5,a @y,6 @s,e @29,8 @h4,6 @s,o @2c,d 9 @d8,4 @7v,5 @3w,5 @ke,4 @d8,9 @31,d 4 @ir,5 24 @s,k @lv,7 25 @s,n @kb,4 26 @34,a @6u,7 @nc,a 27 @s,k @ls,7 28 @68,5 @jz,a 2 @oz,4 @3w,7 29 @s,k @nf,7 2a @1k,e 9 3 4 5 3 @o7,8 2b @s,h @oz,a 2c @34,7 @du,4 @1h,c @qg,4 2d @s,n @jg,4 2e @1k,e @4l,a 7 8 9 2f @s,h @s0,a 2g 0 1 @c7,4 1 2 @s,j 0"⟩

def catalog9_1_decodedChunks : List (Option (List CatalogEntry)) :=
  [DiskCovering.N12.Lower.Energy.Metric.CatalogInput.decode 10 9 1281 250 catalog9_1_0_input,
   DiskCovering.N12.Lower.Energy.Metric.CatalogInput.decode 10 9 1281 41 catalog9_1_1_input]

theorem catalog9_1_encodings_checked : catalog9_1_decodedChunks.all Option.isSome = true := by native_decide

def catalog9_1_0 : List CatalogEntry :=
  DiskCovering.N12.Lower.Energy.Metric.CatalogInput.getDecoded catalog9_1_decodedChunks catalog9_1_encodings_checked ⟨0, by decide⟩

def catalog9_1_1 : List CatalogEntry :=
  DiskCovering.N12.Lower.Energy.Metric.CatalogInput.getDecoded catalog9_1_decodedChunks catalog9_1_encodings_checked ⟨1, by decide⟩

def catalog9_1 : List CatalogEntry := catalog9_1_0 ++ catalog9_1_1

end DiskCovering.N12.Lower.Energy.Inputs.Metric
