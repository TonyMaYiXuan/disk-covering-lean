module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block005
public import DiskCovering.N25.Lower.B15.PhaseArea.Block006
public import DiskCovering.N25.Lower.B15.PhaseArea.Block007
public import DiskCovering.N25.Lower.B15.PhaseArea.Block008
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block033
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block034
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block035
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block036
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block038
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block039
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block040
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block041
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block042
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block043
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block044
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block045
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block046
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block005
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block006
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block007
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block008
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block033
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block034
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block035
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block036
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block038
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block039
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block040
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block041
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block042
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block043
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block044
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block045
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block046
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block018

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 483

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Wide.Block038.signatures,
  .main PhaseArea.Block005.shapes PhaseArea.Block005.publication.val PhaseArea.Block005.publication.property,
  .extra PhaseExtra.Block033.signatures,
  .extra PhaseExtra.Wide.Block039.signatures,
  .main PhaseArea.Block006.shapes PhaseArea.Block006.publication.val PhaseArea.Block006.publication.property,
  .extra PhaseExtra.Block034.signatures,
  .extra PhaseExtra.Wide.Block040.signatures,
  .extra PhaseExtra.Wide.Block041.signatures,
  .main PhaseArea.Block007.shapes PhaseArea.Block007.publication.val PhaseArea.Block007.publication.property,
  .extra PhaseExtra.Block035.signatures,
  .extra PhaseExtra.Wide.Block042.signatures,
  .extra PhaseExtra.Wide.Block043.signatures,
  .main PhaseArea.Block008.shapes PhaseArea.Block008.publication.val PhaseArea.Block008.publication.property,
  .extra PhaseExtra.Wide.Block044.signatures,
  .extra PhaseExtra.Block036.signatures,
  .extra PhaseExtra.Wide.Block045.signatures,
  .extra PhaseExtra.Wide.Block046.signatures]

private def payload : CompactData.Payload := ⟨12630,
    "df hp 6 1 2 3 1 3 9 3 4 9 4 5 9 5 6 9 6 7 9 0 0 6 hp 5 2 @k,g 7 hq 9 0 1 2 0 2 9 0 8 9 @t,8 6 4 @t,5 7 8 @r,3 h @w,j 9 5 6 7 5 @w,7 i @w,4 @t,4 \
      @35,e @w,9 j @w,m 9 6 7 8 6 @w,4 k @w,j @3k,6 @w,5 2 c hq 7 @2i,m 2 d hq 5 @q,6 @26,a 2 e hq 7 @4u,7 7 8 0 7 @4x,a 0 0 8 hq 4 @5k,9 @h,5 9 @h,8 \
      @34,6 0 0 a @3u,4 8 @2b,6 1 8 @87,d @34,4 0 b @w,7 @t,4 2 3 4 2 @8a,f 0 c hq 6 @w,9 @1j,b d @43,4 @40,7 @5m,c 0 0 e @6z,6 @q,7 @9q,c @bf,6 f \
      @8r,p @2i,6 g @2i,6 @w,4 @41,7 @q,8 h @8l,d @4l,c i @8l,4 @2z,6 5 3 5 9 8 9 @k,3 j @1a,4 @e5,f @9b,5 0 k hq 6 @q,h @n,3 l @n,d @b8,7 0 0 m @20,d \
      @bb,b 0 n hq 4 @q,3 @cc,a 0 o hq 3 @3l,6 @e,5 p hr @hw,u l @w,j @h0,c m @w,4 @hw,r n @w,m @hw,9 o hr 6 @t,3 @hn,h f hr @hn,o g hr @hn,i h @4l,9 \
      @hn,e @7y,8 q @w,p @9h,6 r @3p,3 @6d,a @cu,4 @7w,5 s @70,m @9n,9 t @1j,d @w,4 @1j,5 u hr 7 @jx,f @ea,8 v @29,4 @jr,9 @64,h 3 0 @1m,7 @w,a @2z,7 \
      3 1 hr 4 @j4,9 @n,3 0 3 2 @9k,p @23,6 3 @w,a @2z,l 4 @w,m @35,9 5 @3v,4 @w,4 @eq,g 3 6 @c2,7 @g3,4 @29,b 7 @c2,a @q,6 @1d,9 8 hr @hu,4 @9k,a 3 9 \
      @17,4 @ll,a @1x,b a hr @10m,6 @1u,7 @mb,4 3 b @k,7 @li,b 3 c hs @ie,u p @w,4 @95,c @43,e 1 q @w,4 @sf,c @ur,6 @ep,8 4 0 @w,g @1v,d 0 4 1 @w,6 \
      @l2,o 4 2 @w,m @9q,8 4 3 hs 6 @w,3 @8g,f 0 2 i hs @l2,f @ki,9 j hs 4 @l2,8 @k3,5 2 k hs 3 @rb,9 0 2 l hs 5 @kh,c 5 @8o,4 d @5g,d @1aq,h 3 e \
      @1g,3 @14a,f 3 f @k,3 @8i,b @b8,5 g hs @oh,c @k,6 h hs 4 @8k,9 @h,5 i hs 6 @nq,f @n,5 @53,3 @n,3 @gn,b k ht @vj,t 4 4 @w,j @9l,c 5 @w,4 @d5,q 4 \
      6 @w,4 @d5,r 7 @w,g @d5,f 8 @w,6 @d5,p 9 @w,m @d5,9 a ht @sz,8 @9n,b 0 2 m @5z,g @l4,e 2 n ht @1fg,8 @s9,f 2 o @q,8 @4r,g 2 p @7f,7 @1f8,f @2c,9 \
      q @w,m @2i,9 r @2i,4 @97,a @1m,b s @85,d @r8,g 0 2 t @1m,4 @1g7,k 2 u @73,4 @7z,c @1j,4 0 2 v @1d,6 @1nt,h 0 5 0 @q,5 @su,i 0 5 1 ht 5 @ce,b \
      @k,6 2 ht 3 @1gt,9 0 5 3 @8l,j @hj,6 l @6z,g @wi,f m @6z,7 @142,h 3 n @gw,g @zh,f o @69,4 @w,a @k7,8 @b0,5 @1n3,q 3 q @75,j @29,6 r @gh,a @df,f \
      @2i,6 @b0,7 @148,p @b0,6 @jv,j 3 @b0,6 @1ms,f 0 3 @b0,6 @1ms,j 6 0 hu @os,u b @w,4 @os,r c @w,4 @os,r d @w,g @os,f e @w,6 @os,p f @w,m @os,9 g \
      hu 3 @w,3 @fg,8 4 hu 7 @p0,8 @3s,e 5 5 hu 3 @y9,9 0 5 6 hu @xm,6 @pe,e 5 7 hu @1ai,d @1l,5 8 hu 5 @45,g 5 9 @8l,9 @1ob,l 6 1 @9h,d @k0,d @1s,4 6 \
      2 @ad,m @5x,8 6 3 hu @15m,7 @5d,a 6 4 @ax,g @12u,e 6 5 @a1,j @1s,c 6 hu @1hc,6 @7s,d @1m,5 @6u,3 @1d,6 @3m,b 8 hv @ev,u h @w,4 @c7,r i @w,m \
      @c7,9 j hv @nn,6 @x4,d 0 5 a hv 5 @1er,b @k,6 b @17,4 @zx,9 @20,7 0 6 9 hv @26s,f @6f,6 @1u,3 @b3,h b hv @1ap,4 @k,6 @1ni,4 6 c hw @66,u k @w,4 \
      @k5,r l @w,6 @72,p m @w,m @72,9 n @w,a @2l,f @w,6 o hw @7y,l c hw 5 @2kx,f 0 5 d hw @13r,c @114,c e @q,6 @3p,8 @2n,a 5 f @73,9 @mk,l 6 d @w,g \
      @1vt,e 6 @2i,5 @2r9,k 6 f @q,9 @4i,8 @h1,8 g @ab,j @12c,b 6 h @1m,d @in,c i @7h,4 @q,7 @n8,b j @7h,4 @n,7 @ja,8 @c8,5 @16r,q 6 @c8,5 @9k,f @3p,c \
      @c8,5 @z1,q 6 @c8,5 @17t,q 6 o @5h,4 @1ge,k 6 p @cy,7 @18j,e 6 q @h5,d @1wv,h 6 r @da,g @as,9 s @e0,j @q,6 t @e0,j @3p,6 u @hj,p @w,6 v @w,d \
      @73,h 7 0 @5h,4 @w,7 @gf,a 7 1 @n,8 @2q6,d 7 2 @n,g @1x,6 3 @c8,4 @cs,e 7 4 hw @3en,f @jm,5 7 5 hx @pz,u p @w,4 @pz,r q @w,g @15n,e 8 0 @w,6 \
      @p3,o 8 1 hx @2o0,4 @2az,a 5 g hx @19p,c h hx @19p,o i hx @19b,l j hx @19b,i k hx @19b,i l hx 4 @3t,d 5 m @7d,d @18w,h 7 6 @w,m @ac,9 7 @w,4 \
      @m0,q 7 8 @w,7 @l4,i @cr,6 9 @7d,3 @2va,8 @rs,4 7 a hx @2ic,i @23,6 b @q,4 @3p,l c @7p,7 @n,f d hy @t5,t 8 2 @w,j @70,b 8 3 hy @1jt,7 @26,5 e hy \
      2 2 @b,7 f hz @2h,u 4 @w,j @2h,c 5 @w,4 @15x,q 8 6 hz 2 @35p,7 5 n hz @3fi,b 7 g i0 @10f,g @dp,8 o i0 @xg,7 @t9,9 0 5 p @k,4 8 @3pf,5 @e9,9 q i0 \
      @jd,t 5 r @1g,4 @rk,9 @20,6 s @k,d @14,6 t @k,7 @34,c u i0 5 @e8,g 5 v @34,4 @1ow,l @5u,6 h @w,4 @3vu,q 7 i i0 @1ho,k 7 j i1 @aq,u 7 @w,j @9u,c \
      8 @w,4 @13j,q 8 9 @w,4 @rk,r a @w,6 @ci,p b @3k,9 @1c8,a @1s,b 9 0 i1 @2o7,c @132,b 9 1 @q,g @9r,8 9 2 @q,4 @3hw,9 @26,c 3 i1 @3er,k 9 4 i1 \
      @zg,k 9 5 @n,4 @2ld,h 9 6 @1x,3 @3p1,i 7 k @96,m @bl,9 l @96,7 @sh,o m @52,4 @2l8,k 7 n @as,d @491,h 7 o @bo,g @3e,f p @as,j @1s,c q @bo,m @w,9 \
      r @w,a @3k,l s @7l,3 @wr,b @hn,8 t @a5,d @1a,9 u i1 @wu,o v @a8,a @dl,b a 0 i1 @3pj,4 @bc,a a 1 i2 @qr,a @2y2,7 9 7 @k,d @10i,5 9 8 @k,4 @rb,4 \
      @t5,a 9 9 i2 @18f,4 @1i,8 a i2 @e1,l b @n,g @fy,6 c @n,4 @hb,i d @n,g @53,6 2 i3 @nu,u c @w,4 @m2,r d @w,m @1ei,9 e i3 @4a2,n 9 @q,h @1g,8 9 f \
      i3 @ms,i @4u,6 3 @q,4 @8c,6 @ba,e a 4 i3 @2ds,h a 5 i3 @2xv,f @1i4,5 a 6 i3 @2d5,h a 7 i3 @19v,f @3u,5 a 8 i4 @wo,u f @w,j @7y,c g @w,4 @1zb,q 8 \
      h @w,4 @9q,r i @w,m @9q,9 j @4g,p @96,6 g i4 @27g,a @3e,d 9 @3e,k @1m,c i i4 @c8,o j i4 @4ma,h 9 k i4 @491,h 9 l @3g,d @bw,c 9 i4 @25f,5 @n,g a \
      @43,g @zk,e a b @7h,p @w,6 c @w,a @qh,k a d i4 @f7,4 @e0,e e @3v,3 @t1,i a f i4 3 @29o,a a g i4 @1e1,h a h i4 4 @9d,d a i i4 3 @2d,6 2 9 @e,3 j \
      i5 @u,3 @s,7 3 @h,4 k i6 @ga,u @w,k @ei,c l @w,4 @ga,r m @w,4 @ga,r n i6 4 @my,9 @cn,5 m i6 @1lm,h 9 n i6 @42n,k a l i6 @411,n a m @q,d @8y,c n \
      @q,4 @ye,a @8q,b o @2t,4 @i9,h a p @1d,4 @40g,k a q @q,d @2t,c r @5x,4 @rl,7 @h,5 s i6 @3ya,7 @2b,5 t i6 @b7,c u i7 @3e3,9 @14l,9 v i7 @5m2,7 \
      @76,7 b 0 @h,a @y,5 b 1 i7 @5gw,n b 2 i7 @4ms,9 @17,6 3 @h,4 @1gs,b b 4 i7 @1i2,k b 5 @n,g @1r,6 6 @n,a @iq,b b 7 @2e,7 @1gr,7 0 b 8 i8 @1zv,h 9 \
      o i8 @53,7 @7d,7 9 p i8 @1rl,t 9 q @w,j @ql,c r i8 @1n9,l s @n,a @198,c t i8 @4tq,4 @3g,7 b 9 i9 @kr,u o @w,j @iz,c p @w,4 @kr,r q @w,4 @kr,q c \
      0 i9 @1f3,l u @3b,d @1ls,h b a i9 @37i,c @n,9 b @n,8 @18l,d b c @3p,6 @3t1,o b d i9 @2rl,b b e i9 @2rl,9 @a1,e b f i9 @g6,f g i9 @5uz,n b h i9 \
      @3um,4 @51,e i @k,7 @4y,c j i9 @5d2,h b k i9 @1cw,9 @15y,b b l i9 6 @9r,f 1 @1a,4 m i9 @mx,b b n ia @cw,t c 1 ia @4mh,g @w,6 0 9 v @1m,d @ab,i o \
      ia @5r6,g @1iw,4 b p @29,b @63,e q @q,4 @22m,a @q,b r @23,4 @3ef,h b s @n,b @1a,b t @n,6 @w4,f b u @4w,4 @22r,q b @5s,5 @1aa,q d 0 @w,a @1aa,k d \
      1 @w,d @b3,h d 2 @w,j @ea,b d 3 @73,4 @w,7 @4a,d d 4 ia @320,a @g7,4 d 5 @h,3 @2ks,b 0 d 6 @6r,3 @13i,i d 7 ia @dn,b d 8 ib @dn,u 2 @w,j @or,c 3 \
      @w,4 @2o8,q c 4 @w,g @2o,f 5 @w,4 @3hk,q c 6 @w,g @yf,e c 7 @w,6 @t7,p @68,5 @5cl,p b 0 2 0 0 2 1 2 5 1 3 0 0 5 @3,3 1 0 6 0 0 6 1 0 8 0 0 8 \
      @6,3 2 e 0 @1s,t 8 @1s,6 0 3 0 0 3 1 @1t,c e 1 ib @3xr,n e @9e,5 @1rp,q e 3 @1m,4 @5r,j 0 e 4 @q,7 @3jc,g 0 e 5 ib @5vf,7 @vc,a e 6 ib @105,9 \
      @8h,b e @8h,5 @4v4,q d 9 @2t,4 @w,a @az,a d a @ej,d @3my,h d b @ff,g @61,e d c @2i,9 @5p0,f d d @q,8 @db,g d e ib @rp,k d f @eu,d @1lz,h d g \
      @8a,5 @fq,c @67,8 h @q,e @1g,b i @2z,4 @p7,c @na,6 j @bz,a @qq,l k @w,j @6u,c l @w,m @1s,9 m ib @1nz,n d n @q,d @qr,c o ib 6 @125,j d p @n,a \
      @1a,c q @n,4 @2n,i r @n,a @1a,c s ic @sx,u 9 @w,4 @s1,r a @w,g @1s,f b @w,4 @s1,r c @w,g @s1,f d @4g,9 @480,l e 8 @w,g @lc,f @5c,5 @2m9,q e \
      @5c,e @9x,h e @5c,e @o0,i c ic @g7,5 @68,e 0 e d ic @4yg,n d t @q,9 @nr,b @az,5 u @q,d @1os,b d v ic @256,h f 0 @1a,4 @3fy,g @20,4 f 1 @q,h \
      @6l,7 f 2 @4t,g @t,4 0 f 3 @6c,6 @l0,o f 4 @w,j @k4,b f 5 ic @k4,n f 6 ic @3b6,k f 7 ic @289,e f 8 @14,4 @232,h f 9 @2h,4 @d0,f @37,6 a ic @kl,k \
      f b ic @48u,b f c ic @u,3 @pm,7 @1dq,4 f d id @el,u e id @3ws,n e f id @3iw,d @e3,5 g @1a,4 @l7,j 0 e h @2w,4 @20s,l @26,6 i id @68r,k e j @29,j \
      @5m,6 e @29,p @9d,6 f @29,5 @bm,f 0 f g id @3cl,k f h ie @s4,u e @w,4 @qc,r f @w,6 @4z1,o c g ie @5g0,h e k @1g,4 @6tq,q e l ie @nc,l m ie \
      @6re,n e n @2t,4 @q,a @mg,4 e o ie @6qo,b e p ie @f8,k e q @72,9 @2b5,l f i @w,m @id,9 j @43,4 @1f6,k f k @q,9 @5o9,f f @66,5 @5o9,h f m @7p,g \
      @125,e f n @8l,j @kv,c o @9h,p @w,6 p @84,4 @5ye,e f q @4l,4 @1pm,k f r @q,g @20,9 s @5b,4 @1hz,h f t @fc,d @rr,i u @cd,6 @5o3,i f v @q,g @9q,8 \
      g 0 @q,j @1g,5 g 1 @hi,d @8d,h g 2 @ff,a @rb,e g 3 @gs,6 @5nx,7 @6o,8 g 4 @n,d @1a,9 5 if @m6,u h @w,4 @1de,r i if @ad,6 @b9,7 @2z,5 6 if @8x,d \
      @1nx,7 g 7 if @14a,n g 8 if 3 @8a5,a g 9 @14,3 @6qn,l g a if @2di,4 @5nc,a g b @h,7 @mg,8 g c @3f,3 @ez,i g d @4m,3 @i4,b @3pf,4 g e ig @6y,u j \
      @w,j @29p,c k @w,4 @1m4,r l @w,g @2o,f m @w,4 @1l8,r n @w,6 @2d9,p o @1s,d @28h,i r @2o,p @w,6 s ig @52p,n e t ig @46l,n e u ig @3zv,9 @k,9 v \
      @20,4 @1kt,k g f ig @3uo,g @kb,5 g @1d,9 @eg,g h @q,e @ch,b i @99,j @w,c @bx,5 @183,q g @bx,5 @nj,r l @7h,5 @3ln,j g m ig @5t3,7 @e,5 n @7v,4 \
      @1ic,k g o @q,a @pd,f p ig @3mu,k g q @1d,d @23,c r"⟩

@[no_expose] def decoded : Option (Array Row) := Codec.decodeBlock banks payload

theorem checked : IndexedBlocks.checkArrayBlock accept blockSize decoded = true := by
  native_decide

opaque checkedBlock : IndexedBlocks.CheckedArrayBlock accept blockSize :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded decoded checked

def rows : List Row := checkedBlock.rows.toList

theorem rows_checked : rows.all accept = true := by
  simpa only [rows, Array.all_toList] using checkedBlock.checked

theorem rows_length : rows.length = blockSize := by
  simpa only [rows, Array.length_toList] using checkedBlock.count

/-- The list assembler consumes the same export from packed and array blocks. -/
def checkedRows : {data : List Row // data.all accept = true} :=
  ⟨rows, rows_checked⟩

theorem row_checked (i : Fin blockSize) : accept (checkedBlock.get i) = true :=
  checkedBlock.get_check i

def tickets : List PhaseDirect.Ticket := PhaseDirect.bindAll rows rows_checked

def word637 : List PhaseDirect.Ticket := (tickets.drop 0).take 2
def word638 : List PhaseDirect.Ticket := (tickets.drop 2).take 25
def word639 : List PhaseDirect.Ticket := (tickets.drop 27).take 26
def word640 : List PhaseDirect.Ticket := (tickets.drop 53).take 18
def word641 : List PhaseDirect.Ticket := (tickets.drop 71).take 33
def word642 : List PhaseDirect.Ticket := (tickets.drop 104).take 20
def word643 : List PhaseDirect.Ticket := (tickets.drop 124).take 9
def word644 : List PhaseDirect.Ticket := (tickets.drop 133).take 34
def word645 : List PhaseDirect.Ticket := (tickets.drop 167).take 19
def word646 : List PhaseDirect.Ticket := (tickets.drop 186).take 4
def word647 : List PhaseDirect.Ticket := (tickets.drop 190).take 5
def word648 : List PhaseDirect.Ticket := (tickets.drop 195).take 11
def word649 : List PhaseDirect.Ticket := (tickets.drop 206).take 26
def word650 : List PhaseDirect.Ticket := (tickets.drop 232).take 8
def word651 : List PhaseDirect.Ticket := (tickets.drop 240).take 11
def word652 : List PhaseDirect.Ticket := (tickets.drop 251).take 22
def word653 : List PhaseDirect.Ticket := (tickets.drop 273).take 1
def word654 : List PhaseDirect.Ticket := (tickets.drop 274).take 16
def word655 : List PhaseDirect.Ticket := (tickets.drop 290).take 10
def word656 : List PhaseDirect.Ticket := (tickets.drop 300).take 7
def word657 : List PhaseDirect.Ticket := (tickets.drop 307).take 19
def word658 : List PhaseDirect.Ticket := (tickets.drop 326).take 19
def word659 : List PhaseDirect.Ticket := (tickets.drop 345).take 35
def word660 : List PhaseDirect.Ticket := (tickets.drop 380).take 28
def word661 : List PhaseDirect.Ticket := (tickets.drop 408).take 10
def word662 : List PhaseDirect.Ticket := (tickets.drop 418).take 30
def word663 : List PhaseDirect.Ticket := (tickets.drop 448).take 11
def word664 : List PhaseDirect.Ticket := (tickets.drop 459).take 24

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block018
