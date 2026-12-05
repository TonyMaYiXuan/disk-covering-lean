module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block014

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨1841,
    "2 io r 1 4 1 0 1 3 e 6 0 6 7 0 1 5 6 7 7 d 0 d e 0 0 0 1 7 @q,4 2 @q,h 1 5 @m,a 0 7 8 0 1 6 7 8 8 0 0 @p,3 1 d @6,3 @1m,4 @3,3 2 @3,3 3 5 2 9 0 9 \
      a 0 0 a b 0 0 b c @o,3 2 8 c 4 0 4 5 0 0 5 6 0 @2e,f d @u,i @2m,b @2c,7 0 2 3 0 1 3 4 5 3 @2g,e @4o,4 @1o,7 1 4 5 6 5 b @m,4 @1v,6 6 8 @u,4 7 8 \
      a 1 @44,e @m,e 4 @m,a @34,5 1 1 2 3 0 @6a,9 @x,4 @64,x 1 @64,s @1o,e @32,8 @1o,12 @u,i @7s,17 @1o,9 @7s,b 1 3 4 0 1 7 @7s,4 @1w,d 1 2 3 4 2 8 1 \
      5 0 8 9 1 @q,h @4y,4 3 4 6 0 3 5 6 0 4 5 7 0 4 6 7 0 5 6 8 0 5 7 8 ip 10 @cc,4 1 2 e 5 @4g,c 0 8 9 0 1 @d,3 9 @9u,5 @4g,4 0 @3b,4 3 4 6 4 @3q,6 \
      c d 0 @e0,8 @1o,14 5 @1o,16 8 @1o,11 @jq,b @4w,p 5 4 a @9c,8 @1o,1a @ae,f @1o,u @4w,h @3c,17 @1o,f @3c,16 @ky,5 @li,9 @bo,v @3c,g 6 7 @1u,4 \
      @hs,b @1o,n @v2,t 1 8 c 3 @1k,e @m,e @c6,8 @ta,5 @8m,1n @1o,y @8m,q @1o,g @8m,18 @1o,14 @im,k @50,h @aa,14 @1o,17 @3c,h @16a,l 0 0 2 8 @xw,6 \
      @108,f @ro,15 @1o,16 @42,k @12,8 @wy,6 @1m,5 @2a,q @sa,y @2a,4 @12,7 @2a,a @b,3 4 @4,3 8 @10e,8 0 2 3 5 0 2 4 5 @z2,g"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block014
