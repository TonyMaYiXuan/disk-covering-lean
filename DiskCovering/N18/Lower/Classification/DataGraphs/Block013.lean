module

public import DiskCovering.N18.Lower.Classification.CensusTypes
meta import DiskCovering.N18.Lower.Classification.CensusTypes

@[expose] public section

namespace DiskCovering.N18.Classification.Census
set_option maxRecDepth 1000000

def graphs13Payload : CompactData.Payload := ⟨5767, "1v d l 3 0 1 2 3 0 2 d 3 0 c e 3 0 d e 3 2 3 h 3 2 d h 3 3 4 h 3 4 5 g 3 4 g h 3 5 6 g 3 6 7 g 3 7 8 f 3 7 f g 3 8 9 f 3 9 a f 3 a b f 3 b c e 3 b e f 3 d @4,4 f g 3 d g h @2e,5 @2a,4 g 3 0 d g 3 1 2 d 3 2 3 d 3 3 4 d 3 4 5 e 3 4 d e 3 5 6 e 3 6 7 e 3 7 8 e @26,5 8 e @2a,c h 3 b f h 3 c g h @2e,9 f @2e,b h 3 0 d h @2e,1f g 3 b f g @2e,d @4s,28 g 3 e @4s,2b @9g,5 @2i,4 @76,25 @2a,5 3 e @9k,1r g 3 a f g @9o,5 @9k,o @2e,1o h 3 b @by,23 h 3 a f h @eg,6 @gq,n @2e,1o @j4,26 @9k,g @ec,1y @by,g @ec,26 @by,8 @j4,i @9k,1w @nw,1u g 3 9 f g @j8,5 @j4,s @xg,1c h 3 9 f h @gu,5 @ec,24 @4s,k @so,1i f 3 7 e f @j8,5 @qa,24 @2e,10 h @14m,1d @4s,o @so,q @2e,20 @4s,22 @by,2m @14m,1i @2e,10 @by,2a @j4,26 @170,8 @76,26 @2e,c @j4,1q @v2,12 @2e,20 @4s,22 @nw,22 @2e,o @9k,1y h 3 a g @1go,6 @9k,24 @2e,g @ec,2a @14m,1u @170,k @so,1u @2e,o @gq,2a @76,26 @so,22 @2e,o @j4,2a @ec,22 @li,c @ec,22 @2e,g @1e6,1m g 3 8 f g @j8,5 @v2,24 @2e,s @4s,2a @1bs,1q @76,o @j4,1q @2e,s @1bs,1a f 3 6 e f @j8,5 @v2,q @1bs,1e @2e,s @ec,q @36o,w @4s,g @298,c @2py,1m @2e,s @392,1m @9k,10 @170,1e @by,10 @so,1e @by,10 @4s,26 @li,q @ec,1w @3g8,i @ec,1w @3im,y e 3 3 d e @j8,5 @ec,16 @1q4,y @2e,1k @1zo,u @4s,18 @14m,16 @76,s @170,1m @2e,1k @76,1m @1bs,c @222,1a @2e,1k @by,1i g @48w,7 @2e,1y g 3 6 e @4ba,4 @4b6,6 @1gk,6 @320,4 @490,a @gq,8 e f g c m 3 0 1 e 3 0 b e @j0,5 1 @4do,5 @j4,4 c 3 3 c @14q,4 c 3 5 6 c @2e,6 c h 3 6 g h @2i,7 @2e,6 @174,6 f @4do,5 c d @j8,4 @1bw,9"⟩

def graphs13Decoded := decodeGraphs graphs13Payload

def graphs13 : Array RawGraph := graphs13Decoded.getD #[]

theorem graphs13_valid :
    (graphs13Decoded.isSome && (graphs13.size == 67)) = true := by native_decide

end DiskCovering.N18.Classification.Census
