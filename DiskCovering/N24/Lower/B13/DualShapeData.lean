module

public import DiskCovering.Exact.Certificate.CompactData

@[expose] public section

namespace DiskCovering.N24.B13.DualShapeData

def sources : Array Int := (CompactData.decode 14 "0 1 2 5 6 7 8 9 a b c d e f").getD #[]
attribute [irreducible] sources

def fans : Array Int := (CompactData.decode 126 "0 2 2 1 2 1 2 2 1 @9,4 @8,4 2 @9,7 @e,4 1 @9,9 @m,4 @9,6 @11,5 @9,5 @d,6 @1q,6 @9,8 2 0 1 @3,4 @2a,5 2 0 @2j,7 @2b,8 @1y,b @27,5 2 1").getD #[]
attribute [irreducible] fans

def faces : Array Int := (CompactData.decode 462 "cn7 191c1 iyp 194ht cna pak 11xg paw 1els 23v4 2t7k 47q8 2ta8 5mkg 8fi8 b94w gv0g b9q8 mjgg xqf4 mlts 1vif4 188w 2a68 2jh8g 3r0u8 2m41s 2qbr4 5gni8 7nbb4 5xibk 6v7y8 8qn7k @x,c 5mf4 8fgg 5mkg @x,5 192ww 1vgu8 @x,5 5883k 7ki68 5gni8 5xibk 4dbls 8464g @x,k @1u,7 @x,4 6v7y8 8qn7k 6bn 191c1 194ht cna iyq cng paw 11xk @x,f 2iry8 3r0u8 2k074 @x,h 1en4 5mf4 47r4 @x,v 2ta8 47r4 @4l,a @x,p 5mv4 b9q8 gv7k @x,x baww mlts xr7k @3o,d mk8x 194ht 1vf9d @y,i @4l,h 1el4 11xk 23uw 2t68 47ps 2t7k @7c,5 mi9s xq0w mjgg 192ww 1vgu8 188w 2iry8 3r0u8 51wjk 7iebk 540e8 5883k 5gni8 3flz4 7sxkw 4dbls @x,9 1els @89,7 @x,s @a3,5 @x,v @5i,5 @x,x @96,5 @3o,8").getD #[]
attribute [irreducible] faces

end DiskCovering.N24.B13.DualShapeData
