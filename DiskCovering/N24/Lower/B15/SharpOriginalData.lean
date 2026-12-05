module

public import DiskCovering.N24.Lower.B15.SharpPacket
meta import DiskCovering.N24.Lower.B15.SharpPacket

@[expose] public section

namespace DiskCovering.N24.B15.SharpOriginal
open CompactData

def fullFaceData : Payload := ⟨930, "0 1 f 0 e l 0 f m 0 l m 1 2 f 2 3 f 3 4 f 4 5 g 4 f g 5 6 g 6 7 h 6 g h 7 8 h 8 9 i 8 h i 9 a i a b j a i j b c j c d k c j k d e k e k l f g n f m n g h n h i n i j n j k n k l m k m n @2l,h g 2 f g 3 4 g 4 5 h 4 g h 5 6 h 6 7 i 6 h i 7 8 i 8 9 j 8 i j 9 a j a b k a j k b c k c d @2l,1c @56,20 n l @56,7 m 0 f @53,1f l c k l d e l e l m @2l,t @7r,u @ac,1r @56,1w l m f l @7u,g @fi,k g 3 f g 4 5 g 5 6 h 5 g @56,6 i 7 h i 8 9 i 9 a j 9 i j a b j b c k b j @cx,6 l d @ac,v @fi,l @i3,3c @ko,2c @n9,1d"⟩

def parsed := parse fullFaceData (readMany (readMany (readMany (SharpPacket.readFin 24) 3) 31) 10)

theorem decoded : parsed.isSome = true := by native_decide

def faces (i : Fin 10) : List (List (Fin 24)) := (parsed.getD []).getD i.val []

attribute [irreducible] fullFaceData parsed faces
end DiskCovering.N24.B15.SharpOriginal
