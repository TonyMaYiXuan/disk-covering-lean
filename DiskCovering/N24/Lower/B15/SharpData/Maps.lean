module

public import DiskCovering.N24.Lower.B15.SharpPacket
meta import DiskCovering.N24.Lower.B15.SharpPacket
import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N24.B15.SharpData.Block000
open SharpPacket

def data : CompactData.Payload := ⟨851, "a 7 -1 n f k g i j h f e 1 8 7 5 a c d 2 3 0 6 b 4 9 f g n j k n g h n f g n i j n h i n 4 5 f 6 7 f a j k 8 9 k 1 g h 3 f g 1 2 g c i j e h i d e i a b j 0 e h 0 1 h 4 5 f @2d,5 h j k i g @2d,l h i @2g,4 j k @2g,4 5 f g 6 7 f 9 a @2d,5 h i 3 g h 1 2 h c j k e i j d e j a b k 0 e i 0 1 i 4 5 g @4q,2h l @4q,n k l @4q,j a k l 8 9 l @4q,z h i j h @73,m g h @9j,4 @9g,6 @2d,7 @9g,5 0 1 h @73,7 @9g,j @73,5 @4q,29 8 @73,2h @gj,4 @73,p @gj,9 @73,c 1 g h 2 3 @gj,o @9g,7 j j @gj,t i j @bt,b @iw,6 @gj,8 b c j @gj,8 j @bt,h @2d,w @4q,g @iw,9 i @24,4 @l9,8 @iw,7"⟩
def rows := (decode data).getD []
theorem valid : (decode data).isSome=true := by native_decide
theorem count : rows.length=10 := by native_decide
open Candidate SharpMap

-- Recompile the rod lookup and its consumers with the proved FastFin rule.
private def rodAddressAt : Rod → RodAddress := compiledBody% rodAddress
@[local csimp] private theorem rodAddressAt_eq : rodAddress = rodAddressAt := rfl

private def contactVertexAt : Fin 35 → Vertex := compiledBody% contactVertex
@[local csimp] private theorem contactVertexAt_eq : contactVertex = contactVertexAt := rfl

private def edgeAt : Rod → Vertex × Vertex := compiledBody% edges
@[local csimp] private theorem edgeAt_eq : edges = edgeAt := rfl

private def checkMap : MapRow → Bool := compiledBody% MapRow.check
@[local csimp] private theorem checkMap_eq : MapRow.check = checkMap := rfl

theorem checked : rows.all (fun r => r.toMap.check)=true := by native_decide
attribute [irreducible] rows data

end DiskCovering.N24.B15.SharpData.Block000
