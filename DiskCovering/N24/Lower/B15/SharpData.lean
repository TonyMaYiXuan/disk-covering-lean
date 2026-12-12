module

public import DiskCovering.N24.Lower.B15.SharpPacket
meta import DiskCovering.N24.Lower.B15.SharpPacket
import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N24.Lower.B15.SharpData.Block000
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B15.SharpPacket

def data : Exact.Certificate.CompactStream.Payload := ⟨851, "0^8S*009Qm1OoyAW(EcY00bjK(f^cReBpj+/0rYp/l(grIIR%q(bGo@IOoPNk2qsavj!ybr4rp3l@nHMmhDC8(Tj9;7.uxJ2rOfhTZJA(-v2[x/9FfFEiwg5Djx@HL/x&i0E!?59f%uIVMOSq0-Q!EYV8nNz5b*0h&Q_JQ5Zm)xICx1M(D010-ch-xIk6@6(/xMJUFI+e3SsG,Y5].,~y!c$N!NO1sa$iPKW@fstT0@-(IYu0aEUQDj/zy1x;Hqynvnn00C0*.556SRd7F!p#H8(Kd@ROB@oij8j77v-y,VGQ&Is;Q3E/G0aC!!mFzVYsx/gbjYSYt*ML+$$M*145KFOz6)Ocz0K"⟩
def rows := (decode data).getD []
theorem valid : (decode data).isSome=true := by native_decide
theorem count : rows.length=10 := by native_decide
open DiskCovering.N24.Lower.Candidate Candidate.CenterBalance DiskCovering.N24.Lower.B15.SharpMap

-- Recompile the rod lookup and its consumers with the proved FastFin rule.
private def rodAddressAt : Rod → RodAddress := compiledBody% rodAddress
@[local csimp] private theorem rodAddressAt_eq : rodAddress = rodAddressAt := rfl

private def contactVertexAt : Fin 35 → Vertex := compiledBody% contactVertex
@[local csimp] private theorem contactVertexAt_eq : contactVertex = contactVertexAt := rfl

private def edgeAt : Rod → Vertex × Vertex := compiledBody% edges
@[local csimp] private theorem edgeAt_eq : edges = edgeAt := rfl

private def checkMap : MapRow → Bool := compiledBody% SharpMap.MapRow.check
@[local csimp] private theorem checkMap_eq : SharpMap.MapRow.check = checkMap := rfl

theorem checked : rows.all (fun r => r.toMap.check)=true := by native_decide
attribute [irreducible] rows data

end DiskCovering.N24.Lower.B15.SharpData.Block000
