module

public import DiskCovering.N28.Lower.B17.K8.LocalPrice
meta import DiskCovering.N28.Lower.B17.K8.LocalPrice

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightLocal
open DiskCovering.N28.Lower.Energy.Area.Network

private theorem valid0 : checkBlock OneTriple.Block000.certified=true :=by native_decide

theorem checked : DiskCovering.N28.Lower.B17.OneTriple.blocks.Forall (fun b=>checkBlock b.2=true) :=by
  simp only [DiskCovering.N28.Lower.B17.OneTriple.blocks,List.forall_cons]
  exact ⟨valid0, True.intro⟩

end DiskCovering.N28.Lower.B17.K8.EightLocal
