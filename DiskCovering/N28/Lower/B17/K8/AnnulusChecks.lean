module

public import DiskCovering.N28.Lower.B17.K8.Annulus
meta import DiskCovering.N28.Lower.B17.K8.Annulus

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightAnnulus
open DiskCovering.N28.Lower.Energy.Area.Network

private theorem valid0 : blockCheck Shell.EightShell.Block000.certified=true :=by native_decide

theorem checked : DiskCovering.N28.Lower.B17.K8.EightShell.blocks.Forall (fun b=>blockCheck b.2=true) :=by
  simp only [DiskCovering.N28.Lower.B17.K8.EightShell.blocks,List.forall_cons]
  exact ⟨valid0, True.intro⟩

end DiskCovering.N28.Lower.B17.K8.EightAnnulus
