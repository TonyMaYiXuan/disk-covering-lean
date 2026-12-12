module

public import DiskCovering.N25.Lower.B15.PhaseArea.Model
public import DiskCovering.N25.Lower.B15.PhaseArea.ArcData
meta import DiskCovering.N25.Lower.B15.PhaseArea.ArcData

@[expose] public section

namespace DiskCovering.N25.Lower.B15.PhaseArea.ArcCheck

theorem actual_check : ((fun c : Bool => c)) (checkArcs) = true := by
  native_decide

theorem approved (k : Fin 7) : ArcValid k (arcs k)=true :=
  List.all_eq_true.mp actual_check k (List.mem_finRange k)

end DiskCovering.N25.Lower.B15.PhaseArea.ArcCheck
