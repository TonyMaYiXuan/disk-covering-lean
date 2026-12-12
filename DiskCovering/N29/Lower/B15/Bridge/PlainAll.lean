module

public import DiskCovering.N29.Lower.B15.Bridge.PlainFirst
public import DiskCovering.N29.Lower.B15.Bridge.SourceArea
meta import DiskCovering.N29.Lower.B15.Bridge.PlainFirst
meta import DiskCovering.N29.Lower.B15.Bridge.SourceArea

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch positiveOwners)
open scoped Classical
noncomputable section

def remaining := (List.finRange 507).all fun i => if i=0 ∨ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i<0 then true else checked i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows : remaining=true := by native_decide

theorem original {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} {hb : (positiveOwners d).card=15} {P : ShellPatch (positiveOwners d) Q D.labels.1}
    {hk : P.size=10} {Z : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.Carriers D Q hb P hk} (S : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Joint (fun _ => True) Z)
    (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Joint (fun i => DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i=(-1)) Z := by
  obtain ⟨i,g,f,R,U,eq,cls,_,ports,area,anc,loc⟩ := S
  rcases cls with signed|pos
  · exact ⟨i,g,f,R,U,eq,Or.inl signed,signed,ports,area,anc,loc⟩
  · have ok : checked i=true := by
      by_cases zero : i=0
      · simpa only [zero] using first
      · have yes := List.all_eq_true.mp rows i (List.mem_finRange i)
        simpa only [zero,not_lt.mpr pos.1,or_self,ite_false] using yes
    exact (exclude U i eq ok hr hu).elim

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain
