module

public import DiskCovering.N29.Lower.B16.SmallEarExit
public import DiskCovering.N29.Lower.B16.WideBranch

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open OwnerAnnulus.Sixteen
open scoped Classical
noncomputable section

theorem original_28 {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
    {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} [NeZero P.size]
    {hb : (positiveOwners d).card=16} (M : CappedMinimum 29 n r d) (hn : n=28) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (H : OwnerAnnulus.Sixteen.Wide.Classified D hb P) : False := by
  cases H with
  | island => omega
  | leaf => omega
  | ear _ _ _ face only _ _ _ _ => exact impossible D hb M hn coarse cap face only
  | ring => omega

end
end DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar
