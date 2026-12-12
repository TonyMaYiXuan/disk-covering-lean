module

public import DiskCovering.N29.Lower.B15.K12.PairResult
public import DiskCovering.N29.Lower.B15.K12.PairFirst
meta import DiskCovering.N29.Lower.B15.K12.PairResult
meta import DiskCovering.N29.Lower.B15.K12.PairFirst

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord

theorem all_levels : complete=true:=by native_decide

theorem original {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q) (W : CountWindow d r)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (sz : P.size=12) (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d) : Joined D Q:=
  original_of_check all_levels P M A W coarse cap hn hb hq sz noOOO
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
