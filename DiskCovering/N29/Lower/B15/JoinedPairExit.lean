module

public import DiskCovering.N29.Lower.B15.JoinedPairLedger

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First
open K12.Classification.OwnerAnnulus.Fifteen.TwelvePair (FanRows caps internal internal_eq only pureFaces)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar K12.Classification.OwnerAnnulus.Fifteen.TwelveStar
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem no_seven_eight (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (size : P.size=12) (central : TwoStep.Slab.Central P)
    {x y : Fin n} (hx : x∈Q\shell Q (positiveOwners d) D.labels.1) (hy : y∈Q\shell Q (positiveOwners d) D.labels.1)
    (ne : x≠y) (two : (caps D Q x y).card=2) (dx : (neighbors D.labels.1 x).card=7)
    (dy : (neighbors D.labels.1 y).card=8) : False := by
  have h:=ledger table P A M cap hn hb hq size central hx hy ne two
  simp only [dx,dy] at h
  norm_num [TwoStep.Slab.required,TwoStep.Slab.requiredAt,TwoStep.Slab.fanFloor,TwoStep.Slab.ringFloor,table,effective,leftGrid,rightGrid,leftPair,
    rightPair,leftRate,rightRate,jointGrid] at h
  linarith only [h,Real.pi_lt_d6]

/-- In the two-deep physical disk one internal shell chord would force two
labelled full stars of degrees seven and eight with the same two DDS faces. -/
theorem at_least_two (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (size : P.size=12) (central : TwoStep.Slab.Central P)
    (rows : FanRows D Q) (degrees : TwelveStar.Negative.Degrees P) : 2≤(internal P).card := by
  have number:=internal_eq P size hq rows
  obtain ⟨x,y,ne,labs,_,capCount,left,right,count,lower,_⟩:=rows
  have dx : x∈Q\shell Q (positiveOwners d) D.labels.1:=labs.symm ▸ Finset.mem_insert_self x {y}
  have dy : y∈Q\shell Q (positiveOwners d) D.labels.1:=labs.symm ▸ Finset.mem_insert_of_mem (b := x) (Finset.mem_singleton_self y)
  have ux:=(degrees x dx).1 size
  have uy:=(degrees y dy).1 size
  by_contra! small
  have eq : (pureFaces D Q).card=1:=by omega
  have order : ((neighbors D.labels.1 x).card=7 ∧ (neighbors D.labels.1 y).card=8) ∨
    ((neighbors D.labels.1 y).card=7 ∧ (neighbors D.labels.1 x).card=8):=by omega
  rcases order with ⟨a,b⟩|⟨a,b⟩
  · exact no_seven_eight P A M cap hn hb hq size central dx dy ne capCount a b
  · have swap : caps D Q y x=caps D Q x y:=by ext f;simp [caps,and_comm]
    exact no_seven_eight P A M cap hn hb hq size central dy dx ne.symm (swap.symm ▸ capCount) a b

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First
