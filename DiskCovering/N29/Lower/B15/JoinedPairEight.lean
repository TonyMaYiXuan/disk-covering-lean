module

public import DiskCovering.N29.Lower.B15.JoinedPairEightData
public import DiskCovering.N29.Lower.B15.TwoStepAllFans
meta import DiskCovering.N29.Lower.B15.JoinedPairEightData
meta import DiskCovering.N29.Lower.B15.TwoStepAllFans

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.Eight
open K12.Classification.OwnerAnnulus.Fifteen.TwelvePair (FanRows caps internal internal_eq only)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar K12.Classification.OwnerAnnulus.Fifteen.TwelveStar
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem edgeA : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.edgeRun leftRate leftPair ⟨0,11/7⟩ leftDepth=true:=by native_decide
theorem edgeB : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.edgeRun rightRate rightPair ⟨0,11/7⟩ rightDepth=true:=by native_decide
theorem meshA : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts leftRate 0 0 leftGrid=true:=by native_decide
theorem meshB : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts rightRate 0 0 rightGrid=true:=by native_decide
theorem meshAB : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts 0 leftRate rightRate jointGrid=true:=by native_decide
def table : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.Tariff:=⟨leftRate,rightRate,leftPair,rightPair,leftGrid,rightGrid,jointGrid,
  meshA,meshB,meshAB,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.curve edgeA,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.curve edgeB⟩

theorem no_six_eight (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (size : P.size=12) (central : TwoStep.Slab.Central P)
    {x y : Fin n} (hx : x∈Q\shell Q (positiveOwners d) D.labels.1) (hy : y∈Q\shell Q (positiveOwners d) D.labels.1)
    (ne : x≠y) (two : (caps D Q x y).card=2) (dx : (neighbors D.labels.1 x).card=6)
    (dy : (neighbors D.labels.1 y).card=8) : False := by
  have h:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.ledger table P A M cap hn hb hq size central hx hy ne two
  simp only [dx,dy] at h
  norm_num [TwoStep.Slab.required,TwoStep.Slab.requiredAt,TwoStep.Slab.fanFloor,table,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.effective,
    leftGrid,rightGrid,leftPair,rightPair,leftRate,rightRate,jointGrid] at h
  linarith only [h,Real.pi_lt_d6]

/-- Once every actual two-step fan is charged, the remaining twelve-shell
disk has two deep stars of degrees six or seven and two to four internal chords. -/
theorem remaining (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (size : P.size=12) (central : TwoStep.Slab.Central P)
    (rows : FanRows D Q) (high : TwelveStar.Negative.Degrees P)
    (low : ∀ x∈Q\shell Q (positiveOwners d) D.labels.1,6≤(neighbors D.labels.1 x).card) :
    (∀ x∈Q\shell Q (positiveOwners d) D.labels.1,6≤(neighbors D.labels.1 x).card ∧ (neighbors D.labels.1 x).card≤7) ∧
    2≤(internal P).card ∧ (internal P).card≤4 := by
  have number:=internal_eq P size hq rows
  obtain ⟨x,y,ne,labs,_,capCount,left,right,sum,positive,_⟩:=rows
  have hx : x∈Q\shell Q (positiveOwners d) D.labels.1:=labs.symm ▸ Finset.mem_insert_self x {y}
  have hy : y∈Q\shell Q (positiveOwners d) D.labels.1:=labs.symm ▸ Finset.mem_insert_of_mem (b := x) (Finset.mem_singleton_self y)
  have hiX:=(high x hx).1 size;have hiY:=(high y hy).1 size
  have loX:=low x hx;have loY:=low y hy
  have rot : caps D Q y x=caps D Q x y:=by ext f;simp [caps,and_comm]
  have back : (caps D Q y x).card=2:=rot.symm ▸ capCount
  have noX : (neighbors D.labels.1 x).card≠8:=by
    intro deg
    rcases (by omega : (neighbors D.labels.1 y).card=6 ∨ (neighbors D.labels.1 y).card=7) with h|h
    · exact no_six_eight P A M cap hn hb hq size central hy hx ne.symm back h deg
    · exact DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.no_seven_eight P A M cap hn hb hq size central hy hx ne.symm back h deg
  have noY : (neighbors D.labels.1 y).card≠8:=by
    intro deg
    rcases (by omega : (neighbors D.labels.1 x).card=6 ∨ (neighbors D.labels.1 x).card=7) with h|h
    · exact no_six_eight P A M cap hn hb hq size central hx hy ne capCount h deg
    · exact DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.no_seven_eight P A M cap hn hb hq size central hx hy ne capCount h deg
  refine ⟨?_,by omega,by omega⟩
  intro w wm
  have tag:=labs ▸ wm
  rcases (show w=x ∨ w=y by simpa using tag) with rfl|rfl <;> exact ⟨by omega,by omega⟩

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.Eight
