module

public import DiskCovering.N29.Lower.B15.K12.SharpOriginal
public import DiskCovering.N29.Lower.B15.K12.SharpRates
public import DiskCovering.N29.Lower.B15.K12.FlexibleLedger
meta import DiskCovering.N29.Lower.B15.K12.SharpOriginal
meta import DiskCovering.N29.Lower.B15.K12.SharpRates
meta import DiskCovering.N29.Lower.B15.K12.FlexibleLedger

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair.Sharp
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelveStar
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem edge : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.edgeRun rate pair ⟨0,11/7⟩ fuel=true := by native_decide
theorem mesh_single : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts rate 0 0 single = true := by native_decide
theorem mesh_joined : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts 0 rate rate joined = true := by native_decide
def table : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.Tariff := ⟨rate,rate,pair,pair,single,single,joined,mesh_single,mesh_single,mesh_joined,
  DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.curve edge,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.curve edge⟩

theorem no_seven_seven (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (size : P.size=12) (central : ∀ (T : Orientation D.labels), (∀ f,0<tripleArea d (T.val f)) →
      TwoStep.Slab.Sharp.lower ≤ (∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ i,pay T (outerFace P i)))
    {x y : Fin n} (hx : x∈Q\shell Q (positiveOwners d) D.labels.1) (hy : y∈Q\shell Q (positiveOwners d) D.labels.1)
    (ne : x≠y) (two : (caps D Q x y).card=2) (dx : (neighbors D.labels.1 x).card=7)
    (dy : (neighbors D.labels.1 y).card=7) : False := by
  have h:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.ledger_from table TwoStep.Slab.Sharp.lower P A M cap hn hb hq size central hx hy ne two
  simp only [dx,dy] at h
  norm_num [TwoStep.Slab.Sharp.lower,table,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.effective,
    single,pair,rate,joined] at h
  linarith only [h,Real.pi_lt_d6]

theorem mixedLeft : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.edgeRun mixA mixLeft ⟨0,11/7⟩ fuelX=true := by native_decide
theorem mixedRight : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.edgeRun mixB mixRight ⟨0,11/7⟩ fuelY=true := by native_decide
theorem mixedA : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts mixA 0 0 mixX=true := by native_decide
theorem mixedB : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts mixB 0 0 mixY=true := by native_decide
theorem mixedAB : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts 0 mixA mixB mixJ=true := by native_decide
def mixed : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.Tariff := ⟨mixA,mixB,mixLeft,mixRight,mixX,mixY,mixJ,mixedA,mixedB,mixedAB,
  DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.curve mixedLeft,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.curve mixedRight⟩

theorem no_six_seven (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (size : P.size=12) (central : ∀ (T : Orientation D.labels), (∀ f,0<tripleArea d (T.val f)) →
      TwoStep.Slab.Sharp.lower ≤ (∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ i,pay T (outerFace P i)))
    {x y : Fin n} (hx : x∈Q\shell Q (positiveOwners d) D.labels.1) (hy : y∈Q\shell Q (positiveOwners d) D.labels.1)
    (ne : x≠y) (two : (caps D Q x y).card=2) (dx : (neighbors D.labels.1 x).card=6)
    (dy : (neighbors D.labels.1 y).card=7) : False := by
  have h:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.ledger_from mixed TwoStep.Slab.Sharp.lower P A M cap hn hb hq size central hx hy ne two
  simp only [dx,dy] at h
  norm_num [TwoStep.Slab.Sharp.lower,mixed,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.effective,
    mixX,mixY,mixLeft,mixRight,mixA,mixB,mixJ] at h
  linarith only [h,Real.pi_lt_d6]

theorem at_least_three (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (size : P.size=12) (rows : FanRows D Q)
    (degree : ∀ w∈Q\shell Q (positiveOwners d) D.labels.1,6≤(neighbors D.labels.1 w).card ∧ (neighbors D.labels.1 w).card≤7)
    (central : ∀ (T : Orientation D.labels), (∀ f,0<tripleArea d (T.val f)) →
      TwoStep.Slab.Sharp.lower ≤ (∑ f∈onBlock D.labels.1 Q,pay T f)+
      (∑ i,pay T (outerFace P i))) : 3≤(internal P).card := by
  have number := internal_eq P size hq rows
  obtain ⟨x,y,ne,labs,_,two,left,right,sum,positive,_⟩ := rows
  have hx : x∈Q\shell Q (positiveOwners d) D.labels.1 := labs.symm ▸ Finset.mem_insert_self x {y}
  have hy : y∈Q\shell Q (positiveOwners d) D.labels.1 := labs.symm ▸ Finset.mem_insert_of_mem (b:=x) (Finset.mem_singleton_self y)
  have dx := degree x hx
  have dy := degree y hy
  by_contra! small
  apply no_seven_seven P A M cap hn hb hq size central hx hy ne two <;> omega

theorem four_chords (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (size : P.size=12) (rows : FanRows D Q)
    (degree : ∀ w∈Q\shell Q (positiveOwners d) D.labels.1,6≤(neighbors D.labels.1 w).card ∧ (neighbors D.labels.1 w).card≤7)
    (central : ∀ (T : Orientation D.labels), (∀ f,0<tripleArea d (T.val f)) →
      TwoStep.Slab.Sharp.lower ≤ (∑ f∈onBlock D.labels.1 Q,pay T f)+
      (∑ i,pay T (outerFace P i))) : (internal P).card=4 := by
  have last := at_least_three P A M cap hn hb hq size rows degree central
  have number := internal_eq P size hq rows
  obtain ⟨x,y,ne,labs,_,two,left,right,sum,positive,_⟩ := rows
  have hx : x∈Q\shell Q (positiveOwners d) D.labels.1 := labs.symm ▸ Finset.mem_insert_self x {y}
  have hy : y∈Q\shell Q (positiveOwners d) D.labels.1 := labs.symm ▸ Finset.mem_insert_of_mem (b:=x) (Finset.mem_singleton_self y)
  have dx := degree x hx
  have dy := degree y hy
  have back : (caps D Q y x).card=2 := by
    have rev : caps D Q y x=caps D Q x y := by ext f;simp [caps,and_comm]
    rw [rev,two]
  by_contra fail
  rcases (by omega : (neighbors D.labels.1 x).card=6 ∧ (neighbors D.labels.1 y).card=7 ∨
      (neighbors D.labels.1 x).card=7 ∧ (neighbors D.labels.1 y).card=6) with ⟨six,seven⟩|⟨seven,six⟩
  · exact no_six_seven P A M cap hn hb hq size central hx hy ne two six seven
  · exact no_six_seven P A M cap hn hb hq size central hy hx ne.symm back six seven

theorem six_edge : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.edgeRun unifRate unifPair ⟨0,11/7⟩ unifFuel=true := by native_decide
theorem six_mesh : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts unifRate 0 0 unifGrid=true := by native_decide
theorem six_joint : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts 0 unifRate unifRate unifJoint=true := by native_decide
def six : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.Tariff := ⟨unifRate,unifRate,unifPair,unifPair,unifGrid,unifGrid,unifJoint,
  six_mesh,six_mesh,six_joint,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.curve six_edge,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.curve six_edge⟩

theorem no_six_six (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (size : P.size=12) (central : ∀ (T : Orientation D.labels), (∀ f,0<tripleArea d (T.val f)) →
      TwoStep.Slab.Sharp.lower ≤ (∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ i,pay T (outerFace P i)))
    {x y : Fin n} (hx : x∈Q\shell Q (positiveOwners d) D.labels.1) (hy : y∈Q\shell Q (positiveOwners d) D.labels.1)
    (ne : x≠y) (two : (caps D Q x y).card=2) (dx : (neighbors D.labels.1 x).card=6)
    (dy : (neighbors D.labels.1 y).card=6) : False := by
  have fit (m : ℕ) (h : m≤2) : 13/10+(m:ℝ)*(2743/5000)≤1709/1250+(m:ℝ)*(515/1000) := by
    have bound : (m:ℝ)≤2 := by exact_mod_cast h
    linarith only [bound]
  have h:=DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.ledger_at six TwoStep.Slab.Sharp.lower (515/1000) (1709/1250) fit P A M cap hn hb hq size central hx hy ne two
  simp only [dx,dy] at h
  norm_num [TwoStep.Slab.Sharp.lower,six,DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.effective_at,unifRate,unifPair,unifGrid,unifJoint] at h
  linarith only [h,Real.pi_gt_d6]

theorem twelve_exit (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (size : P.size=12) (rows : FanRows D Q)
    (degree : ∀ w∈Q\shell Q (positiveOwners d) D.labels.1,6≤(neighbors D.labels.1 w).card ∧ (neighbors D.labels.1 w).card≤7)
    (central : ∀ (T : Orientation D.labels), (∀ f,0<tripleArea d (T.val f)) →
      TwoStep.Slab.Sharp.lower ≤ (∑ f∈onBlock D.labels.1 Q,pay T f)+
      (∑ i,pay T (outerFace P i))) : False := by
  have four := four_chords P A M cap hn hb hq size rows degree central
  have number := internal_eq P size hq rows
  obtain ⟨x,y,ne,labs,_,two,left,right,sum,positive,_⟩ := rows
  have hx : x∈Q\shell Q (positiveOwners d) D.labels.1 := labs.symm ▸ Finset.mem_insert_self x {y}
  have hy : y∈Q\shell Q (positiveOwners d) D.labels.1 := labs.symm ▸ Finset.mem_insert_of_mem (b:=x) (Finset.mem_singleton_self y)
  have dx := degree x hx
  have dy := degree y hy
  apply no_six_six P A M cap hn hb hq size central hx hy ne two <;> omega

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair.Sharp
