module

public import DiskCovering.N29.Lower.B18.EarBankFull
public import DiskCovering.N29.Lower.B18.FanTwoFull

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped Classical
noncomputable section

/-- After orienting the shorter of the two original DSS fans, the
surviving nine-shell disk has at most one SSS ear and at least
three DSS sectors on each side. -/
theorem residual {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (inc : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v)
    (inside : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.InnerThirds D.labels.1 Q v)
    (ear : EarPositions (onBlock D.labels.1 Q) (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) v)
    {x y : Fin n} (xy : x≠y) (pair : Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1={x,y})
    (dd : y∈neighbors D.labels.1 x) (fans : FanCounts D Q x y)
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2) :
    (earStarts (onBlock D.labels.1 Q) v).card≤1 ∧
      3≤(starOnly (onBlock D.labels.1 Q) x y).card ∧ 3≤(starOnly (onBlock D.labels.1 Q) y x).card := by
  let B := earStarts (onBlock D.labels.1 Q) v
  let F := onBlock D.labels.1 Q
  let S := DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1
  have side {a b : Fin n} (ne : a≠b) (deep : Q \ S={a,b}) (join : b∈neighbors D.labels.1 a)
      (count : FanCounts D Q a b) (twoDDS : (F.filter (fun f => a∈f ∧ b∈f)).card=2)
      (short : (starOnly F a b).card≤(starOnly F b a).card) :
      B.card≤1 ∧ 3≤(starOnly F a b).card := by
    have tot := count.2.2.2.2
    have lo := count.1
    change 2≤(starOnly F a b).card at lo
    have orig : B.card=(F.filter (fun f => f⊆S)).card := ear.2.2.1
    change (starOnly F a b).card+(starOnly F b a).card+(F.filter (fun f => f⊆S)).card=9 at tot
    have size := (finite_pairs B ear.2.1).1
    have small : 2*(starOnly F a b).card≤(live B).card := by omega
    by_cases none : B.card=0
    · refine ⟨by omega,?_⟩
      by_contra! low
      exact DiskCovering.N29.Lower.B18.Classification.Eighteen.FanTwo.exclude D L W hu hb P G inside ne deep join count twoDDS (by
        change (F.filter (fun f => f⊆S)).card=0
        omega) (by
        change (starOnly F a b).card=2
        omega)
    · have pos : 0<B.card := by omega
      have order := DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.original D P inc ear ne deep join count twoDDS
      have survive : ¬(1<B.card ∨ (starOnly F a b).card=2) :=
        fun h => exclude D L W hu hb P G ear order count pos small h
      omega
  rcases le_total (starOnly F x y).card (starOnly F y x).card with one|two
  · obtain ⟨few,low⟩ := side xy pair dd fans dds one
    exact ⟨few,low,low.trans one⟩
  · have rev : Q \ S={y,x} := pair.trans (Finset.pair_comm x y)
    have count : (F.filter (fun f => y∈f ∧ x∈f)).card=2 := by simpa only [and_comm] using dds
    obtain ⟨few,low⟩ := side xy.symm rev (neighbor_symm dd) (swapped_fan fans) count two
    exact ⟨few,low.trans two,low⟩
end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank
