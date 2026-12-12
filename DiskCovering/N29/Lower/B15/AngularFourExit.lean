module

public import DiskCovering.N29.Lower.B15.AngularFourGate

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Index Measured)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def cutoff (k : ℕ) : ℚ := -(38961/10000)*(15-2*(k:ℚ))-(38362/10000)*(2*(k:ℚ))+
    2*(3141592/1000000)*(99/8+77/100)
def Eligible (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (k : ℕ) : Prop :=
  ∀ (i : Id), DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Embedded D Q (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.graph i) → cutoff k≤ceiling i

theorem original (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) {v o : Fin P.size→Fin n} {K : Full D Q v o} {B : Frame P.size}
    (R : Reading K hb B) (measured : Measured K) (actual : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) K B) (sz : P.size=10) :
    Eligible D Q (count B 2) := by
  have all : Q∪positiveOwners d=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_union_of_disjoint A.nonowners,hq,hb,Finset.card_univ,Fintype.card_fin,hn])
  obtain ⟨T,pos⟩ := D.incidences.recurs.original_orientation M
  have lower := K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Sharp.budget_at P A R M cap hn hq (Or.inl sz) (le_refl (count B 2)) measured actual T pos
  intro i form
  have bound := upper i (correct_all i) form P A M cap all T pos (TwoStep.Slab.ordinaryCycle (Or.inl sz))
  have q : ((cutoff (count B 2)):ℝ)=K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Sharp.demand (count B 2) := by
    unfold cutoff K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Sharp.demand;push_cast;ring
  exact_mod_cast q.trans_le (lower.trans bound)

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four
