module

public import DiskCovering.N29.Lower.B15.Four.MaskBill
public import DiskCovering.N29.Lower.B15.Four.RepairExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Reading)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id price)
open Index.Domain.Witness DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open scoped Classical BigOperators
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {G : FaceSet 14}

theorem exclude (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (hb : (positiveOwners d).card=15) (q14 : Q.card=14) (size : P.size=10)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d) (B : Embedded D Q G)
    (C : Finset (Fin 14)) : accepts G C=false:=by
  cases h : accepts G C
  · rfl
  · obtain ⟨subset,ok,price⟩:=of_decide_eq_true h
    have all : Q∪positiveOwners d=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_union_of_disjoint A.nonowners,q14,hb,Finset.card_univ,Fintype.card_fin,hn])
    obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
    have need:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.needed P A M coarse hu hn hb q14 size noOOO T pos
    have paid:=bound B P A M hu T pos (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.ten_frame size) all subset ok
    have cost : (∑ f∈G,(roof G C f:ℝ))<(threshold:ℝ)+(credit C:ℝ):=by exact_mod_cast price
    have low:=mul_le_mul_of_nonneg_left (show 2*(314159/100000:ℝ)≤2*Real.pi by linarith only [Real.pi_gt_d6])
      (show 0≤66/100*(C.card:ℝ) by positivity)
    norm_num [threshold,credit] at cost
    exfalso
    linarith only [cost,paid,need,low]

def Constraints (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) : Prop:=
  (∀ (i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Id),DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Reading i D Q → ∀ C,accepts (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.cells i) C=false) ∧
  (∀ (i : Index.Supplement.Slot),Supplemental i D Q → ∀ C,accepts (Index.Supplement.cells i) C=false)

theorem survivors (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (hb : (positiveOwners d).card=15) (q14 : Q.card=14) (size : P.size=10)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d) : Constraints D Q:=by
  constructor
  · intro i B;exact exclude P A M coarse hu hn hb q14 size noOOO (original B)
  · intro i B;exact exclude P A M coarse hu hn hb q14 size noOOO (extra B)

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask
