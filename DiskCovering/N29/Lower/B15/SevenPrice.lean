module

public import DiskCovering.N29.Lower.B15.SevenOwner
meta import DiskCovering.N29.Lower.B15.SevenOwner

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.LongChords
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord
open Ten.Four.Chord (t radiusDom footprint)
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord (face_price tree priced)
open scoped Classical BigOperators
noncomputable section
variable {n m : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n} {a : Lifts m}

private theorem fiber_cases : ∀ T : Finset (Fin 7),
    (∀ i∈T,∀ j∈T,i<j→j.val≤ i.val+1) →
    T=∅ ∨ (∃ i,T={i}) ∨ ∃ i : Fin 6,T={i.castSucc,i.succ} := by native_decide

/-- For ordered lifts of either sign, seven consecutive rim edges cannot
pay a full winding when closed by a physical SS chord. A nonadjacent
repeat merges the intervening path. All remaining repeat classes are
singletons or consecutive pairs and pay the exact seven-edge tree. -/
theorem seven_signed (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=15)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (i : Fin m) : span a i 7<2*Real.pi-139/100 := by
  let O:=↥(positiveOwners d)
  let atI (j : Fin 7):=B18.K9.Classification.Eighteen.Chord.slot i j.val
  let tag (j : Fin 7) : O:=⟨o (atI j),L.2.2.1 _⟩
  by_cases localOnly : ∀ j k : Fin 7,tag j=tag k → j<k → k.val≤j.val+1
  · let δ (j : Fin 7):=(a (atI j)).val/2
    let fiber (z : O):=Finset.univ.filter fun j : Fin 7=>tag j=z
    let bill (z : O):=∑ j∈fiber z,δ j
    have line (z : O) : bill z+(24/25)*DiskCovering.N29.Lower.Classification.ShellPrice.beta (t d z.val)≤((fiber z).card:ℝ)*(3202/10000)+(24/25)*(2236/10000) := by
      have att (j : Fin 7) (h : j∈fiber z) : o (atI j)=z.val := congrArg Subtype.val (Finset.mem_filter.mp h).2
      have single : bill z≤((fiber z).card:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.h (t d z.val) := by
        calc _≤∑ _j∈fiber z,DiskCovering.N29.Lower.Classification.ShellPrice.h (t d z.val) := Finset.sum_le_sum (fun j h=>by
                simpa only [δ,att j h] using face_price M W cap L G (atI j))
             _=_:=by simp [nsmul_eq_mul]
      have capped : bill z≤DiskCovering.N29.Lower.Classification.ShellPrice.k (t d z.val) := by
        obtain empty|⟨j,J⟩|⟨j,J⟩:=fiber_cases (fiber z) fun k km l lm h=>
          localOnly k l (((Finset.mem_filter.mp km).2).trans (Finset.mem_filter.mp lm).2.symm) h
        · have dom:=(radiusDom M cap z.property).1
          have tp : 0<t d z.val:=by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at dom;linarith
          simpa only [bill,empty,Finset.sum_empty,DiskCovering.N29.Lower.Classification.ShellPrice.k] using (Real.arcsin_nonneg.mpr (div_nonneg (by norm_num) tp.le))
        · have h:=att j (J.symm ▸ Finset.mem_singleton_self j)
          have cost:=one_or_two M W cap L G (atI j) 0 (by decide) (by rw [slot_zero])
          simpa only [bill,J,Finset.sum_singleton,δ,span,Nat.zero_add,Finset.sum_range_one,slot_zero,h] using cost
        · let x:=atI j.castSucc
          have nx : B18.K9.Classification.Eighteen.Chord.slot x 1=atI j.succ:=slot_add _ j.val 1
          have a0:=att j.castSucc (J.symm ▸ Finset.mem_insert_self _ _)
          have a1:=att j.succ (J.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have cost:=one_or_two M W cap L G x 1 (by decide) (by
            change o (B18.K9.Classification.Eighteen.Chord.slot x 1)=o (atI j.castSucc)
            rw [nx,a0,a1])
          have ne : j.castSucc≠j.succ:=by intro e;have:=congrArg Fin.val e;dsimp at this;omega
          have sum : span a x 2=(a (atI j.castSucc)).val+(a (atI j.succ)).val := by simp [span,Finset.sum_range_succ,slot_zero,nx,x]
          rw [sum] at cost
          change _≤DiskCovering.N29.Lower.Classification.ShellPrice.k (t d (o (atI j.castSucc))) at cost
          rw [a0] at cost
          simp only [bill,J,Finset.sum_pair ne,δ]
          linarith only [cost]
      have bound:=(tree.sound 7 (by norm_num) (fiber z).card (by simpa only [Fintype.card_fin] using Finset.card_le_univ (fiber z))
        (radiusDom M cap z.property) priced).2
      apply (add_le_add_left (le_min single capped) ((24/25)*DiskCovering.N29.Lower.Classification.ShellPrice.beta (t d z.val))).trans
      norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.angleCap] at bound ⊢;exact bound
    have count : (∑ z : O,((fiber z).card:ℝ))=7 := by
      calc _=∑ z : O,∑ j : Fin 7,if tag j=z then (1:ℝ) else 0 := by simp [fiber]
           _=∑ j : Fin 7,∑ z : O,if tag j=z then (1:ℝ) else 0 := Finset.sum_comm
           _=_:=by simp
    have total : (∑ z : O,bill z)=span a i 7/2 := by
      simp only [bill,fiber,Finset.sum_filter]
      rw [Finset.sum_comm];simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,δ,←Finset.sum_div]
      unfold span;rw [←Fin.sum_univ_eq_sum_range]
    have cz : Fintype.card O=15:=(Fintype.card_coe _).trans hb
    have all:=Finset.sum_le_sum (s:=Finset.univ) fun z _=>line z
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,total,count,Finset.sum_const,
      Finset.card_univ,cz,nsmul_eq_mul] at all
    have circ : Real.pi≤∑ z : O,DiskCovering.N29.Lower.Classification.ShellPrice.beta (t d z.val):=by
      calc
        Real.pi ≤ ∑ z ∈ positiveOwners d, DiskCovering.N29.Lower.Classification.ShellPrice.beta (t d z) := footprint M cap
        _ = _ := (Finset.sum_coe_sort _ _).symm
    norm_num at all
    linarith only [all,circ,Real.pi_gt_d4]
  · push Not at localOnly
    obtain ⟨j,k,eq,lt,apart⟩:=localOnly
    have strong:=distant_pair M W cap L G i j k (by omega) (congrArg Subtype.val eq)
    linarith only [strong,Real.pi_gt_d4]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.LongChords
