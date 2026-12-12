module

public import DiskCovering.N29.Lower.B18.OneEarRun
public import DiskCovering.N29.Lower.B18.NoEar
meta import DiskCovering.N29.Lower.B18.OneEarRun
meta import DiskCovering.N29.Lower.B18.NoEar

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.OneEar
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped BigOperators Classical

def verifyRemaining (check : Fin 16→Bool) : Bool := decide (∀ t : Fin 16,t≠probe → check t=true)
def remaining : Bool := verifyRemaining verified
theorem remaining_checked : remaining=true := by native_decide

private theorem verifyRemaining_sound (check : Fin 16→Bool) (ok : verifyRemaining check=true)
    (t : Fin 16) (other : t≠probe) : check t=true := by
  unfold verifyRemaining at ok
  exact (of_decide_eq_true ok) t other

noncomputable section
theorem exclude {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a)
    (ear : EarPositions (onBlock D.labels.1 Q) (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) v)
    {x y : Fin n} (order : DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.Addressed (onBlock D.labels.1 Q) v x y) (fans : FanCounts D Q x y)
    (single : (earStarts (onBlock D.labels.1 Q) v).card=1)
    (three : 3≤(starOnly (onBlock D.labels.1 Q) x y).card)
    (small : (starOnly (onBlock D.labels.1 Q) x y).card≤4)
    (distinct : ∀ i,o i≠o (finRotate 9 i)) : False := by
  let B := earStarts (onBlock D.labels.1 Q) v
  let k : Fin 5 := ⟨(starOnly (onBlock D.labels.1 Q) x y).card,by omega⟩
  obtain ⟨j,hj,orig,_,_,_⟩ := DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.placement D P ear order fans
  obtain ⟨t,hB,hk⟩ := coverage B single j hj k three
  let o' := o ∘ perm j
  obtain ⟨P',G'⟩ := rotate_labels P G j
  have groups := actual_groups D L W hu P' G'
  have own (i) : o' i∈positiveOwners d := P'.2.2.1 i
  have zero : duplicates o'=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro i hit
    exact distinct (perm j i) (by simpa only [o',Function.comp_apply,commutes] using (Finset.mem_filter.mp hit).2)
  obtain ⟨w,z,wind,hw,lim,tips,raw,steps⟩ := DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank.placed D L W hu P G B ear.2.1 j hj k x y orig (faces t)
    (by rw [faces,hB,hk])
  have ok : verified t=true := by
    by_cases eq : t=probe
    · simpa only [eq] using probe_ok
    · exact verifyRemaining_sound verified remaining_checked t eq
  exact DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.impossibleFor _ _ _ ok d o' zero.symm (fun i => owner_range L hu _ (own i)) (repeated_demand L hu hb _ groups own)
    w z wind hw lim tips raw steps

/-- The distinct-provider case is now excluded for both surviving central
topologies of the actual nine-shell block. -/
theorem repeated {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (inc : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v)
    (inside : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.InnerThirds D.labels.1 Q v)
    (ear : EarPositions (onBlock D.labels.1 Q) (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) v)
    {x y : Fin n} (xy : x≠y) (pair : Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1={x,y})
    (dd : y∈neighbors D.labels.1 x) (fans : FanCounts D Q x y)
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2)
    (survive : (earStarts (onBlock D.labels.1 Q) v).card≤1 ∧
      3≤(starOnly (onBlock D.labels.1 Q) x y).card ∧ 3≤(starOnly (onBlock D.labels.1 Q) y x).card) :
    ∃ i,o i=o (finRotate 9 i) := by
  let F := onBlock D.labels.1 Q
  let S := DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1
  let B := earStarts F v
  have sz : B.card=(F.filter (fun f => f⊆S)).card := ear.2.2.1
  by_cases none : B.card=0
  · exact repeat_of_no_ear D L W hu hb P G inside xy pair dd fans dds (sz.symm.trans none)
  have one : B.card=1 := by have h := survive.1; change B.card≤1 at h; omega
  have tot := fans.2.2.2.2
  change (starOnly F x y).card+(starOnly F y x).card+(F.filter (fun f => f⊆S)).card=9 at tot
  by_contra! distinct
  by_cases small : (starOnly F x y).card≤4
  · exact exclude D L W hu hb P G ear (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.original D P inc ear xy pair dd fans dds) fans one survive.2.1 small distinct
  · have rev : Q \ S={y,x} := pair.trans (Finset.pair_comm x y)
    have count : (F.filter (fun f => y∈f ∧ x∈f)).card=2 := by simpa only [and_comm] using dds
    have swapped := swapped_fan fans
    exact exclude D L W hu hb P G ear (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.original D P inc ear xy.symm rev (neighbor_symm dd) swapped count)
      swapped one survive.2.2 (by
        change (starOnly F y x).card≤4
        omega) distinct
end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.OneEar
