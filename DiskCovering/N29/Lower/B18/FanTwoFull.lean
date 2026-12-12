module

public import DiskCovering.N29.Lower.B18.FanTwoCost
public import DiskCovering.N29.Lower.B18.DuplicateExit
meta import DiskCovering.N29.Lower.B18.FanTwoCost
meta import DiskCovering.N29.Lower.B18.DuplicateExit

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.FanTwo
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped BigOperators Classical

def verifyRemaining (roles : Fin 37→Finset (Fin 9)) (check : Fin 37→Bool) : Bool :=
  decide (∀ row : Fin 37,row≠probe → (roles row).Nonempty → check row=true)

def remaining : Bool := verifyRemaining role verified
theorem nonempty_rows_checked : remaining=true := by native_decide

private theorem verifyRemaining_sound (roles : Fin 37→Finset (Fin 9)) (check : Fin 37→Bool)
    (ok : verifyRemaining roles check=true) (row : Fin 37) (first : row≠probe) (used : (roles row).Nonempty) :
    check row=true := by
  unfold verifyRemaining at ok
  exact (of_decide_eq_true ok) row first used

noncomputable section
theorem exclude {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (inside : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.InnerThirds D.labels.1 Q v)
    {x y : Fin n} (xy : x≠y) (pair : Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1={x,y})
    (dd : y∈neighbors D.labels.1 x) (fans : FanCounts D Q x y)
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2)
    (noEar : ((onBlock D.labels.1 Q).filter (fun f => f⊆DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)).card=0)
    (two : (starOnly (onBlock D.labels.1 Q) x y).card=2) : False := by
  by_cases firstDouble : DiskCovering.N29.Lower.B18.Classification.Eighteen.Duplicate.startsTogether (onBlock D.labels.1 Q) v o x
  · exact DiskCovering.N29.Lower.B18.Classification.Eighteen.Duplicate.exclude D L W hu hb P G inside xy pair dd fans dds noEar two firstDouble
  obtain ⟨j,s,faces,ports,_,_⟩ := original_layout 2 D L hu P inside (original_ports D L W hu P G) xy pair dd fans dds noEar two
  let o' := o ∘ perm j
  obtain ⟨P',G'⟩ := rotate_labels P G j
  have groups := actual_groups D L W hu P' G'
  have own (i) : o' i∈positiveOwners d := P'.2.2.1 i
  by_cases nonempty : (duplicates o').Nonempty
  · obtain ⟨row,hit⟩ := keys (duplicates o') groups.2.1 groups.1
    have ok : verified row=true := by
      by_cases first : row=probe
      · simpa only [first] using probe_ok
      · exact verifyRemaining_sound role verified nonempty_rows_checked row first (by simpa only [hit] using nonempty)
    obtain ⟨w,z,wind,far,lim,tips,raw,_,_,stepCap⟩ := physical_realization (labelFor 2) D L hu s o' faces ports
    exact row_impossible row ok d o' hit (fun i => owner_range L hu _ (own i))
      (repeated_demand L hu hb o' groups own) w z wind far lim tips raw stepCap
  · have distinct (i) : o i≠o (finRotate 9 i) := by
      intro h
      obtain ⟨k,rfl⟩ := (perm j).surjective i
      exact nonempty ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [o',Function.comp_apply,commutes] using h⟩⟩
    exact exclude_two_fan_distinct D L W hu hb P G inside xy pair dd fans dds noEar two distinct

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.FanTwo
