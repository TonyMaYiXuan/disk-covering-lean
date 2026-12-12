module

public import DiskCovering.N30.Lower.B15.PositiveCells.OriginalAreas

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open B16.Individual.Hermitian DiskCovering.N30.Lower.B15.Annulus
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

/-- An occurrence uses only names of switch, center and face labels of
the frozen diagram. The rods are checked as original incidences. -/
structure Source (r : Row) where
  name : Site→N M
  reversed : Bool
  pins : Pins M name reversed
  incidence : ∀ e∈r.rods,RodAt M name e.nodes

/-- No area inequality is a field of a source. The two patches consist of
named original triangles; internal edge multiplicities cancel exactly. -/
theorem affordable_source_excluded (hB : M.diagram.B=15) {w : Leg (original M).val→ℝ}
    (H : Balanced (scaled M) w) (r : Row) (hr : checkRow r=true)
    (paid : DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.affordable r=true) (S : Source M r)
    (outer : Filling M S.name outerCycle 43)
    (cut : Filling M S.name (cutCycle r.word) (DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.remaining r.word)) : False := by
  have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp hr).1
  obtain ⟨_,_,_,_,_,hd,_,_⟩:=valid
  apply DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.exclude r hr paid (Z M S.reversed S.name)
  · intro e he; exact rod_cost M hB H _ _ e (S.incidence e he)
  · intro j hj
    have idx:=List.snd_lt_of_mem_zipIdx hj
    exact unit M S.pins j.2 (by omega)
  · simpa only [DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.outerLimit,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat] using
      filling_bound M S.reversed outer
  · simpa only [DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.cutLimit,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using
      filling_bound M S.reversed cut
  · exact floor M hB S.pins

theorem annulus_excluded (hB : M.diagram.B=15) {w : Leg (original M).val→ℝ}
    (H : Balanced (scaled M) w) (i : Fin 176)
    (S : Source M (DiskCovering.N30.Lower.B15.Annulus.entry i)) (outer : Filling M S.name outerCycle 43)
    (cut : Filling M S.name (cutCycle (DiskCovering.N30.Lower.B15.Annulus.entry i).word) (DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.remaining (DiskCovering.N30.Lower.B15.Annulus.entry i).word)) : False :=
  affordable_source_excluded M hB H _ (DiskCovering.N30.Lower.B15.Annulus.table.property (i.cast DiskCovering.N30.Lower.B15.Annulus.table_size.symm))
    (DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.annulus_affordable i) S outer cut

/-- Each of the 99 high-deep models only needs its original incidence
placement. Its 43 outer and 17 central triangles and the oriented
boundary cancellation are fixed by its model, including the repeated
port and diamond cases. No geometric estimate is supplied by the caller. -/
theorem high_excluded (hB : M.diagram.B=15) {w : Leg (original M).val→ℝ}
    (H : Balanced (scaled M) w) (i : Fin 99) (S : Source M (DiskCovering.N30.Lower.B15.HighDeep.entry i).physical)
    (hits : ∀ f∈band (DiskCovering.N30.Lower.B15.HighDeep.entry i).physical.word++inside (DiskCovering.N30.Lower.B15.HighDeep.entry i).physical.faces,
      OriginalTriangle M S.name f) : False := by
  let r:=(DiskCovering.N30.Lower.B15.HighDeep.entry i).physical
  obtain ⟨ho,hc,hlen,hlen'⟩:=high_patches i
  have hr:= (Bool.and_eq_true_iff.mp (DiskCovering.N30.Lower.B15.HighDeep.table.property (i.cast DiskCovering.N30.Lower.B15.HighDeep.table_size.symm))).2
  exact affordable_source_excluded M hB H r hr (DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.high_affordable i) S
    ⟨band r.word++inside r.faces,hlen.le,hits,ho⟩
    ⟨inside r.faces,hlen'.le,(fun f hf=>hits f (List.mem_append.mpr (Or.inr hf))),hc⟩

end
end DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows
