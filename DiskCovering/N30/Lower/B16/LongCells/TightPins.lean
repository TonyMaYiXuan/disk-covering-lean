module

public import DiskCovering.N30.Lower.B16.LongCells.OriginalRuns

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells
open DiskCovering.N30.Lower.Classification Classification.OwnerWindows Classification.MinimumStress Classification.FaceStressModel
open Classification.MinimumWeights Classification.LocalBalance B15.PositiveCells
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

def tightPins : Finset (Fin (original M).val.B) := Finset.univ.filter fun i=>
  ∀ b : Bool,sqDist ((scaled M).q i) ((scaled M).c (site (.inr (i,b))))=1

private theorem same_position (H : Balanced (scaled M) w) {i j : Fin (original M).val.B}
    (hi : 0<radialWeight (scaled M) w i) (pos : (scaled M).q j=(scaled M).q i) :
    j∈tightPins M := by
  let s:=scaled M
  have eqn (a b : Bool) : sqDist (s.q j) (s.c (site (.inr (j,b))))=sqDist (s.q i) (s.c (site (.inr (i,a)))):=by
    have le:=tip_nearest M (.inr (j,b)) (site (.inr (i,a)))
    have ge:=tip_nearest M (.inr (i,a)) (site (.inr (j,b)))
    change sqDist (s.q j) _≤sqDist (s.q j) _ at le
    change sqDist (s.q i) _≤sqDist (s.q i) _ at ge
    rw [←pos] at ge
    rw [←pos]
    exact le_antisymm le ge
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun b=>?_⟩
  rcases (radial_mass M H i).2.mp hi with left|right
  · exact (eqn false b).trans (unit_of_positive H (.inr (i,false)) left)
  · exact (eqn true b).trans (unit_of_positive H (.inr (i,true)) right)

def runInterior (d : Fin (original M).val.B × Fin (original M).val.B) :=
  (Finset.Ico 1 (d.2.val+2)).image (afterPin M d.1)

private theorem interior_count (S : RunBudget M w) :
    ((originalRuns M w).biUnion (runInterior M)).card≤6 := by
  have bound (d : Fin (original M).val.B × Fin (original M).val.B) :
      (runInterior M d).card≤d.2.val+1:=by
    apply Finset.card_image_le.trans
    rw [Nat.card_Ico]
    omega
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun d _=>bound d)).trans S.holes_bound)

theorem unforced_mem (S : ReactionSum.Gaps M w)
    (uniq : ∀ i,0<radialWeight (scaled M) w i → i∈LimitPins.isolated M)
    (z : Fin (original M).val.B) (zero : radialWeight (scaled M) w z≤0) :
    z∈(originalRuns M w).biUnion (runInterior M):=by
  classical
  obtain ⟨i,t,two,room,hl,hr,gap,k,kpos,kt,at_z⟩:=missing_interval M S.pins.balanced z zero
  let n:=t-2
  have count : n+2=t:=by dsimp [n];omega
  let d:Fin (original M).val.B × Fin (original M).val.B := (i,⟨n,by omega⟩)
  let G : IsolatedGap M w :=
    ⟨i,n,by rwa [count],uniq i hl,by rw [count];exact uniq _ hr,hl,by rwa [count],by rwa [count]⟩
  have mem : d∈originalRuns M w:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,G,rfl,rfl⟩
  apply Finset.mem_biUnion.mpr
  exact ⟨d,mem,Finset.mem_image.mpr ⟨k,Finset.mem_Ico.mpr ⟨kpos,by change k<n+2;rwa [count]⟩,at_z⟩⟩

theorem unpaid_subset (S : ReactionSum.Gaps M w)
    (uniq : ∀ i,0<radialWeight (scaled M) w i → i∈LimitPins.isolated M) :
    Finset.univ\tightPins M⊆(originalRuns M w).biUnion (runInterior M):=by
  classical
  intro z hz
  have miss:=(Finset.mem_sdiff.mp hz).2
  have zero : radialWeight (scaled M) w z≤0:=le_of_not_gt (fun h=>miss (same_position M S.pins.balanced h rfl))
  exact unforced_mem M S uniq z zero

private theorem ten_of_regular (hb : M.diagram.B=16) (S : ReactionSum.Gaps M w) (P : RunBudget M w)
    (uniq : ∀ i,0<radialWeight (scaled M) w i → i∈LimitPins.isolated M) : 10≤(tightPins M).card := by
  classical
  let U:=(originalRuns M w).biUnion (runInterior M)
  have card : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  have subset:=unpaid_subset M S uniq
  have bound:=(Finset.card_le_card subset).trans (interior_count M P)
  have card_univ_eq : (Finset.univ : Finset (Fin (original M).val.B)).card = 16 := by
    rw [Finset.card_univ, Fintype.card_fin, card]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ_eq] at bound
  omega

/-- Either ten original switches already have both exact radii or the
unique collapsed arc ends at a saturated triple of its consecutive owners. -/
structure PinDichotomy (w : Leg (original M).val→ℝ) : Prop where
  budget : RunBudget M w
  alternatives : 10≤(tightPins M).card ∨
    ∃ k∈LimitPins.collapsed M,k∈tightPins M ∧ (original M).val.boundary.next k∈tightPins M ∧
      ∃ i,0<radialWeight (scaled M) w i ∧ (scaled M).q i=(scaled M).q k

theorem original_saturation (hb : M.diagram.B=16) : ∃ w,ReactionSum.Gaps M w ∧ PinDichotomy M w := by
  obtain ⟨w,S,P⟩:=original_packing M hb
  refine ⟨w,S,P,?_⟩
  by_cases regular : ∀ i,0<radialWeight (scaled M) w i → i∈LimitPins.isolated M
  · exact Or.inl (ten_of_regular M hb S P regular)
  · push Not at regular
    obtain ⟨i,load,apart⟩:=regular
    obtain ⟨k,collapsed,eq⟩:=LimitPins.shared_position M hb apart
    have next:=(Finset.mem_filter.mp collapsed).2
    exact Or.inr ⟨k,collapsed,same_position M S.pins.balanced load eq.symm,
      same_position M S.pins.balanced load (next.symm.trans eq.symm),i,load,eq⟩

end
end DiskCovering.N30.Lower.B16.LongCells
