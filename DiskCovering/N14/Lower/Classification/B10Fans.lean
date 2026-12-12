module

public import DiskCovering.N14.Lower.Classification.B10MixedWord
public import DiskCovering.N14.Lower.Classification.FourCycleWord
public import DiskCovering.N14.Lower.Classification.Fan4Exclusion

@[expose] public section

/-! Extract the complete four-fan word from the real B10 mixed ring.
The orientation is selected from one actual transition; the same choice
is retained for the eventual physical frame and all node transports. -/
namespace DiskCovering.N14.Lower.Classification.B10Fans
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N14.Lower.Classification.SmallCore DiskCovering.N14.Lower.Classification.B10Faces
noncomputable section

variable {ρ : ℝ} {D : ActualBoundaryData ρ}
variable (K : QuadrilateralCore D) (hρ : ρ < radiusMajorant) (hB : D.boundaryCount=10)

def start : Fin D.boundaryCount := (K.edge 3).guard

def ownerIndex (reversed : Bool) (i : ℕ) : Fin D.boundaryCount :=
  ⟨if reversed then ((start K).val+D.boundaryCount-i)%D.boundaryCount
    else ((start K).val+i)%D.boundaryCount,by
      split <;> exact Nat.mod_lt _ D.cycle.count_pos⟩

def edgeIndex (reversed : Bool) (i : ℕ) : Fin D.boundaryCount :=
  if reversed then ownerIndex K reversed (i+1) else ownerIndex K reversed i

def actualWord (reversed : Bool) (i : ℕ) : Fin D.prepared.m :=
  DiskCovering.N14.Lower.Classification.B10MixedWord.word hρ (edgeIndex K reversed i)

def position (reversed : Bool) (j : Fin 4) : ℕ :=
  if reversed then D.forwardDistance (K.edge j).guard (start K)
    else D.forwardDistance (start K) (K.edge j).guard

theorem ownerIndex_zero (reversed : Bool) : ownerIndex K reversed 0=start K := by
  apply Fin.ext
  have hs := (start K).isLt
  cases reversed <;> simp [ownerIndex,Nat.mod_eq_of_lt hs,Nat.add_mod_right]

include hB in
theorem ownerIndex_period (reversed : Bool) : ownerIndex K reversed 10=start K := by
  apply Fin.ext
  have hs := (start K).isLt
  simp only [hB] at hs
  cases reversed <;> simp only [ownerIndex,hB,Bool.false_eq_true,ite_false,ite_true]
  · omega
  · omega

include hB in
theorem ownerIndex_succ (reversed : Bool) (i : ℕ) (hi : i < 10) :
    ownerIndex K reversed (i+1)=
      if reversed then D.previous (ownerIndex K reversed i)
      else D.cycle.next (ownerIndex K reversed i) := by
  cases reversed
  · apply Fin.ext
    have hs := (start K).isLt
    simp only [hB] at hs
    simp only [ownerIndex,Bool.false_eq_true,ite_false,
      DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,hB]
    omega
  · simp only [ite_true]
    apply D.cycle.next_injective
    rw [D.next_previous]
    apply Fin.ext
    have hs := (start K).isLt
    simp only [hB] at hs
    simp only [ownerIndex,ite_true,
      DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,hB]
    omega

include hB in
theorem index_position (reversed : Bool) (j : Fin 4) :
    ownerIndex K reversed (position K reversed j)=(K.edge j).guard := by
  apply Fin.ext
  have hs := (start K).isLt
  have hj := (K.edge j).guard.isLt
  simp only [hB] at hs hj
  cases reversed <;>
    simp only [ownerIndex,position,DiskCovering.N14.Lower.Classification.ActualBoundaryData.forwardDistance,
      Bool.false_eq_true,ite_false,ite_true,hB] <;> omega

include hB in
theorem position_of_index (reversed : Bool) (i : ℕ) (hi : i < 10)
    (j : Fin 4) (he : (K.edge j).guard=ownerIndex K reversed i) :
    position K reversed j=i := by
  have hs := (start K).isLt
  have hj := (K.edge j).guard.isLt
  have hev := congrArg Fin.val he
  simp only [hB] at hs hj
  cases reversed <;>
    simp only [ownerIndex,position,DiskCovering.N14.Lower.Classification.ActualBoundaryData.forwardDistance,
      Bool.false_eq_true,ite_false,ite_true,hB] at hev ⊢ <;> omega

include hρ hB in
theorem position_distinct (reversed : Bool) : Function.Injective (position K reversed) := by
  intro i j hij
  apply SmallCore.QuadrilateralCore.guards_injective D K hρ hB
  change (K.edge i).guard=(K.edge j).guard
  rw [← index_position K hB reversed i,← index_position K hB reversed j,hij]

theorem position_cut (reversed : Bool) : position K reversed 3=0 := by
  cases reversed <;>
    simp [position,start,DiskCovering.N14.Lower.Classification.ActualBoundaryData.forwardDistance]

include hB in
theorem position_lt (reversed : Bool) (j : Fin 4) : position K reversed j < 10 := by
  cases reversed <;> simp only [position,Bool.false_eq_true,ite_false,ite_true]
  · simpa only [hB] using D.forwardDistance_lt (start K) (K.edge j).guard
  · simpa only [hB] using D.forwardDistance_lt (K.edge j).guard (start K)

include hB in
theorem words_at_step (reversed : Bool) (i : ℕ) (hi : 0 < i) (hiB : i < 10) :
    (actualWord K hρ reversed (i-1),actualWord K hρ reversed i)=
      if reversed then
        (DiskCovering.N14.Lower.Classification.B10MixedWord.word hρ (ownerIndex K reversed i),
          DiskCovering.N14.Lower.Classification.B10MixedWord.word hρ (D.previous (ownerIndex K reversed i)))
      else
        (DiskCovering.N14.Lower.Classification.B10MixedWord.word hρ (D.previous (ownerIndex K reversed i)),
          DiskCovering.N14.Lower.Classification.B10MixedWord.word hρ (ownerIndex K reversed i)) := by
  cases reversed
  · simp only [actualWord,edgeIndex,Bool.false_eq_true,ite_false]
    have hn := ownerIndex_succ K hB false (i-1) (by omega)
    simp only [Bool.false_eq_true,ite_false,Nat.sub_add_cancel (by omega : 1 ≤ i)] at hn
    rw [hn,D.previous_next]
  · simp only [actualWord,edgeIndex,ite_true,
      Nat.sub_add_cancel (by omega : 1 ≤ i)]
    rw [ownerIndex_succ K hB true i hiB]
    rfl

def reversed : Bool := decide (DiskCovering.N14.Lower.Classification.B10MixedWord.word hρ (start K) ≠ K.label 0)

include hB in
theorem initial : actualWord K hρ (reversed K hρ) 0=K.label 0 := by
  have ht := DiskCovering.N14.Lower.Classification.B10MixedWord.guard_transition K hρ hB 3
  have hn : DiskCovering.N14.Lower.Classification.B10Faces.next 3=0 := by rfl
  rw [hn] at ht
  by_cases h : DiskCovering.N14.Lower.Classification.B10MixedWord.word hρ (start K)=K.label 0
  · have hr : reversed K hρ=false := by simp [reversed,h]
    rw [hr]
    simpa only [actualWord,edgeIndex,Bool.false_eq_true,ite_false,ownerIndex_zero] using h
  · have hr : reversed K hρ=true := by simp only [reversed,decide_eq_true_eq]; exact h
    rw [hr]
    simp only [actualWord,edgeIndex,ite_true]
    rw [ownerIndex_succ K hB true 0 (by omega),ownerIndex_zero]
    rcases ht with ht|ht
    · exact (h ht.2).elim
    · exact ht.1

def data : DiskCovering.N14.Lower.Classification.FourCycleWord.Data (Fin D.prepared.m) 10 where
  label := K.label
  injective := K.injective
  word := actualWord K hρ (reversed K hρ)
  position := position K (reversed K hρ)
  distinct := position_distinct K hρ hB _
  lt := position_lt K hB _
  cut := position_cut K _
  initial := initial K hρ hB
  constant i hi hiB hnone := by
    let rev := reversed K hρ
    have hc := DiskCovering.N14.Lower.Classification.B10MixedWord.constant_at_non_guard K hρ hB (ownerIndex K rev i) (by
      intro j hj
      exact hnone j (position_of_index K hB rev i hiB j hj))
    have hw := words_at_step K hρ hB rev i hi hiB
    change actualWord K hρ rev (i-1)=actualWord K hρ rev i
    cases hr : rev <;> simp only [hr,Bool.false_eq_true,ite_false,ite_true] at hw hc ⊢
    · have hfirst := congrArg Prod.fst hw
      have hlast := congrArg Prod.snd hw
      exact hfirst.trans (hc.trans hlast.symm)
    · have hfirst := congrArg Prod.fst hw
      have hlast := congrArg Prod.snd hw
      exact hfirst.trans (hc.symm.trans hlast.symm)
  transition j hj := by
    let rev := reversed K hρ
    have hp : 0 < position K rev j := by
      have hd := position_distinct K hρ hB rev
      have hz := position_cut K rev
      by_contra hn
      have he : position K rev j=position K rev 3 := by omega
      exact hj (hd he)
    have ht := DiskCovering.N14.Lower.Classification.B10MixedWord.guard_transition K hρ hB j
    have hw := words_at_step K hρ hB rev (position K rev j) hp (position_lt K hB rev j)
    rw [index_position K hB] at hw
    have hn : DiskCovering.N14.Lower.Classification.B10Faces.next j=DiskCovering.N14.Lower.Classification.FourCycleWord.next j := by rfl
    rw [hn] at ht
    change (actualWord K hρ rev (position K rev j-1)=K.label j ∧
      actualWord K hρ rev (position K rev j)=K.label (DiskCovering.N14.Lower.Classification.FourCycleWord.next j)) ∨
      (actualWord K hρ rev (position K rev j-1)=K.label (DiskCovering.N14.Lower.Classification.FourCycleWord.next j) ∧
      actualWord K hρ rev (position K rev j)=K.label j)
    cases hr : rev <;> simp only [hr,Bool.false_eq_true,ite_false,ite_true] at hw ⊢
    · have hfirst := congrArg Prod.fst hw
      have hlast := congrArg Prod.snd hw
      rcases ht with ht|ht
      · exact Or.inl ⟨hfirst.trans ht.1,hlast.trans ht.2⟩
      · exact Or.inr ⟨hfirst.trans ht.1,hlast.trans ht.2⟩
    · have hfirst := congrArg Prod.fst hw
      have hlast := congrArg Prod.snd hw
      rcases ht with ht|ht
      · exact Or.inr ⟨hfirst.trans ht.2,hlast.trans ht.1⟩
      · exact Or.inl ⟨hfirst.trans ht.2,hlast.trans ht.1⟩

include hB in
theorem word_endpoints (rev : Bool) (i : ℕ) (hi : i < 10) :
    VoronoiAdjacent D.prepared.center (actualWord K hρ rev i)
      (D.cycle.owner (ownerIndex K rev i)) ∧
    VoronoiAdjacent D.prepared.center (actualWord K hρ rev i)
      (D.cycle.owner (ownerIndex K rev (i+1))) := by
  have h := D.outerInner_pair hρ (edgeIndex K rev i)
  cases hr : rev
  · simp only [hr,actualWord,edgeIndex,Bool.false_eq_true,ite_false] at h ⊢
    rw [ownerIndex_succ K hB false i hi]
    exact h
  · simp only [hr,actualWord,edgeIndex,ite_true] at h ⊢
    have hn := ownerIndex_succ K hB true i hi
    simp only [ite_true] at hn
    have he : D.cycle.next (ownerIndex K true (i+1))=ownerIndex K true i := by
      rw [hn,D.next_previous]
    rw [he] at h
    exact ⟨h.2,h.1⟩

theorem fan_owner_neighbor (j : Fin 4) (i : ℕ)
    (hi : (data K hρ hB).start j ≤ i ∧ i ≤ (data K hρ hB).stop j) :
    VoronoiAdjacent D.prepared.center (K.label j)
      (D.cycle.owner (ownerIndex K (reversed K hρ) i)) := by
  let T := data K hρ hB
  change T.start j ≤ i ∧ i ≤ T.stop j at hi
  have hb := T.bounds j
  by_cases he : i < T.stop j
  · have hw := T.block_constant j i ⟨hi.1,he⟩
    have hp := word_endpoints K hρ hB (reversed K hρ) i (by omega)
    simpa only [show actualWord K hρ (reversed K hρ) i=K.label j from hw] using hp.1
  · have hei : i=T.stop j := by omega
    have hprev : T.start j ≤ i-1 ∧ i-1 < T.stop j := by omega
    have hw := T.block_constant j (i-1) hprev
    have hp := word_endpoints K hρ hB (reversed K hρ) (i-1) (by omega)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i),
      show actualWord K hρ (reversed K hρ) (i-1)=K.label j from hw] using hp.2

theorem count_le_three (j : Fin 4) : (data K hρ hB).count j ≤ 3 := by
  let T := data K hρ hB
  change T.count j ≤ 3
  let rev := reversed K hρ
  let first := if rev then ownerIndex K rev (T.stop j) else ownerIndex K rev (T.start j)
  have hbounds := T.bounds j
  have hcount := D.fan_owner_count_le_four hρ hB first (T.count j+1) (K.label j) (by
    intro k hk
    let i := if rev then T.stop j-k else T.start j+k
    have hi : T.start j ≤ i ∧ i ≤ T.stop j := by
      dsimp only [FourCycleWord.Data.count] at hk
      cases hr : rev <;> simp only [i,hr,Bool.false_eq_true,ite_false,ite_true]
        <;> omega
    have he : ownerIndex K rev i=D.cyclicIndex first k := by
      apply Fin.ext
      have hs := (start K).isLt
      simp only [hB] at hs
      dsimp only [FourCycleWord.Data.count] at hk
      cases hr : rev <;>
        simp only [ownerIndex,DiskCovering.N14.Lower.Classification.ActualBoundaryData.cyclicIndex,first,i,hr,hB,
          Bool.false_eq_true,ite_false,ite_true] <;> omega
    rw [← he]
    exact fan_owner_neighbor K hρ hB j i hi)
  omega

theorem lengths_domain :
    (∀j : Fin 4,1 ≤ (data K hρ hB).count j ∧ (data K hρ hB).count j ≤ 3) ∧
    (data K hρ hB).count 0+(data K hρ hB).count 1+
      (data K hρ hB).count 2+(data K hρ hB).count 3=10 := by
  exact ⟨fun j => ⟨(data K hρ hB).count_positive j,count_le_three K hρ hB j⟩,
    (data K hρ hB).count_sum⟩

end
end DiskCovering.N14.Lower.Classification.B10Fans
