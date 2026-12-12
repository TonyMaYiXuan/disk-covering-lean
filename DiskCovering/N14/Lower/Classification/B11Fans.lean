module

public import DiskCovering.N14.Lower.Classification.B11MixedWord
public import DiskCovering.N14.Lower.Classification.ThreeCycleWord
public import DiskCovering.N14.Lower.Classification.Fan5Consumer

@[expose] public section

/-! Extract the complete three-fan word from the real B11 mixed ring.
The orientation is selected from one actual transition; the same choice
is retained for the eventual physical frame and all node transports. -/
namespace DiskCovering.N14.Lower.Classification.B11Fans
open DiskCovering.Geometry.Basic (length vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N14.Lower.Classification.SmallCore DiskCovering.N14.Lower.Classification.B11Faces
noncomputable section

private theorem index_cases : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide +kernel
private theorem next_0 : DiskCovering.N14.Lower.Classification.B11Faces.next 0=1 := by decide +kernel
private theorem next_1 : DiskCovering.N14.Lower.Classification.B11Faces.next 1=2 := by decide +kernel
private theorem next_2 : DiskCovering.N14.Lower.Classification.B11Faces.next 2=0 := by decide +kernel

variable {ρ : ℝ} {D : ActualBoundaryData ρ}
variable (K : TriangleCore D) (hρ : ρ < radiusMajorant) (hB : D.boundaryCount=11)

def start : Fin D.boundaryCount := (K.edge 2).guard

def ownerIndex (reversed : Bool) (i : ℕ) : Fin D.boundaryCount :=
  ⟨if reversed then ((start K).val+D.boundaryCount-i)%D.boundaryCount
    else ((start K).val+i)%D.boundaryCount,by
      split <;> exact Nat.mod_lt _ D.cycle.count_pos⟩

def edgeIndex (reversed : Bool) (i : ℕ) : Fin D.boundaryCount :=
  if reversed then ownerIndex K reversed (i+1) else ownerIndex K reversed i

def actualWord (reversed : Bool) (i : ℕ) : Fin D.prepared.m :=
  DiskCovering.N14.Lower.Classification.B11MixedWord.word hρ hB (edgeIndex K reversed i)

def position (reversed : Bool) (j : Fin 3) : ℕ :=
  if reversed then D.forwardDistance (K.edge j).guard (start K)
    else D.forwardDistance (start K) (K.edge j).guard

theorem ownerIndex_zero (reversed : Bool) : ownerIndex K reversed 0=start K := by
  apply Fin.ext
  have hs := (start K).isLt
  cases reversed <;> simp [ownerIndex,Nat.mod_eq_of_lt hs,Nat.add_mod_right]

include hB in
theorem ownerIndex_period (reversed : Bool) : ownerIndex K reversed 11=start K := by
  apply Fin.ext
  have hs := (start K).isLt
  simp only [hB] at hs
  cases reversed <;> simp only [ownerIndex,hB,Bool.false_eq_true,ite_false,ite_true]
  · omega
  · omega

include hB in
theorem ownerIndex_succ (reversed : Bool) (i : ℕ) (hi : i < 11) :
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
theorem index_position (reversed : Bool) (j : Fin 3) :
    ownerIndex K reversed (position K reversed j)=(K.edge j).guard := by
  apply Fin.ext
  have hs := (start K).isLt
  have hj := (K.edge j).guard.isLt
  simp only [hB] at hs hj
  cases reversed <;>
    simp only [ownerIndex,position,DiskCovering.N14.Lower.Classification.ActualBoundaryData.forwardDistance,
      Bool.false_eq_true,ite_false,ite_true,hB] <;> omega

include hB in
theorem position_of_index (reversed : Bool) (i : ℕ) (hi : i < 11)
    (j : Fin 3) (he : (K.edge j).guard=ownerIndex K reversed i) :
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
  apply DiskCovering.N14.Lower.Classification.B11Faces.guards_injective K hρ
  change (K.edge i).guard=(K.edge j).guard
  rw [← index_position K hB reversed i,← index_position K hB reversed j,hij]

theorem position_cut (reversed : Bool) : position K reversed 2=0 := by
  cases reversed <;>
    simp [position,start,DiskCovering.N14.Lower.Classification.ActualBoundaryData.forwardDistance]

include hB in
theorem position_lt (reversed : Bool) (j : Fin 3) : position K reversed j < 11 := by
  cases reversed <;> simp only [position,Bool.false_eq_true,ite_false,ite_true]
  · simpa only [hB] using D.forwardDistance_lt (start K) (K.edge j).guard
  · simpa only [hB] using D.forwardDistance_lt (K.edge j).guard (start K)

include hB in
theorem words_at_step (reversed : Bool) (i : ℕ) (hi : 0 < i) (hiB : i < 11) :
    (actualWord K hρ hB reversed (i-1),actualWord K hρ hB reversed i)=
      if reversed then
        (DiskCovering.N14.Lower.Classification.B11MixedWord.word hρ hB (ownerIndex K reversed i),
          DiskCovering.N14.Lower.Classification.B11MixedWord.word hρ hB (D.previous (ownerIndex K reversed i)))
      else
        (DiskCovering.N14.Lower.Classification.B11MixedWord.word hρ hB (D.previous (ownerIndex K reversed i)),
          DiskCovering.N14.Lower.Classification.B11MixedWord.word hρ hB (ownerIndex K reversed i)) := by
  cases reversed
  · simp only [actualWord,edgeIndex,Bool.false_eq_true,ite_false]
    have hn := ownerIndex_succ K hB false (i-1) (by omega)
    simp only [Bool.false_eq_true,ite_false,Nat.sub_add_cancel (by omega : 1 ≤ i)] at hn
    rw [hn,D.previous_next]
  · simp only [actualWord,edgeIndex,ite_true,
      Nat.sub_add_cancel (by omega : 1 ≤ i)]
    rw [ownerIndex_succ K hB true i hiB]; rfl

def reversed : Bool := decide (DiskCovering.N14.Lower.Classification.B11MixedWord.word hρ hB (start K) ≠ K.label 0)

include hB in
theorem initial : actualWord K hρ hB (reversed K hρ hB) 0=K.label 0 := by
  have ht := DiskCovering.N14.Lower.Classification.B11MixedWord.guard_transition K hρ hB 2
  have hn : DiskCovering.N14.Lower.Classification.B11Faces.next 2=0 := by rfl
  rw [hn] at ht
  by_cases h : DiskCovering.N14.Lower.Classification.B11MixedWord.word hρ hB (start K)=K.label 0
  · have hr : reversed K hρ hB=false := by simp [reversed,h]
    rw [hr]
    simpa only [actualWord,edgeIndex,Bool.false_eq_true,ite_false,ownerIndex_zero] using h
  · have hr : reversed K hρ hB=true := by simp only [reversed,decide_eq_true_eq]; exact h
    rw [hr]
    simp only [actualWord,edgeIndex,ite_true]
    rw [ownerIndex_succ K hB true 0 (by omega),ownerIndex_zero]
    rcases ht with ht|ht
    · exact (h ht.2).elim
    · exact ht.1

def data : DiskCovering.N14.Lower.Classification.ThreeCycleWord.Data (Fin D.prepared.m) 11 where
  label := K.label
  injective := K.injective
  word := actualWord K hρ hB (reversed K hρ hB)
  position := position K (reversed K hρ hB)
  distinct := position_distinct K hρ hB _
  lt := position_lt K hB _
  cut := position_cut K _
  initial := initial K hρ hB
  constant i hi hiB hnone := by
    let rev := reversed K hρ hB
    have hc := DiskCovering.N14.Lower.Classification.B11MixedWord.constant_at_non_guard K hρ hB (ownerIndex K rev i) (by
      intro j hj
      exact hnone j (position_of_index K hB rev i hiB j hj))
    have hw := words_at_step K hρ hB rev i hi hiB
    change actualWord K hρ hB rev (i-1)=actualWord K hρ hB rev i
    cases hr : rev <;> simp only [hr,Bool.false_eq_true,ite_false,ite_true] at hw hc ⊢
    · have hfirst := congrArg Prod.fst hw
      have hlast := congrArg Prod.snd hw
      exact hfirst.trans (hc.trans hlast.symm)
    · have hfirst := congrArg Prod.fst hw
      have hlast := congrArg Prod.snd hw
      exact hfirst.trans (hc.symm.trans hlast.symm)
  transition j hj := by
    let rev := reversed K hρ hB
    have hp : 0 < position K rev j := by
      have hd := position_distinct K hρ hB rev
      have hz := position_cut K rev
      by_contra hn
      have he : position K rev j=position K rev 2 := by omega
      exact hj (hd he)
    have ht := DiskCovering.N14.Lower.Classification.B11MixedWord.guard_transition K hρ hB j
    have hw := words_at_step K hρ hB rev (position K rev j) hp (position_lt K hB rev j)
    rw [index_position K hB] at hw
    have hn : DiskCovering.N14.Lower.Classification.B11Faces.next j=DiskCovering.N14.Lower.Classification.ThreeCycleWord.next j := by rfl
    rw [hn] at ht
    change (actualWord K hρ hB rev (position K rev j-1)=K.label j ∧
      actualWord K hρ hB rev (position K rev j)=K.label (DiskCovering.N14.Lower.Classification.ThreeCycleWord.next j)) ∨
      (actualWord K hρ hB rev (position K rev j-1)=K.label (DiskCovering.N14.Lower.Classification.ThreeCycleWord.next j) ∧
      actualWord K hρ hB rev (position K rev j)=K.label j)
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

def fanFirst (j : Fin 3) : Fin D.boundaryCount :=
  if reversed K hρ hB then ownerIndex K (reversed K hρ hB) ((data K hρ hB).stop j)
  else ownerIndex K (reversed K hρ hB) ((data K hρ hB).start j)

/-- Read every complete fan in the positive direction of the original
owner cycle. In the reversed frame, edge slots are shifted by one. -/
theorem fan_word_forward (j : Fin 3) (k : ℕ) (hk : k < (data K hρ hB).count j) :
    DiskCovering.N14.Lower.Classification.B11MixedWord.word hρ hB (D.cyclicIndex (fanFirst K hρ hB j) k)=K.label j := by
  let T := data K hρ hB
  let rev := reversed K hρ hB
  let i := if rev then T.stop j-1-k else T.start j+k
  have hb := T.bounds j
  have hi : T.start j ≤ i ∧ i < T.stop j := by
    change k < T.stop j-T.start j at hk
    cases hr : rev <;> simp only [i,hr,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have hw := T.block_constant j i hi
  change actualWord K hρ hB rev i=K.label j at hw
  have he : edgeIndex K rev i=D.cyclicIndex (fanFirst K hρ hB j) k := by
    change edgeIndex K rev i=D.cyclicIndex
      (if rev then ownerIndex K rev (T.stop j) else ownerIndex K rev (T.start j)) k
    apply Fin.ext
    have hs := (start K).isLt
    simp only [hB] at hs
    change k < T.stop j-T.start j at hk
    cases hr : rev <;>
      simp only [edgeIndex,ownerIndex,DiskCovering.N14.Lower.Classification.ActualBoundaryData.cyclicIndex,
        i,hr,hB,Bool.false_eq_true,ite_false,ite_true] <;> omega
  simpa only [actualWord,he] using hw

/-- All count+2 original anchors, including skipped ear endpoints, are
three rods from the fan's one actual inner site. -/
theorem fan_anchors (j : Fin 3) :
    ∀ k ≤ (data K hρ hB).count j+1,
      length (vsub (D.prepared.center (K.label j))
        (boundaryPoint (D.cycle.turns
          (D.cyclicIndex (fanFirst K hρ hB j) k).castSucc))) ≤ 3*ρ := by
  let T := data K hρ hB
  let a := fanFirst K hρ hB j
  have hn := T.count_positive j
  intro k hk
  change k ≤ T.count j+1 at hk
  by_cases hkin : k < T.count j
  · have hw := fan_word_forward K hρ hB j k hkin
    have h := (DiskCovering.N14.Lower.Classification.B11MixedWord.word_three_anchors K hρ hB (D.cyclicIndex a k)).1
    change DiskCovering.N14.Lower.Classification.B11MixedWord.word hρ hB (D.cyclicIndex a k)=K.label j at hw
    rw [hw] at h
    exact h
  · have hlast : T.count j-1 < T.count j := by omega
    have hw := fan_word_forward K hρ hB j (T.count j-1) hlast
    have h := DiskCovering.N14.Lower.Classification.B11MixedWord.word_three_anchors K hρ hB (D.cyclicIndex a (T.count j-1))
    rw [hw] at h
    have hnext : D.cycle.next (D.cyclicIndex a (T.count j-1))=
        D.cyclicIndex a (T.count j) := by
      rw [← D.cyclicIndex_next, Nat.sub_add_cancel (by omega : 1 ≤ T.count j)]
    have hnext2 : D.cycle.next (D.cycle.next (D.cyclicIndex a (T.count j-1)))=
        D.cyclicIndex a (T.count j+1) := by rw [hnext,← D.cyclicIndex_next]
    rw [hnext2,hnext] at h
    have hk' : k=T.count j ∨ k=T.count j+1 := by omega
    rcases hk' with rfl | rfl
    · exact h.2.1
    · exact h.2.2

theorem count_lt_eleven (j : Fin 3) : (data K hρ hB).count j < 11 := by
  let T := data K hρ hB
  have ho := T.ordered
  change T.count j < 11
  rcases index_cases j with rfl | rfl | rfl <;> norm_num [ThreeCycleWord.Data.count,ThreeCycleWord.Data.start,
    ThreeCycleWord.Data.stop] <;> omega

theorem count_le_five (j : Fin 3) : (data K hρ hB).count j ≤ 5 := by
  let T := data K hρ hB
  have hn := count_lt_eleven K hρ hB j
  change T.count j<11 at hn
  change T.count j ≤ 5
  have hnB : T.count j+1 ≤ D.boundaryCount := by simp only [hB]; omega
  have hfoot := D.three_rod_block hρ (fanFirst K hρ hB j) (T.count j+1) hnB
    (D.prepared.center (K.label j)) (fan_anchors K hρ hB j)
  have hbound := D.cyclicTurn_bounds hρ (fanFirst K hρ hB j) (T.count j+1) hnB
  by_contra! hcount
  have hrest : D.boundaryCount-(T.count j+1) ≤ 4 := by simp only [hB]; omega
  have hrestR : ((D.boundaryCount-(T.count j+1) : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hrest
  have hmul := mul_le_mul_of_nonneg_right hrestR responsibilityCap_pos.le
  have hbudget := hbound.2.2.2
  have hstrict := hfoot.2
  norm_num [responsibilityCap,responsibilityCapRat,threeRodFootprintCap,
    threeRodFootprintCapRat] at hmul hbudget hstrict
  linarith

def previous (j : Fin 3) : Fin 3 := DiskCovering.N14.Lower.Classification.B11Faces.next (DiskCovering.N14.Lower.Classification.B11Faces.next j)

def fanOrder (rev : Bool) (j : Fin 3) : Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective
    (fun k => if rev then (![previous j,j,DiskCovering.N14.Lower.Classification.B11Faces.next j] k)
      else (![j,previous j,DiskCovering.N14.Lower.Classification.B11Faces.next j] k))
    (by rcases index_cases j with rfl | rfl | rfl <;> cases rev <;> decide +kernel)

theorem fanOrder_zero (rev : Bool) (j : Fin 3) :
    fanOrder rev j 0=if rev then previous j else j := by cases rev <;> rfl
theorem fanOrder_one (rev : Bool) (j : Fin 3) :
    fanOrder rev j 1=if rev then j else previous j := by cases rev <;> rfl
theorem fanOrder_two (rev : Bool) (j : Fin 3) : fanOrder rev j 2=DiskCovering.N14.Lower.Classification.B11Faces.next j := by
  cases rev <;> rfl

theorem owner_at_fan_start (j : Fin 3) :
    ownerIndex K (reversed K hρ hB) ((data K hρ hB).start j)=
      (K.edge (previous j)).guard := by
  let T := data K hρ hB
  let rev := reversed K hρ hB
  change ownerIndex K rev (T.start j)=(K.edge (previous j)).guard
  rcases index_cases j with rfl | rfl | rfl
  · exact ownerIndex_zero K rev
  · change ownerIndex K rev (position K rev 0)=(K.edge 0).guard
    exact index_position K hB rev 0
  · change ownerIndex K rev (position K rev 1)=(K.edge 1).guard
    exact index_position K hB rev 1

theorem owner_at_fan_stop (j : Fin 3) :
    ownerIndex K (reversed K hρ hB) ((data K hρ hB).stop j)=(K.edge j).guard := by
  let T := data K hρ hB
  let rev := reversed K hρ hB
  change ownerIndex K rev (T.stop j)=(K.edge j).guard
  rcases index_cases j with rfl | rfl | rfl
  · exact index_position K hB rev 0
  · exact index_position K hB rev 1
  · exact ownerIndex_period K hB rev

theorem fan_last_index (j : Fin 3) :
    D.cyclicIndex (fanFirst K hρ hB j) ((data K hρ hB).count j)=
      if reversed K hρ hB then
        ownerIndex K (reversed K hρ hB) ((data K hρ hB).start j)
      else ownerIndex K (reversed K hρ hB) ((data K hρ hB).stop j) := by
  let T := data K hρ hB
  let rev := reversed K hρ hB
  have hb := T.bounds j
  have hs := (start K).isLt
  simp only [hB] at hs
  change D.cyclicIndex
    (if rev then ownerIndex K rev (T.stop j) else ownerIndex K rev (T.start j))
    (T.count j)=if rev then ownerIndex K rev (T.start j) else ownerIndex K rev (T.stop j)
  apply Fin.ext
  cases hr : rev <;>
    simp only [ownerIndex,
      DiskCovering.N14.Lower.Classification.ActualBoundaryData.cyclicIndex,ThreeCycleWord.Data.count,hB,
      Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem fan_first_guard (j : Fin 3) :
    (K.edge (fanOrder (reversed K hρ hB) j 1)).guard=fanFirst K hρ hB j := by
  rw [fanOrder_one]
  unfold fanFirst
  cases hr : reversed K hρ hB <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · simpa only [hr] using (owner_at_fan_start K hρ hB j).symm
  · simpa only [hr] using (owner_at_fan_stop K hρ hB j).symm

theorem fan_last_guard (j : Fin 3) :
    (K.edge (fanOrder (reversed K hρ hB) j 0)).guard=
      D.cyclicIndex (fanFirst K hρ hB j) ((data K hρ hB).count j) := by
  rw [fanOrder_zero,fan_last_index]
  cases hr : reversed K hρ hB <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · simpa only [hr] using (owner_at_fan_stop K hρ hB j).symm
  · simpa only [hr] using (owner_at_fan_start K hρ hB j).symm

include hB in
private theorem distance_indices (rev : Bool) (a b : ℕ) (ha : a ≤ 11) (hb : b ≤ 11) :
    D.forwardDistance (ownerIndex K rev a) (ownerIndex K rev b)=
      if rev then (a+11-b)%11 else (b+11-a)%11 := by
  have hs := (start K).isLt
  simp only [hB] at hs
  cases rev <;> simp only [ownerIndex,DiskCovering.N14.Lower.Classification.ActualBoundaryData.forwardDistance,
    hB,Bool.false_eq_true,ite_false,ite_true] <;> omega

def thirdOffset (j : Fin 3) : ℕ :=
  D.forwardDistance (fanFirst K hρ hB j) (K.edge (DiskCovering.N14.Lower.Classification.B11Faces.next j)).guard

theorem thirdOffset_gt (j : Fin 3) : (data K hρ hB).count j < thirdOffset K hρ hB j := by
  let T := data K hρ hB
  let rev := reversed K hρ hB
  have ho := T.ordered
  have hp := T.lt (DiskCovering.N14.Lower.Classification.B11Faces.next j)
  have hb := T.bounds j
  have hc := T.cut
  have hformula : thirdOffset K hρ hB j=
      if rev then (T.stop j+11-T.position (DiskCovering.N14.Lower.Classification.B11Faces.next j))%11
      else (T.position (DiskCovering.N14.Lower.Classification.B11Faces.next j)+11-T.start j)%11 := by
    unfold thirdOffset
    rw [← index_position K hB rev (DiskCovering.N14.Lower.Classification.B11Faces.next j)]
    change D.forwardDistance
      (if rev then ownerIndex K rev (T.stop j) else ownerIndex K rev (T.start j))
      (ownerIndex K rev (T.position (DiskCovering.N14.Lower.Classification.B11Faces.next j)))=_
    cases hr : rev
    · simp only [Bool.false_eq_true,ite_false]
      exact distance_indices K hB false (T.start j) (T.position (DiskCovering.N14.Lower.Classification.B11Faces.next j))
        (by omega) hp.le
    · simp only [ite_true]
      exact distance_indices K hB true (T.stop j) (T.position (DiskCovering.N14.Lower.Classification.B11Faces.next j)) hb.2 hp.le
  rw [hformula]
  change T.count j < _
  rcases index_cases j with rfl | rfl | rfl <;> cases hr : rev <;>
    norm_num [ThreeCycleWord.Data.count,ThreeCycleWord.Data.start,ThreeCycleWord.Data.stop,
      next_0,next_1,next_2,hr] at hc ⊢ <;> omega

theorem count_le_four (j : Fin 3) : (data K hρ hB).count j ≤ 4 := by
  let T := data K hρ hB
  have hfive := count_le_five K hρ hB j
  change T.count j ≤ 5 at hfive
  change T.count j ≤ 4
  by_contra! hnot
  have he : T.count j=5 := by omega
  have hthird0 : 6 ≤ thirdOffset K hρ hB j := by
    have h := thirdOffset_gt K hρ hB j
    change T.count j < thirdOffset K hρ hB j at h
    omega
  have hthird1 : thirdOffset K hρ hB j < 11 := by
    have h := D.forwardDistance_lt (fanFirst K hρ hB j) (K.edge (DiskCovering.N14.Lower.Classification.B11Faces.next j)).guard
    simpa only [thirdOffset,hB] using h
  have hthird : (K.edge (fanOrder (reversed K hρ hB) j 2)).guard=
      D.cyclicIndex (fanFirst K hρ hB j) (thirdOffset K hρ hB j) := by
    rw [fanOrder_two]
    exact (D.cyclicIndex_forwardDistance (fanFirst K hρ hB j)
      (K.edge (DiskCovering.N14.Lower.Classification.B11Faces.next j)).guard).symm
  have he' : (data K hρ hB).count j=5 := he
  exact K.six_owner_fan_impossible hρ hB (fanFirst K hρ hB j)
    (fanOrder (reversed K hρ hB) j) (fan_first_guard K hρ hB j)
    (by simpa only [he'] using fan_last_guard K hρ hB j)
    (thirdOffset K hρ hB j) hthird0 hthird1 hthird j
    (by simpa only [he'] using fan_anchors K hρ hB j)

theorem lengths_domain :
    (∀j : Fin 3,1 ≤ (data K hρ hB).count j ∧ (data K hρ hB).count j ≤ 4) ∧
    (data K hρ hB).count 0+(data K hρ hB).count 1+(data K hρ hB).count 2=11 :=
  ⟨fun j => ⟨(data K hρ hB).count_positive j,count_le_four K hρ hB j⟩,
    (data K hρ hB).count_sum⟩

end
end DiskCovering.N14.Lower.Classification.B11Fans
