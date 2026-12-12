module

public import DiskCovering.N15.Lower.Classification.Census.AngleTransport
public import DiskCovering.N15.Lower.Classification.Census.FourRodGeometry

@[expose] public section

/-! Recover the actual Farkas and tree angle constraints from one normalized
rod realization.  A finite coefficient identity binds mask sums to their
true circular endpoints.  The only analytic input is the proved four-rod
chord alternative, not a feasibility assumption stored in a certificate.
-/
namespace DiskCovering.N15.Lower.Classification.Census

open scoped BigOperators
open Geometry.UnitDiskVoronoi

def gapSumExpr (B : Nat) : TurnExpr :=
  TurnExpr.sum B (fun i : Fin B => sourceGapExpr B i.val)

def maskExpr (B mask : Nat) : TurnExpr :=
  TurnExpr.sum B (fun i : Fin B =>
    if mask.testBit i.val then sourceGapExpr B i.val else TurnExpr.const B 0)

def spanExpr (B i j : Nat) : TurnExpr :=
  TurnExpr.shift (if j < i then 1 else 0)
    (TurnExpr.sub B (TurnExpr.basis B j) (TurnExpr.basis B i))

def selectedGaps (B mask : Nat) : Finset (Fin B) :=
  Finset.univ.filter (fun i => mask.testBit i.val)

def MaskValid (m : Model) (mask : Nat) : Prop :=
  let i := maskStart m.B mask
  let j := maskEnd m.B mask
  i < m.B ∧ j < m.B ∧ i ≠ j ∧ anchorsLinked m i j = true ∧
  maskExpr m.B mask = spanExpr m.B i j ∧
  (selectedGaps m.B mask).card * 10306 < 100000-21954

instance (m : Model) (mask : Nat) : Decidable (MaskValid m mask) := by
  unfold MaskValid
  infer_instance

def angleConstraintsCheck (m : Model) : Bool :=
  m.check && decide (gapSumExpr m.B = TurnExpr.const m.B 1) &&
  match signature m with
  | none => false
  | some masks => masks.all (fun mask => decide (MaskValid m mask))

theorem maskExpr_eval (B mask : Nat) (u : Nat → ℝ) :
    (maskExpr B mask).eval B u =
      maskValue B mask (fun i => cyclicGap B u i.val) := by
  rw [maskExpr,TurnExpr.eval_sum]
  unfold maskValue
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : mask.testBit i.val = true
  · simp only [h,ite_true,sourceGapExpr_eval B i.val i.isLt u]
  · simp [h,TurnExpr.eval_const]

theorem spanExpr_eval (B i j : Nat) (hi : i < B) (hj : j < B) (u : Nat → ℝ) :
    (spanExpr B i j).eval B u = u j-u i + if j < i then 1 else 0 := by
  simp only [spanExpr,TurnExpr.eval_shift,TurnExpr.eval_sub,
    TurnExpr.eval_basis B i hi u,TurnExpr.eval_basis B j hj u]
  split_ifs <;> norm_num

theorem mask_gap_upper {B mask : Nat} {x : Fin B → ℝ}
    (hx : ∀ i, x i ≤ (arcCap : ℝ)) :
    maskValue B mask x ≤ (selectedGaps B mask).card * (arcCap : ℝ) := by
  have heq : maskValue B mask x = ∑ i ∈ selectedGaps B mask, x i := by
    simp [maskValue,selectedGaps,Finset.sum_filter]
  rw [heq]
  calc
    (∑ i ∈ selectedGaps B mask, x i) ≤ ∑ _i ∈ selectedGaps B mask, (arcCap : ℝ) :=
      Finset.sum_le_sum (fun i hi => hx i)
    _ = _ := by simp

/-- The actual four-rod bound selects the short branch because the sum of
the same elementary responsibility caps is below the complementary branch. -/
theorem maskConstraint_sound {m : Model} {r : ℝ} (A : AngularRealization m r)
    (hrU : r ≤ DiskCovering.N15.Lower.Classification.radiusMajorant) (mask : Nat) (hm : MaskValid m mask) :
    maskValue m.B mask (fun i => cyclicGap m.B A.turns i.val) ≤ (fourRodCap : ℝ) ∧
      RowHolds (maskDifference m.B mask) A.turns := by
  let i := maskStart m.B mask
  let j := maskEnd m.B mask
  rcases hm with ⟨hi,hj,hij,hlink,hexpr,hcost⟩
  have heval := congrArg (fun e : TurnExpr => e.eval m.B A.turns) hexpr
  rw [maskExpr_eval,spanExpr_eval m.B i j hi hj A.turns] at heval
  let delta : ℝ := A.turns j-A.turns i + if j < i then 1 else 0
  have heq : maskValue m.B mask (fun k => cyclicGap m.B A.turns k.val) = delta := heval
  have hrange : 0 ≤ delta ∧ delta ≤ 1 := by
    have hx := A.range i hi
    have hy := A.range j hj
    by_cases hji : j < i
    · have hmono := A.monotone j i hji.le hi
      dsimp [delta]
      rw [ite_eq_left hji]
      constructor <;> linarith
    · have hmono := A.monotone i j (by omega) hj
      dsimp [delta]
      rw [ite_eq_right hji]
      constructor <;> linarith
  have hchord : sqDist (boundaryPoint (A.turns i))
      (boundaryPoint (A.turns j + if j < i then 1 else 0)) ≤ 16*r^2 := by
    have h := linked_anchors_sqDist A.rods i j hi hj hlink
    rw [A.anchors i hi,A.anchors j hj] at h
    split_ifs <;> simpa only [add_zero,boundaryPoint_period_one] using h
  have halt := four_rod_turn_alternative A.nonnegative hrU
    (show 0 ≤ A.turns j+(if j < i then 1 else 0)-A.turns i by
      dsimp [delta] at hrange; linarith [hrange.1])
    (show A.turns j+(if j < i then 1 else 0)-A.turns i ≤ 1 by
      dsimp [delta] at hrange; linarith [hrange.2]) hchord
  have halternative : delta ≤ (fourRodCap : ℝ) ∨ 1-(fourRodCap : ℝ) ≤ delta := by
    change _ ≤ DiskCovering.N15.Lower.Classification.fourRodCap ∨ 1-DiskCovering.N15.Lower.Classification.fourRodCap ≤ _ at halt
    have hcap : DiskCovering.N15.Lower.Classification.fourRodCap = (fourRodCap : ℝ) := by
      norm_num [DiskCovering.N15.Lower.Classification.fourRodCap,DiskCovering.N15.Lower.Classification.fourRodCapRat,fourRodCap]
    rw [hcap] at halt
    dsimp [delta]
    rcases halt with h | h
    · left; linarith
    · right; linarith
  have hbound := mask_gap_upper (mask := mask) (fun k : Fin m.B => (A.gaps k k.isLt).2)
  have hcostR : (selectedGaps m.B mask).card*(arcCap : ℝ) < 1-(fourRodCap : ℝ) := by
    have hn : ((selectedGaps m.B mask).card : ℝ)*10306 < 100000-21954 := by
      norm_num at hcost ⊢
      exact_mod_cast hcost
    norm_num [arcCap,fourRodCap]
    nlinarith
  have hsmall : delta < 1-(fourRodCap : ℝ) := by rw [← heq]; exact hbound.trans_lt hcostR
  have hdelta : delta ≤ (fourRodCap : ℝ) := by
    rcases halternative with h | h
    · exact h
    · exact False.elim ((not_lt_of_ge h) hsmall)
  refine ⟨by rwa [heq], ?_⟩
  change 100000*(A.turns j-A.turns i) ≤ ((21954-(if j < i then 100000 else 0) : Int) : ℝ)
  dsimp [delta] at hdelta
  norm_num [fourRodCap] at hdelta
  split_ifs at * <;> norm_num at * <;> linarith

theorem angleConstraints_sound {m : Model} {r : ℝ}
    (hcheck : angleConstraintsCheck m = true) (A : AngularRealization m r)
    (hrU : r ≤ DiskCovering.N15.Lower.Classification.radiusMajorant) :
    ∃ masks, signature m = some masks ∧
      GapConstraints m.B masks (fun i => cyclicGap m.B A.turns i.val) ∧
      (∀ row ∈ baseConstraints m.B masks, RowHolds row A.turns) := by
  have hmodel : m.check = true := by
    simp only [angleConstraintsCheck,Bool.and_eq_true_iff] at hcheck
    tauto
  have hsumExpr : gapSumExpr m.B = TurnExpr.const m.B 1 := by
    simp only [angleConstraintsCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at hcheck
    tauto
  have hvalid := DiskCovering.N15.Lower.Classification.Model.valid_of_check hmodel
  have hB : 0 < m.B := by rcases hvalid.1 with h | h <;> omega
  have hsum : (∑ i : Fin m.B, cyclicGap m.B A.turns i.val) = 1 := by
    have h := congrArg (fun e : TurnExpr => e.eval m.B A.turns) hsumExpr
    rw [gapSumExpr,TurnExpr.eval_sum,TurnExpr.eval_const] at h
    have he (i : Fin m.B) := sourceGapExpr_eval m.B i.val i.isLt A.turns
    simpa only [he,Int.cast_one] using h
  cases hsig : signature m with
  | none => simp [angleConstraintsCheck,hsig] at hcheck
  | some masks =>
    have hmask : ∀ mask ∈ masks, MaskValid m mask := by
      have hh : masks.all (fun mask => decide (MaskValid m mask)) = true := by
        simp only [angleConstraintsCheck,hsig,Bool.and_eq_true_iff] at hcheck
        tauto
      intro mask hm
      exact of_decide_eq_true ((List.all_eq_true.mp hh) mask hm)
    refine ⟨masks,rfl,⟨fun i => A.gaps i i.isLt,hsum,?_⟩,?_⟩
    · intro mask hm
      exact (maskConstraint_sound A hrU mask (hmask mask hm)).1
    · intro row hrow
      simp only [baseConstraints,List.mem_append,or_assoc] at hrow
      rcases hrow with hadj | hwrap | hmaskrow
      · obtain ⟨i,hi,hmem⟩ := List.mem_flatMap.mp hadj
        have hi' := List.mem_range.mp hi
        have hgap := A.gaps i (by omega)
        have hmod : (i+1)%m.B = i+1 := Nat.mod_eq_of_lt (by omega)
        have hneq : i+1 ≠ m.B := by omega
        simp only [cyclicGap,hmod,hneq,ite_false,add_zero] at hgap
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
        rcases hmem with heq | heq <;> subst row <;>
          dsimp [RowHolds] <;> norm_num [arcCap] at hgap ⊢ <;> linarith
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hwrap
        rcases hwrap with heq | heq
        · subst row
          have hgap := A.gaps (m.B-1) (by omega)
          have hlast : m.B-1+1 = m.B := by omega
          simp only [cyclicGap,hlast,Nat.mod_self,ite_true] at hgap
          dsimp [RowHolds]
          norm_num [arcCap] at hgap ⊢
          linarith
        · subst row
          have hlast := A.range (m.B-1) (by omega)
          dsimp [RowHolds]
          rw [A.zero]
          norm_num
          linarith [hlast.2]
      · obtain ⟨mask,hm,heq⟩ := List.mem_map.mp hmaskrow
        rw [← heq]
        exact (maskConstraint_sound A hrU mask (hmask mask hm)).2

end DiskCovering.N15.Lower.Classification.Census
