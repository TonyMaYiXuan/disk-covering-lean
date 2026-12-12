module

public import DiskCovering.N16.Lower.Classification.Geometry
public import DiskCovering.N16.Lower.Classification.TwoCoreDisjointEars
public import DiskCovering.N16.Lower.Classification.TwoCoreTwoEarGeometry

@[expose] public section

/-! The overlapping ear caps use the same five actual boundary owners. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.N16.Root

open DiskCovering Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

open scoped BigOperators

noncomputable section

private theorem overlap_blocks {B : ℕ} (hB : B = 12) (a : Fin B) :
    let b := (finRotate B)^[2] a
    earBlock a ∪ earBlock b =
      Finset.univ.image (fun j : Fin 5 => (finRotate B)^[j.val] a) ∧
    earBlock a ∩ earBlock b = {b} := by
  subst B
  have h : ∀ a : Fin 12,
      let b := (finRotate 12)^[2] a
      earBlock a ∪ earBlock b =
        Finset.univ.image (fun j : Fin 5 => (finRotate 12)^[j.val] a) ∧
      earBlock a ∩ earBlock b = {b} := by decide +kernel
  exact h a

private theorem shared_ear_width (ρ : ℝ) (s : TwoCoreInput ρ)
    (hB : s.B = 12) (a : Fin s.B)
    (ha : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s a 0)
      (twoCoreOwnerAfter ρ s a 2))
    (hb : (actualLinkSkeleton s.centers).Adj
      (twoCoreOwnerAfter ρ s ((finRotate s.B)^[2] a) 0)
      (twoCoreOwnerAfter ρ s ((finRotate s.B)^[2] a) 2)) :
    (∑ k ∈ twoCoreOwnerBlockSet ρ s a 5, twoCoreArc ρ s k) ≤ 37566/100000 := by
  let b := (finRotate s.B)^[2] a
  let c := (finRotate s.B)^[2] b
  let d := (finRotate s.B)^[5] a
  have hc : c = (finRotate s.B)^[4] a := by
    simp [c,b]
  have hd : next c = d := by
    rw [hc]
    have hnext (i : Fin s.B) : next i = finRotate s.B i := by
      apply Fin.ext
      rw [finRotate_val]
      rfl
    rw [hnext]
    exact (Function.iterate_succ_apply' (finRotate s.B) 4 a).symm
  obtain ⟨h₁,ha₁,hb₁⟩ := twoCore_short_chord_has_row ρ s a 2 ha
  obtain ⟨h₂,hb₂,hc₂⟩ := twoCore_short_chord_has_row ρ s b 2 hb
  let ia : Fin 16 := ⟨a.val,lt_of_lt_of_le a.isLt s.boundary_le⟩
  let ib : Fin 16 := ⟨b.val,lt_of_lt_of_le b.isLt s.boundary_le⟩
  let ic : Fin 16 := ⟨c.val,lt_of_lt_of_le c.isLt s.boundary_le⟩
  let q := circlePoint (s.boundary.angle ⟨a.val,by omega⟩)
  let t := circlePoint (s.boundary.angle ⟨c.val+1,by omega⟩)
  have h₀ := s.boundary.left_rod a
  have h₁a := s.witness_rods h₁ ia ha₁
  have h₁b := s.witness_rods h₁ ib hb₁
  have h₂b := s.witness_rods h₂ ib hb₂
  have h₂c := s.witness_rods h₂ ic hc₂
  have h₃ := s.boundary.right_rod c
  have hdist : length (vsub q t) ≤ 6*ρ := by
    change length (vsub q (s.centers ia)) ≤ ρ at h₀
    change length (vsub t (s.centers ic)) ≤ ρ at h₃
    rw [length_vsub_swap] at h₁a h₂b h₃
    linarith [length_vsub_triangle q (s.centers ia) t,
      length_vsub_triangle (s.centers ia) (s.witness h₁) t,
      length_vsub_triangle (s.witness h₁) (s.centers ib) t,
      length_vsub_triangle (s.centers ib) (s.witness h₂) t,
      length_vsub_triangle (s.witness h₂) (s.centers ic) t]
  let w := ∑ k ∈ twoCoreOwnerBlockSet ρ s a 5, twoCoreArc ρ s k
  have hw : w = twoCoreForwardTurn ρ s a d :=
    twoCoreOwnerBlock_forward ρ s a 5 (by omega) (by omega)
  have hw0 : 0 ≤ w := by rw [hw]; exact (twoCoreForwardTurn_bounds ρ s a d).1
  have hw1 : w ≤ 1 := by rw [hw]; exact (twoCoreForwardTurn_bounds ρ s a d).2
  have hwsmall : w ≤ 5*(9974/100000 : ℝ) := by
    unfold w
    calc
      _ ≤ ∑ _k ∈ twoCoreOwnerBlockSet ρ s a 5, (9974/100000 : ℝ) :=
        Finset.sum_le_sum (fun k _ => (twoCoreArc_bounds ρ s k).2)
      _ = _ := by simp [twoCoreOwnerBlock_card ρ s a 5 (by omega)]
  let u := twoCoreBoundaryTurn ρ s a.val
  have hq : boundaryPoint u = q := by
    simp [u,q,twoCoreBoundaryTurn,twoCoreAnchorTurn,show a.val ≤ s.B by omega,boundaryPoint_radian]
  have ht : boundaryPoint (u+w) = t := by
    have hw' : u+w = twoCoreBoundaryTurn ρ s d.val + if d.val < a.val then 1 else 0 := by
      rw [hw,twoCore_forwardTurn_eq_lift]
      dsimp [u]
      ring
    rw [hw']
    split_ifs
    · rw [boundaryPoint_period_one]
      simp [t,twoCoreBoundaryTurn,twoCoreAnchorTurn,boundaryPoint_radian,
        ← hd,twoCore_next_anchor ρ s c]
    · simp [t,twoCoreBoundaryTurn,twoCoreAnchorTurn,boundaryPoint_radian,
        ← hd,twoCore_next_anchor ρ s c]
  have hshort := sixRod_shortArc ρ u (u+w) s.radius_nonneg
    (force_upper_of_below_radius s.radius_lt) (by linarith) (by linarith)
    (by linarith) (by simpa only [hq,ht] using hdist)
  change w ≤ 37566/100000
  linarith

private theorem TwoCoreSupportedCycle.four_overlapping_ears_impossible
    {ρ : ℝ} {s : TwoCoreInput ρ} {hn : 4 = s.I} (c : TwoCoreSupportedCycle ρ s 4 hn)
    (hB : s.B = 12) (a : Fin s.B)
    (ha : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s a 0)
      (twoCoreOwnerAfter ρ s a 2))
    (hb : (actualLinkSkeleton s.centers).Adj
      (twoCoreOwnerAfter ρ s ((finRotate s.B)^[2] a) 0)
      (twoCoreOwnerAfter ρ s ((finRotate s.B)^[2] a) 2)) : False := by
  classical
  let b := (finRotate s.B)^[2] a
  let d := (finRotate s.B)^[2] b
  let capA := twoCoreEarCap ρ s a
  let capB := twoCoreEarCap ρ s b
  let cap := capA ∪ capB
  let arc := twoCoreArc ρ s
  let w₁ := ∑ k ∈ capA, arc k
  let w₂ := ∑ k ∈ capB, arc k
  let w := ∑ k ∈ cap, arc k
  let insideA := (Finset.univ : Finset (Fin 4)).filter (fun k => c.guardIndex k ∈ capA)
  let insideB := (Finset.univ : Finset (Fin 4)).filter (fun k => c.guardIndex k ∈ capB)
  let inside := (Finset.univ : Finset (Fin 4)).filter (fun k => c.guardIndex k ∈ cap)
  let inc := fun k : Fin 4 => signedIncrement (c.cycle.point k) (c.cycle.point (next k))
  have hb' : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s b 0)
      (twoCoreOwnerAfter ρ s b 2) := hb
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (c.four_ear_exactly_one_guard hB a ha)
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (c.four_ear_exactly_one_guard hB b hb')
  change insideA = {i} at hi
  change insideB = {j} at hj
  have hgi : c.guardIndex i ∈ capA :=
    (Finset.mem_filter.mp (show i ∈ insideA by rw [hi]; simp)).2
  have hgj : c.guardIndex j ∈ capB :=
    (Finset.mem_filter.mp (show j ∈ insideB by rw [hj]; simp)).2
  have hinside : inside = {i,j} := by
    have he : inside = insideA ∪ insideB := by ext k; simp [inside,insideA,insideB,cap]
    rw [he,hi,hj]
    simp
  have hcaps := overlap_blocks hB a
  change earBlock a ∪ earBlock b = _ ∧ earBlock a ∩ earBlock b = {b} at hcaps
  have hcap : cap = twoCoreOwnerBlockSet ρ s a 5 := by
    unfold cap capA capB
    rw [twoCoreEarCap_eq_block,twoCoreEarCap_eq_block]
    exact hcaps.1
  have hinter : capA ∩ capB = {b} := by
    simpa only [capA,capB,twoCoreEarCap_eq_block] using hcaps.2
  have hcard : cap.card = 5 := hcap ▸ twoCoreOwnerBlock_card ρ s a 5 (by omega)
  have hwidthsum : w₁+w₂ = w+arc b := by
    have h := Finset.sum_union_inter (s₁ := capA) (s₂ := capB) (f := arc)
    rw [hinter,Finset.sum_singleton] at h
    exact h.symm
  have hQ₁ := (c.ear_Q_and_arc_budget a ha 5 (by omega)).2.2.1 i
    (show i ∈ insideA by rw [hi]; simp)
  have hQ₂ := (c.ear_Q_and_arc_budget b hb' 5 (by omega)).2.2.1 j
    (show j ∈ insideB by rw [hj]; simp)
  change |inc i| < 2*Real.pi*(865/1000-3*w₁) at hQ₁
  change |inc j| < 2*Real.pi*(865/1000-3*w₂) at hQ₂
  have hout := twoCore_cap_outside_guard_lower ρ s cap c.guardIndex c.guardIndex_injective 3
    (by omega)
  change 1-w-((3+inside.card : ℕ) : ℝ)*(9974/100000) ≤
    ∑ k ∈ Finset.univ \ inside, arc (c.guardIndex k) at hout
  by_cases hij : i = j
  · subst j
    have hw : w ≤ 37566/100000 := by unfold w; rw [hcap]; exact shared_ear_width ρ s hB a ha hb
    rw [hinside,show ({i,i} : Finset (Fin 4)) = {i} by simp] at hout
    simp only [Finset.card_singleton,Nat.reduceAdd,Nat.cast_ofNat] at hout
    exact four_core_shared_guard_two_ear_contradiction inc (fun k => arc (c.guardIndex k))
      i w₁ w₂ w hw (by linarith [(twoCoreArc_bounds ρ s b).1])
      hout c.four_winding_lower hQ₁ hQ₂ (fun k _ => c.actual_F_twelve_sevenths k)
  · have hgi' : c.guardIndex i = a := by
      rcases c.guard_in_ear_endpoint a ha i hgi with hh | hh
      · exact hh
      · have hmem : c.guardIndex i ∈ capB := by
          rw [show c.guardIndex i = b from hh]
          simp [capB,twoCoreEarCap_eq_block,earBlock]
        have : i ∈ insideB := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmem⟩
        rw [hj] at this
        exact False.elim (hij (Finset.mem_singleton.mp this))
    have hgj' : c.guardIndex j = d := by
      rcases c.guard_in_ear_endpoint b hb' j hgj with hh | hh
      · have hmem : c.guardIndex j ∈ capA := by
          rw [hh]
          simp [capA,twoCoreEarCap_eq_block,earBlock,b]
        have : j ∈ insideA := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmem⟩
        rw [hi] at this
        exact False.elim (hij (Finset.mem_singleton.mp this).symm)
      · exact hh
    have hw₁ := twoCore_ear_width_endpoints ρ s a
    have hw₂ := twoCore_ear_width_endpoints ρ s b
    change w₁-9974/100000 ≤ arc a+arc b at hw₁
    change w₂-9974/100000 ≤ arc b+arc d at hw₂
    have hcount : inside.card = 2 := by rw [hinside]; simp [hij]
    rw [hcount,hinside] at hout
    have hout' : 1-6*(9974/100000 : ℝ)-
        (1/2)*(arc (c.guardIndex i)+arc (c.guardIndex j)+w₁+w₂) ≤
        ∑ k ∈ Finset.univ \ ({i,j} : Finset (Fin 4)), arc (c.guardIndex k) := by
      rw [hgi',hgj']
      push_cast at hout
      linarith
    exact four_core_distinct_guard_shared_end_two_ear_contradiction inc
      (fun k => arc (c.guardIndex k)) i j hij w₁ w₂ hout' c.four_winding_lower hQ₁ hQ₂
      (by
        convert c.actual_F_six_fifths i using 1
        norm_num [arc])
      (by
        convert c.actual_F_six_fifths j using 1
        norm_num [arc])
      (fun k _ => c.actual_F_twelve_sevenths k)

/-- Every pair of actual B12 ear chords has the same start owner. -/
theorem TwoCoreSupportedCycle.four_outer_ear_unique {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 4 = s.I} (c : TwoCoreSupportedCycle ρ s 4 hn) (hB : s.B = 12)
    (a b : Fin s.B)
    (ha : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s a 0)
      (twoCoreOwnerAfter ρ s a 2))
    (hb : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s b 0)
      (twoCoreOwnerAfter ρ s b 2)) : a = b := by
  by_contra hne
  rcases twoCore_B12_two_ear_positions ρ s hB a b hne ha hb with hd | hd | hd
  · exact c.four_disjoint_ears_impossible hB a b ha hb hd
  · subst b
    exact c.four_overlapping_ears_impossible hB a ha hb
  · subst a
    exact c.four_overlapping_ears_impossible hB b hb ha

end
end DiskCovering.N16.Lower.Classification
