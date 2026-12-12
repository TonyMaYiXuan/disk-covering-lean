module

public import DiskCovering.N18.Lower.Classification.SupportedCircle
public import DiskCovering.N18.Lower.Classification.SupportLedger
public import DiskCovering.N18.Lower.Classification.GuardCapacityCircle
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle

@[expose] public section

/-!
The support ledger of one actual geometrically supported circle.

For a singleton guard we use its actual BII-face witness and the F cap.
For a repeated guard every edge lies in the same disk of radius 2U about
that physical boundary owner. The union of all of that guard's direction
shadows is therefore in one G cap, even when its occurrences are not
consecutive. The finite cap-cover theorem charges this cap only once.

The remaining topological input is explicitly `RayCover`: every positive
unit ray meets the actual straight-edge circle. This property is to be
proved by the actual disk extraction, and is stronger than an abstract
cycle or a lower bound on the sum of unoriented edge angles.
-/

namespace DiskCovering.N18.Lower.Classification
open Root (thresholdU thresholdU_pos)
open Geometry.Basic (blend length sqNorm sqNorm_nonneg vsmul vsub)

open scoped BigOperators
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.Capacity DiskCovering.N18.Lower.Classification.GuardCapacity

noncomputable section

namespace SupportedCircle

variable {R : ℝ} {P : StrictInput R} {k : ℕ} (C : SupportedCircle P k)

def RayCover : Prop := ∀ q, sqNorm q=1 → ∃ i t s,
  0≤t ∧ t≤1 ∧ 0<s ∧
  blend t (P.diagram.center (C.vertex i))
    (P.diagram.center (C.vertex (C.next i)))=vsmul s q

def guardSet : Finset (Fin P.boundary.count) := Finset.univ.image C.guard

def guardFiber (b : Fin P.boundary.count) : Finset (Fin k) :=
  Finset.univ.filter (fun i => C.guard i=b)

def repeated (b : Fin P.boundary.count) : Prop := 1<(C.guardFiber b).card

instance (b : Fin P.boundary.count) : Decidable (C.repeated b) := by
  unfold repeated
  infer_instance

def repeatedGuards : Finset (Fin P.boundary.count) := C.guardSet.filter C.repeated

abbrev Guard := ↥C.guardSet

theorem guard_mem_guardSet (i : Fin k) : C.guard i∈C.guardSet :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem guardSet_nonempty (hk : 0<k) : C.guardSet.Nonempty :=
  ⟨C.guard ⟨0,hk⟩,C.guard_mem_guardSet _⟩

theorem guardSet_card_le : C.guardSet.card≤k := by
  have hh := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := C.guard)
  simpa only [guardSet,Finset.card_univ,Fintype.card_fin] using hh

theorem fiber_nonempty {b : Fin P.boundary.count} (hb : b∈C.guardSet) :
    (C.guardFiber b).Nonempty := by
  obtain ⟨i,hi,hg⟩ := Finset.mem_image.mp hb
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,hg⟩⟩

theorem exists_guard_index (b : C.Guard) : ∃ i, C.guard i=b.val := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp b.property
  exact ⟨i,hi⟩

def representative (b : C.Guard) : Fin k := Classical.choose (C.exists_guard_index b)

theorem representative_guard (b : C.Guard) : C.guard (C.representative b)=b.val :=
  Classical.choose_spec (C.exists_guard_index b)

theorem representative_owner_mem (b : C.Guard) :
    P.boundary.owner b.val∈(C.face (C.representative b)).val := by
  rw [← C.representative_guard b]
  exact C.owner_mem _

theorem eq_representative_of_not_repeated (b : C.Guard) (hn : ¬ C.repeated b.val)
    (i : Fin k) (hi : C.guard i=b.val) : i=C.representative b := by
  have hcard : (C.guardFiber b.val).card≤1 := Nat.le_of_not_gt hn
  apply Finset.card_le_one.mp hcard
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,C.representative_guard b⟩

/-- Counting fibers shows that every repeated owner costs at least one
extra circle edge beyond its first occurrence. -/
theorem repeated_guard_count : C.guardSet.card+C.repeatedGuards.card≤k := by
  classical
  have hsum : (∑ b∈C.guardSet, (C.guardFiber b).card)=k := by
    symm
    simpa only [guardFiber,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin k))) (t := C.guardSet) (f := C.guard)
        (fun i _ => C.guard_mem_guardSet i))
  have hterm (b : Fin P.boundary.count) (hb : b∈C.guardSet) :
      1+(if C.repeated b then 1 else 0)≤(C.guardFiber b).card := by
    have hpos := Finset.card_pos.mpr (C.fiber_nonempty hb)
    by_cases hr : C.repeated b
    · simp only [ite_eq_left hr]
      exact Nat.succ_le_of_lt hr
    · simp only [ite_eq_right hr,add_zero]
      exact hpos
  have hindicator : (∑ b∈C.guardSet, if C.repeated b then 1 else 0)=
      C.repeatedGuards.card := by
    rw [← Finset.sum_filter]
    simp [repeatedGuards]
  have hh := Finset.sum_le_sum hterm
  rw [hsum,Finset.sum_add_distrib,hindicator] at hh
  simpa using hh

theorem guard_injective_of_card (hcard : C.guardSet.card=k) : Function.Injective C.guard := by
  classical
  have hrep := C.repeated_guard_count
  have hzero : C.repeatedGuards.card=0 := by omega
  have hempty : C.repeatedGuards=∅ := Finset.card_eq_zero.mp hzero
  intro i j hij
  let b : C.Guard := ⟨C.guard i,C.guard_mem_guardSet i⟩
  have hn : ¬ C.repeated b.val := by
    intro hr
    have hm : b.val∈C.repeatedGuards := Finset.mem_filter.mpr ⟨b.property,hr⟩
    rw [hempty] at hm
    exact Finset.notMem_empty _ hm
  have hi := C.eq_representative_of_not_repeated b hn i rfl
  have hj := C.eq_representative_of_not_repeated b hn j hij.symm
  exact hi.trans hj.symm

def capCenter (b : C.Guard) : Point :=
  if C.repeated b.val then P.diagram.center (P.boundary.owner b.val)
  else P.facePoint (C.face (C.representative b))

def capRod (b : C.Guard) : ℝ :=
  if C.repeated b.val then 2*(thresholdU : ℝ) else (thresholdU : ℝ)

def capWidth (b : C.Guard) : ℝ :=
  Real.arcsin (C.capRod b/length (C.capCenter b))/Real.pi

theorem capRod_nonneg (b : C.Guard) : 0≤C.capRod b := by
  unfold capRod
  split_ifs <;> linarith [thresholdU_pos]

theorem capCenter_far (b : C.Guard) : C.capRod b<length (C.capCenter b) := by
  by_cases hr : C.repeated b.val
  · simp only [capRod,capCenter,ite_eq_left hr]
    have ht := (P.arc_in_F_domain b.val).2.2.2.1
    have hl := P.owner_radial_lower b.val
    have hp := mul_lt_mul_of_pos_left ht thresholdU_pos
    nlinarith
  · simp only [capRod,capCenter,ite_eq_right hr]
    exact P.face_length_gt_U b.val (C.face (C.representative b))
      (C.representative_owner_mem b)

private theorem blend_sqDist_le {x y w : Point} {t r : ℝ}
    (ht0 : 0≤t) (ht1 : t≤1)
    (hx : sqDist x w≤r^2) (hy : sqDist y w≤r^2) :
    sqDist (blend t x y) w≤r^2 := by
  have hid : sqDist (blend t x y) w=
      t*sqDist x w+(1-t)*sqDist y w-t*(1-t)*sqDist x y := by
    dsimp [sqDist,blend]
    ring
  have hx' := mul_le_mul_of_nonneg_left hx ht0
  have hy' := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht1)
  have hsub : 0≤t*(1-t)*sqDist x y :=
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1))
      (sqNorm_nonneg (vsub x y))
  rw [hid]
  nlinarith

/-- Every point of every edge owned by b is in b's single selected cap
disk. This includes all occurrences of a repeated, nonconsecutive guard. -/
theorem edge_in_cap_disk (b : C.Guard) (i : Fin k) (hi : C.guard i=b.val)
    {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) :
    sqDist (blend t (P.diagram.center (C.vertex i))
      (P.diagram.center (C.vertex (C.next i)))) (C.capCenter b)≤(C.capRod b)^2 := by
  by_cases hr : C.repeated b.val
  · simp only [capCenter,capRod,ite_eq_left hr]
    have ho : P.boundary.owner b.val∈(C.face i).val := by
      rw [← hi]
      exact C.owner_mem i
    have howner := P.face_rods_U (C.face i) ho
    have hx := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
      (P.face_rods_U (C.face i) (C.first_mem i)) howner
    have hy := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
      (P.face_rods_U (C.face i) (C.second_mem i)) howner
    apply blend_sqDist_le ht0 ht1
    · nlinarith
    · nlinarith
  · have heq := C.eq_representative_of_not_repeated b hr i hi
    simp only [capCenter,capRod,ite_eq_right hr]
    rw [← heq]
    exact blend_sqDist_le ht0 ht1
      (P.face_rods_U (C.face i) (C.first_mem i))
      (P.face_rods_U (C.face i) (C.second_mem i))

theorem capWidth_le_FG (b : C.Guard) :
    C.capWidth b ≤ (if C.repeated b.val then valueG (P.arc b.val)
      else value .F (P.arc b.val)) := by
  by_cases hr : C.repeated b.val
  · simp only [capWidth,capCenter,capRod,ite_eq_left hr,valueG,radialG]
    have ht := (P.arc_in_F_domain b.val).2.2.2.1
    have hT : 0<scaledRadius (P.arc b.val) := by linarith
    have hcenter : 0<length (P.diagram.center (P.boundary.owner b.val)) := by
      have hf := C.capCenter_far b
      simp only [capCenter,capRod,ite_eq_left hr] at hf
      linarith [thresholdU_pos]
    have hratio : 2*(thresholdU : ℝ)/length (P.diagram.center (P.boundary.owner b.val))≤
        2/scaledRadius (P.arc b.val) := by
      apply (div_le_div_iff₀ hcenter hT).2
      nlinarith [P.owner_radial_lower b.val]
    exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hratio) Real.pi_pos.le
  · simp only [capWidth,capCenter,capRod,ite_eq_right hr,value]
    exact div_le_div_of_nonneg_right
      (Real.arcsin_le_arcsin (P.face_inverse_ratio_le b.val
        (C.face (C.representative b)) (C.representative_owner_mem b))) Real.pi_pos.le

theorem capWidth_le_F_extra (b : C.Guard) :
    C.capWidth b≤value .F (P.arc b.val)+(if C.repeated b.val then (1/15 : ℝ) else 0) := by
  have hb := C.capWidth_le_FG b
  by_cases hr : C.repeated b.val
  · simp only [ite_eq_left hr] at hb ⊢
    have hg := DiskCovering.N18.Lower.Classification.SupportLedgerData.radial_gap (scaledRadius (P.arc b.val))
      (P.arc_in_F_domain b.val).2.2.2.1
    change valueG (P.arc b.val)-value .F (P.arc b.val)<1/15 at hg
    linarith
  · simpa only [ite_eq_right hr,add_zero] using hb

/-- The topological ray covering is converted to a union-of-caps budget,
once per physical owner. No edge-shadow sum is substituted for this union. -/
theorem cap_cover (hRay : C.RayCover) : 1≤∑ b : C.Guard, C.capWidth b := by
  apply DiskCovering.N18.Lower.Classification.GuardCapacityCircle.physical_caps_cover C.capCenter C.capRod
    C.capRod_nonneg C.capCenter_far
  intro q hq
  obtain ⟨i,t,s,ht0,ht1,hs,he⟩ := hRay q hq
  let b : C.Guard := ⟨C.guard i,C.guard_mem_guardSet i⟩
  have hd := C.edge_in_cap_disk b i rfl ht0 ht1
  rw [he] at hd
  exact ⟨b,s,hs,hd⟩

theorem sum_over_guards (f : Fin P.boundary.count → ℝ) :
    (∑ b : C.Guard, f b.val)=∑ b∈C.guardSet, f b := by
  exact Finset.sum_attach C.guardSet f

/-- The actual cover budget used by the rational support ledger. The
boundary responsibility of every selected owner occurs exactly once. -/
theorem merged_cover_bound (hRay : C.RayCover) :
    1≤(∑ b∈C.guardSet, value .F (P.arc b))+
      ((k : ℝ)-(C.guardSet.card : ℝ))/15 := by
  classical
  have hc := C.cap_cover hRay
  have hs : (∑ b : C.Guard, C.capWidth b)≤
      ∑ b : C.Guard, (value .F (P.arc b.val)+
        if C.repeated b.val then (1/15 : ℝ) else 0) :=
    Finset.sum_le_sum (fun b _ => C.capWidth_le_F_extra b)
  rw [C.sum_over_guards (fun b => value .F (P.arc b) +
    if C.repeated b then (1/15 : ℝ) else 0)] at hs
  rw [Finset.sum_add_distrib] at hs
  have hindicator : (∑ b∈C.guardSet, if C.repeated b then (1/15 : ℝ) else 0)=
      (C.repeatedGuards.card : ℝ)/15 := by
    rw [← Finset.sum_filter]
    simp only [repeatedGuards,Finset.sum_const,nsmul_eq_mul]
    ring
  rw [hindicator] at hs
  have hcount : (C.guardSet.card : ℝ)+(C.repeatedGuards.card : ℝ)≤(k : ℝ) := by
    exact_mod_cast C.repeated_guard_count
  linarith

/-- Even before the merged budget, the actual F shadow bound rules out a
circle of fewer than three edges. This avoids a separate graph assumption. -/
theorem card_ge_three (C : SupportedCircle P k) : 3≤k := by
  have ht (i : Fin k) : P.edgeShadow (C.vertex i) (C.vertex (C.next i))≤12151/50000 :=
    (C.ordinary i).2.trans (DiskCovering.N18.Lower.Classification.SupportLedgerData.F_global_upper
      (P.arc (C.guard i)) (C.ordinary i).1).le
  have hs := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin k))) => ht i)
  have hsum : (∑ i, P.edgeShadow (C.vertex i) (C.vertex (C.next i)))≤
      (k : ℝ)*(12151/50000 : ℝ) := by simpa using hs
  by_contra hn
  have hk : k≤2 := by omega
  have hkR : (k : ℝ)≤2 := by exact_mod_cast hk
  nlinarith [C.covers_directions]

/-- All retained count branches follow from an actual supported circle and
its actual positive-ray covering, with no numerical or guard premise. -/
theorem actual_guard_counts (hRay : C.RayCover) :
    DiskCovering.N18.Lower.Classification.SupportLedger.Retained P.boundary.count k C.guardSet.card := by
  have hk : 3≤k := C.card_ge_three
  have hne : C.guardSet.Nonempty := C.guardSet_nonempty (by omega)
  have hK : 1≤C.guardSet.card := Finset.card_pos.mpr hne
  have htotal : P.boundary.count+k≤18 := by
    have hi := P.circle_card_le_inner C
    have hc := P.innerSites_count
    have hm := P.diagram.within_budget
    omega
  apply DiskCovering.N18.Lower.Classification.SupportLedger.classify_counts P.boundary_count_ge_eleven hk htotal hK
    C.guardSet_card_le
  intro line
  apply DiskCovering.N18.Lower.Classification.SupportLedger.strict_count_bound P.arc C.guardSet hne
    (fun b _ => P.arc_in_F_domain b) _ (C.merged_cover_bound hRay) line
  exact selected_owner_resource P.arc C.guardSet P.arc_sum
    (fun i => (P.arc_lt_cap i).le) rfl

theorem preliminary (hRay : C.RayCover) :
    (P.boundary.count=11 ∧ 6≤k) ∨
    (P.boundary.count=12 ∧ 5≤k) ∨ (P.boundary.count=13 ∧ 5≤k) :=
  DiskCovering.N18.Lower.Classification.SupportLedger.preliminary_of_retained (C.actual_guard_counts hRay)

theorem guards_injective_six (hRay : C.RayCover)
    (hB : P.boundary.count=11) (hk : k=6) : Function.Injective C.guard := by
  apply C.guard_injective_of_card
  have h := C.actual_guard_counts hRay
  rcases h with h | h | h | h | h | h | h <;> omega

theorem guards_injective_five (hRay : C.RayCover)
    (hB : P.boundary.count=12) (hk : k=5) : Function.Injective C.guard := by
  apply C.guard_injective_of_card
  have h := C.actual_guard_counts hRay
  rcases h with h | h | h | h | h | h | h <;> omega

theorem distinct_guard_bounds (hRay : C.RayCover) :
    5≤C.guardSet.card ∧ (P.boundary.count=11 → 6≤C.guardSet.card) := by
  have h := C.actual_guard_counts hRay
  exact ⟨DiskCovering.N18.Lower.Classification.SupportLedger.five_guards_of_retained h,
    DiskCovering.N18.Lower.Classification.SupportLedger.six_guards_of_retained h⟩

/-- The same actual circle now supplies the former preliminary and small
circle guard hypotheses of the single-deep-point counting theorem. -/
theorem actual_eighteen (hRay : C.RayCover) (D : P.OriginFace) :
    P.diagram.m=18 ∧
    ((P.boundary.count=11 ∧ P.innerSites.card=7 ∧ k=7) ∨
     (P.boundary.count=11 ∧ P.innerSites.card=7 ∧ k=6) ∨
     (P.boundary.count=12 ∧ P.innerSites.card=6 ∧ k=6) ∨
     (P.boundary.count=12 ∧ P.innerSites.card=6 ∧ k=5) ∨
     (P.boundary.count=13 ∧ P.innerSites.card=5 ∧ k=5)) :=
  P.actual_eighteen_of_supported_circle C D (C.preliminary hRay)
    (C.guards_injective_six hRay) (C.guards_injective_five hRay)

end SupportedCircle
end
end DiskCovering.N18.Lower.Classification
