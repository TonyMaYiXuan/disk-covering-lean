module

public import DiskCovering.Geometry.Circle.CircleSampleCount
public import DiskCovering.Geometry.Basic.Rotation
public import DiskCovering.Geometry.Basic.CoverStability
meta import DiskCovering.Geometry.Circle.CircleSampleCount
meta import DiskCovering.Geometry.Basic.Rotation
meta import DiskCovering.Geometry.Basic.CoverStability

@[expose] public section

/-!
Five explicit far-side circle witnesses force three remote centers.
This supplies the same-layer neighbor quota from actual circle coverage.
The argument is finite and works for arbitrary centers; it does not assume
an ordered irredundant arc cover or a Delaunay structure after projection.
-/

namespace DiskCovering.N25.Lower.Geometry.ProjectedNeighborCount
open DiskCovering.Geometry.Basic (Rotation length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqDist_eq sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

abbrev Sample := Fin 5

def turn (i : Sample) : ℚ := (87+19*(i.val : ℚ))/250

def far (i j : Sample) : Prop :=
  2 ≤ (i.val : ℤ)-j.val ∨ 2 ≤ (j.val : ℤ)-i.val

instance (i j : Sample) : Decidable (far i j) := by unfold far; infer_instance

def check : Bool :=
  (List.finRange 5).all (fun i =>
    Exact.Interval.RationalTrig.checkCosTurn (turn i) (-1001/1000) (-577/1000)) &&
  (List.finRange 5).all (fun i => (List.finRange 5).all (fun j =>
    if far i j then Exact.Interval.RationalTrig.checkCosTurn |turn i-turn j| (-1) (579/1000)
    else true))

theorem actual_check : check=true := by native_decide

theorem three_have_far (i j k : Sample) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    far i j ∨ far i k ∨ far j k := by
  have h : ∀ i j k : Sample, i≠j → i≠k → j≠k →
      far i j ∨ far i k ∨ far j k := by decide +kernel
  exact h i j k hij hik hjk

def point (i : Sample) : Point := boundaryPoint (turn i : ℝ)

theorem point_unit (i : Sample) : sqNorm (point i)=1 := boundaryPoint_sqNorm _

theorem point_first_le (i : Sample) : (point i).1 ≤ -577/1000 := by
  have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp actual_check).1 i (by simp)
  simpa [point, boundaryPoint] using (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hc).2

theorem far_distance {i j : Sample} (hij : far i j) :
    (421/500 : ℝ) ≤ sqDist (point i) (point j) := by
  have hi := List.all_eq_true.mp (Bool.and_eq_true_iff.mp actual_check).2 i (by simp)
  have hj := List.all_eq_true.mp hi j (by simp)
  have hc : Exact.Interval.RationalTrig.checkCosTurn |turn i-turn j| (-1) (579/1000)=true := by
    simpa only [ite_eq_left hij] using hj
  have hb := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hc).2
  have he : 2*Real.pi*|((turn i : ℝ)-(turn j : ℝ))| =
      |2*Real.pi*((turn i : ℝ)-(turn j : ℝ))| := by
    rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
  push_cast at hb
  rw [he,Real.cos_abs] at hb
  unfold point
  rw [sqDist_eq,boundaryPoint_sqNorm,boundaryPoint_sqNorm,boundaryPoint_dot]
  linarith

/-- The radius conditions are exact scalar inequalities, uniform in the
center direction and independent of all graph labels. -/
def RadiusConditions (σ : ℝ) : Prop :=
  0 < σ ∧ σ < 1 ∧ 4*σ^2 < 421/500 ∧
    9*σ^2 < 1+(1-σ)^2+(577/500)*(1-σ)

theorem point_far_from_axis {σ d : ℝ} (hσ : RadiusConditions σ)
    (hd : 1-σ ≤ d) (i : Sample) : 9*σ^2 < sqDist (point i) (d,0) := by
  have hd0 : 0<d := lt_of_lt_of_le (by linarith [hσ.2.1]) hd
  have hprod := mul_le_mul_of_nonneg_left (point_first_le i) hd0.le
  have hsq : (1-σ)^2 ≤ d^2 := by
    nlinarith [sq_nonneg (d-(1-σ)),mul_nonneg (sub_nonneg.mpr hd)
      (show 0 ≤ d+(1-σ) by linarith [hσ.2.1])]
  have hu := point_unit i
  dsimp [sqNorm] at hu
  dsimp [sqDist]
  nlinarith [hσ.2.2.2]

def served (q : Rotation) (c : Point) (σ : ℝ) : Finset Sample :=
  Finset.univ.filter fun j => sqDist (q.inverse.apply (point j)) c ≤ σ^2

theorem served_card_le_two (q : Rotation) (c : Point) {σ : ℝ}
    (hσ : RadiusConditions σ) : (served q c σ).card ≤ 2 := by
  classical
  by_contra! hlarge
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp hlarge
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have hk' := (Finset.mem_filter.mp hk).2
  rcases three_have_far i j k hij hik hjk with h | h | h
  · have hd := DiskCovering.Geometry.Circle.CircleSampleCount.same_disk_distance hi' hj'
    rw [q.inverse.sqDist_apply] at hd
    linarith [far_distance h,hσ.2.2.1]
  · have hd := DiskCovering.Geometry.Circle.CircleSampleCount.same_disk_distance hi' hk'
    rw [q.inverse.sqDist_apply] at hd
    linarith [far_distance h,hσ.2.2.1]
  · have hd := DiskCovering.Geometry.Circle.CircleSampleCount.same_disk_distance hj' hk'
    rw [q.inverse.sqDist_apply] at hd
    linarith [far_distance h,hσ.2.2.1]

theorem near_center_close {p q c : Point} {σ : ℝ} (hσ : 0≤σ)
    (hp : sqDist p c ≤ 4*σ^2) (hq : sqDist q c ≤ σ^2) :
    sqDist q p ≤ 9*σ^2 := by
  have hpc : length (vsub p c) ≤ 2*σ :=
    length_le_of_sq_le (by positivity) (by
      change sqDist p c ≤ (2*σ)^2
      nlinarith [hp])
  have hqc : length (vsub q c) ≤ σ := length_le_of_sq_le hσ hq
  have ht := length_vsub_triangle q c p
  rw [length_vsub_swap c p] at ht
  have hlen : length (vsub q p) ≤ 3*σ := by linarith
  have hs := length_sq (vsub q p)
  change length (vsub q p)^2=sqDist q p at hs
  nlinarith [length_nonneg (vsub q p)]

def remote {ι : Type*} [DecidableEq ι] (S : Finset ι) (c : ι → Point)
    (p : Point) (σ : ℝ) : Finset ι :=
  S.filter fun i => 4*σ^2 < sqDist p (c i)

/-- Three distinct original labels are needed beyond distance 2σ from p. -/
theorem three_remote {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (c : ι → Point) {σ : ℝ} (hσ : RadiusConditions σ)
    (hcover : ∀ x : Point, sqNorm x=1 → ∃ i∈S, sqDist x (c i)≤σ^2)
    (p : Point) (hp : 1-σ ≤ length p) :
    3 ≤ (remote S c p σ).card := by
  classical
  have hp0 : 0<length p := lt_of_lt_of_le (by linarith [hσ.2.1]) hp
  have hpn : 0<sqNorm p := by nlinarith [length_sq p]
  let q := DiskCovering.Geometry.Basic.Rotation.align p hpn
  have haxis : q.apply p=(length p,0) := DiskCovering.Geometry.Basic.Rotation.align_axis p hpn
  have hpoint (j : Sample) :
      9*σ^2 < sqDist (q.inverse.apply (point j)) p := by
    have he := q.sqDist_apply (q.inverse.apply (point j)) p
    rw [q.apply_inverse,haxis] at he
    rw [← he]
    exact point_far_from_axis hσ hp j
  have hcoverSample : ∀ j : Sample, ∃ i∈remote S c p σ,
      j∈served q (c i) σ := by
    intro j
    obtain ⟨i,hi,hix⟩ := hcover (q.inverse.apply (point j)) (by
      rw [q.inverse.sqNorm_apply,point_unit])
    have hremote : 4*σ^2 < sqDist p (c i) := by
      by_contra! hn
      have hclose := near_center_close hσ.1.le hn hix
      linarith [hpoint j]
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hremote⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hix⟩⟩
  have hfull : (remote S c p σ).biUnion (fun i => served q (c i) σ)=
      (Finset.univ : Finset Sample) := by
    ext j
    simp only [Finset.mem_biUnion,Finset.mem_univ,iff_true]
    exact hcoverSample j
  have hcard : ((remote S c p σ).biUnion (fun i => served q (c i) σ)).card ≤
      ∑ i ∈ remote S c p σ, (served q (c i) σ).card := Finset.card_biUnion_le
  rw [hfull] at hcard
  have hsum : (∑ i∈remote S c p σ, (served q (c i) σ).card) ≤
      2*(remote S c p σ).card := by
    calc
      _ ≤ ∑ _i∈remote S c p σ, 2 :=
        Finset.sum_le_sum (fun i _ => served_card_le_two q (c i) hσ)
      _ = _ := by simp [Nat.mul_comm]
  have hn : 5 ≤ 2*(remote S c p σ).card := by simpa using hcard.trans hsum
  omega

/-- Any actual adjacency relation whose edges have length at most 2σ obeys
the same-layer quota.  The cover can be supplied by one central block or by
the entire shell; no assertion about those objects is hidden in this lemma. -/
theorem neighbor_quota {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (c : ι → Point) (Adj : ι → ι → Prop)
    [DecidableRel Adj] {σ : ℝ} (hσ : RadiusConditions σ)
    (hcover : ∀ x : Point, sqNorm x=1 → ∃ i∈S, sqDist x (c i)≤σ^2)
    (hloop : ∀ i, ¬Adj i i)
    (hedge : ∀ i∈S, ∀ j∈S, Adj i j → sqDist (c i) (c j)≤4*σ^2)
    {i : ι} (hi : i∈S) (hfar : 1-σ ≤ length (c i)) :
    (S.filter (Adj i)).card+4 ≤ S.card := by
  classical
  let N := S.filter (Adj i)
  have hiN : i∉N := by simp [N,hloop i]
  have hsub : insert i N ⊆ S := Finset.insert_subset hi (Finset.filter_subset _ _)
  have hrsub : remote S c (c i) σ ⊆ S \ insert i N := by
    intro j hj
    obtain ⟨hjS,hjfar⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_sdiff.mpr ⟨hjS,?_⟩
    intro hjN
    rcases Finset.mem_insert.mp hjN with heq | hn
    · subst j
      simp [sqDist] at hjfar
      nlinarith [sq_nonneg σ]
    · have hadj := (Finset.mem_filter.mp hn).2
      linarith [hedge i hi j hjS hadj]
  have hr := three_remote S c hσ hcover (c i) hfar
  have hcard := Finset.card_le_card hrsub
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_insert_of_notMem hiN] at hsum
  change N.card+4 ≤ S.card
  omega

end
end DiskCovering.N25.Lower.Geometry.ProjectedNeighborCount
