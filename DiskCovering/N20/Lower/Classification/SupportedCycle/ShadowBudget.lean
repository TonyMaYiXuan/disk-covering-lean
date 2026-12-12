module

public import DiskCovering.N20.Lower.Classification.CentralSix
public import DiskCovering.Geometry.Basic.VectorAngle

@[expose] public section

/-!
An all-direction cover by finitely many sets of angular diameter at most
2π w has total width at least one.  The widths in the case-20 application
are below 3/10.  No measurability, connectedness, or choice of arc midpoint
is assumed: finite equally spaced samples and the cyclic clique theorem
give N ≤ N ∑ w + card(ι), and an Archimedean choice of N removes the error.
Thus the repeated-owner shadow may be disconnected and still counts once.
-/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle.ShadowBudget
open Geometry.Basic (length length_nonneg length_sq sqNorm)

open Geometry.UnitDiskVoronoi Geometry.Basic.VectorAngle
open scoped BigOperators
noncomputable section

theorem boundary_length (u : ℝ) : length (boundaryPoint u)=1 := by
  have h := length_sq (boundaryPoint u)
  rw [boundaryPoint_sqNorm] at h
  nlinarith [length_nonneg (boundaryPoint u)]

/-- The principal angle selects the shorter of the two circular gaps. -/
theorem close_turns_of_angle {u v w : ℝ} (huv : u ≤ v) (hspan : v-u ≤ 1)
    (hangle : angle (boundaryPoint u) (boundaryPoint v) ≤ 2*Real.pi*w) :
    v-u ≤ w ∨ 1-(v-u) ≤ w := by
  have hformula : angle (boundaryPoint u) (boundaryPoint v) =
      Real.arccos (Real.cos (2*Real.pi*(v-u))) := by
    unfold angle
    rw [boundary_length,boundary_length,boundaryPoint_dot]
    simp only [one_mul,div_one]
    rw [show 2*Real.pi*(u-v)=-(2*Real.pi*(v-u)) by ring,Real.cos_neg]
  by_cases hh : v-u ≤ 1/2
  · left
    rw [hformula,Real.arccos_cos
      (by nlinarith [Real.pi_pos] : 0 ≤ 2*Real.pi*(v-u))
      (by nlinarith [Real.pi_pos] : 2*Real.pi*(v-u) ≤ Real.pi)] at hangle
    nlinarith [Real.pi_pos]
  · right
    have hcos : Real.cos (2*Real.pi*(v-u)) =
        Real.cos (2*Real.pi*(1-(v-u))) := by
      rw [show 2*Real.pi*(1-(v-u))=-(2*Real.pi*(v-u))+2*Real.pi by ring,
        Real.cos_add_two_pi,Real.cos_neg]
    rw [hformula,hcos,Real.arccos_cos
      (by nlinarith [Real.pi_pos] : 0 ≤ 2*Real.pi*(1-(v-u)))
      (by nlinarith [Real.pi_pos] : 2*Real.pi*(1-(v-u)) ≤ Real.pi)] at hangle
    nlinarith [Real.pi_pos]

def sample (N j : ℕ) : Point := boundaryPoint ((j : ℝ)/(N : ℝ))

def served (A : Set Point) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun j => sample N j ∈ A)

def slots (N : ℕ) (w : ℝ) : ℕ := Nat.floor ((N : ℝ)*w)+1

theorem slots_pos (N : ℕ) (w : ℝ) : 0 < slots N w := by
  unfold slots
  omega

theorem slots_upper {N : ℕ} {w : ℝ} (hw : 0 ≤ w) :
    (slots N w : ℝ) ≤ (N : ℝ)*w+1 := by
  have h := Nat.floor_le (show 0 ≤ (N : ℝ)*w by positivity)
  simpa only [slots,Nat.cast_add,Nat.cast_one] using add_le_add_left h 1

theorem slots_lower (N : ℕ) (w : ℝ) :
    (N : ℝ)*w < (slots N w : ℝ) := by
  simpa only [slots,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((N : ℝ)*w)

theorem slots_third {N : ℕ} {w : ℝ} (hN : 30 ≤ N)
    (hw0 : 0 ≤ w) (hw : w ≤ 3/10) : 3*slots N w ≤ N := by
  have h := slots_upper (N := N) hw0
  have hm := mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ N by positivity)
  have hNR : (30 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : (3 : ℝ)*(slots N w : ℝ) ≤ N := by linarith
  exact_mod_cast hr

theorem sample_indices_near {N i j : ℕ} {w : ℝ}
    (hN : 0 < N) (hij : i ≤ j) (hj : j < N)
    (hangle : angle (sample N i) (sample N j) ≤ 2*Real.pi*w) :
    j-i < slots N w ∨ N-slots N w < j-i := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hjR : (j : ℝ) < N := by exact_mod_cast hj
  have hgap : (j : ℝ)/(N : ℝ)-(i : ℝ)/(N : ℝ) =
      ((j-i : ℕ) : ℝ)/(N : ℝ) := by rw [Nat.cast_sub hij]; ring
  have h := close_turns_of_angle
    (div_le_div_of_nonneg_right hijR hNR.le)
    (show (j : ℝ)/(N : ℝ)-(i : ℝ)/(N : ℝ) ≤ 1 by
      rw [← sub_div]
      apply (div_le_iff₀ hNR).2
      have hi0 : (0 : ℝ) ≤ i := by positivity
      linarith) hangle
  rw [hgap] at h
  have hslot := slots_lower N w
  rcases h with hsmall | hlarge
  · left
    have hd : ((j-i : ℕ) : ℝ) ≤ (N : ℝ)*w := by
      have hh := (div_le_iff₀ hNR).mp hsmall
      nlinarith only [hh]
    exact_mod_cast hd.trans_lt hslot
  · have hdiffN : j-i ≤ N := by omega
    have hd : ((N-(j-i) : ℕ) : ℝ) ≤ (N : ℝ)*w := by
      rw [Nat.cast_sub hdiffN]
      have hm := mul_le_mul_of_nonneg_left hlarge hNR.le
      have he : (N : ℝ)*(1-((j-i : ℕ) : ℝ)/(N : ℝ))=
          (N : ℝ)-((j-i : ℕ) : ℝ) := by field_simp [hNR.ne']
      rwa [he] at hm
    have hNat : N-(j-i) < slots N w := by exact_mod_cast hd.trans_lt hslot
    have hpos := slots_pos N w
    omega

theorem served_card_le {A : Set Point} {N : ℕ} {w : ℝ}
    (hN : 30 ≤ N) (hw0 : 0 ≤ w) (hw : w ≤ 3/10)
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, angle p q ≤ 2*Real.pi*w) :
    (served A N).card ≤ slots N w := by
  classical
  apply DiskCovering.N20.Lower.Classification.CentralSix.cyclic_clique_card_le (slots_pos N w) (slots_third hN hw0 hw)
  · intro i hi
    exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  · intro i hi j hj hij
    apply sample_indices_near (by omega : 0 < N) hij
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    exact hdiam _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2

theorem finite_budget {ι : Type*} [Fintype ι] (A : ι → Set Point) (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∀ i, w i ≤ 3/10)
    (hcover : ∀ p : Point, sqNorm p=1 → ∃ i, p ∈ A i)
    (hdiam : ∀ i, ∀ p ∈ A i, ∀ q ∈ A i, angle p q ≤ 2*Real.pi*w i)
    (N : ℕ) (hN : 30 ≤ N) :
    (N : ℝ) ≤ (N : ℝ)*(∑ i, w i)+(Fintype.card ι : ℝ) := by
  classical
  have hsub : Finset.range N ⊆ Finset.univ.biUnion (fun i => served (A i) N) := by
    intro j hj
    obtain ⟨i,hi⟩ := hcover (sample N j) (boundaryPoint_sqNorm _)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hj,hi⟩⟩
  have hcount : N ≤ ∑ i, slots N (w i) := by
    calc
      N = (Finset.range N).card := (Finset.card_range _).symm
      _ ≤ (Finset.univ.biUnion (fun i => served (A i) N)).card := Finset.card_le_card hsub
      _ ≤ ∑ i, (served (A i) N).card := Finset.card_biUnion_le
      _ ≤ ∑ i, slots N (w i) := Finset.sum_le_sum (fun i _ =>
        served_card_le hN (hw0 i) (hw i) (hdiam i))
  have hcast : (N : ℝ) ≤ ∑ i, (slots N (w i) : ℝ) := by exact_mod_cast hcount
  calc
    (N : ℝ) ≤ ∑ i, (slots N (w i) : ℝ) := hcast
    _ ≤ ∑ i, ((N : ℝ)*w i+1) := Finset.sum_le_sum (fun i _ => slots_upper (hw0 i))
    _ = (N : ℝ)*(∑ i, w i)+(Fintype.card ι : ℝ) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp

/-- A genuine covering inequality, with no supplied measure or angular-sum
premise.  Its hypotheses refer only to the actual directional sets. -/
theorem budget {ι : Type*} [Fintype ι] (A : ι → Set Point) (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∀ i, w i ≤ 3/10)
    (hcover : ∀ p : Point, sqNorm p=1 → ∃ i, p ∈ A i)
    (hdiam : ∀ i, ∀ p ∈ A i, ∀ q ∈ A i, angle p q ≤ 2*Real.pi*w i) :
    1 ≤ ∑ i, w i := by
  by_contra! hsmall
  have hδ : 0 < 1-∑ i, w i := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (max (30 : ℝ)
    ((Fintype.card ι : ℝ)/(1-∑ i, w i)))
  have hN30 : 30 ≤ N := by
    have hh : (30 : ℝ) < N := (le_max_left _ _).trans_lt hN
    have hhN : 30 < N := by exact_mod_cast hh
    omega
  have hstrict : (Fintype.card ι : ℝ) < (N : ℝ)*(1-∑ i, w i) := by
    exact (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hN)
  have h := finite_budget A w hw0 hw hcover hdiam N hN30
  nlinarith

end
end DiskCovering.N20.Lower.Classification.SupportedCycle.ShadowBudget
