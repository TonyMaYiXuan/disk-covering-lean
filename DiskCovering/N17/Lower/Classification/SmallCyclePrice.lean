module

public import DiskCovering.N17.Lower.Classification.SupportedCycle
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-! Two affine prices suffice for the N17 small-cycle reduction.

The checker certifies a finite cover of the entire responsibility-arc
interval and exact outward trigonometric inequalities on each cell. Its
continuous soundness uses the two actual anchor rods and the actual BII
witness. No global concavity of F or G is required by this route.
-/

namespace DiskCovering.N17.Lower.Classification.SmallCyclePrice
open Geometry.Basic (length_vsub_swap vsub)

open Geometry.Basic.AngleIncrement
open Geometry.UnitDiskVoronoi
open scoped BigOperators RealInnerProductSpace
open InnerProductGeometry

structure Cell where
  lo : ℚ
  hi : ℚ
  radial : ℚ
  cosUpper : ℚ
  sinLower : ℚ
  deriving DecidableEq, Repr

def Cell.check (p q : ℚ) (c : Cell) : Bool :=
  decide (0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ 193 / 2000 ∧
    0 ≤ c.sinLower ∧ 2 * (14927 / 50000 : ℚ) < c.radial ∧ c.radial ≤ c.cosUpper ∧
    (14927 / 50000 : ℚ)^2 < 1 + c.radial^2 - 2 * c.cosUpper * c.radial ∧
    (14927 / 50000 : ℚ)^2 < (c.radial - 14927 / 50000)^2 * c.sinLower^2) &&
  Exact.Interval.RationalTrig.checkCosTurn (c.lo / 2) (-2) c.cosUpper &&
  Exact.Interval.RationalTrig.checkSinTurn ((q - p * c.hi) / 2) c.sinLower 2

structure Price where
  slope : ℚ
  intercept : ℚ
  cell : Fin 64 → Cell

def Price.check (P : Price) : Bool :=
  decide (0 ≤ P.slope ∧ P.intercept ≤ 1 / 2 ∧
    0 ≤ P.intercept - P.slope * (193 / 2000)) &&
  (List.finRange 64).all (fun i =>
    decide ((P.cell i).lo = (i.val : ℚ) * (193 / 128000) ∧
      (P.cell i).hi = ((i.val + 1 : ℕ) : ℚ) * (193 / 128000)) &&
    (P.cell i).check P.slope P.intercept)

noncomputable section

theorem Cell.sound (c : Cell) (p q : ℚ) (h : c.check p q = true) :
    (0 : ℝ) ≤ c.lo ∧ (c.lo : ℝ) ≤ c.hi ∧ (c.hi : ℝ) ≤ arcTurnCap ∧
    (0 : ℝ) ≤ c.sinLower ∧ 2 * structuralUpper < c.radial ∧
    (c.radial : ℝ) ≤ c.cosUpper ∧
    structuralUpper^2 < 1 + (c.radial : ℝ)^2 - 2 * (c.cosUpper : ℝ) * c.radial ∧
    structuralUpper^2 < ((c.radial : ℝ) - structuralUpper)^2 * (c.sinLower : ℝ)^2 ∧
    Real.cos (2 * Real.pi * ((c.lo / 2 : ℚ) : ℝ)) ≤ c.cosUpper ∧
    (c.sinLower : ℝ) ≤ Real.sin (2 * Real.pi * (((q - p * c.hi) / 2 : ℚ) : ℝ)) := by
  simp only [Cell.check, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlo, horder, hhi, hs, hr, hc, hrad, hang⟩, hcos⟩, hsin⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hlo
  · exact_mod_cast horder
  · change (c.hi : ℝ) ≤ 193 / 2000
    have ht : (c.hi : ℝ) ≤ ((193 / 2000 : ℚ) : ℝ) := by exact_mod_cast hhi
    push_cast at ht
    exact ht
  · exact_mod_cast hs
  · change 2 * (14927 / 50000 : ℝ) < c.radial
    have ht := (Rat.cast_lt (K := ℝ)).2 hr
    push_cast at ht
    exact ht
  · exact_mod_cast hc
  · change (14927 / 50000 : ℝ)^2 < _
    have ht : (((14927 / 50000 : ℚ)^2 : ℚ) : ℝ) <
        ((1 + c.radial^2 - 2 * c.cosUpper * c.radial : ℚ) : ℝ) := by
      exact_mod_cast hrad
    push_cast at ht
    exact ht
  · change (14927 / 50000 : ℝ)^2 <
      ((c.radial : ℝ) - 14927 / 50000)^2 * (c.sinLower : ℝ)^2
    have ht : (((14927 / 50000 : ℚ)^2 : ℚ) : ℝ) <
        (((c.radial - 14927 / 50000)^2 * c.sinLower^2 : ℚ) : ℝ) := by
      exact_mod_cast hang
    push_cast at ht
    exact ht
  · exact (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcos).2
  · exact (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsin).1

theorem finite_grid_cover (n : ℕ) (hn : 0 < n) (d a : ℝ)
    (ha : 0 ≤ a) (hb : a ≤ (n : ℝ) * d) :
    ∃ i : Fin n, (i.val : ℝ) * d ≤ a ∧ a ≤ ((i.val + 1 : ℕ) : ℝ) * d := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        refine ⟨0, ?_, ?_⟩
        · simpa using ha
        · simpa using hb
      · have hn' : 0 < n := Nat.pos_of_ne_zero hn0
        by_cases hc : a ≤ (n : ℝ) * d
        · obtain ⟨i, hlo, hhi⟩ := ih hn' a ha hc
          exact ⟨i.castSucc, hlo, hhi⟩
        · exact ⟨⟨n, Nat.lt_succ_self n⟩, le_of_lt (lt_of_not_ge hc), hb⟩

theorem Price.cell_checked (P : Price) (h : P.check = true) (i : Fin 64) :
    (P.cell i).check P.slope P.intercept = true := by
  have hs := h
  simp only [Price.check, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hi := (List.all_eq_true.mp hs.2) i (by simp)
  exact (Bool.and_eq_true_iff.mp hi).2

theorem Price.cover (P : Price) (h : P.check = true) (a : ℝ)
    (ha : 0 ≤ a) (hb : a ≤ arcTurnCap) :
    ∃ i : Fin 64, ((P.cell i).lo : ℝ) ≤ a ∧ a ≤ ((P.cell i).hi : ℝ) := by
  obtain ⟨i, hlo, hhi⟩ := finite_grid_cover 64 (by norm_num) (193 / 128000) a ha
    (by norm_num [arcTurnCap] at hb ⊢; exact hb)
  have hs := h
  simp only [Price.check, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hi := (List.all_eq_true.mp hs.2) i (by simp)
  have hgrid : (P.cell i).lo = (i.val : ℚ) * (193 / 128000) ∧
      (P.cell i).hi = ((i.val + 1 : ℕ) : ℚ) * (193 / 128000) := by
    simpa only [decide_eq_true_eq] using (Bool.and_eq_true_iff.mp hi).1
  refine ⟨i, ?_, ?_⟩
  · rw [hgrid.1]
    push_cast
    exact hlo
  · rw [hgrid.2]
    push_cast
    simpa only [Nat.cast_add, Nat.cast_one] using hhi

theorem owner_norm_above_cell {ρ : ℝ} (G : PreparedCover ρ)
    (j : Fin G.boundary.count) (p q : ℚ) (c : Cell) (hc : c.check p q = true)
    (hlo : (c.lo : ℝ) ≤ G.arc j) :
    (c.radial : ℝ) < ‖pointComplex (G.centers (G.boundary.owner j))‖ := by
  rcases c.sound p q hc with ⟨hc0, _, hcHi, _, _, hcRad, hRad, _, hCos, _⟩
  let u := 2 * Real.pi * G.boundary.turns j.castSucc
  let v := 2 * Real.pi * G.boundary.turns j.succ
  let a := G.arc j
  have ha : 0 ≤ a ∧ a ≤ arcTurnCap := ⟨(G.arc_pos j).le, (G.arc_lt_cap j).le⟩
  have haEq : 2 * Real.pi * a = v - u := by dsimp [a, u, v, DiskCovering.N17.Lower.Classification.PreparedCover.arc]; ring
  have hgap0 : 0 ≤ v - u := by
    rw [← haEq]
    exact mul_nonneg (by positivity) ha.1
  have hgapPi : v - u ≤ Real.pi := by
    have hcap : arcTurnCap < 1 / 2 := by norm_num [arcTurnCap]
    nlinarith [Real.pi_pos]
  have hcosArg : 2 * Real.pi * ((c.lo / 2 : ℚ) : ℝ) = Real.pi * (c.lo : ℝ) := by
    push_cast
    ring
  rw [hcosArg] at hCos
  have hloPi : Real.pi * (c.lo : ℝ) ≤ Real.pi * a :=
    mul_le_mul_of_nonneg_left hlo Real.pi_pos.le
  have hcosMono : Real.cos (Real.pi * a) ≤ Real.cos (Real.pi * (c.lo : ℝ)) := by
    apply Real.strictAntiOn_cos.antitoneOn
      (show Real.pi * (c.lo : ℝ) ∈ Set.Icc 0 Real.pi by
        constructor
        · exact mul_nonneg Real.pi_pos.le hc0
        · norm_num [arcTurnCap] at hcHi
          nlinarith [Real.pi_pos])
      (show Real.pi * a ∈ Set.Icc 0 Real.pi by
        constructor
        · exact mul_nonneg Real.pi_pos.le ha.1
        · have ha1 : a ≤ 1 := ha.2.trans (by norm_num [arcTurnCap])
          nlinarith [Real.pi_pos]) hloPi
  have hu := pointComplex_circle_norm u
  have hv := pointComplex_circle_norm v
  have hrodU : ‖pointComplex (circlePoint u) -
      pointComplex (G.centers (G.boundary.owner j))‖ ≤ ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact G.cell_rod (G.boundary.arc_endpoints j).1
  have hrodV : ‖pointComplex (circlePoint v) -
      pointComplex (G.centers (G.boundary.owner j))‖ ≤ ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact G.cell_rod (G.boundary.arc_endpoints j).2
  have hsum : ‖pointComplex (circlePoint u) + pointComplex (circlePoint v)‖ ≤
      2 * (c.cosUpper : ℝ) := by
    rw [circle_sum_norm u v hgap0 hgapPi]
    have heq : (v - u) / 2 = Real.pi * a := by nlinarith [haEq]
    rw [heq]
    linarith
  have hstrict : ρ^2 < 1 + (c.radial : ℝ)^2 - 2 * (c.cosUpper : ℝ) * c.radial := by
    nlinarith [G.radius_nonneg, G.radius_upper, structuralUpper_pos]
  exact owner_norm_of_anchor_sum _ _ _ _ _ _ G.radius_nonneg hcRad
    hu hv hrodU hrodV hsum hstrict

theorem edge_cell_price {ρ : ℝ} {G : PreparedCover ρ} {k : ℕ} (S : LocalCycle G k)
    (i : Fin k) (p q : ℚ) (hp : 0 ≤ p) (hq : q ≤ 1 / 2)
    (hqa : 0 ≤ q - p * (193 / 2000)) (c : Cell) (hc : c.check p q = true)
    (hlo : (c.lo : ℝ) ≤ G.arc (S.support i))
    (hhi : G.arc (S.support i) ≤ (c.hi : ℝ)) :
    |signedIncrement (S.point i) (S.point (finRotate k i))| <
      2 * Real.pi * ((q : ℝ) - (p : ℝ) * G.arc (S.support i)) := by
  let j := S.support i
  let a := G.arc j
  rcases c.sound p q hc with ⟨hc0, hcOrder, hcHi, hs, hcR, _, _, hMargin, _, hSin⟩
  have hpR : (0 : ℝ) ≤ p := by exact_mod_cast hp
  have hqR : (q : ℝ) ≤ 1 / 2 := by
    have ht : (q : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq
    push_cast at ht
    exact ht
  have hqaR : 0 ≤ (q : ℝ) - (p : ℝ) * arcTurnCap := by
    change 0 ≤ (q : ℝ) - (p : ℝ) * (193 / 2000)
    have ht : (0 : ℝ) ≤ ((q - p * (193 / 2000) : ℚ) : ℝ) := by
      exact_mod_cast hqa
    push_cast at ht
    exact ht
  have hb := owner_norm_above_cell G j p q c hc hlo
  let x := pointComplex (S.point i)
  let y := pointComplex (S.point (finRotate k i))
  let w := pointComplex (S.witness i)
  let b := pointComplex (G.centers (G.boundary.owner j))
  have hwb : ‖w - b‖ ≤ ρ := by
    rw [show w - b = pointComplex (vsub (S.witness i)
      (G.centers (G.boundary.owner j))) from pointComplex_sub _ _]
    rw [pointComplex_norm]
    exact S.owner_rod i
  have hnorm : ‖b‖ ≤ ‖w‖ + ρ := by
    have h := norm_add_le w (b - w)
    have he : w + (b - w) = b := by ring
    rw [he, norm_sub_rev] at h
    linarith
  have hwr : ρ < ‖w‖ := by nlinarith [G.radius_nonneg, G.radius_upper]
  have hwLower : (c.radial : ℝ) - structuralUpper ≤ ‖w‖ := by linarith [G.radius_upper]
  let β : ℝ := Real.pi * ((q : ℝ) - (p : ℝ) * (c.hi : ℝ))
  have hβ0 : 0 ≤ β := by
    have hm := mul_le_mul_of_nonneg_left hcHi hpR
    apply mul_nonneg Real.pi_pos.le
    linarith
  have hβhalf : β ≤ Real.pi / 2 := by
    have hterm : 0 ≤ (p : ℝ) * (c.hi : ℝ) := mul_nonneg hpR (hc0.trans hcOrder)
    have hle : (q : ℝ) - (p : ℝ) * (c.hi : ℝ) ≤ 1 / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle Real.pi_pos.le
    dsimp [β]
    nlinarith
  have hsinArg : 2 * Real.pi * (((q - p * c.hi) / 2 : ℚ) : ℝ) = β := by
    dsimp [β]
    push_cast
    ring
  rw [hsinArg] at hSin
  have hW0 : 0 ≤ (c.radial : ℝ) - structuralUpper := by linarith [structuralUpper_pos]
  have hw2 : ((c.radial : ℝ) - structuralUpper)^2 ≤ ‖w‖^2 := by nlinarith [norm_nonneg w]
  have hs2 : (c.sinLower : ℝ)^2 ≤ (Real.sin β)^2 := by nlinarith
  have hprod := mul_le_mul hw2 hs2 (sq_nonneg (c.sinLower : ℝ)) (sq_nonneg ‖w‖)
  have hmargin : ρ^2 < ‖w‖^2 * (Real.sin β)^2 := by
    nlinarith [G.radius_nonneg, G.radius_upper, structuralUpper_pos]
  have hx : ‖x - w‖ ≤ ρ := by
    dsimp [x, w]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact S.first_rod i
  have hy : ‖y - w‖ ≤ ρ := by
    dsimp [y, w]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact S.second_rod i
  have hxp := angle_lt_of_close_sine x w ρ β G.radius_nonneg hwr hx hβ0 hβhalf hmargin
  have hyp := angle_lt_of_close_sine y w ρ β G.radius_nonneg hwr hy hβ0 hβhalf hmargin
  have htri := angle_le_angle_add_angle y w x
  have hang : angle y x < 2 * β := by rw [angle_comm w x] at htri; linarith
  rw [Complex.angle_eq_abs_arg (pointComplex_ne_zero (S.point_nonzero _))
    (pointComplex_ne_zero (S.point_nonzero _))] at hang
  have hdiff : 0 ≤ (p : ℝ) * ((c.hi : ℝ) - a) := mul_nonneg hpR (sub_nonneg.mpr hhi)
  have hpricediff := mul_nonneg (show 0 ≤ 2 * Real.pi by positivity) hdiff
  change |signedIncrement (S.point i) (S.point (finRotate k i))| < 2 * β at hang
  dsimp [β, a, j] at hang hpricediff ⊢
  nlinarith

theorem Price.edge_price (P : Price) (h : P.check = true)
    {ρ : ℝ} {G : PreparedCover ρ} {k : ℕ} (S : LocalCycle G k) (i : Fin k) :
    |signedIncrement (S.point i) (S.point (finRotate k i))| <
      2 * Real.pi * ((P.intercept : ℝ) - (P.slope : ℝ) * G.arc (S.support i)) := by
  have hs := h
  simp only [Price.check, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨k, hlo, hhi⟩ := P.cover h (G.arc (S.support i))
    (G.arc_pos _).le (G.arc_lt_cap _).le
  exact edge_cell_price S i P.slope P.intercept hs.1.1 hs.1.2.1 hs.1.2.2
    (P.cell k) (P.cell_checked h k) hlo hhi

end
end DiskCovering.N17.Lower.Classification.SmallCyclePrice
