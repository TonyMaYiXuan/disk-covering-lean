module

public import DiskCovering.N16.Lower.Classification.FanBoundaryChart
public import DiskCovering.N16.Lower.Classification.TwoCoreAdjacentSpan
public import DiskCovering.N16.Lower.Classification.TwoCoreAnchorWindow

@[expose] public section

/-! The actual four inner centers share an ordered real lift across the four
guards. A certificate may also name an anchor reached from either incident
owner, as long as it stays in the checked span of the same fan. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

def FanAnchorSupport {ρ : ℝ} (s : TwoCoreInput ρ) (owner : Fin s.B) (u : Fin 16) : Prop :=
  ∃ f : Fin s.faces.length,
    owner.val ∈ faceVertices (s.faces.get f) ∧ u.val ∈ faceVertices (s.faces.get f)

def fanInnerIncrement (ρ : ℝ) (s : TwoCoreInput ρ) (u : Fin 4 → Fin 16) (j : Fin 4) : ℝ :=
  signedIncrement (s.centers (u j)) (s.centers (u (j+1))) / (2*Real.pi)

private theorem FanAnchorSupport.nonzero {ρ : ℝ} {s : TwoCoreInput ρ}
    {owner : Fin s.B} {u : Fin 16} (h : FanAnchorSupport s owner u) :
    s.centers u ≠ (0,0) := by
  obtain ⟨f, ho, hu⟩ := h
  exact twoCore_face_site_nonzero ρ s owner u f ho hu

private theorem fanChart_left_near (ρ : ℝ) (s : TwoCoreInput ρ) (rotation : Fin s.B)
    (k : ℕ) (u : Fin 16) (hs : FanAnchorSupport s (fanChartOwner s rotation k) u) :
    ‖pointComplex (s.centers u) -
      pointComplex (circlePoint (2*Real.pi*fanChartTurn ρ s rotation k))‖ ≤ 3*ρ := by
  rw [fanChart_left_anchor]
  obtain ⟨f, ho, hu⟩ := hs
  exact twoCore_left_anchor_near ρ s (fanChartOwner s rotation k) u f ho hu

private theorem fanChart_right_near (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (rotation : Fin s.B) (k : ℕ) (u : Fin 16)
    (hs : FanAnchorSupport s (fanChartOwner s rotation ((k+11)%12)) u) :
    ‖pointComplex (s.centers u) -
      pointComplex (circlePoint (2*Real.pi*fanChartTurn ρ s rotation k))‖ ≤ 3*ρ := by
  let q := (k+11)%12
  have he : fanChartOwner s rotation (q+1) = fanChartOwner s rotation k := by
    apply Fin.ext
    change (rotation.val+(q+1))%s.B = (rotation.val+k)%s.B
    suffices h : (rotation.val+(q+1))%12 = (rotation.val+k)%12 by simpa only [hB]
    dsimp [q]
    omega
  have hc : circlePoint (2*Real.pi*fanChartTurn ρ s rotation k) =
      circlePoint (2*Real.pi*fanChartTurn ρ s rotation (q+1)) := by
    rw [fanChart_left_anchor, fanChart_left_anchor]
    exact congrArg (fun j : Fin s.B =>
      circlePoint (s.boundary.angle ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) he.symm
  rw [hc, fanChart_right_anchor]
  obtain ⟨f, ho, hu⟩ := hs
  exact twoCore_right_anchor_near ρ s (fanChartOwner s rotation q) u f ho hu

private theorem fanChart_short_span (ρ : ℝ) (s : TwoCoreInput ρ) (rotation : Fin s.B)
    (i k : ℕ) (hi : i ≤ k) (hk : k ≤ i+6) :
    0 ≤ 2*Real.pi*fanChartTurn ρ s rotation k -
        2*Real.pi*fanChartTurn ρ s rotation i ∧
      2*Real.pi*fanChartTurn ρ s rotation k -
        2*Real.pi*fanChartTurn ρ s rotation i < 6*Real.pi/5 := by
  have h := fanChart_span_bounds ρ s rotation i k hi
  have hcount : ((k-i : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (show k-i ≤ 6 by omega)
  have hshort : fanChartTurn ρ s rotation k - fanChartTurn ρ s rotation i < 3/5 := by
    linarith [h.2, hcount]
  have hpi : 0 < 2*Real.pi := by positivity
  rw [← mul_sub]
  exact ⟨mul_nonneg hpi.le h.1, by
    linarith [mul_lt_mul_of_pos_left hshort hpi]⟩

/-- The four actual inner edge increments have one real lift. A verified
local anchor is at distance strictly less than (37566/200000) turn from
the same lifted inner angle used by the edge prices. -/
theorem fan_four_lift (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (rotation : Fin s.B) (u : Fin 4 → Fin 16) (g : Fin 5 → ℕ)
    (hg0 : g 0 = 0) (hg4 : g 4 = 12)
    (hspan : ∀ j : Fin 4, g j.castSucc ≤ g j.succ ∧ g j.succ ≤ g j.castSucc+6)
    (hleft : ∀ j : Fin 4, FanAnchorSupport s (fanChartOwner s rotation (g j.castSucc)) (u j))
    (hright : ∀ j : Fin 4, FanAnchorSupport s (fanChartOwner s rotation (g j.succ)) (u j)) :
    ∃ x : Fin 4 → ℝ,
      (∀ j : Fin 4, fanInnerIncrement ρ s u j = x (j+1)-x j+(if j = 3 then 1 else 0)) ∧
      (∀ (j : Fin 4) (k : ℕ), g j.castSucc ≤ k → k ≤ g j.castSucc+6 →
        (FanAnchorSupport s (fanChartOwner s rotation k) (u j) ∨
          FanAnchorSupport s (fanChartOwner s rotation ((k+11)%12)) (u j)) →
        |x j-fanChartTurn ρ s rotation k| < 37566/200000) := by
  let inner (j : Fin 5) := u ⟨j.val%4, Nat.mod_lt _ (by decide)⟩
  let rad (k : ℕ) := 2*Real.pi*fanChartTurn ρ s rotation k
  let a (j : Fin 5) := rad (g j)
  let p (j : Fin 5) := pointComplex (s.centers (inner j))
  have hi (j : Fin 4) : inner j.castSucc = u j := by
    dsimp [inner]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hn (j : Fin 4) : inner j.succ = u (j+1) := by
    dsimp [inner]
    congr 1
  have hloop : fanChartOwner s rotation (g 4) = fanChartOwner s rotation (g 0) := by
    rw [hg4, hg0]
    apply Fin.ext
    change (rotation.val+12)%s.B = (rotation.val+0)%s.B
    simp [hB]
  have hs (j : Fin 5) : FanAnchorSupport s (fanChartOwner s rotation (g j)) (inner j) := by
    by_cases hj : j.val < 4
    · let i : Fin 4 := ⟨j.val, hj⟩
      have he : i.castSucc = j := Fin.ext rfl
      rw [← he, hi]
      exact hleft i
    · have he : j = 4 := Fin.ext (by have := j.isLt; omega)
      rw [he, hloop]
      exact hleft 0
  have hp (j : Fin 5) : p j ≠ 0 := pointComplex_ne_zero (hs j).nonzero
  have hl (j : Fin 5) : |Complex.arg (p j / pointComplex (circlePoint (a j)))| <
      2*Real.pi/5 :=
    commonAnchor_arg ρ _ _ s.radius_nonneg (twoCore_radius_le_sharp ρ s) (hs j).nonzero
      (fanChart_left_near ρ s rotation (g j) (inner j) (hs j))
  have hr (j : Fin 4) :
      |Complex.arg (p j.castSucc / pointComplex (circlePoint (a j.succ)))| < 2*Real.pi/5 := by
    simp only [p, a, rad, hi]
    exact commonAnchor_arg ρ _ _ s.radius_nonneg (twoCore_radius_le_sharp ρ s) (hleft j).nonzero
      (fanChart_left_near ρ s rotation (g j.succ) (u j) (hright j))
  have hap : a 4 = a 0 + 2*Real.pi := by
    change rad (g 4) = rad (g 0) + 2*Real.pi
    rw [hg4, hg0]
    have he := fanChart_period ρ s rotation 0
    simp only [Nat.zero_add, hB] at he
    dsimp [rad]
    rw [he]
    ring
  obtain ⟨lift, hperiod, hlift, hedge⟩ := four_fan_lift p a hp rfl hap
    (fun j => fanChart_short_span ρ s rotation _ _ (hspan j).1 (hspan j).2) hl hr
  let x (j : Fin 4) := lift j.castSucc/(2*Real.pi)
  have hpi : 0 < 2*Real.pi := by positivity
  refine ⟨x, ?_, ?_⟩
  · intro j
    have hj := hedge j
    simp only [p, hi, hn] at hj
    change lift j.succ - lift j.castSucc =
      signedIncrement (s.centers (u j)) (s.centers (u (j+1))) at hj
    dsimp [fanInnerIncrement, x]
    rw [← sub_div, ← hj]
    by_cases h : j = 3
    · subst j
      rw [show (3 : Fin 4).succ = 4 by rfl,
        show ((3 : Fin 4)+1).castSucc = 0 by rfl, hperiod, ite_eq_left rfl]
      field_simp [hpi.ne']
      ring
    · have hv : j.val ≠ 3 := fun h' => h (Fin.ext h')
      have he : (j+1).castSucc = j.succ := by
        apply Fin.ext
        change (j.val+1)%4 = j.val+1
        exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
      rw [he, ite_eq_right h, add_zero]
  · intro j k hj hk hsupport
    have hnear : ‖pointComplex (s.centers (u j)) - pointComplex (circlePoint (rad k))‖ ≤
        3*ρ := by
      rcases hsupport with h | h
      · exact fanChart_left_near ρ s rotation k (u j) h
      · exact fanChart_right_near ρ s hB rotation k (u j) h
    have hw := twoCore_sharp_anchor_window ρ s (u j) (rad k) (hleft j).nonzero hnear
    have hw' : |Complex.arg (p j.castSucc / pointComplex (circlePoint (rad k)))| <
        2*Real.pi/5 := by
      simp only [p, hi]
      linarith [hw, Real.pi_pos]
    have hshort := fanChart_short_span ρ s rotation _ _ hj hk
    have he := shared_anchor_lift _ (hp j.castSucc) _ _ hshort.1 hshort.2 (hl j.castSucc) hw'
    have hcoord : lift j.castSucc - rad k =
        Complex.arg (p j.castSucc / pointComplex (circlePoint (rad k))) := by
      rw [hlift]
      change rad k - a j.castSucc = _ at he
      linarith
    change |lift j.castSucc/(2*Real.pi)-fanChartTurn ρ s rotation k| < _
    rw [show fanChartTurn ρ s rotation k = rad k/(2*Real.pi) by
      dsimp [rad]; field_simp [hpi.ne'], ← sub_div, hcoord, abs_div, abs_of_pos hpi]
    apply (div_lt_iff₀ hpi).mpr
    simpa only [p, hi] using (show
      |Complex.arg (pointComplex (s.centers (u j)) / pointComplex (circlePoint (rad k)))| <
        (37566/200000)*(2*Real.pi) by linarith [hw])

end
end DiskCovering.N16.Lower.Classification
