module

public import DiskCovering.N16.Lower.Classification.FiveCycleRepeatedSupport
meta import DiskCovering.N16.Lower.Classification.FiveCycleRepeatedSupport
public import DiskCovering.N16.Lower.Classification.PriceTwelve
meta import DiskCovering.N16.Lower.Classification.PriceTwelve

@[expose] public section

/-! A five-cycle with one pair of adjacent equal supports.  The shared
owner pays one two-radius cone price, while the other three edges pay their
individual affine prices.  All prices use the existing actual arc cells. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length_vsub_swap)

open DiskCovering.N16.Root

open scoped BigOperators RealInnerProductSpace
open DiskCovering DiskCovering.N16.Lower.Classification.Model
open InnerProductGeometry

noncomputable section

/-- A rational lower sine bound for the shared owner's two-radius cone. -/
def singleSharedSin (c : PriceCell) : ℚ :=
  (37/60 : ℚ) / c.radial + 1/10000

/-- The same 92 actual price cells also certify the steeper shared-owner
price.  No floating-point values enter this finite acceptance gate. -/
def singleSharedCellCheck (c : PriceCell) : Bool :=
  decide (0 ≤ singleSharedSin c ∧
    (37/60 : ℚ)^2 < c.radial^2*(singleSharedSin c)^2) &&
  Exact.Interval.RationalTrig.checkSinTurn ((43/100-(12/7)*c.hi)/2) (singleSharedSin c) 2

theorem singleSharedCells_checked : ∀ i : Fin 92,
    singleSharedCellCheck (priceTwelveCells i) = true := by
  native_decide

theorem singleSharedCell_sound (c : PriceCell) (hc : singleSharedCellCheck c = true) :
    (0 : ℝ) ≤ singleSharedSin c ∧
    (37/60 : ℝ)^2 < (c.radial : ℝ)^2*((singleSharedSin c : ℚ) : ℝ)^2 ∧
    ((singleSharedSin c : ℚ) : ℝ) ≤
      Real.sin (2*Real.pi*(((43/100-(12/7)*c.hi)/2 : ℚ) : ℝ)) := by
  simp only [singleSharedCellCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨hs, hm⟩, hsin⟩
  refine ⟨?_, ?_, (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsin).1⟩
  · exact_mod_cast hs
  · have h' : (((37/60 : ℚ)^2 : ℚ) : ℝ) <
        ((c.radial^2*(singleSharedSin c)^2 : ℚ) : ℝ) := by exact_mod_cast hm
    push_cast at h'
    norm_num at h' ⊢
    exact h'

/-- The old affine cell's radial and cosine checks apply unchanged to the
same actual owner's boundary anchors. -/
theorem owner_norm_above_twelve_cell (k : ℕ) (s : SmallCycleInput k)
    (j : Fin s.B) (c : PriceCell) (hc : priceAffineCheck (361/1000) (12/7) c = true)
    (hlo : (c.lo : ℝ) ≤ ownerArc k s j) :
    (c.radial : ℝ) < ‖pointComplex (s.owner j)‖ := by
  rcases priceAffineCell_sound (361/1000) (12/7) c hc with
    ⟨hc0, _, hcHi, _, _, hcRad, hRad, _, hCos, _⟩
  let u := s.boundary.angle ⟨j.val, by omega⟩
  let v := s.boundary.angle ⟨j.val+1, by omega⟩
  let a := ownerArc k s j
  have ha := ownerArc_bounds k s j
  have haEq : 2*Real.pi*a = v-u := ownerArc_mul k s j
  have hgap0 : 0 ≤ v-u := le_of_lt (s.boundary.gap_pos j)
  have hgapPi : v-u ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hcosArg : 2*Real.pi*((c.lo/2 : ℚ) : ℝ) = Real.pi*(c.lo : ℝ) := by
    push_cast
    ring
  rw [hcosArg] at hCos
  have hloPi : Real.pi*(c.lo : ℝ) ≤ Real.pi*a :=
    mul_le_mul_of_nonneg_left hlo (le_of_lt Real.pi_pos)
  have hcosMono : Real.cos (Real.pi*a) ≤ Real.cos (Real.pi*(c.lo : ℝ)) := by
    apply Real.strictAntiOn_cos.antitoneOn
      (show Real.pi*(c.lo : ℝ) ∈ Set.Icc 0 Real.pi by
        constructor
        · positivity
        · nlinarith [Real.pi_pos])
      (show Real.pi*a ∈ Set.Icc 0 Real.pi by
        constructor
        · exact mul_nonneg (le_of_lt Real.pi_pos) ha.1
        · nlinarith [Real.pi_pos]) hloPi
  have hu : ‖pointComplex (circlePoint u)‖ = 1 := pointComplex_circle_norm u
  have hv : ‖pointComplex (circlePoint v)‖ = 1 := pointComplex_circle_norm v
  have hrodU : ‖pointComplex (circlePoint u) - pointComplex (s.owner j)‖ ≤ s.ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.left_rod j
  have hrodV : ‖pointComplex (circlePoint v) - pointComplex (s.owner j)‖ ≤ s.ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.right_rod j
  have hsum : ‖pointComplex (circlePoint u) + pointComplex (circlePoint v)‖ ≤
      2*(c.cosUpper : ℝ) := by
    rw [circle_sum_norm u v hgap0 hgapPi]
    have heq : (v-u)/2 = Real.pi*a := by nlinarith [haEq]
    rw [heq]
    linarith
  have hr := smallCycle_radius_le_sharp k s
  have hstrict : s.ρ^2 < 1+(c.radial : ℝ)^2-2*(c.cosUpper : ℝ)*c.radial := by
    nlinarith [s.radius_nonneg]
  exact owner_norm_of_anchor_sum _ _ _ _ _ _ s.radius_nonneg hcRad hu hv hrodU hrodV hsum hstrict

/-- A point in the actual owner's two-radius ball has the checked affine
angle price; the true boundary arc of that same owner is used. -/
theorem smallCycle_owner_shared_price (k : ℕ) (s : SmallCycleInput k)
    (j : Fin s.B) (x : Point) (hx : x ≠ (0,0))
    (hnear : ‖pointComplex x-pointComplex (s.owner j)‖ ≤ 2*s.ρ) :
    |Complex.arg (pointComplex x / pointComplex (s.owner j))| <
      Real.pi*(43/100-(12/7)*ownerArc k s j) := by
  let a := ownerArc k s j
  have ha := ownerArc_bounds k s j
  obtain ⟨ci, hlo, hhi⟩ := priceTwelve_cover a ha.1 ha.2
  let c := priceTwelveCells ci
  have hc : priceAffineCheck (361/1000) (12/7) c = true := priceTwelveCells_checked ci
  have hg : singleSharedCellCheck c = true := singleSharedCells_checked ci
  rcases priceAffineCell_sound (361/1000) (12/7) c hc with
    ⟨hc0, hcOrder, hcHi, _, hcR, _, _, _, _, _⟩
  rcases singleSharedCell_sound c hg with ⟨hs0, hm, hSin⟩
  let b := pointComplex (s.owner j)
  have hb : (c.radial : ℝ) < ‖b‖ := owner_norm_above_twelve_cell k s j c hc hlo
  have hpr : 2*s.ρ < ‖b‖ := by
    have hr := smallCycle_radius_le_sharp k s
    linarith
  have hb0 : 0 < ‖b‖ := by nlinarith [s.radius_nonneg]
  let β : ℝ := Real.pi*(43/100-(12/7)*(c.hi : ℝ))
  have ht0 : 0 ≤ (43/100 : ℝ)-(12/7)*(c.hi : ℝ) := by linarith
  have ht2 : (43/100 : ℝ)-(12/7)*(c.hi : ℝ) ≤ 1/2 := by linarith
  have hβ0 : 0 ≤ β := mul_nonneg (le_of_lt Real.pi_pos) ht0
  have hβ2 : β ≤ Real.pi/2 := by
    have h := mul_le_mul_of_nonneg_left ht2 (le_of_lt Real.pi_pos)
    dsimp [β]
    nlinarith
  have harg : 2*Real.pi*(((43/100-(12/7)*c.hi)/2 : ℚ) : ℝ) = β := by
    dsimp [β]
    push_cast
    ring
  rw [harg] at hSin
  have hrad2 : (c.radial : ℝ)^2 ≤ ‖b‖^2 := by nlinarith [norm_nonneg b]
  have hs2 : ((singleSharedSin c : ℚ) : ℝ)^2 ≤ (Real.sin β)^2 := by nlinarith
  have hprod := mul_le_mul hrad2 hs2 (sq_nonneg ((singleSharedSin c : ℚ) : ℝ))
    (sq_nonneg ‖b‖)
  have hmargin : (2*s.ρ)^2 < ‖b‖^2*(Real.sin β)^2 := by
    have hr := smallCycle_radius_le_sharp k s
    nlinarith [s.radius_nonneg]
  have hang := angle_lt_of_close_sine (pointComplex x) b (2*s.ρ) β
    (by linarith [s.radius_nonneg]) hpr hnear hβ0 hβ2 hmargin
  rw [Complex.angle_eq_abs_arg (pointComplex_ne_zero hx)
    (norm_ne_zero_iff.mp (ne_of_gt hb0))] at hang
  have hHiPi : 0 ≤ Real.pi*(12/7)*((c.hi : ℝ)-a) :=
    mul_nonneg (by positivity) (by linarith)
  dsimp [β, b, a] at hang ⊢
  nlinarith

/-- Each actual supported edge has the same 12/7 affine price as the
existing two-core face theorem, with its own anchor interval and witness. -/
theorem smallCycle_edge_price_twelve (k : ℕ) (s : SmallCycleInput k) (i : Fin k) :
    |signedIncrement (s.point i) (s.point (next i))| <
      2*Real.pi*(361/1000-(12/7)*ownerArc k s (s.support i)) := by
  let j := s.support i
  let a := ownerArc k s j
  have ha := ownerArc_bounds k s j
  obtain ⟨ci, hlo, hhi⟩ := priceTwelve_cover a ha.1 ha.2
  let c := priceTwelveCells ci
  have hc : priceAffineCheck (361/1000) (12/7) c = true := priceTwelveCells_checked ci
  have hcr := priceAffineCell_sound (361/1000) (12/7) c hc
  have hcap : (c.hi : ℝ) ≤ 9974/100000 := hcr.2.2.1
  have hzero : 0 ≤ (c.hi : ℝ) := le_trans hcr.1 hcr.2.1
  have hslope : 0 ≤ (((12/7 : ℚ)) : ℝ) := by norm_num
  have hphi0 : 0 ≤ (((361/1000 : ℚ)) : ℝ) -
      (((12/7 : ℚ)) : ℝ)*(c.hi : ℝ) := by norm_num at hcap ⊢; linarith
  have hphi2 : (((361/1000 : ℚ)) : ℝ) -
      (((12/7 : ℚ)) : ℝ)*(c.hi : ℝ) ≤ 1/2 := by norm_num at hzero ⊢; linarith
  let θ₀ := s.boundary.angle ⟨j.val, by omega⟩
  let θ₁ := s.boundary.angle ⟨j.val+1, by omega⟩
  let b := pointComplex (s.owner j)
  let p := pointComplex (s.witness i)
  let x := pointComplex (s.point i)
  let y := pointComplex (s.point (next i))
  have hθ : θ₁-θ₀ = 2*Real.pi*a := (ownerArc_mul k s j).symm
  have h₀ : ‖pointComplex (circlePoint θ₀)-b‖ ≤ s.ρ := by
    dsimp [θ₀, b]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.left_rod j
  have h₁ : ‖pointComplex (circlePoint θ₁)-b‖ ≤ s.ρ := by
    dsimp [θ₁, b]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.right_rod j
  have hpb : ‖p-b‖ ≤ s.ρ := by
    dsimp [p,b,j]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.witness_owner_rod i
  have hxp : ‖x-p‖ ≤ s.ρ := by
    dsimp [x,p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_first_rod i
  have hyp : ‖y-p‖ ≤ s.ρ := by
    dsimp [y,p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_second_rod i
  have hp := priceAffine_cell_edge (361/1000) (12/7) c hc hslope hphi0 hphi2
    s.ρ θ₀ θ₁ a b p x y s.radius_nonneg (smallCycle_radius_le_sharp k s)
    ha.1 ha.2 hlo hhi hθ h₀ h₁ hpb hxp hyp
    (pointComplex_ne_zero (s.point_nonzero i))
    (pointComplex_ne_zero (s.point_nonzero (next i)))
  norm_num at hp ⊢
  exact hp

/-- Any four distinct actual owners account for all but at most seven
boundary arcs when the boundary contains at most eleven owners. -/
theorem four_selected_arc_sum5 (s : SmallCycleInput 5) (hB : s.B ≤ 11)
    (q : Fin 4 → Fin s.B) (hinj : Function.Injective q) :
    1-7*(9974/100000 : ℝ) ≤ ∑ i : Fin 4, ownerArc 5 s (q i) := by
  classical
  let selected : Finset (Fin s.B) := Finset.univ.image q
  let other : Finset (Fin s.B) := Finset.univ \ selected
  have hcard : selected.card = 4 := by
    simp [selected, Finset.card_image_of_injective _ hinj]
  have hother : other.card ≤ 7 := by
    dsimp [other]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ selected), hcard]
    simp only [Finset.card_fin]
    omega
  have hotherR : (other.card : ℝ) ≤ 7 := by exact_mod_cast hother
  have hotherSum : (∑ j ∈ other, ownerArc 5 s j) ≤ 7*(9974/100000 : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ other, (9974/100000 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        exact (ownerArc_bounds 5 s j).2
      _ = (other.card : ℝ)*(9974/100000 : ℝ) := by simp
      _ ≤ 7*(9974/100000 : ℝ) := by nlinarith
  have hpartition : (∑ j ∈ other, ownerArc 5 s j) +
      (∑ j ∈ selected, ownerArc 5 s j) = 1 := by
    dsimp [other]
    rw [Finset.sum_sdiff (Finset.subset_univ selected)]
    exact ownerArc_sum 5 s
  have himage : (∑ j ∈ selected, ownerArc 5 s j) =
      ∑ i : Fin 4, ownerArc 5 s (q i) := by
    dsimp [selected]
    exact Finset.sum_image hinj.injOn
  linarith

/-- The shared owner followed by the three other actual edge supports. -/
def fiveSingleSupports (s : SmallCycleInput 5) (i : Fin 5) (j : Fin 4) : Fin s.B :=
  if j.val = 0 then s.support i
  else if j.val = 1 then s.support (next (next i))
  else if j.val = 2 then s.support (next (next (next i)))
  else s.support (next (next (next (next i))))

/-- One adjacent shared support and three other pairwise-distinct supports
cannot wind around the origin.  The witness data and arcs are those of `s`. -/
theorem fiveCycle_of_single_adjacent_shared (s : SmallCycleInput 5)
    (hB : s.B ≤ 11) (i : Fin 5)
    (hs : s.support i = s.support (next i))
    (hdist : Function.Injective (fiveSingleSupports s i)) :
    |∑ j : Fin 5, signedIncrement (s.point j) (s.point (next j))| < 2*Real.pi := by
  let i1 := next i
  let i2 := next i1
  let i3 := next i2
  let i4 := next i3
  let j := s.support i
  let b := pointComplex (s.owner j)
  let a : Fin 5 → ℝ := fun k => Complex.arg (pointComplex (s.point k) / b)
  let f : Fin 5 → ℝ := fun k => signedIncrement (s.point k) (s.point (next k))
  have hb0 : 0 < ‖b‖ := by
    have hnorm := smallCycle_owner_norm 5 s j
    have hr := smallCycle_radius_le_sharp 5 s
    dsimp [b]
    linarith
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hb0)
  have hnear0 := smallCycle_edge_owner_dist 5 s i
  have hnear1 := smallCycle_edge_owner_dist 5 s i1
  have hnear2 : ‖pointComplex (s.point i2)-b‖ ≤ 2*s.ρ := by
    simpa [b, j, i2, i1, ←hs] using hnear1.2
  have h0 : |a i| < 2*Real.pi/5 :=
    smallCycle_owner_arg 5 s j (s.point i) (s.point_nonzero i) hnear0.1
  have h1 : |a i1| < 2*Real.pi/5 :=
    smallCycle_owner_arg 5 s j (s.point i1) (s.point_nonzero i1) hnear0.2
  have h2 : |a i2| < 2*Real.pi/5 :=
    smallCycle_owner_arg 5 s j (s.point i2) (s.point_nonzero i2) hnear2
  have h01 : f i = a i1-a i :=
    signedIncrement_eq_arg_sub (pointComplex_ne_zero (s.point_nonzero i))
      (pointComplex_ne_zero (s.point_nonzero i1)) hb h0 h1
  have h12 : f i1 = a i2-a i1 :=
    signedIncrement_eq_arg_sub (pointComplex_ne_zero (s.point_nonzero i1))
      (pointComplex_ne_zero (s.point_nonzero i2)) hb h1 h2
  have hp0 : |a i| < Real.pi*(43/100-(12/7)*ownerArc 5 s j) :=
    smallCycle_owner_shared_price 5 s j (s.point i) (s.point_nonzero i) hnear0.1
  have hp2 : |a i2| < Real.pi*(43/100-(12/7)*ownerArc 5 s j) :=
    smallCycle_owner_shared_price 5 s j (s.point i2) (s.point_nonzero i2) hnear2
  have hpair : |f i+f i1| < 2*Real.pi*(43/100-(12/7)*ownerArc 5 s j) := by
    rw [h01,h12]
    have heq : a i1-a i+(a i2-a i1) = a i2-a i := by ring
    rw [heq]
    have habs := abs_sub (a i2) (a i)
    nlinarith
  have hp3 := smallCycle_edge_price_twelve 5 s i2
  have hp4 := smallCycle_edge_price_twelve 5 s i3
  have hp5 := smallCycle_edge_price_twelve 5 s i4
  have hArc := four_selected_arc_sum5 s hB (fiveSingleSupports s i) hdist
  have hexpand : (∑ t : Fin 4, ownerArc 5 s (fiveSingleSupports s i t)) =
      ownerArc 5 s j + ownerArc 5 s (s.support i2) +
        ownerArc 5 s (s.support i3) + ownerArc 5 s (s.support i4) := by
    simp [fiveSingleSupports, Fin.sum_univ_succ, j, i1, i2, i3, i4]
    ring
  rw [hexpand] at hArc
  let A := ownerArc 5 s j + ownerArc 5 s (s.support i2) +
    ownerArc 5 s (s.support i3) + ownerArc 5 s (s.support i4)
  have hbudget : (43/100 : ℝ)+3*(361/1000)-(12/7)*A < 1 := by
    dsimp [A]
    linarith
  have hprice := mul_lt_mul_of_pos_left hbudget (show 0 < 2*Real.pi by positivity)
  have htotal : |f i+f i1| + |f i2| + |f i3| + |f i4| < 2*Real.pi := by
    dsimp [f, A, j] at hpair hp3 hp4 hp5 hprice ⊢
    nlinarith
  have hsum : (∑ t : Fin 5, f t) = f i+f i1+f i2+f i3+f i4 := by
    fin_cases i <;> simp [Fin.sum_univ_succ, i1, i2, i3, i4, next] <;> ring
  change |∑ t : Fin 5, f t| < 2*Real.pi
  rw [hsum]
  have htri1 := abs_add_le (f i+f i1) (f i2)
  have htri2 := abs_add_le (f i+f i1+f i2) (f i3)
  have htri3 := abs_add_le (f i+f i1+f i2+f i3) (f i4)
  linarith

/-- Nonzero winding excludes exactly the one-adjacent-repeat case. -/
theorem fiveCycle_not_single_adjacent_shared (s : SmallCycleInput 5)
    (hB : s.B ≤ 11)
    (hwind : (∑ i : Fin 5, signedIncrement (s.point i) (s.point (next i))) ≠ 0)
    (i : Fin 5) (hs : s.support i = s.support (next i)) :
    ¬ Function.Injective (fiveSingleSupports s i) := by
  intro hdist
  apply hwind
  exact angle_zero_of_abs_lt_two_pi (fiveCycle_coe_sum_zero s)
    (fiveCycle_of_single_adjacent_shared s hB i hs hdist)

end
end DiskCovering.N16.Lower.Classification
