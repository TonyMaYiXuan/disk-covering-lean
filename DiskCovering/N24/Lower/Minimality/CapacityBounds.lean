module

public import DiskCovering.N24.Lower.Minimality.TangentData

@[expose] public section

namespace DiskCovering.N24.Lower.Minimality.SupportPrices
open TangentData.SupportPrices (capacityCheck_sound capacityRow tangent)
open Energy.SupportCapacity
open scoped BigOperators

/-- The multiplicity may be strictly smaller than its integer upper
bound. Each replaced repeated line pays the same price for actual arc. -/
theorem excludes_capacity_row (i : Fin 68) {s t : ℕ} (a : Fin s → ℝ) (b : Fin t → ℝ)
    (ha : ∀ j, a j ∈ physicalDomain (rQ:ℝ)) (hb : ∀ j, b j ∈ physicalDomain (rQ:ℝ))
    (hcount : s + t = (capacityRow i).groups)
    (ht : t ≤ min (capacityRow i).groups ((capacityRow i).shells-(capacityRow i).groups))
    (hm : ((max 0 (1-((capacityRow i).B-(capacityRow i).groups : ℕ)*capQ):ℚ):ℝ) ≤
      (∑ j, a j) + ∑ j, b j)
    (hc : 1 ≤ (∑ j, F (rQ:ℝ) (a j)) + ∑ j, G (rQ:ℝ) (b j)) : False := by
  let d := capacityRow i
  let f := tangent d.single
  let g := tangent d.repeated
  let m := min d.groups (d.shells-d.groups)
  obtain ⟨hF,hG,hp,hp0,hstrict⟩ := capacityCheck_sound d f g (prices_checked i)
  have hf j := line_sound (tangent_checked d.single) (show Energy.SupportCapacity.ThirdRadius.Admissible f.kind from Or.inl hF) (ha j)
  have hg j := line_sound (tangent_checked d.repeated) (show Energy.SupportCapacity.ThirdRadius.Admissible g.kind from Or.inr (Or.inl hG)) (hb j)
  let top : ℝ := max (f.intercept:ℝ) (g.intercept:ℝ)
  refine mixed_exclusion a b (f := (f.intercept:ℝ)) (g := top)
    (price := (f.price:ℝ)) (by exact_mod_cast hp0) ?_ ?_ hm hc ?_
  · intro j
    have hfj := hf j
    change basicCapacity f.kind rQ (a j) ≤ _ at hfj
    simpa only [hF] using hfj
  · intro j
    have hgj := hg j
    change basicCapacity g.kind rQ (b j) ≤ (g.intercept:ℝ)-(g.price:ℝ)*b j at hgj
    rw [hG,← hp] at hgj
    exact hgj.trans (sub_le_sub_right (le_max_right _ _) _)
  · have hNat : m ≤ d.groups := min_le_left _ _
    have he : (d.groups-m:ℕ) + m = d.groups := Nat.sub_add_cancel hNat
    have heR : ((d.groups-m:ℕ):ℝ) + (m:ℝ) = (d.groups:ℝ) := by exact_mod_cast he
    have hst : (s:ℝ)+(t:ℝ) = (d.groups:ℝ) := by exact_mod_cast hcount
    have ht' : (t:ℝ) ≤ (m:ℝ) := by exact_mod_cast ht
    have hle : (f.intercept:ℝ) ≤ top := le_max_left _ _
    have delta := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hle)
    have hs' : ((d.groups-m:ℕ):ℝ)*(f.intercept:ℝ)+(m:ℝ)*top-
        (f.price:ℝ)*((max 0 (1-(d.B-d.groups:ℕ)*capQ):ℚ):ℝ) < 1 := by
      have cast := (Rat.cast_lt (K := ℝ)).mpr hstrict
      simpa only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast, Rat.cast_max, top] using cast
    nlinarith only [hs', delta, congrArg (fun x : ℝ => x*(f.intercept:ℝ)) (hst.trans heR.symm)]

end DiskCovering.N24.Lower.Minimality.SupportPrices
