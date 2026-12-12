module

public import DiskCovering.N19.Lower.Energy.TriangleCapacityLens

@[expose] public section

/-!
Maximizing the true two-rod angle over the radius of its intermediate
witness.  The one-dimensional derivative signs are polynomial: the lens
branch uses B ≥ 2, and the linked branch uses B ≥ C ≥ 2.  Continuity retains
the degenerate left endpoint, where the derivative need not exist.
-/

namespace DiskCovering.N19.Lower.Energy.TriangleCapacity.WitnessRadius
open DiskCovering.Energy.Analytic.TriangleCapacity (Physical b cap cosine cosine_mem_interior delta delta_nonneg delta_pos e eFirst e_eq_cap_at_contact hasDerivAt_cap hasDerivAt_cosine hasDerivAt_e lower_gt_one root_normalize)

noncomputable section

def innerFirst (u s : ℝ) : ℝ :=
  (u ^ 2 - s ^ 2 - 1) / (Real.pi * s * Real.sqrt (delta u s))

def lens (u s : ℝ) : ℝ := e u s + cap s
def joined (u d s : ℝ) : ℝ := e u s + e s d

theorem cosine_symm (u s : ℝ) : cosine u s = cosine s u := by
  unfold cosine
  congr 1 <;> ring

theorem e_symm (u s : ℝ) : e u s = e s u := by rw [e, e, cosine_symm]

theorem continuousAt_e {u s : ℝ} (hu : u ≠ 0) (hs : s ≠ 0) :
    ContinuousAt (fun x => e u x) s := by
  have hn : Continuous (fun x : ℝ => u ^ 2 + x ^ 2 - 1) := by fun_prop
  have hd : Continuous (fun x : ℝ => 2 * x * u) := by fun_prop
  have hd0 : 2 * s * u ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hs) hu
  exact ((Real.continuous_arccos.continuousAt.comp
    (hn.continuousAt.div hd.continuousAt hd0)).div_const Real.pi)

theorem continuousAt_cap {s : ℝ} (hs : s ≠ 0) : ContinuousAt cap s := by
  exact (Real.continuous_arcsin.continuousAt.comp
    (continuousAt_const.div continuousAt_id hs)).div_const Real.pi

theorem hasDerivAt_inner {u s : ℝ} (h : Physical u s) (hstrict : u < s + 1) :
    HasDerivAt (fun x => e u x) (innerFirst u s) s := by
  have hu : 0 < u := by linarith [h.1]
  have hs := h.2.1
  have hc := cosine_mem_interior h hstrict
  have hq : 0 < Real.sqrt (delta u s) := Real.sqrt_pos.mpr (delta_pos h hstrict)
  have hc' : cosine s u ∈ Set.Ioo (0 : ℝ) 1 := by rwa [cosine_symm s u]
  have hh := ((Real.hasDerivAt_arccos (by linarith [hc'.1] : cosine s u ≠ -1)
    (by linarith [hc'.2] : cosine s u ≠ 1)).comp s
      (hasDerivAt_cosine hs.ne' hu.ne')).div_const Real.pi
  have heq : (fun x => Real.arccos (cosine x u) / Real.pi) = (fun x => e u x) := by
    funext x
    exact e_symm x u
  change HasDerivAt (fun x => Real.arccos (cosine x u) / Real.pi) _ s at hh
  rw [heq] at hh
  apply hh.congr_deriv
  rw [cosine_symm s u, root_normalize h]
  unfold innerFirst b
  field_simp [hu.ne', hs.ne', hq.ne', Real.pi_ne_zero]; ring

theorem lens_slope_nonneg {u s : ℝ} (h : Physical u s)
    (hs : 1 < s) (hstrict : u < s + 1) (hb : 2 ≤ b u s) :
    0 ≤ innerFirst u s + DiskCovering.Energy.SupportCapacity.profileFirst 0 1 s := by
  let X := Real.sqrt (delta u s)
  let Y := Real.sqrt (s ^ 2 - 1)
  have hX : 0 < X := Real.sqrt_pos.mpr (delta_pos h hstrict)
  have hY : 0 < Y := Real.sqrt_pos.mpr (by nlinarith)
  have hX2 : X ^ 2 = delta u s := Real.sq_sqrt (delta_nonneg h)
  have hY2 : Y ^ 2 = s ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hb2 : 4 ≤ b u s ^ 2 := by nlinarith
  have hprod := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hb2)
  have hdiff : (b u s * Y) ^ 2 - X ^ 2 = s ^ 2 * (b u s ^ 2 - 4) := by
    rw [mul_pow, hY2, hX2]
    unfold delta
    ring
  have hnonneg : 0 ≤ (b u s * Y) ^ 2 - X ^ 2 := by rw [hdiff]; exact hprod
  have hBY : 0 ≤ b u s * Y := mul_nonneg (by linarith) hY.le
  have hbound : X ≤ b u s * Y := by nlinarith
  have heq : innerFirst u s + DiskCovering.Energy.SupportCapacity.profileFirst 0 1 s =
      (b u s * Y - X) / (Real.pi * s * X * Y) := by
    simp only [innerFirst, DiskCovering.Energy.SupportCapacity.profileFirst, DiskCovering.Energy.SupportCapacity.profileRoot,
      sub_zero, one_pow, b]
    change (u ^ 2 - s ^ 2 - 1) / (Real.pi * s * X) +
      -(1 : ℝ) / (Real.pi * s * Y) = _
    field_simp [hX.ne', hY.ne', (show s ≠ 0 by linarith), Real.pi_ne_zero]; ring
  rw [heq]
  exact div_nonneg (sub_nonneg.mpr hbound) (by positivity)

theorem joined_slope_nonneg {u s d : ℝ}
    (hβ : Physical u s) (hγ : Physical s d)
    (hβstrict : u < s + 1) (hγstrict : s < d + 1)
    (hBC : s ^ 2 - d ^ 2 + 1 ≤ b u s) :
    0 ≤ innerFirst u s + eFirst s d := by
  let B := b u s
  let C := s ^ 2 - d ^ 2 + 1
  let X := Real.sqrt (delta u s)
  let Y := Real.sqrt (delta s d)
  have hX : 0 < X := Real.sqrt_pos.mpr (delta_pos hβ hβstrict)
  have hY : 0 < Y := Real.sqrt_pos.mpr (delta_pos hγ hγstrict)
  have hX2 : X ^ 2 = 4 * s ^ 2 - B ^ 2 := Real.sq_sqrt (delta_nonneg hβ)
  have hY2 : Y ^ 2 = 4 * s ^ 2 - C ^ 2 := by
    have hh := Real.sq_sqrt (delta_nonneg hγ)
    change Y ^ 2 = delta s d at hh
    rw [hh]
    dsimp [delta, b, C]
    ring
  have hC : 2 ≤ C := by dsimp [C]; linarith [hγ.2.2.1]
  have hB : C ≤ B := hBC
  have hdiff : (B * Y) ^ 2 - (C * X) ^ 2 = 4 * s ^ 2 * (B ^ 2 - C ^ 2) := by
    rw [mul_pow, mul_pow, hX2, hY2]
    ring
  have hnonneg : 0 ≤ (B * Y) ^ 2 - (C * X) ^ 2 := by
    rw [hdiff]
    apply mul_nonneg (by positivity)
    nlinarith
  have hBY : 0 ≤ B * Y := mul_nonneg (by linarith) hY.le
  have hCX : 0 ≤ C * X := mul_nonneg (by linarith) hX.le
  have hbound : C * X ≤ B * Y := by nlinarith
  have heq : innerFirst u s + eFirst s d =
      (B * Y - C * X) / (Real.pi * s * X * Y) := by
    unfold innerFirst eFirst
    change (u ^ 2 - s ^ 2 - 1) / (Real.pi * s * X) +
      -(b s d + 2) / (Real.pi * s * Y) = _
    have hBs : u ^ 2 - s ^ 2 - 1 = B := rfl
    have hCs : b s d + 2 = C := by dsimp [b, C]; ring
    rw [hBs, hCs]
    field_simp [hX.ne', hY.ne', (show s ≠ 0 by linarith [hγ.1]), Real.pi_ne_zero]; ring
  rw [heq]
  exact div_nonneg (sub_nonneg.mpr hbound) (by have := hγ.1; positivity)

theorem lens_monotone {u D : ℝ} (hu : 2 < u) (hD : D ^ 2 + 3 ≤ u ^ 2) :
    MonotoneOn (lens u) (Set.Icc (u - 1) D) := by
  have hu0 : 0 < u := by linarith
  have hphys {s : ℝ} (hs : s ∈ Set.Icc (u - 1) D) : Physical u s := by
    have hs0 : 0 < s := by linarith [hs.1]
    have hD0 : 0 < D := hs0.trans_le hs.2
    have hsq : s ^ 2 ≤ D ^ 2 := by
      have hp : 0 ≤ (D - s) * (D + s) :=
        mul_nonneg (sub_nonneg.mpr hs.2) (by positivity)
      nlinarith
    exact ⟨by linarith, hs0, by linarith, by linarith [hs.1]⟩
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (f' := fun s => innerFirst u s + DiskCovering.Energy.SupportCapacity.profileFirst 0 1 s)
  · intro s hs
    have hs0 : s ≠ 0 := (hphys hs).2.1.ne'
    exact ((continuousAt_e hu0.ne' hs0).add (continuousAt_cap hs0)).continuousWithinAt
  · intro s hs
    have hs' : s ∈ Set.Ioo (u - 1) D := by simpa only [interior_Icc] using hs
    have hp := hphys ⟨hs'.1.le, hs'.2.le⟩
    exact ((hasDerivAt_inner hp (by linarith [hs'.1])).add
      (hasDerivAt_cap (by linarith [hs'.1]))).hasDerivWithinAt
  · intro s hs
    have hs' : s ∈ Set.Ioo (u - 1) D := by simpa only [interior_Icc] using hs
    have hp := hphys ⟨hs'.1.le, hs'.2.le⟩
    have hsq : s ^ 2 ≤ D ^ 2 := by
      have hn : 0 ≤ (D - s) * (D + s) :=
        mul_nonneg (sub_nonneg.mpr hs'.2.le) (by linarith [hp.2.1, hs'.2])
      nlinarith
    exact lens_slope_nonneg hp (by linarith [hs'.1]) (by linarith [hs'.1])
      (by unfold b; linarith)

theorem joined_monotone {u d L D : ℝ}
    (hu : 2 < u) (hd : 0 < d) (hL : u - 1 ≤ L)
    (hLd : d ^ 2 + 1 ≤ L ^ 2) (hD : D ≤ d + 1)
    (hBC : 2 * D ^ 2 + 2 ≤ u ^ 2 + d ^ 2) :
    MonotoneOn (joined u d) (Set.Icc L D) := by
  have hu0 : 0 < u := by linarith
  have hphys {s : ℝ} (hs : s ∈ Set.Icc L D) : Physical u s ∧ Physical s d := by
    have hs1 : 1 < s := by linarith [hs.1]
    have hL0 : 0 < L := by linarith
    have hD0 : 0 < D := by linarith [hs.2]
    have hsqL : L ^ 2 ≤ s ^ 2 := by
      have hp : 0 ≤ (s - L) * (s + L) :=
        mul_nonneg (sub_nonneg.mpr hs.1) (by positivity)
      nlinarith
    have hsqD : s ^ 2 ≤ D ^ 2 := by
      have hp : 0 ≤ (D - s) * (D + s) :=
        mul_nonneg (sub_nonneg.mpr hs.2) (by positivity)
      nlinarith
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith [hs.1]⟩,
      hs1, hd, by linarith, hs.2.trans hD⟩
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (f' := fun s => innerFirst u s + eFirst s d)
  · intro s hs
    have hp := hphys hs
    have he : ContinuousAt (fun s => e s d) s := by
      simpa only [e_symm] using continuousAt_e hd.ne' hp.1.2.1.ne'
    exact ((continuousAt_e hu0.ne' hp.1.2.1.ne').add he).continuousWithinAt
  · intro s hs
    have hs' : s ∈ Set.Ioo L D := by simpa only [interior_Icc] using hs
    have hp := hphys ⟨hs'.1.le, hs'.2.le⟩
    exact ((hasDerivAt_inner hp.1 (by linarith [hs'.1])).add
      (hasDerivAt_e hp.2 (by linarith [hs'.2]))).hasDerivWithinAt
  · intro s hs
    have hs' : s ∈ Set.Ioo L D := by simpa only [interior_Icc] using hs
    have hp := hphys ⟨hs'.1.le, hs'.2.le⟩
    have hsq : s ^ 2 ≤ D ^ 2 := by
      have hn : 0 ≤ (D - s) * (D + s) :=
        mul_nonneg (sub_nonneg.mpr hs'.2.le) (by linarith [hp.1.2.1, hs'.2])
      nlinarith
    exact joined_slope_nonneg hp.1 hp.2 (by linarith [hs'.1])
      (by linarith [hs'.2]) (by unfold b; linarith)

theorem nested_bound {u s D d : ℝ} (hu : 2 < u) (hd : 0 < d)
    (hus : u - 1 ≤ s) (hsD : s ≤ D) (hud : u ≤ d + 2)
    (hC : d ^ 2 + 1 < D ^ 2) (hBC : 2 * D ^ 2 + 2 ≤ u ^ 2 + d ^ 2) :
    e u s + (if s ^ 2 ≤ d ^ 2 + 1 then cap s else e s d) ≤ e u D + e D d := by
  have hs1 : 1 < s := by linarith
  have hD1 : 1 < D := by linarith
  have hDcap : D ^ 2 + 3 ≤ u ^ 2 := by linarith
  have hDend : D ≤ d + 1 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hud) (show 0 ≤ d + 2 + u by linarith)
    nlinarith
  by_cases hscap : s ^ 2 ≤ d ^ 2 + 1
  · rw [ite_eq_left hscap]
    let c := Real.sqrt (d ^ 2 + 1)
    have hc : 1 < c := lower_gt_one hd
    have hc2 : c ^ 2 = d ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hsc : s ≤ c := by nlinarith
    have hcD : c ≤ D := by nlinarith
    have huc : u - 1 ≤ c := hus.trans hsc
    have hfirst := lens_monotone hu hDcap ⟨hus, hsD⟩ ⟨huc, hcD⟩ hsc
    have hsecond := joined_monotone hu hd huc (by linarith) hDend hBC
      ⟨le_rfl, hcD⟩ ⟨hcD, le_rfl⟩ hcD
    have hcontact := e_eq_cap_at_contact hc hd hc2
    dsimp [lens, joined] at hfirst hsecond
    rw [hcontact] at hsecond
    linarith
  · rw [ite_eq_right hscap]
    exact joined_monotone hu hd hus (by linarith) hDend hBC
      ⟨le_rfl, hsD⟩ ⟨hsD, le_rfl⟩ hsD

end
end DiskCovering.N19.Lower.Energy.TriangleCapacity.WitnessRadius
