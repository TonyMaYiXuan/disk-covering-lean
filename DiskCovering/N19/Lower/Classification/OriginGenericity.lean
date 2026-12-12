module

public import DiskCovering.N19.Lower.Classification.PreparedGeometry

@[expose] public section

/-!
General position relative to the FIXED origin.  The old common perturbation
avoids degeneracies among sites, but does not exclude a line through two sites
and the origin.  We keep the origin as an additional, unmoved site throughout
the finite extension.  It is removed before the covering budget is counted.
-/

namespace DiskCovering.N19.Lower.Classification.OriginGenericity
open Root (radius)
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve PreparedRadialCover SiteGeneralPosition covers_restrict covers_stable_under_center_moves cross exists_general_position_extension_within_disk exists_irredundant_subcover length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle private_restrict restrictCenters sqNorm unitDisk_iff vsub)

open DiskCovering.N19.Lower.Classification.Model
noncomputable section

private theorem generalPosition_cons {n : ℕ} {c : Fin n → Point}
    (h : SiteGeneralPosition c) (p : Point)
    (hpDistinct : ∀ i, p ≠ c i)
    (hpNoThree : ∀ i j, i ≠ j →
      Geometry.Basic.PerturbationCurve.orientation (c i) (c j) p ≠ 0)
    (hpNoFour : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ FourPointCocircular (c i) (c j) (c k) p)
    (hpNoBoundary : ∀ i j, i ≠ j → ¬ BoundaryCircumcenter (c i) (c j) p) :
    SiteGeneralPosition (Fin.cons p c) := by
  let refined : Fin (n + 1) → Point := Fin.cons p c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
            exact False.elim (hpDistinct j (by simpa [refined] using hij))
    | succ i =>
        cases j using Fin.cases with
        | zero =>
            exact False.elim (hpDistinct i (by simpa [refined] using hij.symm))
        | succ j =>
            have htail : c i = c j := by simpa [refined] using hij
            exact congrArg Fin.succ (h.injective htail)
  · intro i j k hij hjk hik
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j =>
            cases k using Fin.cases with
            | zero => exact (hik rfl).elim
            | succ k =>
                have hjk' : j ≠ k := by simpa using hjk
                rw [Geometry.Basic.PerturbationCurve.orientation_cyclic]
                simpa [refined] using hpNoThree j k hjk'
    | succ i =>
        cases j using Fin.cases with
        | zero =>
            cases k using Fin.cases with
            | zero => exact (hjk rfl).elim
            | succ k =>
                have hik' : i ≠ k := by simpa using hik
                rw [Geometry.Basic.PerturbationCurve.orientation_cyclic,
                  Geometry.Basic.PerturbationCurve.orientation_cyclic]
                simpa [refined] using hpNoThree k i (Ne.symm hik')
        | succ j =>
            cases k using Fin.cases with
            | zero =>
                have hij' : i ≠ j := by simpa using hij
                simpa [refined] using hpNoThree i j hij'
            | succ k =>
                have hij' : i ≠ j := by simpa using hij
                have hjk' : j ≠ k := by simpa using hjk
                have hik' : i ≠ k := by simpa using hik
                exact h.no_three i j k hij' hjk' hik'
  · intro i j k l hij hik hil hjk hjl hkl hbad
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j =>
            cases k using Fin.cases with
            | zero => exact (hik rfl).elim
            | succ k =>
                cases l using Fin.cases with
                | zero => exact (hil rfl).elim
                | succ l =>
                    have hjk' : j ≠ k := by simpa using hjk
                    have hjl' : j ≠ l := by simpa using hjl
                    have hkl' : k ≠ l := by simpa using hkl
                    have hrot := Geometry.Basic.FourPointCocircular.rotate hbad
                    exact hpNoFour j k l hjk' hkl' hjl' (by
                      simpa [refined] using hrot)
    | succ i =>
        cases j using Fin.cases with
        | zero =>
            cases k using Fin.cases with
            | zero => exact (hjk rfl).elim
            | succ k =>
                cases l using Fin.cases with
                | zero => exact (hjl rfl).elim
                | succ l =>
                    have hkl' : k ≠ l := by simpa using hkl
                    have hki : k ≠ i := by simpa using hik.symm
                    have hli : l ≠ i := by simpa using hil.symm
                    have hrot := (Geometry.Basic.FourPointCocircular.rotate hbad).rotate
                    exact hpNoFour k l i hkl' hli hki (by
                      simpa [refined] using hrot)
        | succ j =>
            cases k using Fin.cases with
            | zero =>
                cases l using Fin.cases with
                | zero => exact (hkl rfl).elim
                | succ l =>
                    have hij' : i ≠ j := by simpa using hij
                    have hil' : i ≠ l := by simpa using hil
                    have hjl' : j ≠ l := by simpa using hjl
                    have hrot := ((Geometry.Basic.FourPointCocircular.rotate hbad).rotate).rotate
                    exact hpNoFour l i j hil'.symm hij' hjl'.symm (by
                      simpa [refined] using hrot)
            | succ k =>
                cases l using Fin.cases with
                | zero =>
                    have hij' : i ≠ j := by simpa using hij
                    have hjk' : j ≠ k := by simpa using hjk
                    have hik' : i ≠ k := by simpa using hik
                    exact hpNoFour i j k hij' hjk' hik' (by
                      simpa [refined] using hbad)
                | succ l =>
                    have hij' : i ≠ j := by simpa using hij
                    have hik' : i ≠ k := by simpa using hik
                    have hil' : i ≠ l := by simpa using hil
                    have hjk' : j ≠ k := by simpa using hjk
                    have hjl' : j ≠ l := by simpa using hjl
                    have hkl' : k ≠ l := by simpa using hkl
                    exact h.no_four i j k l hij' hik' hil' hjk' hjl' hkl' (by
                      simpa [refined] using hbad)
  · intro i j k hij hjk hik hboundary
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j =>
            cases k using Fin.cases with
            | zero => exact (hik rfl).elim
            | succ k =>
                have hjk' : j ≠ k := by simpa using hjk
                exact hpNoBoundary j k hjk'
                  (Geometry.Basic.BoundaryCircumcenter.rotate hboundary)
    | succ i =>
        cases j using Fin.cases with
        | zero =>
            cases k using Fin.cases with
            | zero => exact (hjk rfl).elim
            | succ k =>
                have hki : k ≠ i := by simpa using hik.symm
                exact hpNoBoundary k i hki
                  ((Geometry.Basic.BoundaryCircumcenter.rotate hboundary).rotate)
        | succ j =>
            cases k using Fin.cases with
            | zero =>
                have hij' : i ≠ j := by simpa using hij
                exact hpNoBoundary i j hij' hboundary
            | succ k =>
                have hij' : i ≠ j := by simpa using hij
                have hjk' : j ≠ k := by simpa using hjk
                have hik' : i ≠ k := by simpa using hik
                exact h.no_boundary_three i j k hij' hjk' hik' (by
                  simpa [refined] using hboundary)

/-- A finite perturbation with the extra final label fixed at the origin.
Only the first n labels are covering sites. -/
private theorem exists_perturbation_with_fixed_origin :
    ∀ {n : ℕ} (centers : Fin n → Point),
      (∀ i, inUnitDisk (centers i)) →
      ∀ δ : ℝ, 0 < δ →
      ∃ extended : Fin (n + 1) → Point,
        extended (Fin.last n) = (0, 0) ∧
        (∀ i : Fin n, inUnitDisk (extended i.castSucc)) ∧
        (∀ i : Fin n, length (vsub (centers i) (extended i.castSucc)) < δ) ∧
        SiteGeneralPosition extended := by
  intro n
  induction n with
  | zero =>
      intro centers hcenters δ hδ
      refine ⟨fun _ => (0, 0), rfl, ?_, ?_, ?_⟩
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · have hfin (i j : Fin (0 + 1)) : i = j := by
          apply Fin.ext
          have hi := i.isLt
          have hj := j.isLt
          omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i j _; exact hfin i j
        · intro i j k hij _ _; exact False.elim (hij (hfin i j))
        · intro i j k l hij _ _ _ _ _; exact False.elim (hij (hfin i j))
        · intro i j k hij _ _; exact False.elim (hij (hfin i j))
  | succ n ih =>
      intro centers hcenters δ hδ
      let tail : Fin n → Point := fun i => centers i.succ
      obtain ⟨old, horigin, hinside, hmove, hgp⟩ :=
        ih tail (fun i => hcenters i.succ) δ hδ
      obtain ⟨p, hpinside, hpmove, hpdiff, hp3, hp4, _hpold, hpboundary⟩ :=
        exists_general_position_extension_within_disk old hgp.injective hgp.no_three
          hgp.no_boundary_three (centers 0) δ hδ (hcenters 0)
      let refined : Fin (n + 1 + 1) → Point := Fin.cons p old
      refine ⟨refined, ?_, ?_, ?_, generalPosition_cons hgp p hpdiff hp3 hp4 hpboundary⟩
      · have hlast : Fin.last (n + 1) = (Fin.last n).succ := by
          apply Fin.ext
          rfl
        rw [hlast]
        simpa only [refined, Fin.cons_succ] using horigin
      · intro i
        cases i using Fin.cases with
        | zero => simpa [refined] using hpinside
        | succ i => simpa [refined] using hinside i
      · intro i
        cases i using Fin.cases with
        | zero => simpa [refined] using hpmove
        | succ i => simpa [refined, tail] using hmove i

theorem exists_origin_generic_perturbation {n : ℕ} (centers : Fin n → Point)
    (hcenters : ∀ i, inUnitDisk (centers i)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ moved : Fin n → Point,
      (∀ i, inUnitDisk (moved i)) ∧
      (∀ i, length (vsub (centers i) (moved i)) < δ) ∧
      SiteGeneralPosition moved ∧
      (∀ i, moved i ≠ (0, 0)) ∧
      (∀ i j, i ≠ j → orientation (0, 0) (moved i) (moved j) ≠ 0) := by
  obtain ⟨extended, horigin, hinside, hmove, hgp⟩ :=
    exists_perturbation_with_fixed_origin centers hcenters δ hδ
  let moved : Fin n → Point := fun i => extended i.castSucc
  refine ⟨moved, hinside, hmove, hgp.comp Fin.castSucc (Fin.castSucc_injective n), ?_, ?_⟩
  · intro i hi
    have he : extended i.castSucc = extended (Fin.last n) := hi.trans horigin.symm
    exact Fin.castSucc_ne_last i (hgp.injective he)
  · intro i j hij
    have hne : i.castSucc ≠ j.castSucc := (Fin.castSucc_injective n).ne hij
    have h := hgp.no_three (Fin.last n) i.castSucc j.castSucc
      (Fin.castSucc_ne_last i).symm hne (Fin.castSucc_ne_last j).symm
    rw [horigin] at h
    simpa only [orientation, Geometry.Basic.PerturbationCurve.orientation, cross, vsub, moved] using h

/-- Fixed-ceiling radial normalization leaves enough room to impose origin
genericity while keeping the covering radius strictly below the SAME ceiling.
No new site is used to cover the disk. -/
theorem strict_cover_origin_normalized {n : ℕ} {centers : Fin n → Point} {r R : ℝ}
    (hc : covers n centers r) (hrR : r < R) (hR : R < 1) :
    ∃ (ρ : ℝ) (moved : Fin n → Point), r < ρ ∧ ρ < R ∧
      Geometry.Radial.RadialNormalization.NormalizedCover moved ρ ∧
      (∀ i, moved i ≠ (0, 0)) ∧
      (∀ i j, i ≠ j → orientation (0, 0) (moved i) (moved j) ≠ 0) := by
  obtain ⟨σ, old, hrσ, hσR, hold, hnormal⟩ :=
    Geometry.Radial.RadialNormalization.strict_cover_has_fixed_radial_general_position hc hrR hR
  have hR0 : 0 < R := hc.1.trans_lt hrR
  let ρ := (σ + R) / 2
  have hσρ : σ < ρ := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hρ0 : 0 < ρ := hold.1.trans_lt hσρ
  have hradR : 0 < 1 - R ^ 2 := by nlinarith
  have hradρ : 0 < 1 - ρ ^ 2 := by nlinarith
  let L := Real.sqrt (1 - R ^ 2)
  let M := Real.sqrt (1 - ρ ^ 2)
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hLsq : L ^ 2 = 1 - R ^ 2 := Real.sq_sqrt hradR.le
  have hMsq : M ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hradρ.le
  have hLM : L < M := by
    have hrhosq : ρ ^ 2 < R ^ 2 := by nlinarith
    exact Real.sqrt_lt_sqrt hradR.le (by linarith)
  let δ := min (ρ - σ) (M - L) / 2
  have hδ : 0 < δ := by
    exact div_pos (lt_min (sub_pos.mpr hσρ) (sub_pos.mpr hLM)) (by norm_num)
  have hδcover : δ ≤ (ρ - σ) / 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδwall : δ ≤ (M - L) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have holdDisk (i : Fin n) : inUnitDisk (old i) := by
    apply (unitDisk_iff _).mpr
    nlinarith [hnormal.radial_wall i, sq_nonneg R]
  obtain ⟨moved, _hmovedDisk, hmove, hgp, hnonzero, horigin⟩ :=
    exists_origin_generic_perturbation old holdDisk δ hδ
  have hcover : covers n moved ρ := covers_stable_under_center_moves hold hδ.le
    (fun i => (hmove i).le) (by linarith)
  have hwall (i : Fin n) : sqNorm (moved i) < 1 - ρ ^ 2 := by
    have holdLen : length (old i) ≤ L :=
      length_le_of_sq_le hL0 (by rw [hLsq]; exact (hnormal.radial_wall i).le)
    have htriangle := length_vsub_triangle (moved i) (old i) (0, 0)
    rw [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,
      Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,
      length_vsub_swap (moved i) (old i)] at htriangle
    have hlen : length (moved i) < M := by linarith [hmove i]
    nlinarith [length_nonneg (moved i), length_sq (moved i)]
  exact ⟨ρ, moved, hrσ.trans hσρ, hρR,
    ⟨hcover, hwall, hgp.injective, hgp.no_three, hgp.no_four, hgp.no_boundary_three⟩,
    hnonzero, horigin⟩

/-- The actual irredundant subset inherits all origin-relative genericity.
The extra fixed origin used in the construction is absent from this record. -/
theorem prepare_origin_generic {centers : Fin 19 → Point} {r : ℝ}
    (hc : covers 19 centers r) (hr : r < radius) :
    ∃ ρ : ℝ, r < ρ ∧ ρ < radius ∧
      ∃ C : PreparedRadialCover 19 ρ,
        (∀ i, C.center i ≠ (0, 0)) ∧
        (∀ i j, i ≠ j → orientation (0, 0) (C.center i) (C.center j) ≠ 0) := by
  classical
  obtain ⟨ρ, d, hrρ, hρ, hd, hd0, hdorigin⟩ :=
    strict_cover_origin_normalized hc hr DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_lt_one
  obtain ⟨s, hs, hsn, hscover, hsprivate⟩ := exists_irredundant_subcover hd.covering
  let f : Fin s.card → Fin 19 := fun i => (s.equivFin.symm i).val
  have hf : Function.Injective f := by
    intro i j hij
    exact s.equivFin.symm.injective (Subtype.ext hij)
  have hgp : SiteGeneralPosition d :=
    ⟨hd.distinct, hd.no_three_collinear, hd.no_four_cocircular,
      hd.no_boundary_circumcenter⟩
  let C : PreparedRadialCover 19 ρ := {
    m := s.card
    positive := Finset.card_pos.mpr hs
    within_budget := hsn
    center := restrictCenters d s
    cover := covers_restrict hscover
    private_points := private_restrict hsprivate
    normalized := fun i => (unitDisk_iff _).mpr
      (by have := hd.radial_wall (f i); change sqNorm (d (f i)) ≤ 1; nlinarith [sq_nonneg ρ])
    general_position := hgp.comp f hf
    radial_wall := fun i => hd.radial_wall (f i)
  }
  refine ⟨ρ, hrρ, hρ, C, ?_, ?_⟩
  · intro i
    exact hd0 (f i)
  · intro i j hij
    exact hdorigin (f i) (f j) (hf.ne hij)

end
end DiskCovering.N19.Lower.Classification.OriginGenericity
