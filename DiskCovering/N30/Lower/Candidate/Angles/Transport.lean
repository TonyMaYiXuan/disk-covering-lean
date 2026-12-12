module

public import DiskCovering.N30.Lower.Candidate.Angles.Complete
public import DiskCovering.N30.Lower.Candidate.Quantitative
public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
meta import DiskCovering.N30.Lower.Candidate.Angles.Complete
meta import DiskCovering.N30.Lower.Candidate.Quantitative
meta import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Angles
open Root (upperRadius upperRadiusQ)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (Rotation)

open DiskCovering.N30.Lower.Candidate.Stress Force.Stress DiskCovering.N30.Lower.Candidate.Bernstein Energy.Simplex.SignedCircleCertificate
open scoped BigOperators
noncomputable section

theorem original_sharp_cap : 2*Real.arcsin upperRadius ≤ (originalCap : ℝ) := by
  have hs : DiskCovering.Exact.Interval.RationalTrig.checkSinRadian (originalCap/2) upperRadiusQ 1=true := by native_decide
  have hz := (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hs).1
  have ha := (Real.arcsin_le_iff_le_sin (x:=upperRadius) (y:=(originalCap : ℝ)/2)
    (by constructor <;> norm_num [upperRadius,upperRadiusQ])
    (by constructor <;> norm_num [originalCap] <;> linarith [Real.pi_gt_three])).2
    (by simpa only [upperRadius,Rat.cast_div,Rat.cast_ofNat] using hz)
  linarith

theorem physical_gap_cap {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho ≤ upperRadius) (i : Fin D.B) : 2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) i ≤ (originalCap : ℝ) := by
  have hh := (le_div_iff₀ Real.pi_pos).mp ((Energy.Analytic.RadialStrictVoronoiCover.arc_le_arcsin_of_le D) hU i)
  linarith only [original_sharp_cap,hh]

abbrev Symmetry := Fin 4
def permTable (g : Symmetry) := permutations.getD g.val #[]
def reindexed (g : Symmetry) (v : Fin 30) : Fin 30 :=
  ⟨((permTable g).getD v.val 30)%30,Nat.mod_lt _ (by decide)⟩
def boundarySite (j : Anchor) : Fin 30 := Fin.castAdd 14 j
def reversed (g : Symmetry) : Bool := g.val=1 || g.val=2
def mappedOuter (g : Symmetry) (j : Anchor) : Anchor :=
  ⟨((reindexed g (boundarySite j)).val)%16,Nat.mod_lt _ (by decide)⟩
def mappedAnchor (g : Symmetry) (j : Anchor) := if reversed g then mappedOuter g (j+1) else mappedOuter g j
def mappedGap (g : Symmetry) (j : Anchor) := if reversed g then mappedAnchor g (j+1) else mappedAnchor g j

theorem label_transport : (∀ g : Symmetry, ∀ i : Fin 30, (reindexed g i).val=(permTable g).getD i.val 30) ∧
    (∀ g : Symmetry, ∀ j : Anchor,
      (reindexed g (boundarySite j)=boundarySite (mappedAnchor g j) ∧
        reindexed g (boundarySite (j+1))=boundarySite (mappedAnchor g j+1)) ∨
      (reindexed g (boundarySite j)=boundarySite (mappedAnchor g j+1) ∧
        reindexed g (boundarySite (j+1))=boundarySite (mappedAnchor g j))) ∧
    (∀ g : Symmetry, ∀ j : Anchor, if reversed g then mappedAnchor g (j+1)+1=mappedAnchor g j
      else mappedAnchor g j+1=mappedAnchor g (j+1)) ∧
    (∀ g : Symmetry, ∀ i j : Anchor, mappedGap g i=mappedGap g j → i=j) := by native_decide

def iso (g : Symmetry) (φ : Anchor → ℝ) (p : Point) : Point :=
  let t := -φ (mappedAnchor g 0)
  let rot : Rotation := ⟨Real.cos t,Real.sin t,Real.cos_sq_add_sin_sq t⟩
  let u := rot.apply p
  if reversed g then (u.1,-u.2) else u

theorem iso_distance (g : Symmetry) (φ : Anchor → ℝ) (p q : Point) :
    sqDist (iso g φ p) (iso g φ q) = sqDist p q := by
  let t := -φ (mappedAnchor g 0)
  let rot : Rotation := ⟨Real.cos t,Real.sin t,Real.cos_sq_add_sin_sq t⟩
  have hr := rot.sqDist_apply p q
  by_cases h : reversed g=true
  · change sqDist (if reversed g then ((rot.apply p).1,-(rot.apply p).2) else rot.apply p)
      (if reversed g then ((rot.apply q).1,-(rot.apply q).2) else rot.apply q) = _
    rw [ite_eq_left h,ite_eq_left h,← hr]
    dsimp [sqDist]
    ring
  · simpa only [iso,ite_eq_right h,rot,t] using hr

def rawPhase (g : Symmetry) (φ : Anchor → ℝ) (j : Anchor) := if reversed g then
  φ (mappedAnchor g 0)-φ (mappedAnchor g j) else φ (mappedAnchor g j)-φ (mappedAnchor g 0)
def gapTurns (g : Symmetry) (φ : Anchor → ℝ) (j : Anchor) := cyclicGap φ (mappedGap g j)/(2*Real.pi)
def turns (g : Symmetry) (φ : Anchor → ℝ) := earlier (gapTurns g φ)

theorem cap_transport {m : Data} (g : Symmetry) (φ : Anchor → ℝ)
    (hlo : ∀ i, 0≤cyclicGap φ i) (hhi : Capped φ) : CappedTurns (circle m) (gapTurns g φ) (turns g φ) := by
  constructor
  · exact fun j => div_nonneg (hlo _) (by positivity)
  · intro j
    apply cap_contains_radians
    simpa only [originalCap, Rat.cast_div, Rat.cast_ofNat] using hhi (mappedGap g j)
  · let E : Anchor ≃ Anchor := Equiv.ofBijective (mappedGap g) ((Finite.injective_iff_bijective).mp (label_transport.2.2.2 g))
    have he : ∑ j, cyclicGap φ (mappedGap g j)=∑ j,cyclicGap φ j := Equiv.sum_comp E _
    simp only [gapTurns,← Finset.sum_div,he,cyclic_sum,div_self (by positivity : 2*Real.pi≠0)]
  · intro i
    simp [turns,earlier,prefixSet,Finset.sum_filter]

theorem phase_step (g : Symmetry) (φ : Anchor → ℝ) (j : Anchor) :
    2*Real.pi*gapTurns g φ j = rawPhase g φ (j+1)-rawPhase g φ j +
      if (mappedGap g j).val=15 then 2*Real.pi else 0 := by
  have he := label_transport.2.2.1 g j
  have hpi : 2*Real.pi ≠ 0 := by positivity
  by_cases h : reversed g=true
  · simp only [h,ite_true] at he
    simp only [gapTurns,cyclicGap,rawPhase,mappedGap,h,ite_true,he,mul_div_cancel₀ _ hpi]
    ring
  · simp only [ite_eq_right h] at he
    simp only [gapTurns,cyclicGap,rawPhase,mappedGap,ite_eq_right h,he,mul_div_cancel₀ _ hpi]
    ring

theorem periods (g : Symmetry) (φ : Anchor → ℝ) (j : Anchor) :
    ∃ n : Nat, 2*Real.pi*turns g φ j=rawPhase g φ j+(n:ℝ)*(2*Real.pi) := by
  induction j using Fin.induction with
  | zero => exact ⟨0,by simp [turns,earlier,rawPhase]⟩
  | succ i ih =>
    obtain ⟨n,hn⟩ := ih
    have he : i.castSucc+1=i.succ := by
      have ha : ∀ i : Fin 15, i.castSucc+1=i.succ := by native_decide
      exact ha i
    have hs := phase_step g φ i.castSucc
    rw [he] at hs
    change 2*Real.pi*earlier (gapTurns g φ) i.castSucc = _ at hn
    change ∃ n : Nat, 2*Real.pi*earlier (gapTurns g φ) i.succ = _
    rw [earlier_succ,mul_add,hn,hs]
    by_cases h : (mappedGap g i.castSucc).val=15
    · exact ⟨n+1,by simp only [ite_eq_left h,Nat.cast_add,Nat.cast_one]; ring⟩
    · exact ⟨n,by simp only [ite_eq_right h]; ring⟩

def polar (a : ℝ) : Point := (Real.cos a,Real.sin a)

theorem polar_transport (g : Symmetry) (φ : Anchor → ℝ) (j : Anchor) :
    iso g φ (polar (φ (mappedAnchor g j)))=polar (2*Real.pi*turns g φ j) := by
  obtain ⟨n,hn⟩ := periods g φ j
  rw [hn]
  by_cases h : reversed g=true <;> apply Prod.ext <;>
    simp [polar,iso,rawPhase,h,Geometry.Basic.Rotation.apply,Real.cos_sub,Real.sin_sub,Real.cos_add_nat_mul_two_pi,
      Real.sin_add_nat_mul_two_pi] <;> ring

end
end DiskCovering.N30.Lower.Candidate.Angles
