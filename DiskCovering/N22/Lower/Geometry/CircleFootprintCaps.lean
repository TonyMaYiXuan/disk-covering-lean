module

public import DiskCovering.Geometry.CentralPatch.DiskRayCone

@[expose] public section

/-!
The actual footprint of a physical disk on a concentric reference circle.
The circle radius is q*R and the disk radius is R.  The arccosine expression
is derived from the same center and circle point; it is allowed to be zero
or greater than a half-turn.  A finite cover then gives a full-turn resource.
-/

namespace DiskCovering.N22.Lower.Geometry.CircleFootprintCaps
open DiskCovering.Geometry.Basic (dot dot_comm length length_nonneg length_sq sqDist_eq sqNorm sqNorm_eq_zero_iff vsmul)

open DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.CentralPatch.DiskRayCone DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

def footprint (q d : ℝ) : ℝ :=
  Real.arccos ((d^2+q^2-1)/(2*d*q))/Real.pi

theorem footprint_mem (q d : ℝ) : footprint q d ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,?_⟩
  apply (div_le_iff₀ Real.pi_pos).2
  simpa using Real.arccos_le_pi ((d^2+q^2-1)/(2*d*q))

private theorem small_turn_bound {δ h : ℝ}
    (hδ : δ ∈ Set.Icc (-(1/2 : ℝ)) (1/2))
    (hcos : h ≤ Real.cos (2*Real.pi*δ)) :
    |δ| ≤ (Real.arccos h/Real.pi)/2 := by
  have habs : |2*Real.pi*δ| ≤ Real.pi := by
    apply abs_le.mpr
    constructor <;> nlinarith [hδ.1,hδ.2,Real.pi_pos]
  have hcosabs : Real.cos |2*Real.pi*δ|=Real.cos (2*Real.pi*δ) := by
    rcases le_total 0 (2*Real.pi*δ) with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn,Real.cos_neg]
  have ha := Real.arccos_le_arccos hcos
  rw [← hcosabs,Real.arccos_cos (abs_nonneg _) habs] at ha
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at ha
  have hπ : 0 < Real.pi := Real.pi_pos
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  apply (le_div_iff₀ hπ).2
  nlinarith

theorem periodicCap_of_cos {a t h : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcos : h ≤ Real.cos (2*Real.pi*(t-a))) :
    DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap a (Real.arccos h/Real.pi) t := by
  by_cases hlo : -(1/2 : ℝ) ≤ t-a
  · by_cases hhi : t-a ≤ 1/2
    · refine ⟨0,?_⟩
      simpa using small_turn_bound ⟨hlo,hhi⟩ hcos
    · have hδ : t-a-1 ∈ Set.Icc (-(1/2 : ℝ)) (1/2) := by
        constructor <;> linarith [ha.1,ha.2,ht.1,ht.2]
      have hc : Real.cos (2*Real.pi*(t-a-1))=Real.cos (2*Real.pi*(t-a)) := by
        rw [show 2*Real.pi*(t-a-1)=2*Real.pi*(t-a)-2*Real.pi by ring,Real.cos_sub]
        simp
      exact ⟨1,by simpa using small_turn_bound hδ (by rwa [hc])⟩
  · have hδ : t-a+1 ∈ Set.Icc (-(1/2 : ℝ)) (1/2) := by
      constructor <;> linarith [ha.1,ha.2,ht.1,ht.2]
    have hc : Real.cos (2*Real.pi*(t-a+1))=Real.cos (2*Real.pi*(t-a)) := by
      rw [show 2*Real.pi*(t-a+1)=2*Real.pi*(t-a)+2*Real.pi by ring,
        Real.cos_add_two_pi]
    refine ⟨-1,?_⟩
    simpa using small_turn_bound hδ (by rwa [hc])

/-- Exact footprint on the same physical concentric circle.  The disk
center is only required to be nonzero; it may lie inside its own disk. -/
theorem disk_cap {c : Point} {q R t : ℝ}
    (hq : 0 < q) (hR : 0 < R) (hc : 0 < length c)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hd : sqDist (vsmul (q*R) (boundaryPoint t)) c ≤ R^2) :
    DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (center c) (footprint q (length c/R)) t := by
  let L := length c
  let Q := phase c
  let p := vsmul (q*R) (boundaryPoint t)
  have hp : p=polarPoint (q*R) (2*Real.pi*t) := rfl
  have hcrep : c=polarPoint L Q := phase_rep c hc
  have hdot : dot c p=L*(q*R)*Real.cos (2*Real.pi*t-Q) := by
    have h := dot_polarPoint L (q*R) Q (2*Real.pi*t)
    rw [← hcrep,← hp] at h
    exact h
  have hpNorm : sqNorm p=(q*R)^2 := by rw [hp,sqNorm_polarPoint]
  have hidentity : sqDist p c=(q*R)^2+L^2-
      2*L*(q*R)*Real.cos (2*Real.pi*t-Q) := by
    rw [sqDist_eq,hpNorm,← length_sq c,dot_comm p c,hdot]
    ring
  have hL : 0 < L := hc
  have hratio : ((length c/R)^2+q^2-1)/(2*(length c/R)*q)=
      (L^2+(q*R)^2-R^2)/(2*L*(q*R)) := by
    dsimp [L]
    field_simp [hR.ne',hc.ne',hq.ne']
  have hcos : ((length c/R)^2+q^2-1)/(2*(length c/R)*q) ≤
      Real.cos (2*Real.pi*t-Q) := by
    rw [hratio]
    apply (div_le_iff₀ (by positivity : 0 < 2*L*(q*R))).2
    change sqDist p c ≤ R^2 at hd
    rw [hidentity] at hd
    nlinarith
  have hphase : 2*Real.pi*(t-center c)=2*Real.pi*t-Q := by
    dsimp [center,Q]
    field_simp [Real.pi_ne_zero]
  apply periodicCap_of_cos (center_mem c) ht
  rwa [hphase]

/-- This is the full continuous resource supplied by one actual circle.
Every covering disk contributes exactly once at its own physical radius.
-/
theorem one_le_sum_footprints {ι : Type*} [Fintype ι]
    (c : ι → Point) {q R : ℝ} (hq : 0 < q) (hR : 0 < R)
    (hc : ∀ i,0 < length (c i))
    (hcover : ∀ t∈Set.Icc (0 : ℝ) 1,∃ i,
      sqDist (vsmul (q*R) (boundaryPoint t)) (c i) ≤ R^2) :
    1 ≤ ∑ i,footprint q (length (c i)/R) := by
  apply DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths (fun i => center (c i))
    (fun i => footprint q (length (c i)/R)) (fun i => center_mem (c i))
    (fun i => footprint_mem q (length (c i)/R))
  intro t ht
  obtain ⟨i,hi⟩ := hcover t ht
  exact ⟨i,disk_cap hq hR (hc i) ht hi⟩

/-- The center at the origin needs its actual geometric value.  The
arccosine quotient alone would assign one half at `d=0`, which is wrong
both for a completely covered inner circle and a disjoint outer circle. -/
def fullFootprint (q d : ℝ) : ℝ :=
  if d=0 then if q≤1 then 1 else 0 else footprint q d

theorem fullFootprint_mem (q d : ℝ) :
    fullFootprint q d ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hd : d=0
  · by_cases hq : q≤1 <;> simp [fullFootprint,hd,hq]
  · simpa only [fullFootprint,ite_eq_right hd] using footprint_mem q d

theorem fullFootprint_eq {q d : ℝ} (hd : d≠0) :
    fullFootprint q d=footprint q d := by simp [fullFootprint,hd]

theorem fullFootprint_outer_zero {q d : ℝ}
    (hd : 0 ≤ d) (hq : 1 < q) (hfar : d+1 ≤ q) : fullFootprint q d=0 := by
  by_cases hz : d=0
  · simp [fullFootprint,hz,not_le_of_gt hq]
  have hd0 : 0 < d := lt_of_le_of_ne hd (Ne.symm hz)
  rw [fullFootprint_eq hz]
  have hprod : 0 ≤ (q-d-1)*(q-d+1) :=
    mul_nonneg (by linarith) (by linarith)
  have hc : 1 ≤ (d^2+q^2-1)/(2*d*q) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*d*q)).2
    nlinarith
  simp only [footprint,Real.arccos_of_one_le hc,zero_div]

theorem disk_cap_full {c : Point} {q R t : ℝ}
    (hq : 0 < q) (hR : 0 < R) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hd : sqDist (vsmul (q*R) (boundaryPoint t)) c ≤ R^2) :
    DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (center c) (fullFootprint q (length c/R)) t := by
  by_cases hz : length c=0
  · by_cases hq1 : q≤1
    · have hcap := periodicCap_of_cos (center_mem c) ht
        (Real.neg_one_le_cos (2*Real.pi*(t-center c)))
      simpa [fullFootprint,hz,hq1,Real.pi_ne_zero] using hcap
    · have hc0 : c=(0,0) := (sqNorm_eq_zero_iff c).mp (by
        rw [← length_sq,hz]
        norm_num)
      have hnorm : sqNorm (vsmul (q*R) (boundaryPoint t))=(q*R)^2 := by
        change sqNorm (polarPoint (q*R) (2*Real.pi*t))=(q*R)^2
        exact sqNorm_polarPoint _ _
      have hdist : sqDist (vsmul (q*R) (boundaryPoint t)) c=(q*R)^2 := by
        rw [hc0]
        simpa [sqDist,sqNorm] using hnorm
      rw [hdist] at hd
      have hqgt : 1 < q := lt_of_not_ge hq1
      have hmul : R < q*R := by nlinarith
      exact False.elim (by nlinarith [mul_pos hq hR])
  · have hc : 0 < length c := lt_of_le_of_ne (length_nonneg c) (Ne.symm hz)
    have hdiv : length c/R≠0 := div_ne_zero hz hR.ne'
    simpa only [fullFootprint,ite_eq_right hdiv] using disk_cap hq hR hc ht hd

/-- A circle-cover resource allowing arbitrary physical centers, including
the origin, with the origin branch treated exactly. -/
theorem one_le_sum_full_footprints {ι : Type*} [Fintype ι]
    (c : ι → Point) {q R : ℝ} (hq : 0 < q) (hR : 0 < R)
    (hcover : ∀ t∈Set.Icc (0 : ℝ) 1,∃ i,
      sqDist (vsmul (q*R) (boundaryPoint t)) (c i) ≤ R^2) :
    1 ≤ ∑ i,fullFootprint q (length (c i)/R) := by
  apply DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths (fun i => center (c i))
    (fun i => fullFootprint q (length (c i)/R)) (fun i => center_mem (c i))
    (fun i => fullFootprint_mem q (length (c i)/R))
  intro t ht
  obtain ⟨i,hi⟩ := hcover t ht
  exact ⟨i,disk_cap_full hq hR ht hi⟩

end
end DiskCovering.N22.Lower.Geometry.CircleFootprintCaps
