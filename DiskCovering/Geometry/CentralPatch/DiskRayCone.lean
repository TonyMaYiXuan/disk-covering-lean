module

public import DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps
public import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
public import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle

@[expose] public section

/-!
The exact directional footprint of an actual closed disk avoiding the origin.

For a center c and 0 <= R < length c the full-turn width is
  arcsin (R / length c) / pi.
Every positive ray meeting that disk belongs to the corresponding periodic
cap. The center of this cap is selected once from the actual polar direction
of c. No angular ordering, circle sampling or assumed footprint is used.

The local analytic step reuses RelativeBoundaryAngle after scaling the
actual disk by 1 / length c.  The integral period is recovered from equality
of the two actual polar representations via cos_eq_one_iff.
-/

namespace DiskCovering.Geometry.CentralPatch.DiskRayCone
open DiskCovering.Geometry.Basic (blend length sqNorm sqNorm_nonneg vsmul vsub)
open Wheel.PolarChordDistance Wheel.RelativeBoundaryAngle DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

def phase (c : Point) : ℝ :=
  if hc : 0<length c then Classical.choose (FiniteComplex.FiniteSectorPacking.exists_phase hc) else 0

def center (c : Point) : ℝ := phase c/(2*Real.pi)

def aperture (R L : ℝ) : ℝ := Real.arcsin (R/L)/Real.pi
def width (c : Point) (R : ℝ) : ℝ := aperture R (length c)

theorem phase_mem (c : Point) : phase c∈Set.Ico (0:ℝ) (2*Real.pi) := by
  unfold phase
  split_ifs with hc
  · exact (Classical.choose_spec (FiniteComplex.FiniteSectorPacking.exists_phase hc)).1
  · exact ⟨le_rfl,by positivity⟩

theorem phase_rep (c : Point) (hc : 0<length c) :
    c=polarPoint (length c) (phase c) := by
  simpa [phase,hc] using (Classical.choose_spec (FiniteComplex.FiniteSectorPacking.exists_phase hc)).2

theorem center_mem (c : Point) : center c∈Set.Icc (0:ℝ) 1 := by
  have hp : 0<2*Real.pi := by positivity
  exact ⟨div_nonneg (phase_mem c).1 hp.le,
    ((div_lt_one hp).mpr (phase_mem c).2).le⟩

theorem aperture_nonneg {R L : ℝ} (hR : 0≤R) (hL : 0<L) : 0≤aperture R L := by
  have h := Real.arcsin_le_arcsin (div_nonneg hR hL.le)
  have ha : 0≤Real.arcsin (R/L) := by simpa only [Real.arcsin_zero] using h
  exact div_nonneg ha Real.pi_pos.le

theorem aperture_le_half (R L : ℝ) : aperture R L≤1/2 := by
  apply (div_le_iff₀ Real.pi_pos).mpr
  have h := (Real.arcsin_mem_Icc (R/L)).2
  linarith

theorem width_mem {c : Point} {R : ℝ} (hR : 0≤R) (hc : R<length c) :
    width c R∈Set.Icc (0:ℝ) 1 :=
  ⟨aperture_nonneg hR (hR.trans_lt hc),(aperture_le_half R (length c)).trans (by norm_num)⟩

theorem aperture_mono_radius {R S L : ℝ} (hL : 0<L) (hRS : R≤S) :
    aperture R L≤aperture S L :=
  div_le_div_of_nonneg_right
    (Real.arcsin_le_arcsin (div_le_div_of_nonneg_right hRS hL.le)) Real.pi_pos.le

theorem aperture_antitone_distance {R L M : ℝ}
    (hR : 0≤R) (hL : 0<L) (hLM : L≤M) : aperture R M≤aperture R L := by
  have hM := hL.trans_le hLM
  have hratio : R/M≤R/L := by
    apply (div_le_div_iff₀ hM hL).mpr
    exact mul_le_mul_of_nonneg_left hLM hR
  exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hratio) Real.pi_pos.le

theorem width_mono_radius {c : Point} {R S : ℝ}
    (hc : 0<length c) (hRS : R≤S) : width c R≤width c S :=
  aperture_mono_radius hc hRS

theorem periodicCap_mono {a w W t : ℝ}
    (hw : w≤W) (h : FiniteComplex.FiniteCircularCaps.PeriodicCap a w t) :
    FiniteComplex.FiniteCircularCaps.PeriodicCap a W t := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.trans (by linarith)⟩

theorem sqDist_smul (a : ℝ) (p q : Point) :
    sqDist (vsmul a p) (vsmul a q)=a^2*sqDist p q := by
  dsimp [sqDist,vsmul]
  ring

theorem length_positive_ray {scale : ℝ} (hscale : 0<scale) (t : ℝ) :
    length (vsmul scale (boundaryPoint t))=scale := by
  have hnorm : sqNorm (vsmul scale (boundaryPoint t))=scale^2 := by
    calc
      _ = scale^2*sqNorm (boundaryPoint t) := by dsimp [sqNorm,vsmul]; ring
      _ = scale^2 := by rw [boundaryPoint_sqNorm,mul_one]
  unfold length
  rw [hnorm,Real.sqrt_sq_eq_abs,abs_of_pos hscale]

theorem scaled_center (c : Point) (hc : 0<length c) :
    vsmul (1/length c) c=unitPoint (phase c) := by
  have hx := congrArg Prod.fst (phase_rep c hc)
  have hy := congrArg Prod.snd (phase_rep c hc)
  apply Prod.ext
  · simp only [vsmul, unitPoint, polarPoint, one_mul]
    change c.1=length c*Real.cos (phase c) at hx
    rw [hx]
    field_simp [hc.ne']
  · simp only [vsmul, unitPoint, polarPoint, one_mul]
    change c.2=length c*Real.sin (phase c) at hy
    rw [hy]
    field_simp [hc.ne']

theorem scaled_disk {c p : Point} {R : ℝ}
    (hR : 0≤R) (hc : R<length c) (hp : sqDist p c≤R^2) :
    sqDist (vsmul (1/length c) p) (unitPoint (phase c))≤
      4*(R/(2*length c))^2 := by
  have hL := hR.trans_lt hc
  rw [← scaled_center c hL,sqDist_smul]
  calc
    (1/length c)^2*sqDist p c≤(1/length c)^2*R^2 :=
      mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = 4*(R/(2*length c))^2 := by field_simp [hL.ne']; ring

/-- Generic period bridge for an actual ray point with an arbitrary real
phase window. The angle center α need not lie in the principal turn. -/
theorem periodicCap_of_phase {p : Point} {α φ scale t w : ℝ}
    (hpolar : p=polarPoint (length p) φ)
    (hray : p=vsmul scale (boundaryPoint t)) (hscale : 0<scale)
    (hwindow : |φ-α|≤Real.pi*w) :
    FiniteComplex.FiniteCircularCaps.PeriodicCap (α/(2*Real.pi)) w t := by
  have hlen : length p=scale := by rw [hray,length_positive_ray hscale]
  have hp : 0<length p := by rw [hlen]; exact hscale
  have hother : p=polarPoint (length p) (2*Real.pi*t) := by
    calc
      p=vsmul scale (boundaryPoint t) := hray
      _ = polarPoint (length p) (2*Real.pi*t) := by rw [hlen]; rfl
  have heq : polarPoint (length p) (2*Real.pi*t)=polarPoint (length p) φ :=
    hother.symm.trans hpolar
  have hcos : Real.cos (2*Real.pi*t)=Real.cos φ :=
    mul_left_cancel₀ hp.ne' (congrArg Prod.fst heq)
  have hsin : Real.sin (2*Real.pi*t)=Real.sin φ :=
    mul_left_cancel₀ hp.ne' (congrArg Prod.snd heq)
  have hcosdiff : Real.cos (2*Real.pi*t-φ)=1 := by
    rw [Real.cos_sub,hcos,hsin]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff (2*Real.pi*t-φ)).mp hcosdiff
  have hpi : 0<2*Real.pi := by positivity
  have hfrac : t-α/(2*Real.pi)-(k:ℝ)=(φ-α)/(2*Real.pi) := by
    calc
      t-α/(2*Real.pi)-(k:ℝ)=
          (2*Real.pi*t-α-(k:ℝ)*(2*Real.pi))/(2*Real.pi) := by
        field_simp [hpi.ne']
      _ = (φ-α)/(2*Real.pi) := by congr 1; linarith
  refine ⟨k,?_⟩
  rw [hfrac,abs_div,abs_of_pos hpi]
  calc
    |φ-α|/(2*Real.pi)≤(Real.pi*w)/(2*Real.pi) :=
      div_le_div_of_nonneg_right hwindow hpi.le
    _ = w/2 := by field_simp [Real.pi_ne_zero]

def normalizeCenter (a : ℝ) : ℝ := a-(Int.floor a:ℝ)

theorem normalizeCenter_mem (a : ℝ) : normalizeCenter a∈Set.Icc (0:ℝ) 1 := by
  change (0 : ℝ) ≤ Int.fract a ∧ Int.fract a ≤ 1
  exact ⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩

theorem periodicCap_normalize_iff (a w t : ℝ) :
    FiniteComplex.FiniteCircularCaps.PeriodicCap (normalizeCenter a) w t ↔
      FiniteComplex.FiniteCircularCaps.PeriodicCap a w t := by
  have hnorm : normalizeCenter a + (Int.floor a : ℝ) = a := by
    exact Int.fract_add_floor a
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k-Int.floor a,?_⟩
    have heq : t - a - ((k - Int.floor a : ℤ) : ℝ) =
        t - normalizeCenter a - (k : ℝ) := by
      push_cast
      linarith
    rwa [heq]
  · rintro ⟨k,hk⟩
    refine ⟨k+Int.floor a,?_⟩
    have heq : t - normalizeCenter a - ((k + Int.floor a : ℤ) : ℝ) =
        t - a - (k : ℝ) := by
      push_cast
      linarith
    rwa [heq]

theorem periodicCap_of_phase_normalized {p : Point} {α φ scale t w : ℝ}
    (hpolar : p=polarPoint (length p) φ)
    (hray : p=vsmul scale (boundaryPoint t)) (hscale : 0<scale)
    (hwindow : |φ-α|≤Real.pi*w) :
    FiniteComplex.FiniteCircularCaps.PeriodicCap (normalizeCenter (α/(2*Real.pi))) w t :=
  (periodicCap_normalize_iff _ _ _).mpr (periodicCap_of_phase hpolar hray hscale hwindow)

/-- An actual positive ray point in the actual disk belongs to its exact
full-turn periodic cap, including tangency and radius-zero endpoints. -/
theorem ray_mem_of_rep {c p : Point} {R scale t : ℝ}
    (hR : 0≤R) (hc : R<length c) (hscale : 0<scale)
    (hp : p=vsmul scale (boundaryPoint t)) (hd : sqDist p c≤R^2) :
    FiniteComplex.FiniteCircularCaps.PeriodicCap (center c) (width c R) t := by
  have hL : 0<length c := hR.trans_lt hc
  have h2L : 0<2*length c := by positivity
  let q := vsmul (1/length c) p
  let r := R/(2*length c)
  have hr0 : 0≤r := div_nonneg hR h2L.le
  have hrhalf : r<1/2 := by
    apply (div_lt_iff₀ h2L).mpr
    linarith
  have hclose : sqDist q (unitPoint (phase c))≤4*r^2 := scaled_disk hR hc hd
  have hproj := projection_pos_of_close hr0 hrhalf hclose
  have hqpos := length_pos_of_projection hproj
  let φ := angleLift q (phase c)
  have hlift : q=polarPoint (length q) φ := angleLift_represents hproj
  have hwindow : |φ-phase c|≤Real.arcsin (R/length c) := by
    have h := angleLift_cap hr0 hrhalf hclose
    have hratio : 2*r=R/length c := by dsimp [r]; field_simp [hL.ne']
    simpa only [hratio] using h
  have hqray : q=vsmul (scale/length c) (boundaryPoint t) := by
    dsimp [q]
    rw [hp]
    apply Prod.ext <;> dsimp [vsmul] <;> ring
  have hμ : 0<scale/length c := div_pos hscale hL
  apply periodicCap_of_phase (α := phase c) (w := width c R) hlift hqray hμ
  calc
    |φ-phase c|≤Real.arcsin (R/length c) := hwindow
    _ = Real.pi*width c R := by
      dsimp [width,aperture]
      field_simp [Real.pi_ne_zero]

theorem ray_mem {c : Point} {R scale t : ℝ}
    (hR : 0≤R) (hc : R<length c) (hscale : 0<scale)
    (hd : sqDist (vsmul scale (boundaryPoint t)) c≤R^2) :
    FiniteComplex.FiniteCircularCaps.PeriodicCap (center c) (width c R) t :=
  ray_mem_of_rep hR hc hscale rfl hd

/-- Exact convexity of a closed Euclidean disk in squared-distance form. -/
theorem blend_in_disk {p q c : Point} {a R : ℝ}
    (ha0 : 0≤a) (ha1 : a≤1)
    (hp : sqDist p c≤R^2) (hq : sqDist q c≤R^2) :
    sqDist (blend a p q) c≤R^2 := by
  have hid : sqDist (blend a p q) c=
      a*sqDist p c+(1-a)*sqDist q c-a*(1-a)*sqDist p q := by
    dsimp [sqDist,blend]
    ring
  have h1 := mul_le_mul_of_nonneg_left hp ha0
  have h2 := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr ha1)
  have h3 := mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr ha1))
    (sqNorm_nonneg (vsub p q))
  rw [hid]
  change 0≤a*(1-a)*sqDist p q at h3
  nlinarith

theorem blend_ray_mem {p q c : Point} {a R scale t : ℝ}
    (hR : 0≤R) (hc : R<length c) (ha0 : 0≤a) (ha1 : a≤1) (hscale : 0<scale)
    (hrep : blend a p q=vsmul scale (boundaryPoint t))
    (hp : sqDist p c≤R^2) (hq : sqDist q c≤R^2) :
    FiniteComplex.FiniteCircularCaps.PeriodicCap (center c) (width c R) t :=
  ray_mem_of_rep hR hc hscale hrep (blend_in_disk ha0 ha1 hp hq)

/-- The footprint may be enlarged to any certified capacity width. -/
theorem ray_mem_of_width_le {c : Point} {R scale t W : ℝ}
    (hR : 0≤R) (hc : R<length c) (hscale : 0<scale)
    (hd : sqDist (vsmul scale (boundaryPoint t)) c≤R^2)
    (hw : width c R≤W) : FiniteComplex.FiniteCircularCaps.PeriodicCap (center c) W t :=
  periodicCap_mono hw (ray_mem hR hc hscale hd)

/-- A finite actual family of origin-avoiding disks meeting every positive
ray has at least one full turn of total directional capacity. -/
theorem one_le_sum_widths {ι : Type*} [Fintype ι]
    (c : ι → Point) (R : ι → ℝ)
    (hR : ∀ i,0≤R i) (hc : ∀ i,R i<length (c i))
    (hcover : ∀ t∈Set.Icc (0:ℝ) 1,∃ i,∃ scale : ℝ,0<scale ∧
      sqDist (vsmul scale (boundaryPoint t)) (c i)≤(R i)^2) :
    1≤∑ i,width (c i) (R i) := by
  apply FiniteComplex.FiniteCircularCaps.one_le_sum_widths (fun i => center (c i))
    (fun i => width (c i) (R i)) (fun i => center_mem (c i))
    (fun i => width_mem (hR i) (hc i))
  intro t ht
  obtain ⟨i,scale,hscale,hd⟩ := hcover t ht
  exact ⟨i,ray_mem (hR i) (hc i) hscale hd⟩


end
end DiskCovering.Geometry.CentralPatch.DiskRayCone
