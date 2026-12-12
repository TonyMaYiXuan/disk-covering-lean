module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!
Radial cap geometry for finite covers.

The finite-cover argument takes a covering witness at the origin for an
arbitrary family indexed by Fin n. It proves an affine barrier and a vertical
chord section, then transports the section by an explicit orthonormal frame
to obtain the radial cap cell theorem.
-/

namespace DiskCovering.Geometry.Radial.RadialCapCore

noncomputable section

abbrev Point := ℝ × ℝ

def sqNorm (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2
def sqDist (p q : Point) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2
def dot (p q : Point) : ℝ := p.1 * q.1 + p.2 * q.2
def addPoint (p q : Point) : Point := (p.1 + q.1, p.2 + q.2)
def scale (t : ℝ) (p : Point) : Point := (t * p.1, t * p.2)
def blend (t : ℝ) (p q : Point) : Point :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)

theorem sqNorm_nonneg (p : Point) : 0 ≤ sqNorm p := by
  unfold sqNorm
  positivity

theorem sqDist_nonneg (p q : Point) : 0 ≤ sqDist p q := by
  unfold sqDist
  positivity

theorem sqDist_eq_zero_iff (p q : Point) : sqDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hx : (p.1 - q.1) ^ 2 = 0 := by
      dsimp [sqDist] at h
      nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have hy : (p.2 - q.2) ^ 2 = 0 := by
      dsimp [sqDist] at h
      nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    apply Prod.ext
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy)
  · rintro rfl
    simp [sqDist]

theorem sqDist_pos_of_ne {p q : Point} (h : p ≠ q) : 0 < sqDist p q := by
  have hz : sqDist p q ≠ 0 := fun hz => h ((sqDist_eq_zero_iff p q).mp hz)
  exact lt_of_le_of_ne (sqDist_nonneg p q) hz.symm

theorem sqNorm_scale (t : ℝ) (p : Point) :
    sqNorm (scale t p) = t ^ 2 * sqNorm p := by
  dsimp [sqNorm, scale]
  ring

theorem dot_blend (u : Point) (t : ℝ) (p q : Point) :
    dot u (blend t p q) = (1 - t) * dot u p + t * dot u q := by
  dsimp [dot, blend]
  ring

theorem dot_scale_left (t : ℝ) (p q : Point) :
    dot (scale t p) q = t * dot p q := by
  dsimp [dot, scale]
  ring

theorem sqDist_difference_blend (t : ℝ) (p q c d : Point) :
    sqDist (blend t p q) c - sqDist (blend t p q) d =
      (1 - t) * (sqDist p c - sqDist p d) +
        t * (sqDist q c - sqDist q d) := by
  dsimp [sqDist, blend]
  ring

theorem sqNorm_blend (t : ℝ) (p q : Point) :
    sqNorm (blend t p q) =
      (1 - t) * sqNorm p + t * sqNorm q - t * (1 - t) * sqDist p q := by
  dsimp [sqNorm, sqDist, blend]
  ring

theorem unitDisk_blend {p q : Point} {t : ℝ}
    (hp : sqNorm p ≤ 1) (hq : sqNorm q ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : sqNorm (blend t p q) ≤ 1 := by
  have h1t : 0 ≤ 1 - t := by linarith
  have hp' := mul_le_mul_of_nonneg_left hp h1t
  have hq' := mul_le_mul_of_nonneg_left hq ht0
  have herror : 0 ≤ t * (1 - t) * sqDist p q :=
    mul_nonneg (mul_nonneg ht0 h1t) (sqDist_nonneg p q)
  rw [sqNorm_blend]
  nlinarith

/-! ## Radial reflection: all identities use squared coordinates only. -/

theorem radial_reflection_identity
    (x c : Point) (ρ lam : ℝ)
    (hlam : lam = 1 ∨ lam * sqNorm c = 1 - ρ ^ 2) :
    sqDist x (scale lam c) - ρ ^ 2 =
      lam * (sqDist x c - ρ ^ 2) +
        (1 - lam) * (sqNorm x - 1) := by
  have hfactor :
      (sqDist x (scale lam c) - ρ ^ 2) -
        (lam * (sqDist x c - ρ ^ 2) + (1 - lam) * (sqNorm x - 1)) =
      (lam - 1) * (lam * sqNorm c + ρ ^ 2 - 1) := by
    dsimp [sqDist, sqNorm, scale]
    ring
  rcases hlam with hlam | hlam
  · rw [hlam] at hfactor ⊢
    linarith
  · have hzero : lam * sqNorm c + ρ ^ 2 - 1 = 0 := by linarith
    rw [hzero] at hfactor
    linarith

def radialFactor (ρ : ℝ) (c : Point) : ℝ :=
  if sqNorm c ≤ 1 - ρ ^ 2 then 1 else (1 - ρ ^ 2) / sqNorm c

def radialReflect (ρ : ℝ) (c : Point) : Point := scale (radialFactor ρ c) c

theorem radialFactor_pos (ρ : ℝ) (c : Point) (hρ : ρ ^ 2 < 1) :
    0 < radialFactor ρ c := by
  unfold radialFactor
  split_ifs with h
  · norm_num
  · have hk : 0 < 1 - ρ ^ 2 := by linarith
    have hc : 0 < sqNorm c := by linarith [lt_of_not_ge h]
    exact div_pos hk hc

theorem radialFactor_le_one (ρ : ℝ) (c : Point) (hρ : ρ ^ 2 < 1) :
    radialFactor ρ c ≤ 1 := by
  unfold radialFactor
  split_ifs with h
  · exact le_rfl
  · have hc : 0 < sqNorm c := by linarith [lt_of_not_ge h]
    apply (div_le_iff₀ hc).2
    linarith [lt_of_not_ge h]

theorem radialFactor_spec (ρ : ℝ) (c : Point) (hρ : ρ ^ 2 < 1) :
    radialFactor ρ c = 1 ∨
      radialFactor ρ c * sqNorm c = 1 - ρ ^ 2 := by
  unfold radialFactor
  split_ifs with h
  · exact Or.inl rfl
  · right
    have hc : 0 < sqNorm c := by linarith [lt_of_not_ge h]
    exact div_mul_cancel₀ _ hc.ne'

theorem radialReflect_sqNorm_le (ρ : ℝ) (c : Point) (hρ : ρ ^ 2 < 1) :
    sqNorm (radialReflect ρ c) ≤ 1 - ρ ^ 2 := by
  by_cases h : sqNorm c ≤ 1 - ρ ^ 2
  · simp only [radialReflect, radialFactor, ite_eq_left h, scale]
    simpa [sqNorm] using h
  · have hmul : radialFactor ρ c * sqNorm c = 1 - ρ ^ 2 := by
      have hc : 0 < sqNorm c := by linarith [lt_of_not_ge h]
      simp only [radialFactor, ite_eq_right h]
      exact div_mul_cancel₀ _ hc.ne'
    have hle := radialFactor_le_one ρ c hρ
    have hk : 0 ≤ 1 - ρ ^ 2 := by linarith
    calc
      sqNorm (radialReflect ρ c) =
          radialFactor ρ c * (radialFactor ρ c * sqNorm c) := by
            rw [radialReflect, sqNorm_scale]
            ring
      _ = radialFactor ρ c * (1 - ρ ^ 2) := by rw [hmul]
      _ ≤ 1 * (1 - ρ ^ 2) := mul_le_mul_of_nonneg_right hle hk
      _ = 1 - ρ ^ 2 := by ring

/-- A positive lower bound `a` on the finite radial factors supplies a
uniform squared-radius margin.  Taking `a = min_i radialFactor ρ (c_i)`
is the only finite-set step needed for an arbitrary original cover. -/
theorem radialReflect_cover_margin
    (x c : Point) (ρ r a : ℝ)
    (hρ : ρ ^ 2 < 1) (hx : sqNorm x ≤ 1)
    (hc : sqDist x c ≤ r ^ 2) (hr : r ^ 2 ≤ ρ ^ 2)
    (ha : a ≤ radialFactor ρ c) :
    sqDist x (radialReflect ρ c) ≤ ρ ^ 2 - a * (ρ ^ 2 - r ^ 2) := by
  let lam := radialFactor ρ c
  have hlam0 : 0 ≤ lam := (radialFactor_pos ρ c hρ).le
  have hlam1 : lam ≤ 1 := radialFactor_le_one ρ c hρ
  have hid := radial_reflection_identity x c ρ lam (radialFactor_spec ρ c hρ)
  have hc' := mul_le_mul_of_nonneg_left hc hlam0
  have hx' := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 1 - lam by linarith) (show sqNorm x - 1 ≤ 0 by linarith)
  have ha' := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ ρ ^ 2 - r ^ 2 by linarith)
  change sqDist x (scale lam c) ≤ ρ ^ 2 - a * (ρ ^ 2 - r ^ 2)
  dsimp [lam] at ha' hlam0 hlam1 hid hc' hx' ⊢
  nlinarith

def Covers {n : ℕ} (centers : Fin n → Point) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ x : Point, sqNorm x ≤ 1 → ∃ i, sqDist x (centers i) ≤ r ^ 2

/-- Radial reflection retains every original index and gives a uniform
strictly smaller covering radius than the radius used for normalization.
The original centers need not be in the unit disk and need not be distinct.
-/
theorem finite_reflected_cover {n : ℕ}
    (centers : Fin n → Point) (r ρ : ℝ)
    (hc : Covers centers r) (hr : r < ρ) (hρ : ρ ^ 2 < 1) :
    ∃ r' : ℝ, r ≤ r' ∧ r' < ρ ∧
      Covers (fun i => radialReflect ρ (centers i)) r' ∧
      (∀ i, sqNorm (radialReflect ρ (centers i)) ≤ 1 - ρ ^ 2) := by
  classical
  obtain ⟨i₀, _⟩ := hc.2 (0, 0) (by norm_num [sqNorm])
  let S := Finset.univ.image (fun i : Fin n => radialFactor ρ (centers i))
  have hSne : S.Nonempty := by
    refine ⟨radialFactor ρ (centers i₀), ?_⟩
    exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩
  let a := S.min' hSne
  have haPos : 0 < a := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
    change radialFactor ρ (centers i) = a at hi
    rw [← hi]
    exact radialFactor_pos ρ (centers i) hρ
  have haLe : ∀ i : Fin n, a ≤ radialFactor ρ (centers i) := by
    intro i
    have hi : radialFactor ρ (centers i) ∈ S :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact Finset.min'_le S (radialFactor ρ (centers i)) hi
  have haOne : a ≤ 1 := (haLe i₀).trans (radialFactor_le_one ρ (centers i₀) hρ)
  have hρPos : 0 < ρ := lt_of_le_of_lt hc.1 hr
  have hgap : 0 < ρ ^ 2 - r ^ 2 := by
    have hprod : 0 < (ρ - r) * (ρ + r) :=
      mul_pos (sub_pos.mpr hr) (by linarith [hc.1])
    nlinarith
  let q := ρ ^ 2 - a * (ρ ^ 2 - r ^ 2)
  have hrq : r ^ 2 ≤ q := by
    have hprod : 0 ≤ (1 - a) * (ρ ^ 2 - r ^ 2) :=
      mul_nonneg (by linarith) hgap.le
    dsimp [q]
    nlinarith
  have hq0 : 0 ≤ q := (sq_nonneg r).trans hrq
  have hqlt : q < ρ ^ 2 := by
    have hprod := mul_pos haPos hgap
    dsimp [q]
    linarith
  let r' := Real.sqrt q
  have hr'0 : 0 ≤ r' := Real.sqrt_nonneg q
  have hr'sq : r' ^ 2 = q := Real.sq_sqrt hq0
  have hrr' : r ≤ r' := (Real.le_sqrt hc.1 hq0).2 hrq
  have hr'ρ : r' < ρ := (Real.sqrt_lt' hρPos).2 hqlt
  refine ⟨r', hrr', hr'ρ, ⟨hr'0, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hc.2 x hx
    refine ⟨i, ?_⟩
    rw [hr'sq]
    exact radialReflect_cover_margin x (centers i) ρ r a hρ hx hi
      (by linarith) (haLe i)
  · intro i
    exact radialReflect_sqNorm_le ρ (centers i) hρ

/-! ## The closed-segment affine barrier. -/

/-- If all points of a disk section prefer `c` to `d`, and `d` lies on the
inner side of that section, no point of its outer cap can prefer `d` to `c`.
The argument includes equality at the wall. -/
theorem comparison_on_cap_of_section
    (u c d x : Point) (h : ℝ)
    (hd : sqNorm d ≤ 1) (hx : sqNorm x ≤ 1)
    (hwall : dot u d ≤ h) (hcap : h ≤ dot u x)
    (hsection : ∀ y : Point, sqNorm y ≤ 1 → dot u y = h →
      sqDist y c ≤ sqDist y d) :
    sqDist x c ≤ sqDist x d := by
  by_cases hxeq : dot u x = h
  · exact hsection x hx hxeq
  have hxstrict : h < dot u x := lt_of_le_of_ne hcap (Ne.symm hxeq)
  by_contra hbad
  have hfx : 0 < sqDist x c - sqDist x d := by linarith
  have hdc : d ≠ c := by
    intro heq
    subst d
    linarith
  have hfd : 0 < sqDist d c - sqDist d d := by
    simpa [sqDist] using sqDist_pos_of_ne hdc
  have hden : 0 < dot u x - dot u d := by linarith
  let t : ℝ := (h - dot u d) / (dot u x - dot u d)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hwall) hden.le
  have ht1 : t < 1 := by
    apply (div_lt_iff₀ hden).2
    linarith
  let y := blend t d x
  have hyDisk : sqNorm y ≤ 1 := unitDisk_blend hd hx ht0 ht1.le
  have hyCut : dot u y = h := by
    dsimp [y]
    rw [dot_blend]
    dsimp [t]
    field_simp [hden.ne']
    ring
  have hyCompare := hsection y hyDisk hyCut
  have hleft : 0 < (1 - t) * (sqDist d c - sqDist d d) :=
    mul_pos (by linarith) hfd
  have hright : 0 ≤ t * (sqDist x c - sqDist x d) := mul_nonneg ht0 hfx.le
  have hyAffine := sqDist_difference_blend t d x c d
  change sqDist y c - sqDist y d = _ at hyAffine
  linarith

def Cell {n : ℕ} (centers : Fin n → Point) (i : Fin n) (x : Point) : Prop :=
  sqNorm x ≤ 1 ∧ ∀ j, sqDist x (centers i) ≤ sqDist x (centers j)

theorem cell_blend {n : ℕ} (centers : Fin n → Point) (i : Fin n)
    {A C : Point} {t : ℝ} (hA : Cell centers i A) (hC : Cell centers i C)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Cell centers i (blend t A C) := by
  refine ⟨unitDisk_blend hA.1 hC.1 ht0 ht1, ?_⟩
  intro j
  have hA' : sqDist A (centers i) - sqDist A (centers j) ≤ 0 := by
    linarith [hA.2 j]
  have hC' : sqDist C (centers i) - sqDist C (centers j) ≤ 0 := by
    linarith [hC.2 j]
  have hleft := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - t by linarith) hA'
  have hright := mul_nonpos_of_nonneg_of_nonpos ht0 hC'
  have hAffine := sqDist_difference_blend t A C (centers i) (centers j)
  linarith

/-- General cap inclusion, conditional only on the explicit geometric
identity that the disk section is the closed chord from A to C. -/
theorem cap_cell_of_chord_section {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (A C u : Point) (h : ℝ)
    (hcenters : ∀ j, sqNorm (centers j) ≤ 1)
    (hwall : ∀ j, dot u (centers j) ≤ h)
    (hA : Cell centers i A) (hC : Cell centers i C)
    (hsection : ∀ y : Point, sqNorm y ≤ 1 → dot u y = h →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y = blend t A C)
    {x : Point} (hx : sqNorm x ≤ 1) (hcap : h ≤ dot u x) :
    Cell centers i x := by
  refine ⟨hx, ?_⟩
  intro j
  apply comparison_on_cap_of_section u (centers i) (centers j) x h
    (hcenters j) hx (hwall j) hcap
  intro y hy hyCut
  obtain ⟨t, ht0, ht1, rfl⟩ := hsection y hy hyCut
  exact (cell_blend centers i hA hC ht0 ht1).2 j

/-! ## A complete chord section and cap theorem in an orthonormal frame. -/

theorem vertical_chord_section (h k : ℝ) (hk : 0 < k)
    (hcircle : h ^ 2 + k ^ 2 = 1)
    {y : Point} (hy : sqNorm y ≤ 1) (hyCut : y.1 = h) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y = blend t (h, k) (h, -k) := by
  have hySq : y.2 ^ 2 ≤ k ^ 2 := by
    dsimp [sqNorm] at hy
    rw [hyCut] at hy
    nlinarith
  have hybounds := abs_le_of_sq_le_sq' hySq hk.le
  have hylower : -k ≤ y.2 := hybounds.1
  have hyupper : y.2 ≤ k := hybounds.2
  have hden : 0 < 2 * k := by positivity
  let t : ℝ := (k - y.2) / (2 * k)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hyupper) hden.le
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ hden).2
    linarith
  refine ⟨t, ht0, ht1, ?_⟩
  apply Prod.ext
  · dsimp [blend]
    rw [hyCut]
    ring
  · dsimp [blend, t]
    field_simp [hk.ne']
    ring

theorem vertical_cap_cell {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (h k : ℝ)
    (hh : 0 ≤ h) (hk : 0 < k) (hcircle : h ^ 2 + k ^ 2 = 1)
    (hcenters : ∀ j, sqNorm (centers j) ≤ h ^ 2)
    (hA : Cell centers i (h, k)) (hC : Cell centers i (h, -k))
    {x : Point} (hx : sqNorm x ≤ 1) (hcap : h ≤ x.1) :
    Cell centers i x := by
  have hcentersUnit : ∀ j, sqNorm (centers j) ≤ 1 := by
    intro j
    nlinarith [hcenters j, sq_nonneg k]
  have hwall : ∀ j, dot (1, 0) (centers j) ≤ h := by
    intro j
    have hj := hcenters j
    have hjSq : (centers j).1 ^ 2 ≤ h ^ 2 := by
      dsimp [sqNorm] at hj
      nlinarith [sq_nonneg (centers j).2]
    simpa [dot] using le_of_sq_le_sq hjSq hh
  apply cap_cell_of_chord_section centers i (h, k) (h, -k) (1, 0) h
    hcentersUnit hwall hA hC ?_ hx
    (by simpa [dot] using hcap)
  intro y hy hyCut
  exact vertical_chord_section h k hk hcircle hy (by simpa [dot] using hyCut)

theorem vertical_cap_cell_signed {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (h k : ℝ)
    (hh : 0 ≤ h) (hk : k ≠ 0) (hcircle : h ^ 2 + k ^ 2 = 1)
    (hcenters : ∀ j, sqNorm (centers j) ≤ h ^ 2)
    (hA : Cell centers i (h, k)) (hC : Cell centers i (h, -k))
    {x : Point} (hx : sqNorm x ≤ 1) (hcap : h ≤ x.1) :
    Cell centers i x := by
  rcases lt_or_gt_of_ne hk with hkneg | hkpos
  · apply vertical_cap_cell centers i h (-k) hh (by linarith)
      (by nlinarith [hcircle]) hcenters hC
      (by simpa using hA) hx hcap
  · exact vertical_cap_cell centers i h k hh hkpos hcircle hcenters hA hC hx hcap

/-! ## Moving the chord to a coordinate frame uses only ring identities. -/

def frame (u p : Point) : Point :=
  (dot u p, u.1 * p.2 - u.2 * p.1)

theorem frame_sqNorm (u p : Point) :
    sqNorm (frame u p) = sqNorm u * sqNorm p := by
  dsimp [frame, dot, sqNorm]
  ring

theorem frame_sqDist (u p q : Point) :
    sqDist (frame u p) (frame u q) = sqNorm u * sqDist p q := by
  dsimp [frame, dot, sqNorm, sqDist]
  ring

theorem frame_injective {u : Point} (hu : sqNorm u = 1) :
    Function.Injective (frame u) := by
  intro p q hpq
  apply (sqDist_eq_zero_iff p q).mp
  have hz : sqDist (frame u p) (frame u q) = 0 := by rw [hpq]; simp [sqDist]
  simpa only [frame_sqDist, hu, one_mul] using hz

theorem cell_frame_iff {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) {u x : Point}
    (hu : sqNorm u = 1) :
    Cell (fun j => frame u (centers j)) i (frame u x) ↔ Cell centers i x := by
  simp only [Cell, frame_sqNorm, frame_sqDist, hu, one_mul]

theorem cap_cell_in_frame {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (A C u : Point) (h k : ℝ)
    (hu : sqNorm u = 1) (hh : 0 ≤ h) (hk : k ≠ 0)
    (hcircle : h ^ 2 + k ^ 2 = 1)
    (hFA : frame u A = (h, k)) (hFC : frame u C = (h, -k))
    (hcenters : ∀ j, sqNorm (centers j) ≤ h ^ 2)
    (hA : Cell centers i A) (hC : Cell centers i C)
    {x : Point} (hx : sqNorm x ≤ 1) (hcap : h ≤ dot u x) :
    Cell centers i x := by
  let moved := fun j => frame u (centers j)
  have hcenters' : ∀ j, sqNorm (moved j) ≤ h ^ 2 := by
    intro j
    simpa only [moved, frame_sqNorm, hu, one_mul] using hcenters j
  have hA' : Cell moved i (h, k) := by
    rw [← hFA]
    exact (cell_frame_iff centers i hu).2 hA
  have hC' : Cell moved i (h, -k) := by
    rw [← hFC]
    exact (cell_frame_iff centers i hu).2 hC
  have hx' : sqNorm (frame u x) ≤ 1 := by
    simpa only [frame_sqNorm, hu, one_mul] using hx
  have hreal := vertical_cap_cell_signed moved i h k hh hk hcircle
    hcenters' hA' hC' hx' hcap
  exact (cell_frame_iff centers i hu).1 hreal

/-- Two distinct unit-circle points on the same normal section are opposite
endpoints of that section.  This derives the chord geometry rather than
assuming a topological chord theorem. -/
theorem cap_cell_of_normal_chord {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (A C u : Point) (h : ℝ)
    (hu : sqNorm u = 1) (hh : 0 ≤ h)
    (hAunit : sqNorm A = 1) (hCunit : sqNorm C = 1) (hAC : A ≠ C)
    (hALine : dot u A = h) (hCLine : dot u C = h)
    (hcenters : ∀ j, sqNorm (centers j) ≤ h ^ 2)
    (hA : Cell centers i A) (hC : Cell centers i C)
    {x : Point} (hx : sqNorm x ≤ 1) (hcap : h ≤ dot u x) :
    Cell centers i x := by
  let k := (frame u A).2
  let l := (frame u C).2
  have hFA : frame u A = (h, k) := Prod.ext hALine rfl
  have hFC0 : frame u C = (h, l) := Prod.ext hCLine rfl
  have hAnorm : sqNorm (frame u A) = 1 := by rw [frame_sqNorm, hu, hAunit]; ring
  have hCnorm : sqNorm (frame u C) = 1 := by rw [frame_sqNorm, hu, hCunit]; ring
  have hcircle : h ^ 2 + k ^ 2 = 1 := by simpa only [hFA, sqNorm] using hAnorm
  have hcircleC : h ^ 2 + l ^ 2 = 1 := by simpa only [hFC0, sqNorm] using hCnorm
  have hkl : k ≠ l := by
    intro heq
    apply hAC
    apply frame_injective hu
    rw [hFA, hFC0, heq]
  have hl : l = -k := by
    have hsquare : l ^ 2 = k ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with heq | heq
    · exact False.elim (hkl heq.symm)
    · exact heq
  have hk : k ≠ 0 := by
    intro hkzero
    apply hkl
    rw [hkzero, hl, hkzero]
    ring
  have hFC : frame u C = (h, -k) := by rw [hFC0, hl]
  exact cap_cell_in_frame centers i A C u h k hu hh hk hcircle
    hFA hFC hcenters hA hC hx hcap

/-! ## The complete radius-wall cap lemma, with arbitrary endpoints. -/

/-- Whole-cap no-return under a common radial bound.

Only the two endpoint radius bounds are required.  A covering hypothesis
is used by the application solely to supply these two inequalities.  The
centers may coincide, and there is no general-position or irredundancy
assumption in this theorem.
-/
theorem radial_cap_cell {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (s : ℝ) (A C : Point)
    (hsmall : s ^ 2 < 1)
    (hcenters : ∀ j, sqNorm (centers j) ≤ 1 - s ^ 2)
    (hAunit : sqNorm A = 1) (hCunit : sqNorm C = 1)
    (hA : Cell centers i A) (hC : Cell centers i C)
    (hAradius : sqDist A (centers i) ≤ s ^ 2)
    (hCradius : sqDist C (centers i) ≤ s ^ 2)
    {x : Point} (hx : sqNorm x ≤ 1)
    (hcap : dot (addPoint A C) A ≤ dot (addPoint A C) x) :
    Cell centers i x := by
  by_cases hAC : A = C
  · subst C
    have hdot : sqNorm A ≤ dot A x := by
      dsimp [addPoint, dot, sqNorm] at hcap ⊢
      nlinarith
    have hdist : sqDist x A ≤ 0 := by
      have hid : sqDist x A = sqNorm x + sqNorm A - 2 * dot A x := by
        dsimp [sqDist, sqNorm, dot]
        ring
      nlinarith
    have hxeq : x = A := (sqDist_eq_zero_iff x A).mp
      (le_antisymm hdist (sqDist_nonneg x A))
    rw [hxeq]
    exact hA
  let v := addPoint A C
  have hpar : sqNorm v + sqDist A C = 4 := by
    dsimp [v, addPoint, sqNorm, sqDist] at hAunit hCunit ⊢
    nlinarith
  have hchord : sqDist A C ≤ 4 * s ^ 2 := by
    have hmid : 0 ≤
        (A.1 + C.1 - 2 * (centers i).1) ^ 2 +
          (A.2 + C.2 - 2 * (centers i).2) ^ 2 := by positivity
    dsimp [sqDist] at hAradius hCradius ⊢
    nlinarith
  have hv : 0 < sqNorm v := by linarith
  let L := Real.sqrt (sqNorm v)
  have hL : 0 < L := Real.sqrt_pos.mpr hv
  have hLsq : L ^ 2 = sqNorm v := Real.sq_sqrt hv.le
  let u := scale (1 / L) v
  have hu : sqNorm u = 1 := by
    dsimp [u]
    rw [sqNorm_scale, ← hLsq]
    field_simp [hL.ne']
  have hdotA : 2 * dot v A = sqNorm v := by
    dsimp [v, addPoint, dot, sqNorm] at hAunit hCunit ⊢
    nlinarith
  have hdotC : 2 * dot v C = sqNorm v := by
    dsimp [v, addPoint, dot, sqNorm] at hAunit hCunit ⊢
    nlinarith
  have hALine : dot u A = L / 2 := by
    dsimp [u]
    rw [dot_scale_left]
    field_simp [hL.ne']
    nlinarith [hdotA, hLsq]
  have hCLine : dot u C = L / 2 := by
    dsimp [u]
    rw [dot_scale_left]
    field_simp [hL.ne']
    nlinarith [hdotC, hLsq]
  have hcenters' : ∀ j, sqNorm (centers j) ≤ (L / 2) ^ 2 := by
    intro j
    nlinarith [hcenters j, hLsq, hpar, hchord]
  have hcap' : L / 2 ≤ dot u x := by
    have hcapV : dot v A ≤ dot v x := hcap
    have hquot : L / 2 ≤ dot v x / L := by
      apply (le_div_iff₀ hL).2
      nlinarith [hcapV, hdotA, hLsq]
    dsimp [u]
    rw [dot_scale_left]
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hquot
  exact cap_cell_of_normal_chord centers i A C u (L / 2) hu
    (by positivity) hAunit hCunit hAC hALine hCLine hcenters' hA hC hx hcap'

end
end DiskCovering.Geometry.Radial.RadialCapCore
