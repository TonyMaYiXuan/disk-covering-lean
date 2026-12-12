module

public import DiskCovering.Geometry.Basic.Normalization

@[expose] public section

/-! Finite private margins and stability under center movement, for any number
of disks and any strict radius ceiling. No candidate or case input is imported. -/

namespace DiskCovering.Geometry.Basic
open DiskCovering.Geometry.UnitDiskVoronoi (PrivateWitnesses private_centers_injective)

private theorem length_add_le (a b : Point) :
    length (vadd a b) ≤ length a + length b := by
  have hsq : length (vadd a b)^2 =
      length a^2 + 2*dot a b + length b^2 := by
    rw [length_sq (vadd a b), length_sq a, length_sq b]
    dsimp [sqNorm, vadd, dot]
    ring
  have hab := dot_le_length_mul a b
  have ha := length_nonneg a
  have hb := length_nonneg b
  have hs := length_nonneg (vadd a b)
  nlinarith

theorem length_vsub_triangle (a b c : Point) :
    length (vsub a c) ≤ length (vsub a b) + length (vsub b c) := by
  have hvec : vsub a c = vadd (vsub a b) (vsub b c) := by
    apply Prod.ext <;> simp [vsub, vadd]
  rw [hvec]
  exact length_add_le _ _

theorem length_vsub_swap (a b : Point) :
    length (vsub a b) = length (vsub b a) := by
  unfold length
  congr 1
  dsimp [sqNorm, vsub]
  ring

private theorem sqDist_eq_length_vsub (a b : Point) :
    length (vsub a b)^2 = sqDist a b := by
  rw [length_sq]
  rfl

private noncomputable def privateWitnessPoint
    {n : ℕ} (centers : Fin n → Point) (r : ℝ)
    (hprivate : PrivateWitnesses centers r) (i : Fin n) : Point :=
  Classical.choose (hprivate i)

private theorem privateWitnessPoint_spec
    {n : ℕ} (centers : Fin n → Point) (r : ℝ)
    (hprivate : PrivateWitnesses centers r) (i : Fin n) :
    inUnitDisk (privateWitnessPoint centers r hprivate i) ∧
      sqDist (privateWitnessPoint centers r hprivate i) (centers i) ≤ r^2 ∧
      ∀ j, j ≠ i → r^2 <
        sqDist (privateWitnessPoint centers r hprivate i) (centers j) :=
  Classical.choose_spec (hprivate i)

private noncomputable def privateGapFactor
    {n : ℕ} (centers : Fin n → Point) (r : ℝ)
    (hprivate : PrivateWitnesses centers r) (_hr : 0 ≤ r)
    (i j : Fin n) : ℝ :=
  if i = j then 1 else
    min 1 (min
      (length (vsub (privateWitnessPoint centers r hprivate i) (centers j)) - r)
      (length (vsub (centers i) (centers j))))

private theorem privateGapFactor_pos
    {n : ℕ} (centers : Fin n → Point) (r : ℝ)
    (hprivate : PrivateWitnesses centers r) (hr : 0 ≤ r)
    (i j : Fin n) : 0 < privateGapFactor centers r hprivate hr i j := by
  by_cases hij : i = j
  · simp [privateGapFactor, hij]
  · have hdist := (privateWitnessPoint_spec centers r hprivate i).2.2 j (Ne.symm hij)
    have hdistSq : r^2 <
        length (vsub (privateWitnessPoint centers r hprivate i) (centers j))^2 := by
      rw [← sqDist_eq_length_vsub] at hdist
      exact hdist
    have hlen : r <
        length (vsub (privateWitnessPoint centers r hprivate i) (centers j)) := by
      by_contra hnot
      have hnonneg := length_nonneg
        (vsub (privateWitnessPoint centers r hprivate i) (centers j))
      nlinarith
    have hinj := private_centers_injective hprivate
    have hcenters : centers i ≠ centers j := by
      intro heq
      exact hij (hinj heq)
    have hcenterSq : 0 <
        length (vsub (centers i) (centers j))^2 := by
      rw [sqDist_eq_length_vsub]
      exact sqDist_pos hcenters
    have hcenter : 0 < length (vsub (centers i) (centers j)) := by
      have hnonneg := length_nonneg (vsub (centers i) (centers j))
      nlinarith
    simp only [privateGapFactor, ite_eq_right hij]
    exact lt_min (by norm_num)
      (lt_min (sub_pos.mpr hlen) hcenter)

private theorem privateGapFactor_le_one
    {n : ℕ} (centers : Fin n → Point) (r : ℝ)
    (hprivate : PrivateWitnesses centers r) (hr : 0 ≤ r)
    (i j : Fin n) : privateGapFactor centers r hprivate hr i j ≤ 1 := by
  by_cases hij : i = j
  · simp [privateGapFactor, hij]
  · simp [privateGapFactor, hij]

private theorem privateGapFactor_le_distance_gap
    {n : ℕ} (centers : Fin n → Point) (r : ℝ)
    (hprivate : PrivateWitnesses centers r) (hr : 0 ≤ r)
    (i j : Fin n) (hij : i ≠ j) :
    privateGapFactor centers r hprivate hr i j ≤
      length (vsub (privateWitnessPoint centers r hprivate i) (centers j)) - r := by
  simp [privateGapFactor, hij]

private theorem privateGapFactor_le_center_distance
    {n : ℕ} (centers : Fin n → Point) (r : ℝ)
    (hprivate : PrivateWitnesses centers r) (hr : 0 ≤ r)
    (i j : Fin n) (hij : i ≠ j) :
    privateGapFactor centers r hprivate hr i j ≤
      length (vsub (centers i) (centers j)) := by
  simp [privateGapFactor, hij]

private noncomputable def privateUniformMargin
    {n : ℕ} (centers : Fin n → Point) (r : ℝ)
    (hprivate : PrivateWitnesses centers r) (hr : 0 ≤ r) : ℝ :=
  ∏ ij : Fin n × Fin n, privateGapFactor centers r hprivate hr ij.1 ij.2

private theorem privateUniformMargin_pos
    {n : ℕ} (centers : Fin n → Point) (r : ℝ)
    (hprivate : PrivateWitnesses centers r) (hr : 0 ≤ r) :
    0 < privateUniformMargin centers r hprivate hr := by
  unfold privateUniformMargin
  apply Finset.prod_pos
  intro ij _
  exact privateGapFactor_pos centers r hprivate hr ij.1 ij.2

private theorem privateUniformMargin_le_factor
    {n : ℕ} (centers : Fin n → Point) (r : ℝ)
    (hprivate : PrivateWitnesses centers r) (hr : 0 ≤ r)
    (i j : Fin n) :
    privateUniformMargin centers r hprivate hr ≤
      privateGapFactor centers r hprivate hr i j := by
  let factors : Fin n × Fin n → ℝ :=
    fun ij => privateGapFactor centers r hprivate hr ij.1 ij.2
  have hmem : (i,j) ∈ (Finset.univ : Finset (Fin n × Fin n)) := Finset.mem_univ _
  have hrest : ∏ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).erase (i,j),
      factors ij ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro ij hij
      exact (privateGapFactor_pos centers r hprivate hr ij.1 ij.2).le
    · intro ij hij
      exact privateGapFactor_le_one centers r hprivate hr ij.1 ij.2
  have hfactor := Finset.prod_erase_mul
    (s := (Finset.univ : Finset (Fin n × Fin n))) factors hmem
  have hnonneg : 0 ≤ factors (i,j) :=
    (privateGapFactor_pos centers r hprivate hr i j).le
  change (∏ ij : Fin n × Fin n, factors ij) ≤ factors (i,j)
  rw [← hfactor]
  nlinarith

/-- The private-point inequalities on one finite irredundant cover have a
uniform positive distance margin. The product construction makes the margin
explicit in Lean and avoids assuming a compactness or generic-position result. -/
theorem private_witnesses_have_uniform_margin
    {n : ℕ} (centers : Fin n → Point) (r : ℝ)
    (hprivate : PrivateWitnesses centers r) (hr : 0 ≤ r) :
    ∃ witnesses : Fin n → Point,
      (∀ i, inUnitDisk (witnesses i) ∧
        sqDist (witnesses i) (centers i) ≤ r^2 ∧
        (∀ j, j ≠ i → r^2 < sqDist (witnesses i) (centers j))) ∧
      ∃ μ, 0 < μ ∧ ∀ i j, j ≠ i →
        r + μ < length (vsub (witnesses i) (centers j)) ∧
        μ < length (vsub (centers i) (centers j)) := by
  let witnesses : Fin n → Point := privateWitnessPoint centers r hprivate
  let margin : ℝ := privateUniformMargin centers r hprivate hr
  have hmarginPos : 0 < margin := by
    exact privateUniformMargin_pos centers r hprivate hr
  refine ⟨witnesses, ?_, margin/2, by positivity, ?_⟩
  · intro i
    exact privateWitnessPoint_spec centers r hprivate i
  · intro i j hji
    have hfactor := privateUniformMargin_le_factor centers r hprivate hr i j
    have hgap := privateGapFactor_le_distance_gap centers r hprivate hr i j (Ne.symm hji)
    have hcenter := privateGapFactor_le_center_distance centers r hprivate hr i j
      (Ne.symm hji)
    have hmargin : margin ≤
        length (vsub (witnesses i) (centers j)) - r := by
      dsimp [margin, witnesses] at hfactor hgap ⊢
      exact hfactor.trans hgap
    have hseparation : margin ≤ length (vsub (centers i) (centers j)) := by
      dsimp [margin] at hfactor hcenter ⊢
      exact hfactor.trans hcenter
    dsimp [witnesses]
    constructor
    · nlinarith [hmargin, hmarginPos]
    · nlinarith [hseparation, hmarginPos]

/-- A pointwise movement bound converts a radius-`r` cover into a radius-`ρ`
cover whenever the slack pays for the largest center movement. This is the
exact stability statement needed before any generic-position perturbation. -/
theorem covers_stable_under_center_moves
    {n : ℕ} {old new : Fin n → Point} {r δ ρ : ℝ}
    (hcover : covers n old r) (hδ : 0 ≤ δ)
    (hmove : ∀ i, length (vsub (old i) (new i)) ≤ δ)
    (hslack : r + δ ≤ ρ) :
    covers n new ρ := by
  refine ⟨?_, ?_⟩
  · linarith [hcover.1]
  · intro p hp
    obtain ⟨i, hi⟩ := hcover.2 p hp
    have hold : length (vsub p (old i)) ≤ r := by
      rw [← sqDist_eq_length_vsub] at hi
      have hnonneg := length_nonneg (vsub p (old i))
      nlinarith [hcover.1]
    have hnew := length_vsub_triangle p (old i) (new i)
    have hbound : length (vsub p (new i)) ≤ ρ := by
      calc
        length (vsub p (new i)) ≤
            length (vsub p (old i)) + length (vsub (old i) (new i)) := hnew
        _ ≤ r + δ := add_le_add hold (hmove i)
        _ ≤ ρ := hslack
    refine ⟨i, ?_⟩
    rw [← sqDist_eq_length_vsub]
    have hnonneg := length_nonneg (vsub p (new i))
    nlinarith

/-- Private witnesses survive the same movement when their finitely many
competitor distances retain an explicit margin above the new radius plus the
movement allowance. The margin premise is isolated so later finite-minimum
selection can be proved independently of the geometric perturbation. -/
theorem private_witnesses_stable_under_center_moves
    {n : ℕ} {old new : Fin n → Point} {witnesses : Fin n → Point}
    {r δ ρ : ℝ}
    (hprivate : ∀ i, inUnitDisk (witnesses i) ∧
      sqDist (witnesses i) (old i) ≤ r^2 ∧
      (∀ j, j ≠ i → r^2 < sqDist (witnesses i) (old j)))
    (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hmove : ∀ i, length (vsub (old i) (new i)) ≤ δ)
    (hslack : r + δ ≤ ρ)
    (hmargin : ∀ i j, j ≠ i →
      ρ + δ < length (vsub (witnesses i) (old j))) :
    PrivateWitnesses new ρ := by
  intro i
  let p := witnesses i
  obtain ⟨hp, hown, hother⟩ := hprivate i
  have holdLen : length (vsub p (old i)) ≤ r := by
    have hlenSq : length (vsub p (old i))^2 ≤ r^2 := by
      rw [sqDist_eq_length_vsub]
      exact hown
    have hnonneg := length_nonneg (vsub p (old i))
    nlinarith [hlenSq]
  have hnewLen : length (vsub p (new i)) ≤ ρ := by
    calc
      length (vsub p (new i)) ≤
          length (vsub p (old i)) + length (vsub (old i) (new i)) :=
        length_vsub_triangle p (old i) (new i)
      _ ≤ r + δ := add_le_add holdLen (hmove i)
      _ ≤ ρ := hslack
  refine ⟨p, hp, ?_, ?_⟩
  · rw [← sqDist_eq_length_vsub]
    have hnonneg := length_nonneg (vsub p (new i))
    have hρ : 0 ≤ ρ := by linarith
    nlinarith
  · intro j hji
    have hsep := hmargin i j hji
    have hmoveBack : length (vsub (new j) (old j)) ≤ δ := by
      rw [length_vsub_swap]
      exact hmove j
    have htriangle := length_vsub_triangle p (new j) (old j)
    have hnewLower : ρ < length (vsub p (new j)) := by
      linarith
    rw [← sqDist_eq_length_vsub]
    have hnonneg := length_nonneg (vsub p (new j))
    have hρ : 0 ≤ ρ := by linarith
    nlinarith

/-- A strict smaller cover with private points has a positive slack radius
below `ceiling` that tolerates every sufficiently small center movement while
preserving coverage and the same private witnesses. This isolates the exact
stability step needed before a separate general-position construction. -/
theorem strict_cover_perturbation_slack
    {n : ℕ} {old : Fin n → Point} {r ceiling : ℝ}
    (hcover : covers n old r) (hprivate : PrivateWitnesses old r)
    (hradius : r < ceiling) :
    ∃ δ ρ, 0 < δ ∧ r < ρ ∧ ρ < ceiling ∧
      ∀ new : Fin n → Point,
        (∀ i, length (vsub (old i) (new i)) ≤ δ) →
        (∀ i, inUnitDisk (new i)) →
        covers n new ρ ∧ PrivateWitnesses new ρ ∧ Function.Injective new ∧
          (∀ i, inUnitDisk (new i)) := by
  have hr : 0 ≤ r := hcover.1
  obtain ⟨witnesses, hwitnesses, μ, hμ, hmargin⟩ :=
    private_witnesses_have_uniform_margin old r hprivate hr
  let slack : ℝ := ceiling-r
  let δ : ℝ := min μ slack / 8
  let ρ : ℝ := r+2*δ
  have hslackPos : 0 < slack := by dsimp [slack]; exact sub_pos.mpr hradius
  have hminPos : 0 < min μ slack := lt_min hμ hslackPos
  have hδPos : 0 < δ := by dsimp [δ]; positivity
  have hδMu : δ ≤ μ/8 := by
    dsimp [δ]
    exact div_le_div_of_nonneg_right (min_le_left μ slack) (by norm_num)
  have hδSlack : δ ≤ slack/8 := by
    dsimp [δ]
    exact div_le_div_of_nonneg_right (min_le_right μ slack) (by norm_num)
  have hρLower : r < ρ := by dsimp [ρ]; linarith
  have hρUpper : ρ < ceiling := by
    dsimp [ρ]
    dsimp [slack] at hδSlack
    linarith
  have hradSlack : r+δ ≤ ρ := by dsimp [ρ]; linarith
  have hmargin' : ∀ i j, j ≠ i →
      ρ+δ < length (vsub (witnesses i) (old j)) := by
    intro i j hji
    have h := (hmargin i j hji).1
    dsimp [ρ]
    have hthree : 3*δ < μ := by nlinarith [hδMu, hμ]
    linarith
  have hseparation : ∀ i j, i ≠ j →
      μ < length (vsub (old i) (old j)) := by
    intro i j hij
    exact (hmargin i j (Ne.symm hij)).2
  have htwoDelta : 2*δ < μ := by nlinarith [hδMu, hμ]
  refine ⟨δ, ρ, hδPos, hρLower, hρUpper, ?_⟩
  intro new hmove hnewDisk
  have hinjective : Function.Injective new := by
    intro i j heq
    by_contra hne
    have hsep := hseparation i j hne
    have htriangle := length_vsub_triangle (old i) (new i) (old j)
    have hclose : length (vsub (old i) (old j)) ≤ 2*δ := by
      calc
        length (vsub (old i) (old j)) ≤
            length (vsub (old i) (new i)) + length (vsub (new i) (old j)) := htriangle
        _ = length (vsub (old i) (new i)) + length (vsub (new j) (old j)) := by rw [heq]
        _ = length (vsub (old i) (new i)) + length (vsub (old j) (new j)) := by
          rw [length_vsub_swap (new j) (old j)]
        _ ≤ δ+δ := add_le_add (hmove i) (hmove j)
        _ = 2*δ := by ring
    linarith
  refine ⟨covers_stable_under_center_moves hcover hδPos.le hmove hradSlack,
    private_witnesses_stable_under_center_moves hwitnesses hr hδPos.le
      hmove hradSlack hmargin', hinjective, hnewDisk⟩

end DiskCovering.Geometry.Basic
