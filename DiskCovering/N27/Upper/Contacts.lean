module

public import DiskCovering.N27.Upper.Data
public import DiskCovering.Geometry.Circle.CircularCap

@[expose] public section

/-! Exact contact identities at the same chart root. No interval enclosure
containing zero is used to infer an equality. The three retained contact
constraints, the rational unit-circle parametrization, and reflection
identities account for every tight contact. -/
namespace DiskCovering.N27.Upper
open Root (radiusAt_lt_upperRadius radiusAt_pos)
open Root (upperRadius_lt_one)
open Geometry.Basic (vadd vsmul)
noncomputable section
open DiskCovering.N27.Upper.Configuration Root.Chart

private theorem weightedDist_expansion (p q : Point) :
    weightedDist p q = weightedNorm p+weightedNorm q-2*weightedDot p q := by
  dsimp [weightedDist, weightedNorm, weightedDot]
  ring

private theorem weightedNorm_smul (a : ℝ) (p : Point) :
    weightedNorm (vsmul a p) = a^2*weightedNorm p := by
  dsimp [weightedNorm, weightedDot, vsmul]
  ring

private theorem weightedDot_comm (p q : Point) : weightedDot p q = weightedDot q p := by
  dsimp [weightedDot]
  ring

theorem weightedNorm_nonneg (p : Point) : 0 ≤ weightedNorm p := by
  dsimp [weightedNorm, weightedDot]
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem weightedNorm_zero {p : Point} (hp : weightedNorm p = 0) : p = (0,0) := by
  have hx : p.1^2 = 0 := by
    dsimp [weightedNorm, weightedDot] at hp
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hy : p.2^2 = 0 := by
    dsimp [weightedNorm, weightedDot] at hp
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  exact Prod.ext (sq_eq_zero_iff.mp hx) (sq_eq_zero_iff.mp hy)

theorem reflection_norm (c q : Point) (hc : weightedNorm c ≠ 0) :
    weightedNorm (reflection c q) = weightedNorm q := by
  dsimp [reflection, weightedNorm, weightedDot] at hc ⊢
  ring_nf at hc ⊢
  field_simp [hc]
  ring

theorem reflection_distance (c q : Point) (hc : weightedNorm c ≠ 0) :
    weightedDist (reflection c q) c = weightedDist q c := by
  dsimp [reflection, weightedDist, weightedNorm, weightedDot] at hc ⊢
  ring_nf at hc ⊢
  field_simp [hc]
  ring

theorem unit_contact_center_ne_zero {q c : Point} {r : ℝ}
    (hq : weightedNorm q = 1) (hc : weightedDist q c = r^2)
    (hr : r^2 < 1) : weightedNorm c ≠ 0 := by
  intro hzero
  have hz := weightedNorm_zero hzero
  rw [hz] at hc
  have he : weightedDist q (0,0) = weightedNorm q := by
    dsimp [weightedDist, weightedNorm, weightedDot]
    ring
  rw [he,hq] at hc
  linarith

theorem radiusAt_sq_lt_one {z : Root.Vector} (hz : Root.IsRoot z) : (z 4)^2 < 1 := by
  have h0 := radiusAt_pos hz
  have h1 := (radiusAt_lt_upperRadius hz).trans upperRadius_lt_one
  change 0 < z 4 at h0
  change z 4 < 1 at h1
  nlinarith

theorem q0_contact (z : Root.Vector) : weightedDist (1,0) (c0 z) = (z 4)^2 := by
  calc
    _ = (z 4)^2*weightedNorm (unit (z 3)) := by
      dsimp [weightedDist,c0,a,b,weightedNorm,weightedDot]
      ring
    _ = _ := by rw [unit_norm]; ring

theorem c0_norm (z : Root.Vector) : weightedNorm (c0 z) = reflectionDen z := by
  dsimp [weightedNorm,weightedDot,c0,reflectionDen]
  ring

theorem c0_norm_ne_zero {z : Root.Vector} (hz : Root.IsRoot z) :
    weightedNorm (c0 z) ≠ 0 :=
  unit_contact_center_ne_zero (by norm_num [weightedNorm,weightedDot])
    (q0_contact z) (radiusAt_sq_lt_one hz)

theorem q14_coordinates (z : Root.Vector) :
    q14 z = (reflectedX z, reflectedY z) := by
  ext <;> simp only [q14,reflection,c0,weightedNorm,weightedDot,
    reflectedX,reflectedY,reflectionDen,pow_two,div_eq_mul_inv]
  all_goals ring

theorem q14_unit {z : Root.Vector} (hz : Root.IsRoot z) : weightedNorm (q14 z) = 1 := by
  rw [q14,reflection_norm _ _ (c0_norm_ne_zero hz)]
  norm_num [weightedNorm,weightedDot]

theorem q14_contact0 {z : Root.Vector} (hz : Root.IsRoot z) :
    weightedDist (q14 z) (c0 z) = (z 4)^2 := by
  rw [q14,reflection_distance _ _ (c0_norm_ne_zero hz)]
  exact q0_contact z

def reflectedQ (z : Root.Vector) : Point := ((q14 z).1,-(q14 z).2)

theorem reflectedQ_unit {z : Root.Vector} (hz : Root.IsRoot z) :
    weightedNorm (reflectedQ z) = 1 := by
  have hid : weightedNorm (reflectedQ z) = weightedNorm (q14 z) := by
    dsimp [reflectedQ,weightedNorm,weightedDot]
    ring
  rw [hid,q14_unit hz]

theorem c2_formula (z : Root.Vector) :
    c2 z = vadd (reflectedQ z) (vsmul (z 4) (direction z)) := by
  rw [reflectedQ,q14_coordinates]
  ext <;> dsimp [c2,c,d,direction,P,vadd,vsmul]
  all_goals ring

theorem direction_norm (z : Root.Vector) : weightedNorm (direction z) = 1+f1 z := by
  calc
    _ = weightedNorm (unit (z 2))+f1 z := by
      dsimp [direction,P,f1,weightedNorm,weightedDot]
      ring
    _ = _ := by rw [unit_norm]

theorem c2_contact_reflectedQ {z : Root.Vector} (hz : Root.IsRoot z) :
    weightedDist (reflectedQ z) (c2 z) = (z 4)^2 := by
  have hf : f1 z = 0 := hz.levels_zero 0
  rw [c2_formula]
  calc
    _ = (z 4)^2*weightedNorm (direction z) := by
      dsimp [weightedDist,vadd,vsmul,weightedNorm,weightedDot]
      ring
    _ = _ := by rw [direction_norm,hf]; ring

theorem c2_norm_ne_zero {z : Root.Vector} (hz : Root.IsRoot z) :
    weightedNorm (c2 z) ≠ 0 :=
  unit_contact_center_ne_zero (reflectedQ_unit hz) (c2_contact_reflectedQ hz)
    (radiusAt_sq_lt_one hz)

theorem q2_unit {z : Root.Vector} (hz : Root.IsRoot z) : weightedNorm (q2 z) = 1 := by
  change weightedNorm (reflection (c2 z) (reflectedQ z)) = 1
  rw [reflection_norm _ _ (c2_norm_ne_zero hz)]
  exact reflectedQ_unit hz

theorem q2_contact2 {z : Root.Vector} (hz : Root.IsRoot z) :
    weightedDist (q2 z) (c2 z) = (z 4)^2 := by
  change weightedDist (reflection (c2 z) (reflectedQ z)) (c2 z) = _
  rw [reflection_distance _ _ (c2_norm_ne_zero hz)]
  exact c2_contact_reflectedQ hz

/-- The low-degree compact expression used in the source's third constraint. -/
def closureCompact (r E qd kq kd : ℝ) : ℝ :=
  1+r^2*(E^2-4*kd)+r^4*(E^2-1)+2*r*(qd-kq)+
    2*r^3*(kq+(E^2-1-2*kd)*qd)

/-- Reflection eliminates a boundary intersection. This identity holds for
arbitrary weighted-plane vectors under the displayed norm equations. -/
theorem reflection_closure (q d K : Point) (r E f : ℝ)
    (hq : weightedNorm q = 1) (hd : weightedNorm d = 1+f)
    (hK : weightedNorm K = E^2)
    (hC : weightedNorm (vadd q (vsmul r d)) ≠ 0) :
    weightedNorm (vadd q (vsmul r d))*
        (weightedDist (reflection (vadd q (vsmul r d)) q) (vsmul r K)-r^2) =
      closureCompact r E (weightedDot q d) (weightedDot K q) (weightedDot K d)+
        (1+r^2*(E^2-1)+2*r*weightedDot K q)*r^2*f := by
  let C := vadd q (vsmul r d)
  change weightedNorm C ≠ 0 at hC
  have hbase : weightedNorm C*(weightedDist (reflection C q) (vsmul r K)-r^2) =
      weightedNorm C*(weightedNorm q+r^2*weightedNorm K-r^2+
        2*r*weightedDot K q)-4*r*weightedDot q C*weightedDot K C := by
    rw [weightedDist_expansion,reflection_norm _ _ hC,weightedNorm_smul]
    dsimp [reflection,weightedNorm,weightedDot,vsmul] at hC ⊢
    ring_nf at hC ⊢
    field_simp [hC]
    ring
  have hnorm : weightedNorm C = 1+2*r*weightedDot q d+r^2*(1+f) := by
    calc
      _ = weightedNorm q+2*r*weightedDot q d+r^2*weightedNorm d := by
        dsimp [C,vadd,vsmul,weightedNorm,weightedDot]
        ring
      _ = _ := by rw [hq,hd]
  have hqC : weightedDot q C = 1+r*weightedDot q d := by
    calc
      _ = weightedNorm q+r*weightedDot q d := by
        dsimp [C,vadd,vsmul,weightedNorm,weightedDot]
        ring
      _ = _ := by rw [hq]
  have hKC : weightedDot K C = weightedDot K q+r*weightedDot K d := by
    dsimp [C,vadd,vsmul,weightedDot]
    ring
  change weightedNorm C*(weightedDist (reflection C q) (vsmul r K)-r^2) = _
  rw [hbase,hnorm,hqC,hKC,hq,hK]
  dsimp [closureCompact]
  ring

theorem den_is_c0_norm (z : Root.Vector) : den z = weightedNorm (c0 z) := by
  calc
    _ = 1+2*z 4*(unit (z 3)).1+(z 4)^2*weightedNorm (unit (z 3)) := by
      rw [unit_norm]
      dsimp [den]
      ring
    _ = _ := by dsimp [c0,a,b,weightedNorm,weightedDot]; ring

theorem qnum_is_scaled_reflectedQ {z : Root.Vector} (hz : Root.IsRoot z) :
    qnum z = vsmul (weightedNorm (c0 z)) (reflectedQ z) := by
  have hn : reflectionDen z ≠ 0 := by rw [← c0_norm]; exact c0_norm_ne_zero hz
  rw [c0_norm,reflectedQ,q14_coordinates]
  ext <;> simp only [qnum,vsmul,reflectedX,reflectedY]
  all_goals field_simp [hn]
  all_goals dsimp [reflectionDen,a,b]
  all_goals ring

theorem f3_is_scaled_compact {z : Root.Vector} (hz : Root.IsRoot z) :
    f3 z = weightedNorm (c0 z)*closureCompact (z 4) (outer z)
      (weightedDot (reflectedQ z) (direction z))
      (weightedDot (K z) (reflectedQ z)) (weightedDot (K z) (direction z)) := by
  simp only [f3,qd,kq,kd,den_is_c0_norm,qnum_is_scaled_reflectedQ hz]
  dsimp [closureCompact,weightedDot,vsmul]
  ring

theorem q2_contact3 {z : Root.Vector} (hz : Root.IsRoot z) :
    weightedDist (q2 z) (weightedCenters z 3) = (z 4)^2 := by
  have hf1 : f1 z = 0 := hz.levels_zero 0
  have hf3 : f3 z = 0 := hz.levels_zero 2
  have hn := c0_norm_ne_zero hz
  have hc := c2_norm_ne_zero hz
  have hK : weightedNorm (K z) = (outer z)^2 := by
    dsimp [K,weightedNorm,weightedDot]
    ring
  have h := reflection_closure (reflectedQ z) (direction z) (K z)
    (z 4) (outer z) (f1 z) (reflectedQ_unit hz) (direction_norm z) hK
    (by rw [← c2_formula]; exact hc)
  rw [hf1,mul_zero,add_zero,← c2_formula] at h
  have h' := congrArg (fun t => weightedNorm (c0 z)*t) h
  rw [← f3_is_scaled_compact hz,hf3] at h'
  have he : weightedDist (q2 z) (vsmul (z 4) (K z))-(z 4)^2 = 0 := by
    apply (mul_eq_zero.mp (show (weightedNorm (c0 z)*weightedNorm (c2 z))*
      (weightedDist (q2 z) (vsmul (z 4) (K z))-(z 4)^2) = 0 from by
        simpa only [mul_assoc, q2, reflectedQ] using h')).resolve_left
    exact mul_ne_zero hn hc
  have hC3 : weightedCenters z 3 = vsmul (z 4) (K z) := by
    ext <;> simp [weightedCenters,vsmul,K,e] <;> ring
  rw [hC3]
  exact sub_eq_zero.mp he

/-- The same exact D3 action is used for both centers and witnesses. -/
theorem act_norm (g : Fin 6) (p : Point) : weightedNorm (act g p) = weightedNorm p := by
  fin_cases g <;> simp [act,weightedNorm,weightedDot] <;> ring

theorem act_distance (g : Fin 6) (p q : Point) :
    weightedDist (act g p) (act g q) = weightedDist p q := by
  fin_cases g <;> simp [act,weightedDist] <;> ring

private theorem center_action_0_0 (z : Root.Vector) (i : Fin 27)
    (hlo : 0 ≤ i.val) (hhi : i.val < 9) :
    act 0 (weightedCenters z i) = weightedCenters z (centerPermutation 0 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_0_1 (z : Root.Vector) (i : Fin 27)
    (hlo : 9 ≤ i.val) (hhi : i.val < 18) :
    act 0 (weightedCenters z i) = weightedCenters z (centerPermutation 0 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_0_2 (z : Root.Vector) (i : Fin 27)
    (hlo : 18 ≤ i.val) (hhi : i.val < 27) :
    act 0 (weightedCenters z i) = weightedCenters z (centerPermutation 0 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_1_0 (z : Root.Vector) (i : Fin 27)
    (hlo : 0 ≤ i.val) (hhi : i.val < 9) :
    act 1 (weightedCenters z i) = weightedCenters z (centerPermutation 1 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_1_1 (z : Root.Vector) (i : Fin 27)
    (hlo : 9 ≤ i.val) (hhi : i.val < 18) :
    act 1 (weightedCenters z i) = weightedCenters z (centerPermutation 1 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_1_2 (z : Root.Vector) (i : Fin 27)
    (hlo : 18 ≤ i.val) (hhi : i.val < 27) :
    act 1 (weightedCenters z i) = weightedCenters z (centerPermutation 1 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_2_0 (z : Root.Vector) (i : Fin 27)
    (hlo : 0 ≤ i.val) (hhi : i.val < 9) :
    act 2 (weightedCenters z i) = weightedCenters z (centerPermutation 2 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_2_1 (z : Root.Vector) (i : Fin 27)
    (hlo : 9 ≤ i.val) (hhi : i.val < 18) :
    act 2 (weightedCenters z i) = weightedCenters z (centerPermutation 2 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_2_2 (z : Root.Vector) (i : Fin 27)
    (hlo : 18 ≤ i.val) (hhi : i.val < 27) :
    act 2 (weightedCenters z i) = weightedCenters z (centerPermutation 2 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_3_0 (z : Root.Vector) (i : Fin 27)
    (hlo : 0 ≤ i.val) (hhi : i.val < 9) :
    act 3 (weightedCenters z i) = weightedCenters z (centerPermutation 3 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_3_1 (z : Root.Vector) (i : Fin 27)
    (hlo : 9 ≤ i.val) (hhi : i.val < 18) :
    act 3 (weightedCenters z i) = weightedCenters z (centerPermutation 3 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_3_2 (z : Root.Vector) (i : Fin 27)
    (hlo : 18 ≤ i.val) (hhi : i.val < 27) :
    act 3 (weightedCenters z i) = weightedCenters z (centerPermutation 3 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_4_0 (z : Root.Vector) (i : Fin 27)
    (hlo : 0 ≤ i.val) (hhi : i.val < 9) :
    act 4 (weightedCenters z i) = weightedCenters z (centerPermutation 4 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_4_1 (z : Root.Vector) (i : Fin 27)
    (hlo : 9 ≤ i.val) (hhi : i.val < 18) :
    act 4 (weightedCenters z i) = weightedCenters z (centerPermutation 4 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_4_2 (z : Root.Vector) (i : Fin 27)
    (hlo : 18 ≤ i.val) (hhi : i.val < 27) :
    act 4 (weightedCenters z i) = weightedCenters z (centerPermutation 4 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_5_0 (z : Root.Vector) (i : Fin 27)
    (hlo : 0 ≤ i.val) (hhi : i.val < 9) :
    act 5 (weightedCenters z i) = weightedCenters z (centerPermutation 5 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_5_1 (z : Root.Vector) (i : Fin 27)
    (hlo : 9 ≤ i.val) (hhi : i.val < 18) :
    act 5 (weightedCenters z i) = weightedCenters z (centerPermutation 5 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

private theorem center_action_5_2 (z : Root.Vector) (i : Fin 27)
    (hlo : 18 ≤ i.val) (hhi : i.val < 27) :
    act 5 (weightedCenters z i) = weightedCenters z (centerPermutation 5 i) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hlo hhi
  interval_cases iv <;>
    ext <;>
    simp only [act, weightedCenters, centerPermutation, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

theorem center_action (z : Root.Vector) (g : Fin 6) (i : Fin 27) :
    act g (weightedCenters z i) = weightedCenters z (centerPermutation g i) := by
  fin_cases g
  · by_cases h1 : i.val < 9
    · exact center_action_0_0 z i (Nat.zero_le _) h1
    · by_cases h2 : i.val < 18
      · exact center_action_0_1 z i (Nat.le_of_not_lt h1) h2
      · exact center_action_0_2 z i (Nat.le_of_not_lt h2) i.isLt
  · by_cases h1 : i.val < 9
    · exact center_action_1_0 z i (Nat.zero_le _) h1
    · by_cases h2 : i.val < 18
      · exact center_action_1_1 z i (Nat.le_of_not_lt h1) h2
      · exact center_action_1_2 z i (Nat.le_of_not_lt h2) i.isLt
  · by_cases h1 : i.val < 9
    · exact center_action_2_0 z i (Nat.zero_le _) h1
    · by_cases h2 : i.val < 18
      · exact center_action_2_1 z i (Nat.le_of_not_lt h1) h2
      · exact center_action_2_2 z i (Nat.le_of_not_lt h2) i.isLt
  · by_cases h1 : i.val < 9
    · exact center_action_3_0 z i (Nat.zero_le _) h1
    · by_cases h2 : i.val < 18
      · exact center_action_3_1 z i (Nat.le_of_not_lt h1) h2
      · exact center_action_3_2 z i (Nat.le_of_not_lt h2) i.isLt
  · by_cases h1 : i.val < 9
    · exact center_action_4_0 z i (Nat.zero_le _) h1
    · by_cases h2 : i.val < 18
      · exact center_action_4_1 z i (Nat.le_of_not_lt h1) h2
      · exact center_action_4_2 z i (Nat.le_of_not_lt h2) i.isLt
  · by_cases h1 : i.val < 9
    · exact center_action_5_0 z i (Nat.zero_le _) h1
    · by_cases h2 : i.val < 18
      · exact center_action_5_1 z i (Nat.le_of_not_lt h1) h2
      · exact center_action_5_2 z i (Nat.le_of_not_lt h2) i.isLt

end
end DiskCovering.N27.Upper
