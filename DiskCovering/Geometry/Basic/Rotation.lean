module

public import DiskCovering.Geometry.Basic.Plane

@[expose] public section

namespace DiskCovering.Geometry.Basic

/-- A rotation about the fixed target origin, with no numerical angle. -/
structure Rotation where
  c : ℝ
  s : ℝ
  unit : c^2 + s^2 = 1

namespace Rotation

/-- Normalize an exact nonzero labelled direction, placing it on positive x. -/
noncomputable def align (a : Point) (ha : 0 < sqNorm a) : Rotation :=
  ⟨a.1/Real.sqrt (sqNorm a), -a.2/Real.sqrt (sqNorm a), by
    rw [div_pow, div_pow, neg_sq, ← add_div]
    change sqNorm a / (Real.sqrt (sqNorm a))^2 = 1
    rw [Real.sq_sqrt ha.le, div_self (ne_of_gt ha)]⟩

def apply (q : Rotation) (p : Point) : Point :=
  (q.c*p.1-q.s*p.2, q.s*p.1+q.c*p.2)

def inverse (q : Rotation) : Rotation := ⟨q.c, -q.s, by nlinarith [q.unit]⟩

theorem align_axis (a : Point) (ha : 0 < sqNorm a) :
    (align a ha).apply a = (Real.sqrt (sqNorm a), 0) := by
  have hn : Real.sqrt (sqNorm a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  have hs := Real.sq_sqrt ha.le
  apply Prod.ext
  · dsimp [apply, align]
    calc
      _ = (a.1^2+a.2^2)/Real.sqrt (sqNorm a) := by ring
      _ = Real.sqrt (sqNorm a) := by
        apply (div_eq_iff hn).mpr
        change sqNorm a = Real.sqrt (sqNorm a)*Real.sqrt (sqNorm a)
        nlinarith only [hs]
  · dsimp [apply, align]; ring

theorem inverse_apply (q : Rotation) (p : Point) : q.inverse.apply (q.apply p) = p := by
  have h := q.unit
  apply Prod.ext <;> dsimp [apply, inverse] <;> nlinarith [congrArg (fun z : ℝ => z*p.1) h, congrArg (fun z : ℝ => z*p.2) h]

theorem apply_inverse (q : Rotation) (p : Point) : q.apply (q.inverse.apply p) = p := by
  have h := q.unit
  apply Prod.ext <;> dsimp [apply, inverse] <;> nlinarith [congrArg (fun z : ℝ => z*p.1) h, congrArg (fun z : ℝ => z*p.2) h]

theorem sqNorm_apply (q : Rotation) (p : Point) : sqNorm (q.apply p) = sqNorm p := by
  have h := q.unit
  dsimp [sqNorm, apply]
  nlinarith [sq_nonneg p.1, sq_nonneg p.2,
    congrArg (fun z : ℝ => z*(p.1^2+p.2^2)) h]

theorem sqDist_apply (q : Rotation) (p z : Point) :
    sqDist (q.apply p) (q.apply z) = sqDist p z := by
  have he : vsub (q.apply p) (q.apply z) = q.apply (vsub p z) := by
    apply Prod.ext <;> dsimp [vsub, apply] <;> ring
  change sqNorm (vsub (q.apply p) (q.apply z)) = sqNorm (vsub p z)
  rw [he, sqNorm_apply]

theorem inUnitDisk_apply (q : Rotation) (p : Point) : inUnitDisk (q.apply p) ↔ inUnitDisk p := by
  simp only [inUnitDisk, sqDist, sub_zero]
  change sqNorm (q.apply p) ≤ 1 ↔ sqNorm p ≤ 1
  rw [sqNorm_apply]

theorem covers_apply (q : Rotation) {n : ℕ} (C : Fin n → Point) (r : ℝ) :
    covers n (fun i => q.apply (C i)) r ↔ covers n C r := by
  have forward (q : Rotation) (C : Fin n → Point)
      (h : covers n C r) : covers n (fun i => q.apply (C i)) r := by
    refine ⟨h.1, ?_⟩
    intro p hp
    obtain ⟨i, hi⟩ := h.2 (q.inverse.apply p) ((q.inverse.inUnitDisk_apply p).2 hp)
    refine ⟨i, ?_⟩
    have hd := q.sqDist_apply (q.inverse.apply p) (C i)
    rw [q.apply_inverse] at hd
    exact hd.le.trans hi
  constructor
  · intro h
    have hi := forward q.inverse (fun i => q.apply (C i)) h
    simpa only [inverse_apply] using hi
  · exact forward q C

/-- The normalized direction is uniquely fixed by a positive source ray. -/
theorem direction_coefficients (q : Rotation) (L : ℝ) (hL : 0 < L) :
    let a : Point := (L*q.c, -L*q.s)
    a.1 / Real.sqrt (sqNorm a) = q.c ∧
      -(a.2 / Real.sqrt (sqNorm a)) = q.s := by
  dsimp
  have hn : sqNorm (L*q.c, -L*q.s) = L^2 := by
    dsimp [sqNorm]
    nlinarith [congrArg (fun z : ℝ => z*L^2) q.unit]
  rw [hn, Real.sqrt_sq_eq_abs, abs_of_pos hL]
  constructor <;> field_simp

end Rotation
end DiskCovering.Geometry.Basic
