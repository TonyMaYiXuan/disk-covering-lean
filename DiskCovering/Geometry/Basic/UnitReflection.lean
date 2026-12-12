module

public import DiskCovering.Geometry.Basic.Rotation
public import DiskCovering.Geometry.Circle.CirclePhaseBall

@[expose] public section

namespace DiskCovering.Geometry.Basic.UnitReflection

/-- Reflection followed by the rotation sending `(1,0)` to the unit vector
`a`.  Applying it to `a` returns `(1,0)`. -/
def apply (a p : Point) : Point :=
  (a.1*p.1+a.2*p.2, a.2*p.1-a.1*p.2)

theorem sqNorm_apply (a p : Point) (ha : sqNorm a = 1) :
    sqNorm (apply a p) = sqNorm p := by
  have he := congrArg (fun z : ℝ => z*sqNorm p) ha
  dsimp [sqNorm, apply] at he ⊢
  nlinarith only [he]

theorem sqDist_apply (a p q : Point) (ha : sqNorm a = 1) :
    sqDist (apply a p) (apply a q) = sqDist p q := by
  have hv : vsub (apply a p) (apply a q) = apply a (vsub p q) := by
    apply Prod.ext <;> dsimp [apply, vsub] <;> ring
  change sqNorm (vsub (apply a p) (apply a q)) = sqNorm (vsub p q)
  rw [hv, sqNorm_apply a (vsub p q) ha]

theorem involutive (a p : Point) (ha : sqNorm a = 1) :
    apply a (apply a p) = p := by
  have hx := congrArg (fun z : ℝ => z*p.1) ha
  have hy := congrArg (fun z : ℝ => z*p.2) ha
  apply Prod.ext <;> dsimp [apply, sqNorm] at * <;> nlinarith

theorem apply_axis (a : Point) (ha : sqNorm a = 1) : apply a a = (1,0) := by
  apply Prod.ext
  · simpa [apply, sqNorm, pow_two] using ha
  · dsimp [apply]; ring

theorem point_unit (u : ℝ) : sqNorm (Circle.CirclePhaseBall.point u) = 1 := by
  simp [sqNorm, Circle.CirclePhaseBall.point]

theorem phase_formula (h u : ℝ) :
    apply (Circle.CirclePhaseBall.point h) (Circle.CirclePhaseBall.point u) =
      Circle.CirclePhaseBall.point (h-u) := by
  have he : 2*Real.pi*(h-u) = 2*Real.pi*h-2*Real.pi*u := by ring
  apply Prod.ext <;> dsimp [apply, Circle.CirclePhaseBall.point]
  · rw [he, Real.cos_sub]
  · rw [he, Real.sin_sub]

theorem unitDisk_apply (a p : Point) (ha : sqNorm a = 1) :
    inUnitDisk (apply a p) ↔ inUnitDisk p := by
  simp only [inUnitDisk, sqDist, sub_zero]
  change sqNorm (apply a p) ≤ 1 ↔ sqNorm p ≤ 1
  rw [sqNorm_apply a p ha]

theorem covers_apply {n : ℕ} (a : Point) (ha : sqNorm a = 1)
    (centers : Fin n → Point) (r : ℝ) :
    covers n (fun i => apply a (centers i)) r ↔ covers n centers r := by
  have forward (c : Fin n → Point) (hc : covers n c r) :
      covers n (fun i => apply a (c i)) r := by
    refine ⟨hc.1, ?_⟩
    intro p hp
    have hpa : inUnitDisk (apply a p) := (unitDisk_apply a p ha).2 hp
    obtain ⟨i, hi⟩ := hc.2 (apply a p) hpa
    refine ⟨i, ?_⟩
    have hd := sqDist_apply a (apply a p) (c i) ha
    rw [involutive a p ha] at hd
    exact hd.le.trans hi
  constructor
  · intro h
    have h' := forward (fun i => apply a (centers i)) h
    simpa only [involutive a _ ha] using h'
  · exact forward centers

end DiskCovering.Geometry.Basic.UnitReflection
