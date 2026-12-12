module

public import DiskCovering.Geometry.Circle.CircularCap
public import DiskCovering.Geometry.Circle.CircleIntersection

@[expose] public section

namespace DiskCovering.Geometry.Basic
open DiskCovering.Geometry.Circle (CircularCap unit_pair_chord_level)
noncomputable section

def InTriangle (a b c p : Point) : Prop :=
  ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∑ i, w i * (![a,b,c] i).1) = p.1 ∧
    (∑ i, w i * (![a,b,c] i).2) = p.2

/-- Convexity of a Euclidean disk, with explicit finite barycentric coordinates. -/
theorem disk_contains_barycentric {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (v : ι → Point) (p c : Point) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1)
    (hx : (∑ i, w i*(v i).1) = p.1) (hy : (∑ i, w i*(v i).2) = p.2)
    (hb : ∀ i, sqDist (v i) c ≤ r^2) : sqDist p c ≤ r^2 := by
  have hid := weighted_sqDist_identity Finset.univ w v c p hs hx hy
  have hn : 0 ≤ ∑ i, w i*sqDist p (v i) := Finset.sum_nonneg
    (fun i _ => mul_nonneg (hw i) (sqNorm_nonneg (vsub p (v i))))
  have hu : (∑ i, w i*sqDist c (v i)) ≤ r^2 := by
    calc
      _ ≤ ∑ i, w i*r^2 := Finset.sum_le_sum (fun i _ => by
        have h : sqDist c (v i) = sqDist (v i) c := by dsimp [sqDist]; ring
        rw [h]
        exact mul_le_mul_of_nonneg_left (hb i) (hw i))
      _ = r^2 := by rw [← Finset.sum_mul, hs, one_mul]
  linarith

theorem midpoint_distance_le {a b q : Point} {r : ℝ}
    (ha : sqDist q a ≤ r^2) (hb : sqDist q b ≤ r^2) :
    sqDist (blend (1/2) a b) a ≤ r^2 ∧
      sqDist (blend (1/2) a b) b ≤ r^2 := by
  have hn := sqNorm_nonneg (vsub (vadd a b) (vsmul 2 q))
  have hid : 4*sqDist (blend (1/2) a b) a =
      2*sqDist q a+2*sqDist q b-sqNorm (vsub (vadd a b) (vsmul 2 q)) := by
    dsimp [sqDist,sqNorm,vsub,vadd,vsmul,blend]
    ring
  have heq : sqDist (blend (1/2) a b) b = sqDist (blend (1/2) a b) a := by
    dsimp [sqDist,blend]
    ring
  constructor
  · nlinarith only [ha,hb,hn,hid]
  · rw [heq]
    nlinarith only [ha,hb,hn,hid]

/-- A switching triangle is covered by its two center disks. -/
theorem switching_triangle_covered {a b q p : Point} {r : ℝ}
    (ha : sqDist q a ≤ r^2) (hb : sqDist q b ≤ r^2)
    (hp : InTriangle a b q p) : sqDist p a ≤ r^2 ∨ sqDist p b ≤ r^2 := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  have hm := midpoint_distance_le ha hb
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  simp [Fin.sum_univ_succ] at hs hx hy
  by_cases h : w 1 ≤ w 0
  · left
    apply disk_contains_barycentric ![w 0-w 1,2*w 1,w 2] ![a,blend (1/2) a b,q] p a r
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_succ]; linarith
    · simp [Fin.sum_univ_succ,blend]; nlinarith only [hx]
    · simp [Fin.sum_univ_succ,blend]; nlinarith only [hy]
    · intro i; fin_cases i
      · simp [sqDist]; exact sq_nonneg r
      · exact hm.1
      · exact ha
  · right
    have h' : w 0 ≤ w 1 := le_of_not_ge h
    apply disk_contains_barycentric ![w 1-w 0,2*w 0,w 2] ![b,blend (1/2) a b,q] p b r
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_succ]; linarith
    · simp [Fin.sum_univ_succ,blend]; nlinarith only [hx]
    · simp [Fin.sum_univ_succ,blend]; nlinarith only [hy]
    · intro i; fin_cases i
      · simp [sqDist]; exact sq_nonneg r
      · exact hm.2
      · exact hb

/-- An origin fan sector meets either its chord triangle or its circular cap. -/
theorem sector_triangle_or_cap {a b p : Point}
    (ha : sqNorm a = 1) (hb : sqNorm b = 1) (hp : inUnitDisk p)
    (hab : 0 < cross a b) (hap : 0 ≤ cross a p) (hpb : 0 ≤ cross p b) :
    InTriangle (0,0) a b p ∨ CircularCap a b p := by
  let s := cross p b/cross a b
  let t := cross a p/cross a b
  have hs : 0 ≤ s := div_nonneg hpb hab.le
  have ht : 0 ≤ t := div_nonneg hap hab.le
  have hxy : p = vadd (vsmul s a) (vsmul t b) := by
    ext <;> dsimp [s,t,vadd,vsmul]
    all_goals field_simp [hab.ne']; dsimp [cross]; ring
  by_cases hst : s+t ≤ 1
  · left
    refine ⟨![1-s-t,s,t], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_succ]
    · have h := congrArg Prod.fst hxy
      simp [Fin.sum_univ_succ,vadd,vsmul] at h ⊢
      linarith
    · have h := congrArg Prod.snd hxy
      simp [Fin.sum_univ_succ,vadd,vsmul] at h ⊢
      linarith
  · right
    refine ⟨hp, ?_⟩
    have hl := unit_pair_chord_level ha hb
    have hlev : 0 ≤ dot (vadd a b) a := by
      rw [hl]
      exact div_nonneg (sqNorm_nonneg _) (by norm_num)
    have heq : dot (vadd a b) b = dot (vadd a b) a := by
      dsimp [dot,vadd,sqNorm] at *
      nlinarith only [ha,hb]
    have hid : dot (vadd a b) p = (s+t)*dot (vadd a b) a := by
      rw [hxy]
      calc
        _ = s*dot (vadd a b) a+t*dot (vadd a b) b := by
          dsimp [dot,vadd,vsmul]
          ring
        _ = (s+t)*dot (vadd a b) a := by rw [heq]; ring
    rw [hid]
    have hh := mul_le_mul_of_nonneg_right (le_of_not_ge hst) hlev
    simpa using hh


end
end DiskCovering.Geometry.Basic
