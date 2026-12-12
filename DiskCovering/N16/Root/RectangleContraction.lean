module

public import DiskCovering.Exact.Root.RootIsolation
public import DiskCovering.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace DiskCovering.N16.Root

def Rectangle (lo hi : Point) : Set Point :=
  {p | lo.1 ≤ p.1 ∧ p.1 ≤ hi.1 ∧ lo.2 ≤ p.2 ∧ p.2 ≤ hi.2}

theorem rectangle_complete (lo hi : Point) : IsComplete (Rectangle lo hi) := by
  have h : IsClosed (Rectangle lo hi) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  exact h.isComplete

/-- Coordinatewise derivative bounds give a uniform maximum-norm bound on
a rectangle. The two one-dimensional mean-value applications stay inside it. -/
theorem rectangle_lipschitz {lo hi : Point} {f dt dr : Point → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (ht : ∀ p ∈ Rectangle lo hi,
      HasDerivAt (fun u => f (u,p.2)) (dt p) p.1)
    (hr : ∀ p ∈ Rectangle lo hi,
      HasDerivAt (fun u => f (p.1,u)) (dr p) p.2)
    (hdt : ∀ p ∈ Rectangle lo hi, |dt p| ≤ M)
    (hdr : ∀ p ∈ Rectangle lo hi, |dr p| ≤ M)
    {p q : Point} (hp : p ∈ Rectangle lo hi) (hq : q ∈ Rectangle lo hi) :
    |f p-f q| ≤ 2*M*‖p-q‖ := by
  have ht' : |f p-f (q.1,p.2)| ≤ M*|p.1-q.1| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc lo.1 hi.1)
      (f := fun u => f (u,p.2)) (f' := fun u => dt (u,p.2))
      (fun u hu => (ht (u,p.2) ⟨hu.1,hu.2,hp.2.2.1,hp.2.2.2⟩).hasDerivWithinAt)
      (fun u hu => by simpa only [Real.norm_eq_abs] using
        (hdt (u,p.2) ⟨hu.1,hu.2,hp.2.2.1,hp.2.2.2⟩))
      (convex_Icc lo.1 hi.1)
      (show q.1 ∈ Set.Icc lo.1 hi.1 from ⟨hq.1,hq.2.1⟩)
      (show p.1 ∈ Set.Icc lo.1 hi.1 from ⟨hp.1,hp.2.1⟩)
    simpa only [Real.norm_eq_abs] using h
  have hr' : |f (q.1,p.2)-f q| ≤ M*|p.2-q.2| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc lo.2 hi.2)
      (f := fun u => f (q.1,u)) (f' := fun u => dr (q.1,u))
      (fun u hu => (hr (q.1,u) ⟨hq.1,hq.2.1,hu.1,hu.2⟩).hasDerivWithinAt)
      (fun u hu => by simpa only [Real.norm_eq_abs] using
        (hdr (q.1,u) ⟨hq.1,hq.2.1,hu.1,hu.2⟩))
      (convex_Icc lo.2 hi.2)
      (show q.2 ∈ Set.Icc lo.2 hi.2 from ⟨hq.2.2.1,hq.2.2.2⟩)
      (show p.2 ∈ Set.Icc lo.2 hi.2 from ⟨hp.2.2.1,hp.2.2.2⟩)
    simpa only [Real.norm_eq_abs] using h
  have hsum : |f p-f q| ≤ |f p-f (q.1,p.2)|+|f (q.1,p.2)-f q| :=
    abs_sub_le _ _ _
  have h1 : |p.1-q.1| ≤ ‖p-q‖ := by simpa only [Prod.fst_sub, Real.norm_eq_abs] using norm_fst_le (p-q)
  have h2 : |p.2-q.2| ≤ ‖p-q‖ := by simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (p-q)
  have hm1 := mul_le_mul_of_nonneg_left h1 hM
  have hm2 := mul_le_mul_of_nonneg_left h2 hM
  linarith

theorem rectangle_norm_le {center p : Point} {eps : ℝ}
    (hp : p ∈ Rectangle (center.1-eps,center.2-eps) (center.1+eps,center.2+eps)) :
    ‖p-center‖ ≤ eps := by
  rw [norm_prod_le_iff]
  constructor <;> simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  · apply abs_le.mpr; constructor <;> linarith [hp.1,hp.2.1]
  · apply abs_le.mpr; constructor <;> linarith [hp.2.2.1,hp.2.2.2]

theorem rectangle_mem_of_norm_le {center p : Point} {eps : ℝ}
    (hp : ‖p-center‖ ≤ eps) :
    p ∈ Rectangle (center.1-eps,center.2-eps) (center.1+eps,center.2+eps) := by
  have h := norm_prod_le_iff.mp hp
  have hx : |p.1-center.1| ≤ eps := by simpa only [Prod.fst_sub, Real.norm_eq_abs] using h.1
  have hy : |p.2-center.2| ≤ eps := by simpa only [Prod.snd_sub, Real.norm_eq_abs] using h.2
  obtain ⟨hx1,hx2⟩ := abs_le.mp hx
  obtain ⟨hy1,hy2⟩ := abs_le.mp hy
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end DiskCovering.N16.Root
