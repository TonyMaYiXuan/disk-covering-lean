module

public import DiskCovering.Exact.Root.RootIsolation
public import DiskCovering.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace DiskCovering.N6.Root

/-- Three real coordinates with the product maximum norm. -/
abbrev Point3 := Point × ℝ

def Box3 (lo hi : Point3) : Set Point3 :=
  {p | lo.1.1 ≤ p.1.1 ∧ p.1.1 ≤ hi.1.1 ∧
       lo.1.2 ≤ p.1.2 ∧ p.1.2 ≤ hi.1.2 ∧ lo.2 ≤ p.2 ∧ p.2 ≤ hi.2}

theorem box3_complete (lo hi : Point3) : IsComplete (Box3 lo hi) := by
  have c0 : Continuous (fun p : Point3 => p.1.1) := continuous_fst.fst
  have c1 : Continuous (fun p : Point3 => p.1.2) := continuous_fst.snd
  have c2 : Continuous (fun p : Point3 => p.2) := continuous_snd
  have h : IsClosed (Box3 lo hi) :=
    (isClosed_le continuous_const c0).inter
      ((isClosed_le c0 continuous_const).inter
        ((isClosed_le continuous_const c1).inter
          ((isClosed_le c1 continuous_const).inter
            ((isClosed_le continuous_const c2).inter (isClosed_le c2 continuous_const)))))
  exact h.isComplete

/-- Three coordinate derivatives bounded by M imply a 3M maximum-norm bound. -/
theorem box3_lipschitz {lo hi : Point3} {f d0 d1 d2 : Point3 → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (h0 : ∀ p ∈ Box3 lo hi, HasDerivAt (fun u => f ((u,p.1.2),p.2)) (d0 p) p.1.1)
    (h1 : ∀ p ∈ Box3 lo hi, HasDerivAt (fun u => f ((p.1.1,u),p.2)) (d1 p) p.1.2)
    (h2 : ∀ p ∈ Box3 lo hi, HasDerivAt (fun u => f (p.1,u)) (d2 p) p.2)
    (hd0 : ∀ p ∈ Box3 lo hi, |d0 p| ≤ M)
    (hd1 : ∀ p ∈ Box3 lo hi, |d1 p| ≤ M)
    (hd2 : ∀ p ∈ Box3 lo hi, |d2 p| ≤ M)
    {p q : Point3} (hp : p ∈ Box3 lo hi) (hq : q ∈ Box3 lo hi) :
    |f p-f q| ≤ 3*M*‖p-q‖ := by
  have hh0 : |f p-f ((q.1.1,p.1.2),p.2)| ≤ M*|p.1.1-q.1.1| := by
    have h := (show Convex ℝ (Set.Icc lo.1.1 hi.1.1) from convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc lo.1.1 hi.1.1) (f := fun u => f ((u,p.1.2),p.2)) (f' := fun u => d0 ((u,p.1.2),p.2))
      (fun u hu => (h0 ((u,p.1.2),p.2) ⟨hu.1,hu.2,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2⟩).hasDerivWithinAt)
      (fun u hu => by simpa only [Real.norm_eq_abs] using
        (hd0 ((u,p.1.2),p.2) ⟨hu.1,hu.2,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2⟩))
      (show q.1.1 ∈ Set.Icc lo.1.1 hi.1.1 from ⟨hq.1,hq.2.1⟩)
      (show p.1.1 ∈ Set.Icc lo.1.1 hi.1.1 from ⟨hp.1,hp.2.1⟩)
    simpa only [Real.norm_eq_abs] using h
  have hh1 : |f ((q.1.1,p.1.2),p.2)-f ((q.1.1,q.1.2),p.2)| ≤ M*|p.1.2-q.1.2| := by
    have h := (show Convex ℝ (Set.Icc lo.1.2 hi.1.2) from convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc lo.1.2 hi.1.2) (f := fun u => f ((q.1.1,u),p.2)) (f' := fun u => d1 ((q.1.1,u),p.2))
      (fun u hu => (h1 ((q.1.1,u),p.2) ⟨hq.1,hq.2.1,hu.1,hu.2,hp.2.2.2.2.1,hp.2.2.2.2.2⟩).hasDerivWithinAt)
      (fun u hu => by simpa only [Real.norm_eq_abs] using
        (hd1 ((q.1.1,u),p.2) ⟨hq.1,hq.2.1,hu.1,hu.2,hp.2.2.2.2.1,hp.2.2.2.2.2⟩))
      (show q.1.2 ∈ Set.Icc lo.1.2 hi.1.2 from ⟨hq.2.2.1,hq.2.2.2.1⟩)
      (show p.1.2 ∈ Set.Icc lo.1.2 hi.1.2 from ⟨hp.2.2.1,hp.2.2.2.1⟩)
    simpa only [Real.norm_eq_abs] using h
  have hh2 : |f ((q.1.1,q.1.2),p.2)-f q| ≤ M*|p.2-q.2| := by
    have h := (show Convex ℝ (Set.Icc lo.2 hi.2) from convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc lo.2 hi.2) (f := fun u => f (q.1,u)) (f' := fun u => d2 (q.1,u))
      (fun u hu => (h2 (q.1,u) ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.1,hu.1,hu.2⟩).hasDerivWithinAt)
      (fun u hu => by simpa only [Real.norm_eq_abs] using
        (hd2 (q.1,u) ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.1,hu.1,hu.2⟩))
      (show q.2 ∈ Set.Icc lo.2 hi.2 from ⟨hq.2.2.2.2.1,hq.2.2.2.2.2⟩)
      (show p.2 ∈ Set.Icc lo.2 hi.2 from ⟨hp.2.2.2.2.1,hp.2.2.2.2.2⟩)
    simpa only [Real.norm_eq_abs] using h
  have ht0 : |p.1.1-q.1.1| ≤ ‖p-q‖ := by
    have h := (norm_fst_le ((p-q).1)).trans (norm_fst_le (p-q))
    simpa only [Prod.fst_sub, Real.norm_eq_abs] using h
  have ht1 : |p.1.2-q.1.2| ≤ ‖p-q‖ := by
    have h := (norm_snd_le ((p-q).1)).trans (norm_fst_le (p-q))
    simpa only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] using h
  have ht2 : |p.2-q.2| ≤ ‖p-q‖ := by
    simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (p-q)
  have hs0 := abs_sub_le (f p) (f ((q.1.1,p.1.2),p.2)) (f q)
  have hs1 := abs_sub_le (f ((q.1.1,p.1.2),p.2)) (f ((q.1.1,q.1.2),p.2)) (f q)
  have hm0 := mul_le_mul_of_nonneg_left ht0 hM
  have hm1 := mul_le_mul_of_nonneg_left ht1 hM
  have hm2 := mul_le_mul_of_nonneg_left ht2 hM
  linarith

/-- The centered coordinate box coincides with a closed maximum-norm ball. -/
theorem box3_norm_le {center p : Point3} {eps : ℝ}
    (hp : p ∈ Box3 ((center.1.1-eps,center.1.2-eps),center.2-eps)
      ((center.1.1+eps,center.1.2+eps),center.2+eps)) :
    ‖p-center‖ ≤ eps := by
  rw [norm_prod_le_iff]
  constructor
  · rw [norm_prod_le_iff]
    constructor <;> simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    · apply abs_le.mpr; constructor <;> linarith [hp.1,hp.2.1]
    · apply abs_le.mpr; constructor <;> linarith [hp.2.2.1,hp.2.2.2.1]
  · simp only [Prod.snd_sub, Real.norm_eq_abs]
    apply abs_le.mpr; constructor <;> linarith [hp.2.2.2.2.1,hp.2.2.2.2.2]

theorem box3_mem_of_norm_le {center p : Point3} {eps : ℝ}
    (hp : ‖p-center‖ ≤ eps) :
    p ∈ Box3 ((center.1.1-eps,center.1.2-eps),center.2-eps)
      ((center.1.1+eps,center.1.2+eps),center.2+eps) := by
  have h := norm_prod_le_iff.mp hp
  have h' := norm_prod_le_iff.mp h.1
  have hx : |p.1.1-center.1.1| ≤ eps := by
    simpa only [Prod.fst_sub, Real.norm_eq_abs] using h'.1
  have hy : |p.1.2-center.1.2| ≤ eps := by
    simpa only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] using h'.2
  have hz : |p.2-center.2| ≤ eps := by
    simpa only [Prod.snd_sub, Real.norm_eq_abs] using h.2
  obtain ⟨hx1,hx2⟩ := abs_le.mp hx
  obtain ⟨hy1,hy2⟩ := abs_le.mp hy
  obtain ⟨hz1,hz2⟩ := abs_le.mp hz
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end DiskCovering.N6.Root
