module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Upper.Midpoints
meta import DiskCovering.N30.Upper.Midpoints

@[expose] public section

namespace DiskCovering.N30.Upper
open Root (radius)
open Geometry.Basic (cross dot sqNorm vsub)

def dotExpr (a b : PairExpr) : Formula := (a.1.times b.1).plus (a.2.times b.2)

theorem dot_value (z : Root.VectorR) (a b : PairExpr) :
    (dotExpr a b).val z = dot (pointAt z a) (pointAt z b) := rfl

theorem sub_value (z : Root.VectorR) (a b : PairExpr) :
    pointAt z (subExpr a b) = vsub (pointAt z a) (pointAt z b) := by
  simp [pointAt,subExpr,Formula.diff,Formula.val,vsub,sub_eq_add_neg]

def radialComponent (q c : PairExpr) : Formula := dotExpr q (subExpr q c)
def tangentComponent (q c : PairExpr) : Formula := crossExpr q (subExpr q c)
def germBudget (a : Formula) : Bool := (a.diff (.rat (1/32))).positive

theorem germBudget_sound {e : Formula} (he : germBudget e = true) :
    (1/32 : ℝ) ≤ e.val Root.exactRoot := by
  have h := Formula.positive_sound Root.exactRoot_spec he
  have h' : (0 : ℝ) < e.val Root.exactRoot - 1/32 := by
    simpa only [Formula.diff,Formula.val,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,sub_eq_add_neg] using h
  linarith only [h']

theorem boundary_slopes_checked : ∀ k : Fin 16,
    let q := boundaryExpr k
    let a := siteExpr (outerSite k)
    let b := siteExpr (afterSite k)
    germBudget (radialComponent q a) = true ∧ germBudget (radialComponent q b) = true ∧
      germBudget (tangentComponent q a) = true ∧ germBudget (.minus (tangentComponent q b)) = true := by
  native_decide

theorem local_direction {q c p : Point} {r : ℝ} (hunit : sqNorm q = 1)
    (hc : sqDist q c = r^2) (hp : inUnitDisk p) (hclose : sqDist p q ≤ (1/16 : ℝ)^2)
    (hrad : (1/32 : ℝ) ≤ dot q (vsub q c))
    (htan : ((1/32 : ℝ) ≤ cross q (vsub q c) ∧ 0 ≤ cross q (vsub q p)) ∨
      ((1/32 : ℝ) ≤ -cross q (vsub q c) ∧ cross q (vsub q p) ≤ 0)) :
    sqDist p c ≤ r^2 := by
  let α := dot q (vsub q p)
  let β := cross q (vsub q p)
  let u := dot q (vsub q c)
  let v := cross q (vsub q c)
  have rot (x y : Point) : dot q x * dot q y + cross q x * cross q y =
      sqNorm q * dot x y := by dsimp [dot,cross,sqNorm]; ring
  have hsq : α^2+β^2 = sqDist p q := by
    have h := rot (vsub q p) (vsub q p)
    rw [hunit,one_mul] at h
    dsimp [α,β,dot,cross,vsub,sqDist] at h ⊢
    linear_combination h
  have hα : 0 ≤ α := by
    have hp' : sqNorm p ≤ 1 := by simpa [inUnitDisk,sqDist,sqNorm] using hp
    have hid : 2*α = sqNorm q - sqNorm p + sqDist p q := by
      dsimp [α,dot,vsub,sqNorm,sqDist]; ring
    have hnon : 0 ≤ sqDist p q := by dsimp [sqDist]; positivity
    linarith only [hid,hunit,hp',hnon]
  have hαb : α ≤ 1/16 := (sq_le_sq₀ hα (by norm_num)).mp
    (by nlinarith only [hsq,hclose,sq_nonneg β])
  have hβb : |β| ≤ 1/16 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    (by rw [sq_abs]; nlinarith only [hsq,hclose,sq_nonneg α])
  have hquad : sqDist p q ≤ (α+|β|)/16 := by
    have ha := mul_le_mul_of_nonneg_right hαb hα
    have hb := mul_le_mul_of_nonneg_right hβb (abs_nonneg β)
    rw [← sq_abs β] at hsq
    nlinarith only [ha,hb,hsq]
  have hu : α/32 ≤ u*α := by
    have h := mul_le_mul_of_nonneg_right hrad hα
    linarith only [h]
  have hv : |β|/32 ≤ v*β := by
    rcases htan with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [abs_of_nonneg (show 0 ≤ β from h2)]
      have h := mul_le_mul_of_nonneg_right h1 h2
      change (1/32 : ℝ)*β ≤ v*β at h
      linarith only [h]
    · rw [abs_of_nonpos (show β ≤ 0 from h2)]
      have h := mul_le_mul_of_nonneg_right h1 (neg_nonneg.mpr h2)
      change (1/32 : ℝ)*(-β) ≤ (-v)*(-β) at h
      linarith only [h, neg_mul_neg v β]
  have hrot : u*α+v*β = dot (vsub q c) (vsub q p) := by
    simpa only [hunit,one_mul] using rot (vsub q c) (vsub q p)
  have hdist : sqDist p c = sqDist q c + sqDist p q - 2*dot (vsub q c) (vsub q p) := by
    dsimp [sqDist,dot,vsub]; ring
  linarith only [hquad,hu,hv,hrot,hdist,hc]

theorem near_boundary {p : Point} (hp : inUnitDisk p) (k : Fin 16)
    (hclose : sqDist p (boundaryPointAt k) ≤ (1/16 : ℝ)^2) :
    ∃ i : Fin 30, sqDist p (centers i) ≤ radius^2 := by
  obtain ⟨ha,hb,hl,hr⟩ := boundary_slopes_checked k
  have ha' := germBudget_sound ha
  have hb' := germBudget_sound hb
  have hl' := germBudget_sound hl
  have hr' := germBudget_sound hr
  simp only [radialComponent,tangentComponent,Formula.val,dot_value,cross_value,sub_value,
    site_binding] at ha' hb' hl' hr'
  obtain ⟨hunit,hqa,hqb⟩ := boundary_contact k
  by_cases hg : 0 ≤ cross (boundaryPointAt k) (vsub (boundaryPointAt k) p)
  · exact ⟨outerSite k, local_direction hunit hqa hp hclose ha' (.inl ⟨hl',hg⟩)⟩
  · exact ⟨afterSite k, local_direction hunit hqb hp hclose hb' (.inr ⟨hr',(lt_of_not_ge hg).le⟩)⟩

end DiskCovering.N30.Upper
