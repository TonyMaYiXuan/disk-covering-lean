module

public import DiskCovering.N29.Lower.Classification.SharpShellData
public import DiskCovering.N29.Lower.Classification.SignedShellArea

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.SharpShell
open Geometry.Basic (cross)
open B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.TenInnerRadial
open DiskCovering.N29.Lower.Classification.EightPrice (radialAt footprintAt owner_domain_at)
open scoped BigOperators Classical
noncomputable section

/-- Signed area of the true central boundary in the q=3609/800 coordinates.
This normalization applies also to every actual competitor below the pinned cap. -/
def total {n k : ℕ} (d : Fin n→Point) (v : Fin k→Fin n) : ℝ :=
  (scale:ℝ)^2*(∑ i,cross (d (v i)) (d (v (finRotate k i))))/2

theorem nine_area {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (B : (positiveOwners d).card=16) (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)
      (positiveOwners d) D.labels.1 v o) (G : NineGeometry d v a)
    (forward : ∀ i,0≤(a i).val) (inj : Function.Injective o) :
    41412263/2500000 < total d v := by
  have hqr : (scale:ℝ)*r≤1 := by norm_num [Root.cap] at hu; norm_num [scale]; linarith
  have hq : 1<(scale:ℝ) := by norm_num [scale]
  have bound (j : Fin n) (hj : j∈positiveOwners d) : Exact.Interval.Contains vDomain (radialAt scale d j) := by
    simpa [vDomain,Exact.Interval.Contains] using owner_domain_at (zero_le_one.trans hq.le) M hqr hj
  have cap (j : Fin n) (hj : j∈positiveOwners d) : footprintAt scale d j≤(footCap:ℝ) :=
    ((angleRow vDomain scale).sound foot_checked.1 (bound j hj)).trans (by exact_mod_cast foot_checked.2)
  have tar := DiskCovering.N29.Lower.Classification.SignedShellArea.distinct_budget_at hq M hqr L.2.2.1 inj cap
  rw [B] at tar
  let Z := fun i => radialAt scale d (v i)*radialAt scale d (v (finRotate 9 i))*Real.sin (a i).val/2
  have loc (i : Fin 9) :
      (329/20:ℝ)*footprintAt scale d (o i)+(179/10:ℝ)*(a i).val/2-Z i≤
        (329/20:ℝ)*footCap+3613/1000 := by
    obtain ⟨x,U,xx,F⟩ := DiskCovering.N29.Lower.Classification.SignedShellArea.face_at (D:=D) (zero_le_one.trans hq.le) L G M hqr i
    have h := run_sound (P:=nine) (by norm_num [nine]) (by norm_num [nine]) 36 nine_checked
      (bound (o i) (L.2.2.1 i)) (by
        have upper := (abs_le.mp (step_limit (D:=D) M W hu L G
          (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos (D:=D) L M W hu) i)).2
        norm_num [dDomain, Exact.Interval.Contains]
        exact ⟨forward i, by linarith only [upper]⟩) F
    unfold Charge at h
    rw [xx] at h
    dsimp only [Z,footprintAt]
    norm_num [nine,footCap] at h ⊢
    linarith only [h]
  have rows := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => loc i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,G.1] at rows
  have original : total d v=∑ i,Z i := by
    rw [total,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [G.2.1 i]
    dsimp [Z,radialAt]; ring
  rw [original]
  norm_num [footCap] at tar rows
  linarith only [rows,tar,Real.pi_gt_d6]

theorem to_physical {n m : ℕ} {d : Fin n→Point} {r : ℝ} {v : Fin m→Fin n} {K : ℝ}
    (cost : 0≤K) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (bound : (∑ i,cross (d (v i)) (d (v (finRotate m i))))≤2*r^2*K) : total d v≤K := by
  have hq : 0≤(scale:ℝ) := by norm_num [scale]
  have wall : (scale:ℝ)*r≤1 := by norm_num [Root.cap] at cap; norm_num [scale]; linarith
  have sq : ((scale:ℝ)*r)^2≤1 := by simpa using pow_le_pow_left₀ (mul_nonneg hq hr) wall 2
  have a := mul_le_mul_of_nonneg_left bound (sq_nonneg (scale:ℝ))
  have b := mul_le_mul_of_nonneg_right sq cost
  unfold total
  linarith only [a,b]

end
end DiskCovering.N29.Lower.Classification.SharpShell
