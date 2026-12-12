module

public import DiskCovering.N29.Lower.Classification.SharpShellArea
meta import DiskCovering.N29.Lower.Classification.SharpShellArea

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Classification.SharpShell
open DiskCovering.N29.Lower.Classification.SharpShell (Charge Price dDomain footCap foot_checked run run_sound scale total vDomain)
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.TenInnerRadial
open DiskCovering.N29.Lower.Classification.EightPrice (radialAt footprintAt owner_domain_at)
open scoped BigOperators Classical
noncomputable section

/-- Singleton-support coefficients of the original two-deep shell ledger. -/
def single : Price := ⟨1661/2496,125/1092,223/500⟩
theorem single_checked : run single vDomain dDomain 36=true := by native_decide

theorem nine_singletons {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (B : (positiveOwners d).card=17) (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)
      (positiveOwners d) D.labels.1 v o) (G : NineGeometry d v a)
    (forward : ∀ i,0≤(a i).val) (inj : Function.Injective o) :
    66/5 < total d v := by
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
      (8736/1000:ℝ)*footprintAt scale d (o i)+(11627/1000:ℝ)*(a i).val/2-Z i≤
        (8736/1000:ℝ)*(223/500) := by
    obtain ⟨x,U,xx,F⟩ := DiskCovering.N29.Lower.Classification.SignedShellArea.face_at (D:=D) (zero_le_one.trans hq.le) L G M hqr i
    have h := run_sound (P:=single) (by norm_num [single]) (by norm_num [single]) 36 single_checked
      (bound (o i) (L.2.2.1 i)) (by
        simp only [Exact.Interval.Contains, dDomain, Rat.cast_zero]
        exact ⟨forward i,by norm_num; linarith only [(abs_le.mp (step_limit (D:=D) M W hu L G
          (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos (D:=D) L M W hu) i)).2]⟩) F
    unfold Charge at h
    rw [xx] at h
    dsimp only [Z,footprintAt]
    norm_num [single,footCap] at h ⊢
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

end
end DiskCovering.N29.Lower.Residual.Twelve.Classification.SharpShell
