module

public import DiskCovering.N29.Lower.Classification.SignedShellArea
public import DiskCovering.N29.Lower.B16.K9.Parameters
meta import DiskCovering.N29.Lower.Classification.SignedShellArea
meta import DiskCovering.N29.Lower.B16.K9.Parameters

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K9.Classification.SixteenArea
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.EightPrice
open scoped Classical BigOperators
noncomputable section

theorem checked_price : run price vDomain dDomain 24=true := by native_decide

/-- The negative branch uses the complete unit-disk radial wall. No
convexity or ordering of the angles of the shell polygon is assumed. -/
theorem signed_price {x W v δ : ℝ} (hv : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)-1≤v ∧ v≤DiskCovering.N29.Lower.Classification.EightPrice.q) (hd : |δ|≤82/100)
    (hwall : x^2≤(DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2) (F : Face x W v δ) (hfoot : DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.Classification.EightPrice.q v≤2236/10000) :
    price.Charge x v δ := by
  obtain ⟨lo,hi⟩ := abs_le.mp hd
  by_cases pos : 0≤δ
  · exact run_sound (by norm_num [price]) (by norm_num [price]) 24 checked_price
      (by simpa [vDomain,Exact.Interval.Contains] using hv)
      (by simp only [Exact.Interval.Contains, dDomain, Rat.cast_zero]; exact ⟨pos,by norm_num; linarith only [hi]⟩) F
  have neg := le_of_not_ge pos
  have sin : δ≤Real.sin δ := by
    have H := Real.sin_le (neg_nonneg.mpr neg)
    rw [Real.sin_neg] at H
    linarith
  have loss : x^2*(-Real.sin δ) ≤ (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2*(-δ) :=
    (mul_le_mul_of_nonneg_left (neg_le_neg sin) (sq_nonneg x)).trans
      (mul_le_mul_of_nonneg_right hwall (neg_nonneg.mpr neg))
  unfold DiskCovering.N29.Lower.Classification.EightPrice.Price.Charge
  norm_num [price,DiskCovering.N29.Lower.Classification.EightPrice.q] at hfoot loss ⊢
  linarith only [hfoot,loss,lo]

/-- B16 K9 needs at least twelve sites in the actual autonomous block.
There are exactly seven unused owner labels and at most eleven central
triangular faces in the excluded range. -/
theorem twelve_sites {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (B : (positiveOwners d).card=16)
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (area : FaceArea d r Q.card v) (inj : Function.Injective o) :
    12≤Q.card := by
  by_contra! small
  have hqr : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r≤1 := by norm_num [Root.cap] at hu; norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]; linarith only [hu]
  let A := fun i => radial d (v i)*radial d (v (finRotate 9 i))*Real.sin (a i).val
  have tar := DiskCovering.N29.Lower.Classification.SignedShellArea.distinct_budget M hqr L.2.2.1 inj
  rw [B] at tar
  have facecap := DiskCovering.N29.Lower.Classification.SignedShellArea.scaled G area M.covering.1 hqr
  have hf : ((2*Q.card-9-2:ℕ):ℝ)≤11 := by exact_mod_cast (show 2*Q.card-9-2≤11 by omega)
  have areaCap : ∑ i,A i≤11*(26/10:ℝ) := facecap.trans
    (mul_le_mul_of_nonneg_right hf (by norm_num))
  have loc (i : Fin 9) :
      footprint d (o i)+(179/329:ℝ)*(a i).val-(10/329:ℝ)*A i≤149/329 := by
    obtain ⟨x,R,xx,wall,F⟩ := DiskCovering.N29.Lower.Classification.SignedShellArea.face (D:=D) L G M hqr i
    have h := signed_price (owner_domain M hqr (L.2.2.1 i))
      (step_limit (D:=D) M W hu L G (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos (D:=D) L M W hu) i) wall F (other_cap M hqr (L.2.2.1 i))
    unfold DiskCovering.N29.Lower.Classification.EightPrice.Price.Charge at h
    norm_num [price] at h
    rw [xx] at h
    change DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.Classification.EightPrice.q (radial d (o i)) + _ - _ ≤ _ 
    dsimp [A]
    linarith only [h]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => loc i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,G.1] at sum
  norm_num at tar
  linarith only [sum,tar,areaCap,Real.pi_gt_d4]

end
end DiskCovering.N29.Lower.B16.K9.Classification.SixteenArea
