module

public import DiskCovering.N29.Lower.B15.AreaSum

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenArea
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.EightPrice
open scoped BigOperators Classical
noncomputable section

/-- If only twelve sites were available, the true middle disk would contain
at most twelve or eleven faces. The three possible sign counts give three
separate strict contradictions on those very same faces. -/
theorem thirteen_sites {n b : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin b→Fin n} {a : Lifts b}
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (B : (positiveOwners d).card=15) (shell : 10≤b ∧ b<Q.card)
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (area : FaceArea d r Q.card v)
    (turns : DiskCovering.N29.Lower.B15.Classification.FifteenTurns.Forward a) (credit : Real.pi≤DiskCovering.N29.Lower.B15.Classification.FifteenTurns.credit (positiveOwners d) d o a) :
    13≤Q.card := by
  classical
  by_contra! small
  have qR : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r≤1 := by norm_num [Root.cap] at hu; norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]; linarith
  let T := Finset.univ.filter (fun i => 0≤(a i).val)
  have high : T.card≤b := by simpa [T] using Finset.card_le_card (Finset.filter_subset (fun i => 0≤(a i).val) Finset.univ)
  obtain ⟨U,uc,hU⟩ := turns
  have lo : 10≤T.card := by
    rw [←uc]
    exact Finset.card_le_card (show U⊆T from fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU i hi⟩)
  let Z := fun i => radial d (v i)*radial d (v (finRotate b i))*Real.sin (a i).val/2
  have geom := DiskCovering.N29.Lower.Classification.SignedShellArea.scaled G area M.covering.1 qR
  have double : 2*(∑ i,Z i)≤((2*Q.card-b-2:ℕ):ℝ)*(26/10) := by
    dsimp only [Z]; rw [← Finset.sum_div]; linarith only [geom]
  have price (k : Bool) := budget (Q:=Q) M W hu L G k credit (by omega : b≤11)
  have cut (k : Bool) :
      (((tariff k).g+(tariff k).p+(tariff k).c:ℚ):ℝ)*Real.pi≤
      (∑ i,Z i)+(15:ℝ)*(tariff k).p*footprintCap+
      (T.card:ℝ)*(tariff k).fee+((b-T.card:ℕ):ℝ)*(((DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2-(tariff k).g)*(41/100)) := by
    simpa only [B,Nat.cast_ofNat,Z,T] using price k
  have cases : (b=10 ∧ T.card=10) ∨ (b=11 ∧ T.card=10) ∨ (b=11 ∧ T.card=11) := by omega
  rcases cases with caseA | caseB | caseC
  · obtain ⟨size,forward⟩ := caseA
    have nface : ((2*Q.card-b-2:ℕ):ℝ)≤12 := by exact_mod_cast (show 2*Q.card-b-2≤12 by omega)
    have lower := cut false
    have neg : b-T.card=0 := by omega
    rw [neg,forward] at lower
    norm_num [tariff,footprintCap,DiskCovering.N29.Lower.Classification.EightPrice.q] at lower
    linarith only [double,mul_le_mul_of_nonneg_right nface (by norm_num : (0:ℝ)≤26/10),lower,Real.pi_gt_d6]
  · obtain ⟨size,forward⟩ := caseB
    have nface : ((2*Q.card-b-2:ℕ):ℝ)≤11 := by exact_mod_cast (show 2*Q.card-b-2≤11 by omega)
    have lower := cut false
    have neg : b-T.card=1 := by omega
    rw [neg,forward] at lower
    norm_num [tariff,footprintCap,DiskCovering.N29.Lower.Classification.EightPrice.q] at lower
    linarith only [double,mul_le_mul_of_nonneg_right nface (by norm_num : (0:ℝ)≤26/10),lower,Real.pi_gt_d6]
  · obtain ⟨size,forward⟩ := caseC
    have nface : ((2*Q.card-b-2:ℕ):ℝ)≤11 := by exact_mod_cast (show 2*Q.card-b-2≤11 by omega)
    have lower := cut true
    have neg : b-T.card=0 := by omega
    rw [neg,forward] at lower
    norm_num [tariff,footprintCap,DiskCovering.N29.Lower.Classification.EightPrice.q] at lower
    linarith only [double,mul_le_mul_of_nonneg_right nface (by norm_num : (0:ℝ)≤26/10),lower,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B15.Classification.FifteenArea
