module

public import DiskCovering.N29.Lower.Classification.ShellPatch
public import DiskCovering.N29.Lower.B16.K10.HighData

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenTen
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch positiveOwners)
open B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.EightPrice B15.Classification.FifteenArea
open scoped BigOperators Classical
noncomputable section

/-- The same ten signed edges price the filled autonomous disk. A negative
step changes the tariff for the entire loop and is counted at its true sign. -/
theorem twelve_sites {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin 10→Fin n} {a : Lifts 10}
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (B : (positiveOwners d).card=16)
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (area : FaceArea d r Q.card v)
    (credit : Real.pi≤B15.Classification.FifteenTurns.credit (positiveOwners d) d o a) : 12≤Q.card := by
  classical
  by_contra! small
  let T := Finset.univ.filter (fun i => 0≤(a i).val)
  let Z := fun i => radial d (v i)*radial d (v (finRotate 10 i))*Real.sin (a i).val/2
  have qR : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r≤1 := by norm_num [Root.cap] at hu; norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]; linarith
  have geom := DiskCovering.N29.Lower.Classification.SignedShellArea.scaled G area M.covering.1 qR
  have fcnt : ((2*Q.card-10-2:ℕ):ℝ)≤10 := by exact_mod_cast (show 2*Q.card-10-2≤10 by omega)
  have upper : (∑ i,Z i)≤13 := by
    dsimp only [Z]
    rw [←Finset.sum_div]
    linarith only [geom,mul_le_mul_of_nonneg_right fcnt (by norm_num : (0:ℝ)≤26/10)]
  have counts : T.card≤10 := by
    simpa [T] using Finset.card_le_card (Finset.filter_subset (fun i => 0≤(a i).val) Finset.univ)
  have cut (k : Bool) :=
    budget_with (D:=D) (Q:=Q) M W hu L G (supports k)
      (by cases k <;> norm_num [rule,rule0,rule1])
      (by cases k <;> norm_num [rule,rule0,rule1])
      (by cases k <;> norm_num [rule,rule0,rule1,DiskCovering.N29.Lower.Classification.EightPrice.q]) credit
  by_cases ten : T.card=10
  · have h := cut true
    change (((rule true).g+(rule true).p+(rule true).c:ℚ):ℝ)*Real.pi ≤
      (∑ i,Z i)+((positiveOwners d).card:ℝ)*(rule true).p*footprintCap+(T.card:ℝ)*(rule true).fee+
        ((10-T.card:ℕ):ℝ)*(((DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2-(rule true).g)*(41/100)) at h
    rw [B,ten] at h
    norm_num [rule,rule0,footprintCap,DiskCovering.N29.Lower.Classification.EightPrice.q] at h
    linarith only [h,upper,Real.pi_gt_d6]
  · have h := cut false
    change (((rule false).g+(rule false).p+(rule false).c:ℚ):ℝ)*Real.pi ≤
      (∑ i,Z i)+((positiveOwners d).card:ℝ)*(rule false).p*footprintCap+(T.card:ℝ)*(rule false).fee+
        ((10-T.card:ℕ):ℝ)*(((DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2-(rule false).g)*(41/100)) at h
    rw [B,Nat.cast_sub counts] at h
    norm_num [rule,rule1,footprintCap,DiskCovering.N29.Lower.Classification.EightPrice.q] at h
    have low : (T.card:ℝ)≤9 := by exact_mod_cast (show T.card≤9 by omega)
    linarith only [h,upper,low,Real.pi_gt_d6]

theorem block_lower {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (lo : 10≤P.size) (deep : P.size<Q.card)
    (attach : n<(positiveOwners d).card+Q.card+4) : 12≤Q.card := by
  by_cases ten : P.size=10
  · obtain ⟨v,o,a,L,G,area,_,credit⟩ := B15.Classification.FifteenTurns.original_credit A hu attach (P.size_eq ▸ ten)
    exact twelve_sites (D:=D) M W hu hb L G area credit
  · omega

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenTen
