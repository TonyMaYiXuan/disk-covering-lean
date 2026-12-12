module

public import DiskCovering.N29.Lower.B18.PortCost

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost
open Geometry.Basic (length)
open Energy.Graph (weightedEnergy)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators Classical
noncomputable section

attribute [local irreducible] filled grid Blend.Bank.eliminateFor Blend.Bank.gramFor
  DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry correction Blend.Bank.runWith

private theorem verify_parts {a b c d : Bool} (h : ((a && b) && c) && d = true) :
    a=true ∧ b=true ∧ d=true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.2⟩

theorem paidFor {n : ℕ} (es : Fin 60→Node×Node) (r : R) (B : Finset (Fin 9))
    (ok : verifiedFor es r B=true) (d : Fin n→Point) (o : Fin 9→Fin n) (w : Fin 9→Point)
    (eq : B=duplicates o) (range : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (demand : Real.pi-((9+(duplicates o).card:ℕ):ℝ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i)))/
      (multiplicity (duplicates o) i:ℝ))
    (stepCap : ∀ i,|turn w i|≤step (radial (d (o i)))+step (radial (d (o (finRotate 9 i))))) :
    (∑ e : Fin 60,(Blend.Bank.weight r e:ℝ)*rodCap d o e)+(∑ i,(Blend.Bank.κ r i:ℝ)*turn w i)≤(amt r B:ℝ) := by
  let V := fun i => radial (d (o i))
  let mult := multiplicity B
  unfold verifiedFor at ok
  dsimp only at ok
  obtain ⟨_,treeOk,final⟩ := verify_parts ok
  unfold grid at treeOk
  have tree := of_decide_eq_true treeOk
  change (decide (∀ i : Fin 9,Blend.Bank.a r i=DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ∧ Blend.Bank.b r i=0) &&
    decide (∀ t : Fin 4→Fin 9,(1:ℤ)≤(∑ p,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry (filled r B (Blend.Bank.eliminateFor es r)) p t)+
      ⌊correction r B t*10000000⌋))=true at final
  have real := of_decide_eq_true (Bool.and_eq_true_iff.mp final).1
  have lp : 0≤(Blend.Bank.angleWeight r:ℝ) := by unfold Blend.Bank.angleWeight; positivity
  have single (i : Fin 9) : (lastWeight (Blend.Bank.weight r) i:ℝ)*(1+(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-V i)^2+
      (Blend.Bank.angleWeight r:ℝ)*(beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (V i)/(mult i:ℝ))+
      (Blend.Bank.charge r i:ℝ)*step (V i)≤(Blend.Bank.ownerCap r i:ℝ) := by
    have m : 0≤Blend.Bank.angleWeight r/(mult i:ℚ) := by unfold Blend.Bank.angleWeight; positivity
    have bound := Blend.Bank.priceWith_sound r i (Blend.Bank.angleWeight r/(mult i:ℚ)) m (tree i) (range i)
    have leg : Blend.Bank.legBill r i (V i)=(1+(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-V i)^2 := by
      unfold Blend.Bank.legBill
      rw [(real i).1,(real i).2]
      simp [max_eq_left (sq_nonneg _)]
      ring
    rw [leg] at bound
    push_cast at bound
    convert bound using 1
    ring
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => single i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at total
  have pay : (3141592/1000000:ℝ)-((9+B.card:ℕ):ℝ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (V i)/(mult i:ℝ) := by
    change Real.pi-((9+(duplicates o).card:ℕ):ℝ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap≤_ at demand
    rw [←eq] at demand
    linarith only [demand,Real.pi_gt_d6]
  have turns := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (stepCap i)) (show 0≤(Blend.Bank.κ r i:ℝ) by unfold Blend.Bank.κ; positivity))
  change (∑ i,(Blend.Bank.κ r i:ℝ)*turn w i)≤∑ i,(Blend.Bank.κ r i:ℝ)*(step (V i)+step (V (finRotate 9 i))) at turns
  have rotate : (∑ i,(Blend.Bank.κ r i:ℝ)*step (V (finRotate 9 i)))=∑ i,(Blend.Bank.κ r (Blend.Bank.prev i):ℝ)*step (V i) := by
    simpa only [Blend.Bank.prev,Equiv.symm_apply_apply] using (Equiv.sum_comp (finRotate 9)
      (fun i => (Blend.Bank.κ r (Blend.Bank.prev i):ℝ)*step (V i)))
  simp_rw [mul_add] at turns
  rw [Finset.sum_add_distrib,rotate,←Finset.sum_add_distrib] at turns
  simp_rw [←add_mul] at turns
  rw [cap_total]
  simp only [amt,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sum,Rat.cast_ofNat,Rat.cast_natCast]
  simp only [Blend.Bank.charge,Rat.cast_add] at total
  linarith only [total,turns,mul_le_mul_of_nonneg_left pay lp]

theorem impossibleFor {n : ℕ} (es : Fin 60→Node×Node) (r : R) (B : Finset (Fin 9))
    (ok : verifiedFor es r B=true) (d : Fin n→Point) (o : Fin 9→Fin n)
    (eq : B=duplicates o) (range : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (demand : Real.pi-((9+(duplicates o).card:ℕ):ℝ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i)))/
      (multiplicity (duplicates o) i:ℝ))
    (w : Fin 9→Point) (z : Node→Point) (wind : (∑ i,turn w i)=2*Real.pi) (hw : ∀ i,0<length (w i))
    (lim : ∀ i,|turn w i|≤(capAt o i:ℝ)) (tipEq : ∀ i,z (tip i)=anchor (w i))
    (rods : ∀ e : Fin 60,sqDist (z (es e).1) (z (es e).2)≤rodCap d o e)
    (stepCap : ∀ i,|turn w i|≤step (radial (d (o i)))+step (radial (d (o (finRotate 9 i))))) : False := by
  let E := Blend.Bank.eliminateFor es r
  unfold verifiedFor at ok
  dsimp only at ok
  have G := (verify_parts ok).1
  unfold Blend.Bank.gramFor at G
  have domin := Energy.Graph.BoundaryGramResponse.check_sound _ _ _ (Bool.and_eq_true_iff.mp G).1 z
  simp only [graph_cast,Energy.Graph.networkEnergy_edgeNetwork] at domin
  change Energy.Graph.weightedEnergy Blend.Bank.tips (fun p => (Blend.Bank.conductance E p:ℝ)) z≤
    Energy.Graph.weightedEnergy es (fun e => (Blend.Bank.weight r e:ℝ)) z at domin
  have bill : Energy.Graph.weightedEnergy es (fun e => (Blend.Bank.weight r e:ℝ)) z≤
      ∑ e : Fin 60,(Blend.Bank.weight r e:ℝ)*rodCap d o e :=
    Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (rods e) (by unfold Blend.Bank.weight; positivity))
  have net := domin.trans bill
  simp only [Energy.Graph.weightedEnergy,Blend.Bank.tips,tipEq] at net
  have high := paidFor es r B ok d o w eq range demand stepCap
  have low := lowerFor es r B ok o eq w hw wind lim
  linarith only [high,low,net]

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost
