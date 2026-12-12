module

public import DiskCovering.N28.Lower.B17.K8.JointLedger

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightJoint
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open B18.EightShell
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open B16.LowDegree.DeepPayment (patch patch_sum outerArea)
open Minimality.OwnerEdgeTax (A)
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def count (k : ℕ) := (Finset.univ.filter (fun i => A.advance i = k)).card

private theorem counts (h17 : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    (∀ i,1≤A.advance i ∧ A.advance i≤3) ∧ count A 1≤3 ∧
     count A 3=count A 1+1 ∧ count A 2+2*count A 1=7 :=by
  have fan:=DiskCovering.N28.Lower.B17.K8.EightAnnulus.ranges A h17 h8 Q ho hu hn
  have exact_counts (i) : ((if A.advance i=1 then 1 else 0)+(if A.advance i=2 then 1 else 0)+
      (if A.advance i=3 then 1 else 0)=1) ∧
      ((if A.advance i=1 then 1 else 0)+(if A.advance i=2 then 2 else 0)+
      (if A.advance i=3 then 3 else 0)=A.advance i) := by
    have :=fan i
    constructor <;> split_ifs <;> omega
  have n:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => (exact_counts i).1)
  have total:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => (exact_counts i).2)
  have sum:=A.advance_sum Q
  rw [Fintype.card_eq_zero_iff.mpr ho,Nat.add_zero,h17] at sum
  simp only [Finset.sum_add_distrib,Classification.SupportPrice.count_sum,mul_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,h8] at n total
  change count A 1+count A 2+count A 3=8 at n
  change count A 1+count A 2*2+count A 3*3=∑ i,A.advance i at total
  exact ⟨fan,by omega,by omega,by omega⟩

private theorem sum_four (fan : ∀ i,1≤A.advance i ∧ A.advance i≤3) :
    (∑ i,(fanPrice (A.advance i):ℝ))=
      (count A 1:ℝ)*(m₁:ℝ)+(count A 2:ℝ)*(m₂:ℝ)+(count A 3:ℝ)*(m₃:ℝ) :=by
  have per (i) : (fanPrice (A.advance i):ℝ)=(if A.advance i=1 then (m₁:ℝ) else 0)+
      (if A.advance i=2 then (m₂:ℝ) else 0)+(if A.advance i=3 then (m₃:ℝ) else 0) :=by
    have bounds:=fan i
    rcases (by omega : A.advance i=1 ∨ A.advance i=2 ∨ A.advance i=3) with h|h|h <;> simp [h,fanPrice]
  simp only [per,Finset.sum_add_distrib,Classification.SupportPrice.count_sum,count]

private theorem normalized_inner (h17 : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d) (hu : σ<upperRadius)
    (y : Fin 28) (hy : y∈deepSites d) (fee : ℝ) (fit : fee*σ^2 ≤ B16.LowDegree.DeepPayment.deficit d σ y)
    (affordable : fee≤12*Minimality.OwnerEdgeTax.A) :
    outerArea A/upperRadius^2≤12*Minimality.OwnerEdgeTax.A-fee :=by
  have K:=B16.LowDegree.DeepPayment.charge_faces A.diagram.normalized (patch A) (B16.LowDegree.DeepPayment.deep_subset A hy)
  have count : (patch A).card=12 :=(DiskCovering.N28.Lower.B17.K8.EightDeficit.sizes A h17 h8 Q).2
  rw [patch_sum,count] at K
  have sq:=pow_le_pow_left₀ A.diagram.normalized.covering.1 hu.le 2
  have scale:=mul_le_mul_of_nonneg_left sq (sub_nonneg.mpr affordable)
  apply (div_le_iff₀ (sq_pos_of_pos (by norm_num [upperRadius,upperRadiusQ]))).mpr
  change outerArea A+B16.LowDegree.DeepPayment.deficit d σ y≤(12:ℝ)*(Minimality.OwnerEdgeTax.A*σ^2) at K
  linarith only [K,fit,scale]

private theorem price_bound (h17 : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (fee : ℝ)
    (inner : outerArea A/upperRadius^2≤12*Minimality.OwnerEdgeTax.A-fee) :
    (floorBudget (count A 1):ℝ)+21/10*fee≤0 :=by
  have H:=original_ledger A h17 Q h8 ho hu hn
  obtain ⟨fan,xMax,v₃,v₂⟩:=counts A h17 h8 Q ho hu hn
  rw [sum_four A fan] at H
  have t₃ : (count A 3:ℝ)=(count A 1:ℝ)+1 :=by exact_mod_cast v₃
  have t₂ : (count A 2:ℝ)+2*(count A 1:ℝ)=7 :=by exact_mod_cast v₂
  rw [t₃,show (count A 2:ℝ)=7-2*(count A 1:ℝ) by linarith only [t₂]] at H
  have areaHi : Minimality.OwnerEdgeTax.A≤(B16.OwnerCaps.Radial.Grid.upperA:ℝ) :=by
    have h:=Real.sqrt_le_iff.mpr (show 0≤(1732051/1000000:ℝ) ∧ (3:ℝ)≤(1732051/1000000)^2 by norm_num)
    unfold Minimality.OwnerEdgeTax.A B16.OwnerCaps.Radial.Grid.upperA; push_cast; linarith only [h]
  unfold floorBudget
  push_cast
  rw [mul_div_assoc] at H
  linarith only [inner,H,areaHi,Real.pi_gt_d6]

/-- Eight original shell sites and three original deep sites force the one
triple-advance word. Every true deep degree is at least five. -/
theorem original (h17 : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) :
    count A 1=0 ∧ count A 2=7 ∧ count A 3=1 ∧ ∀ z∈deepSites d,5≤(neighbors d z).card :=by
  obtain ⟨_,n₁,n₃,n₂⟩:=counts A h17 h8 Q ho hu hn
  have area1 : 1<Minimality.OwnerEdgeTax.A :=by
    have t:=B18.PortArea.lower_area
    norm_num [B18.PortArea.lowerA] at t
    change 129903810567 / 100000000000 ≤ Minimality.OwnerEdgeTax.A at t
    linarith only [t]
  have five (z) (hz : z∈deepSites d) : 5≤(neighbors d z).card :=by
    have int:=mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
    have four:=Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four A.diagram.normalized hp z int
    by_contra! ne
    have d4 : (neighbors d z).card=4 :=by omega
    have loss:=B16.LowDegree.DeepPayment.original_loss_of_count A (by omega) hp hz
    rw [d4] at loss
    have tax : (11960/10000:ℝ)*σ^2≤B16.LowDegree.DeepPayment.deficit d σ z := by
      norm_num [B16.LowDegree.DeepPayment.amount] at loss ⊢
      exact loss
    have inner:=normalized_inner A h17 h8 Q hu z hz (11960/10000) tax (by linarith only [area1])
    have bad:=price_bound A h17 h8 Q ho hu hn _ inner
    have yes : (0:ℝ)<(floorBudget (count A 1):ℝ)+21/10*(11960/10000) :=by
      have rat := forbid_four ⟨count A 1,by omega⟩
      simpa only [Rat.cast_zero, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 rat
    linarith only [yes,bad]
  obtain ⟨z,hz,small⟩:=DiskCovering.N28.Lower.B17.K8.EightDeficit.low A h17 h8 Q hp
  have dz : (neighbors d z).card=5 :=by have :=five z hz; omega
  have charge:=B16.LowDegree.DeepPayment.original_loss_of_count A (by omega) hp hz
  rw [dz] at charge
  have tax : 67/250*σ^2≤B16.LowDegree.DeepPayment.deficit d σ z :=by
    norm_num [B16.LowDegree.DeepPayment.amount] at charge
    nlinarith only [charge,sq_nonneg σ]
  have cap:=normalized_inner A h17 h8 Q hu z hz (67/250) tax (by linarith only [area1])
  have bad:=price_bound A h17 h8 Q ho hu hn _ cap
  have ne : count A 1≠3 :=by
    intro h
    rw [h] at bad
    have yes : (0:ℝ)<(floorBudget 3:ℝ)+21/10*(67/250) := by
      simpa only [Rat.cast_zero, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
        using (Rat.cast_lt (K := ℝ)).2 forbid_three
    linarith only [yes,bad]
  have zero : count A 1=0 :=by
    by_contra pos
    exact DiskCovering.N28.Lower.B17.K8.EightAnnulus.original A h17 h8 Q ho hu hn hp
      (show count A 1=1 ∨ count A 1=2 by omega)
  exact ⟨zero,by omega,by omega,five⟩

end
end DiskCovering.N28.Lower.B17.K8.EightJoint
