module

public import DiskCovering.N28.Lower.B18.K8.Ledger

@[expose] public section

namespace DiskCovering.N28.Lower.B18.K8.EightShell.Price
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open B16.LowDegree.DeepPayment (patch patch_sum outerArea deficit charge_faces deep_subset)
open Minimality.OwnerEdgeTax (A)
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

private theorem sum_four (fan : ∀ i,1≤A.advance i ∧ A.advance i≤3) :
    (∑ i,(fanPrice (A.advance i):ℝ))=
      (count A 1:ℝ)*(m₁:ℝ)+(count A 2:ℝ)*(m₂:ℝ)+(count A 3:ℝ)*(m₃:ℝ) :=by
  have per (i) : (fanPrice (A.advance i):ℝ)=(if A.advance i=1 then (m₁:ℝ) else 0)+
      (if A.advance i=2 then (m₂:ℝ) else 0)+(if A.advance i=3 then (m₃:ℝ) else 0) :=by
    have bounds:=fan i
    rcases (by omega : A.advance i=1 ∨ A.advance i=2 ∨ A.advance i=3) with h|h|h <;> simp [h,fanPrice]
  simp only [per,Finset.sum_add_distrib,Classification.SupportPrice.count_sum,count]

theorem normalized_inner (h18 : C.count=18) (h8 : A.rim.size=8) (hu : σ<upperRadius)
    (y : Fin 28) (hy : y∈deepSites d) (fee : ℝ) (fit : fee*σ^2 ≤ deficit d σ y)
    (affordable : fee≤10*Minimality.OwnerEdgeTax.A) :
    outerArea A/upperRadius^2≤10*Minimality.OwnerEdgeTax.A-fee :=by
  have K:=charge_faces A.diagram.normalized (patch A) (deep_subset A hy)
  have count : (patch A).card=10 :=by have :=patch_count_sum A h18; omega
  rw [patch_sum,count] at K
  have sq:=pow_le_pow_left₀ A.diagram.normalized.covering.1 hu.le 2
  have scale:=mul_le_mul_of_nonneg_left sq (sub_nonneg.mpr affordable)
  apply (div_le_iff₀ (sq_pos_of_pos (by norm_num [upperRadius,upperRadiusQ]))).mpr
  change outerArea A+deficit d σ y≤(10:ℝ)*(Minimality.OwnerEdgeTax.A*σ^2) at K
  linarith only [K,fit,scale]

private theorem price_bound (h18 : C.count=18) (h8 : A.rim.size=8) (ho : IsEmpty (OwnerFace d))
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (fee : ℝ)
    (inner : outerArea A/upperRadius^2≤10*Minimality.OwnerEdgeTax.A-fee) :
    (floorBudget (count A 1):ℝ)+5/4*fee≤0 :=by
  have H:=original_ledger A h18 h8 ho hu hn
  obtain ⟨fan,xMax,v₃,v₂⟩:=counts A h18 h8 ho hu hn
  rw [sum_four A fan] at H
  have t₃ : (count A 3:ℝ)=(count A 1:ℝ)+2 :=by exact_mod_cast v₃
  have t₂ : (count A 2:ℝ)+2*(count A 1:ℝ)=6 :=by exact_mod_cast v₂
  rw [t₃,show (count A 2:ℝ)=6-2*(count A 1:ℝ) by linarith only [t₂]] at H
  have areaHi : Minimality.OwnerEdgeTax.A≤(B16.OwnerCaps.Radial.Grid.upperA:ℝ) :=by
    have h:=Real.sqrt_le_iff.mpr (show 0≤(1732051/1000000:ℝ) ∧ (3:ℝ)≤(1732051/1000000)^2 by norm_num)
    unfold Minimality.OwnerEdgeTax.A B16.OwnerCaps.Radial.Grid.upperA; push_cast; linarith only [h]
  unfold floorBudget
  push_cast
  simp only [div_eq_mul_inv] at H inner
  linarith only [inner,H,areaHi,Real.pi_gt_d6]

/-- All eight-shell, zero-outer-ear survivors have exactly two triple
fans and adjacent degree-six deep sites. Both prices are applied to
the original coordinates and the actual ten-face central patch. -/
theorem original (h18 : C.count=18) (h8 : A.rim.size=8) (ho : IsEmpty (OwnerFace d))
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) :
    count A 1=0 ∧ count A 2=6 ∧ count A 3=2 ∧
    ∀ y∈deepSites d,6≤(neighbors d y).card :=by
  have hl : 1<Minimality.OwnerEdgeTax.A :=by
    have h:=DiskCovering.N28.Lower.B18.PortArea.lower_area
    change (DiskCovering.N28.Lower.B18.PortArea.lowerA : ℝ) ≤ Minimality.OwnerEdgeTax.A at h
    norm_num [DiskCovering.N28.Lower.B18.PortArea.lowerA] at h
    linarith only [h]
  have root : A.root.val∈deepSites d:=Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
  have nonneg : 0≤deficit d σ A.root.val := by
    apply Finset.sum_nonneg
    intro f _
    have h:=Classification.FaceBudget.face_bound A.diagram.normalized f.val
    dsimp only [Geometry.UnitDiskVoronoi.VoronoiStarArea.A,Geometry.UnitDiskVoronoi.VoronoiStarArea.area]
    linarith only [h]
  have cap:=normalized_inner A h18 h8 hu A.root.val root 0
    (by simpa using nonneg) (by linarith only [hl])
  have zero:=price_bound A h18 h8 ho hu hn 0 cap
  obtain ⟨_,size,threes,twos⟩:=counts A h18 h8 ho hu hn
  have none : count A 1=0 :=by
    by_contra ne
    have p : (0:ℝ)<(floorBudget (count A 1):ℝ) :=by exact_mod_cast positive ⟨count A 1,by omega⟩ ne
    linarith only [p,zero]
  refine ⟨none,by omega,by omega,?_⟩
  intro y hy
  by_contra! small
  have interior:=mem_interiorSites.mp (Finset.mem_sdiff.mp hy).1
  have lo:=Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four A.diagram.normalized hp y interior
  have degree : (neighbors d y).card=4 ∨ (neighbors d y).card=5 :=by omega
  have k:=B17.StarLoss.physical A.diagram.normalized interior lo (by omega)
  change _ ≤ deficit d σ y at k
  have tax : 2704/10000*σ^2≤deficit d σ y :=by
    rcases degree with h|h <;> rw [h] at k <;>
      norm_num only [B17.StarLoss.units,Nat.cast_ofNat] at k <;>
      nlinarith only [k,sq_nonneg σ]
  have paid:=normalized_inner A h18 h8 hu y hy (2704/10000) tax (by linarith only [hl])
  have bad:=price_bound A h18 h8 ho hu hn _ paid
  rw [none] at bad
  have strict : (0:ℝ)<(floorBudget 0:ℝ)+5/4*(2704/10000) := by
    have h := (Rat.cast_lt (K := ℝ)).2 with_five
    push_cast at h
    exact h
  linarith only [bad,strict]

end
end DiskCovering.N28.Lower.B18.K8.EightShell.Price
