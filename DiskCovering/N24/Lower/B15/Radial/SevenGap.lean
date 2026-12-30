module

public import DiskCovering.N24.Lower.B15.Radial.SevenGapData
public import DiskCovering.N24.Lower.B15.Radial.OriginalPatch
public import DiskCovering.N24.Lower.Minimality.OriginalCapacity
meta import DiskCovering.N24.Lower.B15.Radial.SevenGapData
meta import DiskCovering.N24.Lower.B15.Radial.OriginalPatch
meta import DiskCovering.N24.Lower.Minimality.OriginalCapacity

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Basic.SignedAngle Energy.SupportCapacity
open DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport B14.SupportCircle
open Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N24.Lower.B15.Radial.SevenGapData
open scoped BigOperators Classical
noncomputable section

theorem arc_cap : maxArc comparisonRadius≤(cap:ℝ) := by
  have h : Exact.Interval.RationalTrig.checkSinTurn (cap/2) r 1=true := by native_decide
  apply Energy.SupportCapacity.ScalarPointCertificate.arc_cap_of_sin (by norm_num [comparisonRadius,comparisonQ])
    (by norm_num [cap]) (by norm_num [cap])
  convert (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h).1 using 1 <;>
    norm_num [comparisonRadius,comparisonQ,r,cap]; ring_nf

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {root : InteriorVertex D.center} (P : Data D.center (originalBlock root))

theorem arc_domain (hu : D.rho≤comparisonRadius) (j : Fin D.B) :
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) j∈physicalDomain comparisonRadius :=
  ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le,(Energy.Analytic.RadialStrictVoronoiCover.arc_le_arcsin_of_le D) hu _⟩

theorem face_turn_bound (hu : D.rho≤comparisonRadius) (i : Fin P.size) :
    turn (shell D P i) (shell D P (finRotate P.size i)) ≤ F comparisonRadius ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D P i)) := by
  let j := owner D P i
  let f := P.outsideFace i
  have cov := covers_mono_radius D.covering hu
  have hm : D.boundary.owner j=P.support i := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _
  have mem : D.boundary.owner j∈f.val := by rw [hm]; dsimp [f]; rw [P.outside_vertices]; simp
  have L (v) (hv : v∈f.val) := cell_distance_le cov (f.witness_mem D.normalizedCover.no_three_collinear v hv)
  obtain ⟨pp,pm⟩ := boundary_arc_endpoint_bounds D.boundary cov j
  have sq : sqNorm (arcMidpoint D.boundary j)=1 := boundaryPoint_sqNorm _
  have hr : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have ht := (Energy.SupportCapacity.ThirdRadius.radial_bounds hr
    (show comparisonRadius<1/3 by norm_num [comparisonRadius,comparisonQ]) (arc_domain D hu j)).2.2.2.2
  have limit := DiskCovering.N24.Lower.Geometry.SupportCapacityWitness.single sq hr ht pp pm (L _ mem)
    (L (P.vertex i) (by dsimp [f]; rw [P.outside_vertices]; simp))
    (L (P.vertex (finRotate P.size i)) (by dsimp [f]; rw [P.outside_vertices]; simp))
  apply (le_abs_self _).trans
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
  exact limit

/-- After any one marked edge is removed, the six remaining owners carry
at least 1−9 cap in actual boundary responsibility. -/
theorem six_resource (h7 : P.size=7) (hu : D.rho≤comparisonRadius) (hb : D.B=15)
    (howners : (used D P).card=7) (i : Fin P.size) :
    1-9*(cap:ℝ) ≤ ∑ k∈Finset.univ.erase i,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D P k) := by
  let I := (Finset.univ : Finset (Fin P.size)).erase i
  let J := I.image (owner D P)
  have inj : Function.Injective (owner D P) := by
    have im : (Finset.univ.image (owner D P)).card = (Finset.univ : Finset (Fin P.size)).card := by
      simpa only [used,Finset.card_univ,Fintype.card_fin,h7] using howners
    exact fun _ _ e => (Finset.card_image_iff.mp im) (Finset.mem_univ _) (Finset.mem_univ _) e
  have hc : I.card=6 := by simp [I,Finset.card_erase_of_mem,h7]
  have hcj : J.card=6 := (Finset.card_image_of_injective _ inj).trans hc
  have budget := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) J (fun j _ => (arc_domain D hu j).2.trans arc_cap)
  change 1-((D.B:ℝ)-(J.card:ℝ))*(cap:ℝ) ≤ ∑ j∈J,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j at budget
  have hB : (D.B : ℝ) = 15 := by exact_mod_cast hb
  have hJ : (J.card : ℝ) = 6 := by exact_mod_cast hcj
  rw [hB, hJ, show (15 : ℝ) - 6 = 9 by norm_num] at budget
  dsimp only [J] at budget
  rw [Finset.sum_image (fun _ _ _ _ h => inj h)] at budget
  exact budget

/-- Every genuine edge has a positive angular lift at least 92/125.
Only the other six distinct actual supports are priced. -/
theorem seven_gap (h7 : P.size=7) (hu : D.rho≤comparisonRadius) (hb : D.B=15)
    (hd : deepSites D.center⊆originalBlock root) (i : Fin P.size) :
    92/125≤value (shell D P i) (shell D P (finRotate P.size i)) := by
  let v (j : Fin P.size) := turn (shell D P j) (shell D P (finRotate P.size j))
  let usedArc (j : Fin P.size) := (Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D P j)
  let b : ℝ := SevenGapData.tangent.intercept
  let p : ℝ := SevenGapData.tangent.price
  let I := (Finset.univ : Finset (Fin P.size)).erase i
  have sum : ∑ j,v j=1 := rim_sum D P hu hd
  have distinct := Minimality.OriginalCapacity.fifteen_seven_distinct D P hu hb h7 sum
  have price : 0≤p := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_⟩ := Energy.SupportCapacity.TangentCertificate.check_facts checked
    exact (Rat.cast_nonneg (K := ℝ)).mpr hp
  have hcap : ∀ j,v j ≤ b-p*usedArc j := by
    intro j
    apply (face_turn_bound D P hu j).trans
    exact Energy.SupportCapacity.TangentCertificate.sound_third checked
      (by norm_num [r]) (Or.inl rfl) arc_cap (arc_domain D hu _)
  have hc : I.card=6 := by simp [I,Finset.card_erase_of_mem,h7]
  have others := Finset.sum_le_sum (s:=I) (fun j _ => hcap j)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,hc,nsmul_eq_mul] at others
  have full := Finset.sum_erase_add (Finset.univ : Finset (Fin P.size)) v (Finset.mem_univ i)
  rw [sum] at full
  change (∑ j∈I,v j)+v i=1 at full
  have lower := mul_le_mul_of_nonneg_left (six_resource D P h7 hu hb distinct i) price
  change p*(1-9*(cap:ℝ)) ≤ p*∑ j∈I,usedArc j at lower
  let bound := 1-6*b+p*(1-9*(cap:ℝ))
  have tv : bound≤v i := by
    norm_num only [Nat.cast_ofNat] at others
    dsimp only [bound]
    linarith only [others, full, lower]
  have num : 92/125 < 2*(31415/10000)*bound := by
    simpa only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_one, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_add, bound, b, p] using (Rat.cast_lt (K := ℝ)).mpr SevenGapData.margin
  have pos : 0≤bound := by linarith
  have pi : (31415/10000:ℝ)≤Real.pi := by linarith [Real.pi_gt_d4]
  have total := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pi (by norm_num : (0:ℝ)≤2)) pos
  have ht := mul_le_mul_of_nonneg_left tv (by positivity : 0≤2*Real.pi)
  have ident : 2*Real.pi*v i=value (shell D P i) (shell D P (finRotate P.size i)) := by
    dsimp [v,turn]; field_simp [Real.pi_ne_zero]
  linarith

end
end DiskCovering.N24.Lower.B15.Radial
