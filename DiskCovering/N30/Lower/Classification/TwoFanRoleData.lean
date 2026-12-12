module

public import DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry
public import DiskCovering.N30.Lower.Classification.TwoFanMultiplicity
public import DiskCovering.N30.Lower.Classification.TwoFan.RadialPricing
meta import DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry
meta import DiskCovering.N30.Lower.Classification.TwoFanMultiplicity
meta import DiskCovering.N30.Lower.Classification.TwoFan.RadialPricing

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanRoleData
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.TwoFanProjection DiskCovering.N30.Lower.Classification.TwoFanFootprints
open TwoFan.Prices.Radial DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry DiskCovering.N30.Lower.Classification.PhysicalRim
open scoped BigOperators
noncomputable section

/-- Every active slot is one original physical owner; the sum pays for it once. -/
structure Coding {m : ℕ} (f : Fin 9→Fin m) (r : Fin 10) : Prop where
  representative : ∀ i, f (group r i)=f i
  injective : Set.InjOn f (active r : Set (Fin 9))
  repeated_eq : r≠0 → f (repeated r)=f (next (repeated r))

private theorem finite_identities :
    (∀ r : Fin 10, ∀ i : Fin 9, group r i∈active r) ∧
    (∀ r : Fin 10, (active r).card=if r=0 then 9 else 8) ∧
    (∀ i : Fin 9, next i=finRotate 9 i) ∧
    (∀ i : Fin 9, let r : Fin 10 := i.succ
      r≠0 ∧ repeated r=i ∧ next i∉active r) := by native_decide

theorem encode {m : ℕ} {f : Fin 9→Fin m} (h : DiskCovering.N30.Lower.Classification.TwoFanMultiplicity.Profile f) : ∃ r, Coding f r := by
  rcases h with hinj | ⟨i,he,only⟩
  · exact ⟨0,⟨fun j => by simp [group],hinj.injOn,fun h => False.elim (h rfl)⟩⟩
  · let r : Fin 10 := i.succ
    obtain ⟨hr,hrep,hinactive⟩ := finite_identities.2.2.2 i
    change r≠0 at hr
    change repeated r=i at hrep
    change next i∉active r at hinactive
    have heq : f i=f (next i) := by rw [finite_identities.2.2.1]; exact he
    refine ⟨r,⟨?_,?_,fun _ => by rw [hrep]; exact heq⟩⟩
    · intro j
      by_cases hj : j=next i
      · subst j; simp [group,hr,hrep,heq]
      · simp [group,hr,hrep,hj]
    · intro a ha b hb hab
      rcases only a b hab with H | ⟨_,H⟩ | ⟨_,H⟩
      · exact H
      · exact False.elim (hinactive (by rw [finite_identities.2.2.1,←H]; exact hb))
      · exact False.elim (hinactive (by rw [finite_identities.2.2.1,←H]; exact ha))

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {B : Finset (Fin D.m)} (P : Data D.center B) (hk : P.size=9) (b : Fin P.size)

def site (i : Fin 9) := owner D P (index hk b i)
def amount (r : Fin 10) (i : Fin 9) : ℝ :=
  if i∈active r then D.halfArc (site D P hk b i) else 0
def t (i : Fin 9) := excess D P (index hk b i)

theorem amount_rep {r : Fin 10} (C : Coding (site D P hk b) r) (i : Fin 9) :
    amount D P hk b r (group r i) = aperture D P (index hk b i) := by
  rw [amount,ite_eq_left (finite_identities.1 r i),C.representative]
  rfl

private theorem small_gap {i : Fin P.size} (hU : D.rho<upperRadius)
    (h : owner D P i=owner D P (finRotate P.size i)) :
    DiskCovering.Geometry.Basic.SignedAngle.value (carrier P i) (carrier P (finRotate P.size i))≤283/500 := by
  let o := D.center (P.support i)
  have ho := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (P.support_outer i)
  change 1-D.rho≤length o at ho
  have hu : upperRadius < (219/1000:ℝ) := by norm_num [upperRadius,upperRadiusQ]
  have hpos : D.rho<length o := by linarith
  have eq := congrArg D.boundary.owner h
  rw [owner_id,owner_id] at eq
  have h₂ := (carrier_rods D P (finRotate P.size i)).2.2
  rw [←eq] at h₂
  have hangle := DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle D.radius_nonneg hpos (carrier_rods D P i).2.2 h₂
  have hc : Exact.Interval.RationalTrig.checkSinRadian (283/1000) (279/1000) 1=true := by native_decide
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hc).1
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hs
  have hU' : upperRadius<279/1279 := by norm_num [upperRadius,upperRadiusQ]
  have hratio : D.rho/length o ≤ 279/1000 := (div_le_iff₀ (D.radius_nonneg.trans_lt hpos)).mpr (by linarith)
  have ha := (Real.arcsin_le_iff_le_sin' (x:=D.rho/length o) (y:=(283/1000:ℝ))
    (by constructor <;> linarith [Real.pi_gt_three])).mpr (hratio.trans hs)
  apply (le_abs_self _).trans
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_value]
  linarith only [hangle,ha]

structure Physical (r : Fin 10) : Prop where
  angles : ∀ i, gap P hk b i≤(gapCap r i:ℝ)
  bounds : ∀ i, 0≤amount D P hk b r i ∧ amount D P hk b r i≤(usableCap r i:ℝ)
  total : (required r:ℝ)≤∑ i,amount D P hk b r i
  load_le : ∀ i, load (amount D P hk b r (group r i)) ≤ t D P hk b i
  repeated_budget : r≠0 →
    (extraRate:ℝ)*(gap P hk b (repeated r))^2 ≤
      t D P hk b (repeated r)-load (amount D P hk b r (group r (repeated r))) +
      (t D P hk b (next (repeated r))-load (amount D P hk b r (group r (next (repeated r)))))

theorem physical_of_coding (hU : D.rho<upperRadius) (hB : D.B≤19) (hw : ∑ j,
    DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j))=1) {r : Fin 10} (C : Coding (site D P hk b) r) :
    Physical D P hk b r := by
  let A := (active r).image (site D P hk b)
  have hcount : A.card=(active r).card := Finset.card_image_of_injOn C.injective
  have cod (hr : r≠0) :
      owner D P (index hk b (repeated r)) = owner D P (finRotate P.size (index hk b (repeated r))) := by
    simpa only [site,finite_identities.2.2.1,index_next] using C.repeated_eq hr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    by_cases hc : r≠0 ∧ i=repeated r
    · obtain ⟨hr,rfl⟩ := hc
      rw [gapCap, ite_eq_left (show r ≠ 0 ∧ repeated r = repeated r from ⟨hr, rfl⟩)]
      simpa only [Rat.cast_div, Rat.cast_ofNat, gap, raw, index_next] using
        small_gap D P hU (cod hr)
    · rw [gapCap,ite_eq_right hc]
      exact (angular_data P hk b hU hw).1 i
  · intro i
    by_cases hi : i∈active r
    · simp only [amount,usableCap,ite_eq_left hi]
      refine ⟨(D.halfArc_pos _).le, ?_⟩
      rw [show (apertureCap : ℝ) = 0.219806 by norm_num [apertureCap]]
      exact half_cap D hU (site D P hk b i)
    · simp [amount,usableCap,hi]
  · have H := DiskCovering.N30.Lower.Classification.TwoFanFootprints.budget D hU A
    have he : ∑ i, amount D P hk b r i = ∑ j∈A,D.halfArc j := by
      rw [show A=(active r).image (site D P hk b) from rfl,Finset.sum_image C.injective]
      simp only [amount,Finset.sum_ite_mem,Finset.univ_inter]
    rw [←he,hcount,finite_identities.2.1] at H
    have hb : (D.B:ℝ)≤19 := by exact_mod_cast hB
    have hp:=Energy.Analytic.GapSimplex.pi_bounds.1
    by_cases hr : r=0 <;> simp [required,hr,apertureCap] at H ⊢ <;> linarith only [hb,hp,H]
  · intro i
    rw [amount_rep D P hk b C]
    exact excess_lower D P hU _
  · intro hr
    simp only [amount_rep D P hk b C,finite_identities.2.2.1,index_next,t,gap,raw]
    simpa only [extraRate,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using
      pair_excess D P hk hU (index hk b (repeated r)) (cod hr)

theorem physical (hU : D.rho<upperRadius) (hB : D.B≤19) (hw : ∑ j,
    DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j))=1) :
    ∃ r, Physical D P hk b r := by
  obtain ⟨r,C⟩ := encode (DiskCovering.N30.Lower.Classification.TwoFanMultiplicity.reindex P hk b (DiskCovering.N30.Lower.Classification.TwoFanMultiplicity.physical P hk hU hB hw))
  exact ⟨r,physical_of_coding D P hk b hU hB hw C⟩

end
end DiskCovering.N30.Lower.Classification.TwoFanRoleData
