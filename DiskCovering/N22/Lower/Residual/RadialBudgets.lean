module

public import DiskCovering.N22.Lower.Residual.RadialGates.D2E
public import DiskCovering.N22.Lower.Residual.RadialGates.D2N
public import DiskCovering.N22.Lower.Residual.RadialGates.D4SameE
public import DiskCovering.N22.Lower.Residual.RadialGates.D4SameN
public import DiskCovering.N22.Lower.Residual.RadialGates.D4MixedE
public import DiskCovering.N22.Lower.Residual.RadialGates.D4MixedJ
public import DiskCovering.N22.Lower.Residual.RadialGates.D4MixedGM
public import DiskCovering.N22.Lower.Residual.RadialGates.D4TwoE
public import DiskCovering.N22.Lower.Residual.RadialGates.D4TwoGM
meta import DiskCovering.Basic
meta import DiskCovering.Energy.Analytic.ConcaveSupportCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacity
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityAlgebra
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityConcavityTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityMarkedTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityPointCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityProfile
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityRadial
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityRadialTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityTangent
meta import DiskCovering.Geometry.Wheel.DirectArcArea
meta import DiskCovering.Geometry.Wheel.WheelArcCalculus
meta import DiskCovering.Geometry.Wheel.WheelAreaCalculus
meta import DiskCovering.Geometry.Wheel.WheelPriceSupport
meta import DiskCovering.Geometry.Wheel.WheelScalarAlgebra
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.Geometry.Basic.GeneralPosition
meta import DiskCovering.Geometry.Basic.Irredundant
meta import DiskCovering.Geometry.Basic.Planar
meta import DiskCovering.Geometry.Basic.Plane
meta import DiskCovering.Geometry.Basic.VectorAngle
meta import DiskCovering.Geometry.CentralPatch.DiskRayCone
meta import DiskCovering.Geometry.CentralPatch.MarkedLensAngle
meta import DiskCovering.Geometry.CentralPatch.MarkedLensCone
meta import DiskCovering.Geometry.CentralPatch.MarkedLensTransport
meta import DiskCovering.Geometry.Circle.CircularCap
meta import DiskCovering.Geometry.Circle.ClippedChord
meta import DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps
meta import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
meta import DiskCovering.Geometry.Rod.AngularSegment
meta import DiskCovering.Geometry.UnitDiskVoronoi.Boundary
meta import DiskCovering.Geometry.UnitDiskVoronoi.Circle
meta import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi
meta import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
meta import DiskCovering.Geometry.Wheel.WheelTriangleGeometry
meta import DiskCovering.N22.Lower.Compact.Data.Block000
meta import DiskCovering.N22.Lower.Compact.Data.Block001
meta import DiskCovering.N22.Lower.Compact.Residual.RectangleData
meta import DiskCovering.N22.Lower.Compact.Residual.RectangleGate
meta import DiskCovering.N22.Lower.Compact.Residual.RectanglePrimitives
meta import DiskCovering.N22.Lower.Compact.Tables
meta import DiskCovering.N22.Lower.Residual.BallEndpoint
meta import DiskCovering.N22.Lower.Residual.RadialFootprint
meta import DiskCovering.N22.Lower.Residual.RadialGates.D2E
meta import DiskCovering.N22.Lower.Residual.RadialGates.D2N
meta import DiskCovering.N22.Lower.Residual.RadialGates.D4MixedE
meta import DiskCovering.N22.Lower.Residual.RadialGates.D4MixedGM
meta import DiskCovering.N22.Lower.Residual.RadialGates.D4MixedJ
meta import DiskCovering.N22.Lower.Residual.RadialGates.D4SameE
meta import DiskCovering.N22.Lower.Residual.RadialGates.D4SameN
meta import DiskCovering.N22.Lower.Residual.RadialGates.D4TwoE
meta import DiskCovering.N22.Lower.Residual.RadialGates.D4TwoGM
meta import DiskCovering.N22.Lower.Residual.ScalarBudget
meta import DiskCovering.N22.Lower.Residual.ScalarPointCertificate

@[expose] public section

/-!
The nine complete radial gates and their four strict finite budgets.

`Block` averages actual endpoint geometries at one actual owner arc.  Thus
ordinary edges may use their two endpoints, a marked single its one ordinary
endpoint, and a marked double its three ordinary endpoint occurrences.
Every radial charge remains attached to the same endpoint as its angle.

The four final budget lemmas retain the actual cycle angle and allocation
identities as explicit hypotheses; these are supplied by the Voronoi layer.
-/

namespace DiskCovering.N22.Residual.RadialBudgets

open scoped BigOperators
open RectangleGate MarkedCalculus
noncomputable section

structure Block (kind : Kind) (arc : ℝ) where
  count : ℕ
  count_pos : 0 < count
  radius : Fin count → ℝ
  radius_lower : ∀ j, (RadialFootprint.radialFloor : ℝ) ≤ radius j
  endpoint : ∀ j, Geometry kind arc (radius j)

def Block.value {k a} (b : Block k a) (τ : ℚ) : ℝ :=
  (∑ j, (b.endpoint j).value τ)/(b.count : ℝ)

def Block.usedResource {k a} (b : Block k a) (paired : Bool) : ℝ :=
  (factor k : ℝ)*(∑ j, resource paired (b.radius j))/(b.count : ℝ)

theorem mean_line {n : ℕ} (hn : 0 < n) (f r : Fin n → ℝ)
    (p «λ» a c : ℝ) (h : ∀ j, f j+p*a+«λ»*r j ≤ c) :
    (∑ j,f j)/(n : ℝ)+p*a+«λ»*((∑ j,r j)/(n : ℝ)) ≤ c := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have he : (∑ j,f j)/(n : ℝ)+p*a+«λ»*((∑ j,r j)/(n : ℝ)) =
      ((∑ j,f j)+(n : ℝ)*(p*a)+«λ»*(∑ j,r j))/(n : ℝ) := by
    field_simp [hnR.ne']
  rw [he]
  apply (div_le_iff₀ hnR).2
  nlinarith

/-- Averaging costs the owner arc exactly once. -/
theorem Block.bound {k : Kind} {a : ℝ} (b : Block k a) (paired : Bool)
    (τ : ℚ) (p «λ» c : ℝ)
    (hpoint : ∀ j, (b.endpoint j).value τ+p*a+
      «λ»*(factor k : ℝ)*resource paired (b.radius j) ≤ c) :
    b.value τ+p*a+«λ»*b.usedResource paired ≤ c := by
  have h := mean_line b.count_pos
    (fun j => (b.endpoint j).value τ)
    (fun j => (factor k : ℝ)*resource paired (b.radius j)) p «λ» a c
    (fun j => by simpa only [mul_assoc] using hpoint j)
  simpa only [Block.value,Block.usedResource,← Finset.mul_sum,mul_div_assoc,mul_assoc] using h

theorem d2E_block {a : ℝ} (ha : a ∈ physical U) (b : Block .ordinary a) :
    b.value 0+12*a+(3/20)*b.usedResource true ≤ (21905641/20000000 : ℝ) := by
  apply b.bound true 0 12 (3/20) _
  intro j
  simpa [factor] using RadialGates.D2E.bound ha (b.radius_lower j) (b.endpoint j)

theorem d2N_block {a : ℝ} (ha : a ∈ physical U) (b : Block .lens a) :
    b.value 0+12*a+(3/20)*b.usedResource true ≤ (12233261/20000000 : ℝ) := by
  apply b.bound true 0 12 (3/20) _
  intro j
  simpa [factor] using RadialGates.D2N.bound ha (b.radius_lower j) (b.endpoint j)

theorem d4SameE_block {a : ℝ} (ha : a ∈ physical U) (b : Block .ordinary a) :
    b.value 0+(7/6)*a+(3/10)*b.usedResource false ≤ (1137749/5000000 : ℝ) := by
  apply b.bound false 0 (7/6) (3/10) _
  intro j
  simpa [factor] using RadialGates.D4SameE.bound ha (b.radius_lower j) (b.endpoint j)

theorem d4SameN_block {a : ℝ} (ha : a ∈ physical U) (b : Block .lens a) :
    b.value 0+(7/6)*a+(3/10)*b.usedResource false ≤ (24309243/100000000 : ℝ) := by
  apply b.bound false 0 (7/6) (3/10) _
  intro j
  simpa [factor] using RadialGates.D4SameN.bound ha (b.radius_lower j) (b.endpoint j)

theorem d4MixedE_block {a : ℝ} (ha : a ∈ physical U) (b : Block .ordinary a) :
    b.value 0+2*a+(1/5)*b.usedResource false ≤ (28476747/100000000 : ℝ) := by
  apply b.bound false 0 2 (1/5) _
  intro j
  simpa [factor] using RadialGates.D4MixedE.bound ha (b.radius_lower j) (b.endpoint j)

theorem d4MixedJ_block {a : ℝ} (ha : a ∈ physical U) (b : Block .markedSingle a) :
    b.value 0+2*a+(1/5)*b.usedResource false ≤ (15327367/100000000 : ℝ) := by
  apply b.bound false 0 2 (1/5) _
  intro j
  have h := RadialGates.D4MixedJ.bound ha (b.radius_lower j) (b.endpoint j)
  norm_num [factor] at h ⊢
  exact h

theorem d4MixedGM_block {a : ℝ} (ha : a ∈ physical U) (b : Block .markedMixed a) :
    b.value 0+2*a+(1/5)*b.usedResource false ≤ (16079983/50000000 : ℝ) := by
  apply b.bound false 0 2 (1/5) _
  intro j
  have h := RadialGates.D4MixedGM.bound ha (b.radius_lower j) (b.endpoint j)
  norm_num [factor] at h ⊢
  exact h

theorem d4TwoE_block {a : ℝ} (ha : a ∈ physical U) (b : Block .ordinary a) :
    b.value (1/5)+(7/4)*a+(1/6)*b.usedResource false ≤ (3317149/12500000 : ℝ) := by
  apply b.bound false (1/5) (7/4) (1/6) _
  intro j
  simpa [factor] using RadialGates.D4TwoE.bound ha (b.radius_lower j) (b.endpoint j)

theorem d4TwoGM_block {a : ℝ} (ha : a ∈ physical U) (b : Block .markedMixed a) :
    b.value (1/5)+(7/4)*a+(1/6)*b.usedResource false ≤ (15477991/50000000 : ℝ) := by
  apply b.bound false (1/5) (7/4) (1/6) _
  intro j
  have h := RadialGates.D4TwoGM.bound ha (b.radius_lower j) (b.endpoint j)
  norm_num [factor] at h ⊢
  exact h

def originPaired : ℚ := 3585889/5000000
def originSmall : ℚ := 550607/1000000

theorem origin_paired_upper {d : ℝ} (hd : (RadialFootprint.radialFloor : ℝ) ≤ d) :
    RadialFootprint.paired d ≤ (originPaired : ℝ) := by
  have hc : resourceCheck true RadialFootprint.radialFloor
      (RectangleData.pairedResourceCap ⟨0,by decide⟩) = true := by native_decide
  have h := resourceCheck_sound true RadialFootprint.radialFloor
    (RectangleData.pairedResourceCap ⟨0,by decide⟩) hc hd
  have he : resourceUpper true (RectangleData.pairedResourceCap ⟨0,by decide⟩) = originPaired := by native_decide
  simpa only [resource,ite_true,he] using h

theorem origin_small_upper {d : ℝ} (hd : (RadialFootprint.radialFloor : ℝ) ≤ d) :
    RadialFootprint.small d ≤ (originSmall : ℝ) := by
  have hc : resourceCheck false RadialFootprint.radialFloor
      (RectangleData.smallResourceCap ⟨0,by decide⟩) = true := by native_decide
  have h := resourceCheck_sound false RadialFootprint.radialFloor
    (RectangleData.smallResourceCap ⟨0,by decide⟩) hc hd
  have he : resourceUpper false (RectangleData.smallResourceCap ⟨0,by decide⟩) = originSmall := by native_decide
  simpa only [resource,Bool.false_eq_true,ite_false,he] using h

/-- Removing the one actual origin vertex from the actual circle resource. -/
theorem ordinary_resource_lower {n : ℕ} (f : Fin n → ℝ) (o : Fin n)
    (total cap : ℝ) (hcover : total ≤ ∑ i,f i) (horigin : f o ≤ cap) :
    total-cap ≤ ∑ i ∈ Finset.univ.erase o,f i := by
  have hs : (∑ i ∈ Finset.univ.erase o,f i)+f o = ∑ i,f i := by
    exact Finset.sum_erase_add _ _ (Finset.mem_univ o)
  linarith

theorem exclude_radial_priced {B K : ℕ} (a : ArcPartition B K)
    (v r c : Fin K → ℝ) (p «λ» available : ℝ) (hp : 0 ≤ p) («hλ» : 0 ≤ «λ»)
    (hline : ∀ i,v i+p*a.usedArc i+«λ»*r i ≤ c i)
    (hcycle : 1 ≤ ∑ i,v i) (hresource : available ≤ ∑ i,r i)
    (hbudget : (∑ i,c i)-p*(1-((B-K : ℕ) : ℝ)*arcCap)-«λ»*available < 1) : False := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hline i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  have harc := mul_le_mul_of_nonneg_left a.used_sum_lower hp
  have hres := mul_le_mul_of_nonneg_left hresource «hλ»
  linarith

def oneIntercept {K : ℕ} (j : Fin K) (marked ordinary : ℝ) (i : Fin K) : ℝ :=
  if i=j then marked else ordinary

def twoIntercept {K : ℕ} (j l : Fin K) (left right ordinary : ℝ) (i : Fin K) : ℝ :=
  if i=j then left else if i=l then right else ordinary

theorem d2_eight_excluded_at (a : ArcPartition 13 8) (j : Fin 8)
    (v r : Fin 8 → ℝ)
    (hline : ∀ i,v i+12*a.usedArc i+(3/20)*r i ≤
      oneIntercept j (12233261/20000000) (21905641/20000000) i)
    (hcycle : 1 ≤ ∑ i,v i)
    (hresource : 21/10-(originPaired : ℝ) ≤ ∑ i,r i) : False := by
  apply exclude_radial_priced a v r
    (oneIntercept j (12233261/20000000) (21905641/20000000))
    12 (3/20) (21/10-(originPaired : ℝ))
    (by norm_num) (by norm_num) hline hcycle hresource
  fin_cases j <;> norm_num [oneIntercept,Fin.sum_univ_succ,arcCap,originPaired]

theorem d4_same_excluded_at (a : ArcPartition 14 7) (j : Fin 7)
    (v r : Fin 7 → ℝ)
    (hline : ∀ i,v i+(7/6)*a.usedArc i+(3/10)*r i ≤
      oneIntercept j (24309243/100000000) (1137749/5000000) i)
    (hcycle : 1 ≤ ∑ i,v i)
    (hresource : 1-(originSmall : ℝ) ≤ ∑ i,r i) : False := by
  apply exclude_radial_priced a v r
    (oneIntercept j (24309243/100000000) (1137749/5000000))
    (7/6) (3/10) (1-(originSmall : ℝ))
    (by norm_num) (by norm_num) hline hcycle hresource
  fin_cases j <;> norm_num [oneIntercept,Fin.sum_univ_succ,arcCap,originSmall]

theorem d4_mixed_excluded_at (a : ArcPartition 14 7) (single double : Fin 7)
    (hne : single ≠ double) (v r : Fin 7 → ℝ)
    (hline : ∀ i,v i+2*a.usedArc i+(1/5)*r i ≤
      twoIntercept single double (15327367/100000000) (16079983/50000000)
        (28476747/100000000) i)
    (hcycle : 1 ≤ ∑ i,v i)
    (hresource : 1-(originSmall : ℝ) ≤ ∑ i,r i) : False := by
  apply exclude_radial_priced a v r
    (twoIntercept single double (15327367/100000000) (16079983/50000000)
      (28476747/100000000)) 2 (1/5) (1-(originSmall : ℝ))
    (by norm_num) (by norm_num) hline hcycle hresource
  fin_cases single <;> fin_cases double <;>
    first | exact (hne rfl).elim | norm_num [twoIntercept,Fin.sum_univ_succ,arcCap,originSmall]

theorem d4_two_excluded_at (a : ArcPartition 14 6) (j l : Fin 6)
    (hne : j ≠ l) (v r : Fin 6 → ℝ)
    (hline : ∀ i,v i+(7/4)*a.usedArc i+(1/6)*r i ≤
      twoIntercept j l (15477991/50000000) (15477991/50000000)
        (3317149/12500000) i)
    (hcycle : 1 ≤ ∑ i,v i)
    (hresource : 1-(originSmall : ℝ) ≤ ∑ i,r i) : False := by
  apply exclude_radial_priced a v r
    (twoIntercept j l (15477991/50000000) (15477991/50000000)
      (3317149/12500000)) (7/4) (1/6) (1-(originSmall : ℝ))
    (by norm_num) (by norm_num) hline hcycle hresource
  fin_cases j <;> fin_cases l <;>
    first | exact (hne rfl).elim | norm_num [twoIntercept,Fin.sum_univ_succ,arcCap,originSmall]

end
end DiskCovering.N22.Residual.RadialBudgets
