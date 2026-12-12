module

public import DiskCovering.N28.Lower.B18.FourFaceFan
public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxSupport
meta import DiskCovering.N28.Lower.B18.FourFaceFan
meta import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxSupport

@[expose] public section

namespace DiskCovering.N28.Lower.B18.FourFaceFan
open Root (upperRadius)
open Geometry.Basic (cross sqNorm)

open Exact.Interval Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open Minimality.OwnerEdgeTax Minimality.OwnerEdgeTax.Scalar
noncomputable section

private def uncappedCredit {T : Type} (op : Ops T) (s t : T) : T :=
  let e := site op s t
  let n := op.add (op.mul e.x e.x) (op.mul e.y e.y)
  op.mul (op.num 4) (op.sub (op.mul (op.num (62/5)) (op.inv n)) (op.num 1))

private def formulaEndpoint {T : Type} (op : Ops T) (right : Bool) (s u v : T) : T :=
  op.sub (formula op s u v) (uncappedCredit op s (if right then v else u))

private theorem credit_sound {s t : ℝ} {S T : Bounds} (hs : Contains S s) (ht : Contains T t) :
    Holds (uncappedCredit intervalOps (some S) (some T)) (uncappedCredit realOps s t) :=
  (uncappedCredit certOps ⟨(s,some S),hs⟩ ⟨(t,some T),ht⟩).property

private theorem subtract_sound {a b : Option Bounds} {x y : ℝ}
    (ha : Holds a x) (hb : Holds b y) : Holds (intervalOps.sub a b) (x-y) := by
  cases a <;> cases b <;> first | exact trivial | exact subBounds_contains ha hb

private def positiveEndpoint (right : Bool) (b : Cell) : Bool :=
  match formulaEndpoint intervalOps right (some b.s) (some b.u) (some b.v) with
  | some a => decide (0 < a.lo)
  | none => false

private theorem endpoint_pass :
    ∀ a b right : Bool, walkWith (positiveEndpoint right) 35 .s (initial a b) = true := by
  native_decide

private theorem scalar_endpoint {s u v : ℝ} (hs : s ∈ Set.Icc 0 1)
    (hu : u ∈ Set.Icc (-1) 1) (hv : v ∈ Set.Icc (-1) 1) (huv : u ≤ v) (right : Bool) :
    0 < formulaEndpoint realOps right s u v := by
  obtain ⟨a,ha⟩ := mem_sign hu
  obtain ⟨b,hb⟩ := mem_sign hv
  refine walkWith_sound huv (positiveEndpoint right) ?_ 35 .s (initial a b)
    ⟨by simpa [initial,Contains] using hs,ha,hb⟩ (endpoint_pass a b right)
  intro box ⟨hS,hU,hV⟩ good
  have hold : Holds (formulaEndpoint intervalOps right (some box.s) (some box.u) (some box.v))
      (formulaEndpoint realOps right s u v) := by
    cases right
    · exact subtract_sound (formula_sound hS hU hV) (credit_sound hS hU)
    · exact subtract_sound (formula_sound hS hU hV) (credit_sound hS hV)
  cases h : formulaEndpoint intervalOps right (some box.s) (some box.u) (some box.v) with
  | none => simp [positiveEndpoint,h] at good
  | some values =>
    have pos : 0 < values.lo := by simpa [positiveEndpoint,h] using good
    rw [h] at hold
    exact (show (0:ℝ) < values.lo by exact_mod_cast pos).trans_le hold.1

private theorem chart_endpoint {s u v : ℝ} (hs : s ∈ Set.Icc 0 1)
    (hu : u ∈ Set.Icc (-1) 1) (hv : v ∈ Set.Icc (-1) 1) (huv : u ≤ v) (right : Bool) :
    (389/50)*Geometry.Basic.SignedAngle.value (siteXY s u) (siteXY s v)-1/5 +
      endpointCredit (siteXY s (if right then v else u)) ≤
    cross (siteXY s u) (siteXY s v)/2 + tax (sqDist (siteXY s u) (siteXY s v)) := by
  let p := siteXY s u
  let w := siteXY s v
  let e := siteXY s (if right then v else u)
  have hp := site_window hs hu
  have hw := site_window hs hv
  have hx : 0 < p.1 := by linarith only [hp.1]
  have hy : 0 < w.1 := by linarith only [hw.1]
  have phase (t : Point) (h : 10/3 ≤ t.1 ∧ |t.2| ≤ 1) : |t.2/t.1| ≤ 3/10 := by
    have ht : 0 < t.1 := by linarith only [h.1]
    rw [abs_div,abs_of_pos ht]
    exact (div_le_iff₀ ht).mpr (by linarith [h.1,h.2])
  have hA := abs_le.mp (arctan_error (phase p hp))
  have hB := abs_le.mp (arctan_error (phase w hw))
  have hnorm := scalar_endpoint hs hu hv huv right
  have unfold_endpoint : formulaEndpoint realOps right s u v =
      formula realOps s u v - 4*((62/5)/sqNorm e-1) := by
    cases right <;> simp [formulaEndpoint,uncappedCredit,realOps,e,siteXY,sqNorm,div_eq_mul_inv,pow_two]
  rw [unfold_endpoint] at hnorm
  have he := priced_value (389/50) c₀ (19/100) s u v hx.ne' hy.ne'
  change formula realOps s u v = _ at he
  rw [he] at hnorm
  change (389/50)*Geometry.Basic.SignedAngle.value p w-1/5+endpointCredit e ≤ cross p w/2+tax (sqDist p w)
  by_cases h : (62/5 : ℝ)/sqNorm e ≤ 1
  · simpa only [endpointCredit,max_eq_left (sub_nonpos.mpr h),mul_zero,add_zero] using
      chart_support hs hu hv huv
  · unfold endpointCredit
    rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h)),Geometry.Basic.SignedAngle.value_eq_axisPhase_sub hx hy]
    change (389/50)*(Real.arctan (w.2/w.1)-Real.arctan (p.2/p.1))-1/5 +
      4*((62/5)/sqNorm e-1) ≤ _
    change 0 < (c₀:ℝ)+cross p w/2-(↑(389/50:ℚ))*(P (w.2/w.1)-P (p.2/p.1)) -
      (↑(19/100:ℚ))*sqDist p w - 4*((62/5)/sqNorm e-1) at hnorm
    have hroot : (173205/100000:ℝ) ≤ Real.sqrt 3 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have htax := le_max_right 0 (intercept-19/100*sqDist p w)
    change _ ≤ tax (sqDist p w) at htax
    dsimp only [intercept,Minimality.OwnerEdgeTax.A] at htax
    norm_num [c₀] at hnorm
    linarith only [hnorm,htax,hroot,hA.1,hB.2]

/-- The real ordinary edge adjoining a four-face cut pays the usual
face tax and one credit for the same actual cut endpoint. -/
theorem edge_endpoint {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (hn : NormalizedCover c upperRadius) (i : Fin C.count) (right : Bool) :
    (389/50:ℝ)*delta C i-1/5 +
      endpointCredit (scaled upperRadius (c (C.owner (if right then C.next i else i)))) ≤
    edgePrice upperRadius (c (C.owner i)) (c (C.owner (C.next i))) := by
  obtain ⟨K⟩ := chart_of_owner C hn i
  have h := chart_endpoint K.radius K.left K.right K.order right
  rw [K.turn,K.area,K.chord] at h
  unfold endpointCredit at h ⊢
  cases right
  · simp only [Bool.false_eq_true,ite_false,K.leftNorm] at h ⊢
    exact h
  · simp only [ite_true,K.rightNorm] at h ⊢
    exact h

end
end DiskCovering.N28.Lower.B18.FourFaceFan
