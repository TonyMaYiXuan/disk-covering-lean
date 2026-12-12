module

public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxSupport
public import DiskCovering.N28.Lower.Minimality.FiveStarInterval
meta import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxSupport
meta import DiskCovering.N28.Lower.Minimality.FiveStarInterval

@[expose] public section

/-! One full-domain price for the realized ends of a perimeter edge. -/
namespace DiskCovering.N28.Lower.Minimality.OwnerPrice16
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)

open Exact.Interval
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax OwnerEdgeTax.Scalar Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open FiveStar.Secant (prod_sound calcOps Encloses Sound range anchor param spread net Certified certifiedOps)
set_option maxHeartbeats 0
set_option maxRecDepth 16384

noncomputable section

private def expression {T : Type} (op : Ops T) (s u v : T) :=
  pricedAt op (961601/100000) (1257/1000) (13562/100000) s u v (site op s u) (site op s v)

private def model (b : Cell) :=
  expression calcOps (some (param b 0)) (some (param b 1)) (some (param b 2))

private def positive (b : Cell) : Bool :=
  match model b with
  | none => false
  | some a => decide (0 < max a.whole.lo (net b a).lo)

private theorem positive_sound {s u v : ℝ} (b : Cell) (h : b.mem s u v)
    (hp : positive b=true) : 0 < expression realOps s u v := by
  let x : Fin 3 → ℝ := ![s,u,v]
  let t (i : Fin 3) := x i-(anchor b i:ℝ)
  have hr (i : Fin 3) : Contains (range b i) (x i) := by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hm (i : Fin 3) : Encloses t (param b i) (x i) := by
    refine ⟨hr i,(anchor b i:ℝ),fun j => if i=j then 1 else 0,pointBounds_contains _,?_,?_⟩
    · intro j
      by_cases he : i=j <;> simp [param,Exact.Certificate.FiniteTable.vector_get_ofFn,he,pointBounds,Contains]
    · fin_cases i <;> simp [t]
  let z (i : Fin 3) : Certified t := ⟨(x i,some (param b i)),hm i⟩
  have cert : Sound t (model b) (expression realOps s u v) :=
    (expression (certifiedOps t) (z 0) (z 1) (z 2)).property
  cases he : model b with
  | none => simp [positive,he] at hp
  | some a =>
    rw [he] at cert
    obtain ⟨cw,ac,kc,hac,hkc,hval⟩ := cert
    have sp (i : Fin 3) : Contains (spread b i) (t i) := subBounds_contains (hr i) (pointBounds_contains _)
    have hn := addBounds_contains (addBounds_contains (addBounds_contains hac (prod_sound (hkc 0) (sp 0)))
      (prod_sound (hkc 1) (sp 1))) (prod_sound (hkc 2) (sp 2))
    have hn' : Contains (net b a) (expression realOps s u v) := hval.symm ▸ hn
    have hp' : (0:ℚ)<max a.whole.lo (net b a).lo := by simpa [positive,he] using hp
    exact (show (0:ℝ)<max (a.whole.lo:ℝ) ((net b a).lo:ℝ) by exact_mod_cast hp').trans_le
      (max_le cw.1 hn'.1)

private theorem checked : ∀ a b : Bool, walkWith positive 33 .s (initial a b)=true := by
  native_decide

private theorem full_support {s u v : ℝ} (hs : s∈Set.Icc 0 1) (hu : u∈Set.Icc (-1) 1)
    (hv : v∈Set.Icc (-1) 1) (ho : u≤v) : 0 < expression realOps s u v := by
  obtain ⟨a,ha⟩ := mem_sign hu
  obtain ⟨b,hb⟩ := mem_sign hv
  exact walkWith_sound ho positive positive_sound 33 .s (initial a b)
    ⟨by simpa [initial,Contains] using hs,ha,hb⟩ (checked a b)

private theorem arctan_remainder_mono : Monotone (fun x : ℝ => P x-Real.arctan x) := by
  apply monotone_of_hasDerivAt_nonneg (f' := fun x => x^6/(1+x^2)) _ (fun x => by positivity)
  intro x
  convert (deriv_P x).sub (Real.hasDerivAt_arctan x) using 1
  field_simp [show 1+x^2 ≠ 0 by positivity]
  ring

/-- The chord priced here is the same squared chord seen by the adjacent
original face. The fifth-order angle estimate uses monotonicity of its
remainder in the positive orientation of the actual owner edge. -/
theorem price {n : ℕ} {d : Fin n → Point} (C : BoundaryCycle d)
    (hn : NormalizedCover d upperRadius) (i : Fin C.count) :
    (961601/100000:ℝ)*delta C i ≤ 1257/1000 +
      cross (scaled upperRadius (d (C.owner i))) (scaled upperRadius (d (C.owner (C.next i))))/2 -
      (13562/100000:ℝ)*sqDist (scaled upperRadius (d (C.owner i)))
        (scaled upperRadius (d (C.owner (C.next i)))) := by
  obtain ⟨K⟩ := chart_of_owner C hn i
  let a := siteXY K.s K.u
  let b := siteXY K.s K.v
  have hx : 0 < a.1 := by have := (site_window K.radius K.left).1; dsimp [a]; linarith
  have hy : 0 < b.1 := by have := (site_window K.radius K.right).1; dsimp [b]; linarith
  have hd : 0 < delta C i := mul_pos (by positivity)
    (Classification.OwnerPositive.turn_pos C hn (by norm_num [upperRadius,upperRadiusQ]) i)
  have turn : delta C i = Real.arctan (b.2/b.1)-Real.arctan (a.2/a.1) :=
    K.turn.symm.trans (Geometry.Basic.SignedAngle.value_eq_axisPhase_sub hx hy)
  have hab : a.2/a.1 ≤ b.2/b.1 := Real.arctan_strictMono.le_iff_le.mp (by linarith only [hd,turn])
  have happrox := arctan_remainder_mono hab
  have hp := full_support K.radius K.left K.right K.order
  unfold expression at hp
  rw [priced_value _ _ _ _ _ _ hx.ne' hy.ne'] at hp
  rw [turn,←K.area,←K.chord]
  change 0 < (((1257/1000 : ℚ):ℝ))+cross a b/2 -
    (((961601/100000 : ℚ):ℝ))*(P (b.2/b.1)-P (a.2/a.1)) -
    (((13562/100000 : ℚ):ℝ))*sqDist a b at hp
  norm_num at hp
  linarith only [hp,happrox]

end
end DiskCovering.N28.Lower.Minimality.OwnerPrice16
