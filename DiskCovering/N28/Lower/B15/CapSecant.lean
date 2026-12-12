module

public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxSupport
public import DiskCovering.N28.Lower.Minimality.FiveStarInterval
meta import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxSupport
meta import DiskCovering.N28.Lower.Minimality.FiveStarInterval

@[expose] public section

/-! The sixth supporting line for a fifteen-owner cut, on both endpoints of an actual switch. -/
namespace DiskCovering.N28.Lower.B15.CapSecant
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)


open Exact.Interval
open Minimality.OwnerEdgeTax Minimality.OwnerEdgeTax.Scalar Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.FiveStar.Secant (Model prod prod_sound point_sound constant plus minus times reciprocal calcOps Encloses Sound range anchor param spread net)
set_option maxHeartbeats 0
set_option maxRecDepth 16384

noncomputable section

private theorem vector_get_ofFn {α : Type*} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

private def expression {T : Type} (op : Ops T) (s u v : T) :=
  pricedAt op (1667/100) (959/250) (0) s u v (site op s u) (site op s v)

private theorem num_ok (t : Fin 3 → ℝ) (q : ℚ) : Encloses t (constant q) (q:ℝ) := by
  refine ⟨point_sound q,q,fun _ => 0,point_sound q,?_,by ring⟩
  intro i
  simpa only [Minimality.FiveStar.Secant.constant, Vector.get, Vector.toArray_replicate, Array.getElem_replicate, Rat.cast_zero] using point_sound (0 : ℚ)

private theorem plus_ok {t a b x y} (h : Encloses t a x) (g : Encloses t b y) :
    Encloses t (plus a b) (x+y) := by
  obtain ⟨c,k,hc,hk,hx⟩ := h.data
  obtain ⟨d,l,hd,hl,hy⟩ := g.data
  exact ⟨addBounds_contains h.whole g.whole,c+d,fun i => k i+l i,addBounds_contains hc hd,
    fun i => by simpa only [plus, vector_get_ofFn] using addBounds_contains (hk i) (hl i),by rw [hx,hy]; ring⟩

private theorem minus_ok {t a b x y} (h : Encloses t a x) (g : Encloses t b y) :
    Encloses t (minus a b) (x-y) := by
  obtain ⟨c,k,hc,hk,hx⟩ := h.data
  obtain ⟨d,l,hd,hl,hy⟩ := g.data
  exact ⟨subBounds_contains h.whole g.whole,c-d,fun i => k i-l i,subBounds_contains hc hd,
    fun i => by simpa only [minus, vector_get_ofFn] using subBounds_contains (hk i) (hl i),by rw [hx,hy]; ring⟩

private theorem times_ok {t a b x y} (h : Encloses t a x) (g : Encloses t b y) :
    Encloses t (times a b) (x*y) := by
  obtain ⟨c,k,hc,hk,hx⟩ := h.data
  obtain ⟨d,l,hd,hl,hy⟩ := g.data
  refine ⟨prod_sound h.whole g.whole,c*d,fun i => k i*y+c*l i,prod_sound hc hd,
    fun i => by simpa only [times, vector_get_ofFn] using addBounds_contains (prod_sound (hk i) g.whole) (prod_sound hc (hl i)),?_⟩
  rw [hx,hy]; ring

private theorem recip_ok {t a x} (h : Encloses t a x) : Sound t (reciprocal a) x⁻¹ := by
  obtain ⟨c,k,hc,hk,hx⟩ := h.data
  unfold reciprocal
  split
  next hp =>
    have hc0 := (show (0:ℝ)<(a.center.lo:ℝ) by exact_mod_cast hp.1).trans_le hc.1
    have hx0 := (show (0:ℝ)<(a.whole.lo:ℝ) by exact_mod_cast hp.2).trans_le h.whole.1
    have ic := Exact.Interval.Rounded.outward_contains scale _ (positiveInvBounds_contains hp.1 hc)
    have ix := Exact.Interval.Rounded.outward_contains scale _ (positiveInvBounds_contains hp.2 h.whole)
    refine ⟨ix,c⁻¹,fun i => k i* -(c⁻¹*x⁻¹),ic,?_,?_⟩
    · intro i
      simpa only [vector_get_ofFn, rb] using prod_sound (hk i) (negBounds_contains (prod_sound ic ix))
    · field_simp [hc0.ne',hx0.ne']
      nlinarith only [hx]
  next => trivial

private abbrev Certified (t : Fin 3 → ℝ) := {v : ℝ × Option Model // Sound t v.2 v.1}
private noncomputable def certifiedOps (t : Fin 3 → ℝ) : Ops (Certified t) where
  num q := ⟨(q,calcOps.num q),num_ok t q⟩
  add a b := ⟨(a.val.1+b.val.1,calcOps.add a.val.2 b.val.2),by
    obtain ⟨⟨x,_|a⟩,ha⟩ := a <;> obtain ⟨⟨y,_|b⟩,hb⟩ := b <;> first | exact trivial | exact plus_ok ha hb⟩
  sub a b := ⟨(a.val.1-b.val.1,calcOps.sub a.val.2 b.val.2),by
    obtain ⟨⟨x,_|a⟩,ha⟩ := a <;> obtain ⟨⟨y,_|b⟩,hb⟩ := b <;> first | exact trivial | exact minus_ok ha hb⟩
  mul a b := ⟨(a.val.1*b.val.1,calcOps.mul a.val.2 b.val.2),by
    obtain ⟨⟨x,_|a⟩,ha⟩ := a <;> obtain ⟨⟨y,_|b⟩,hb⟩ := b <;> first | exact trivial | exact times_ok ha hb⟩
  inv a := ⟨(a.val.1⁻¹,calcOps.inv a.val.2),by
    obtain ⟨⟨x,_|a⟩,ha⟩ := a <;> first | exact trivial | exact recip_ok ha⟩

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
      by_cases he : i=j <;> simp [param,he,pointBounds,Contains,vector_get_ofFn]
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
    (1667/100:ℝ)*delta C i ≤ 959/250 +
      cross (scaled upperRadius (d (C.owner i))) (scaled upperRadius (d (C.owner (C.next i))))/2 -
      (0:ℝ)*sqDist (scaled upperRadius (d (C.owner i)))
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
  change 0 < (((959/250 : ℚ):ℝ))+cross a b/2 -
    (((1667/100 : ℚ):ℝ))*(P (b.2/b.1)-P (a.2/a.1)) -
    (((0 : ℚ):ℝ))*sqDist a b at hp
  norm_num at hp
  linarith only [hp,happrox]

end
end DiskCovering.N28.Lower.B15.CapSecant
