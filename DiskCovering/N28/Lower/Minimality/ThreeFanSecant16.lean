module

public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxSupport
public import DiskCovering.N28.Lower.Minimality.FiveStarInterval
meta import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxSupport
meta import DiskCovering.N28.Lower.Minimality.FiveStarInterval

@[expose] public section

/-! Full-domain prices for untouched owner edges in the fan cuts. -/
namespace DiskCovering.N28.Lower.Minimality.ThreeFanSecant16
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)

open Exact.Interval
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax OwnerEdgeTax.Scalar Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open FiveStar.Secant (prod_sound calcOps Encloses Sound range anchor param spread net Certified certifiedOps)
set_option maxHeartbeats 0
set_option maxRecDepth 16384

noncomputable section

def priceData (j : Fin 6) : ℚ × ℚ × ℚ :=
  ![(25/2,26115/12500,0),(1173/100,19977/10000,89923/1000000),
    (98943/10000,108662/100000,0),(11,14991/10000,0),
    (98943/10000,135105/100000,12854/100000),(98943/10000,173682/100000,7/25)] j

def expression {T : Type} (op : Ops T) (j : Fin 6) (s u v : T) :=
  pricedAt op (priceData j).1 (priceData j).2.1 (priceData j).2.2 s u v (site op s u) (site op s v)

def potential (j : Fin 16) : ℚ :=
  ((#v[43160,-43160,23485,-3418,592,-100,17,-3,0,0,3,-17,100,-592,3418,-23485].get) j : ℚ)/1000000
def sharedCap (j : Fin 16) : ℚ :=
  ((#v[492974,1975207,899062,1349559,1279833,1291797,1289770,1290110,1290066,1290110,
    1289770,1291797,1279833,1349559,899062,1975207].get) j : ℚ)/1000000
def sharedPrice (j : Fin 16) : ℚ := if j=0 then 3441/10000 else if j=1 ∨ j=15 then 0 else 13517/100000
def shared {T : Type} (op : Ops T) (j : Fin 16) (s u v : T) :=
  let p := site op s u
  let w := site op s v
  let n (a : Site T) := op.add (op.mul a.x a.x) (op.mul a.y a.y)
  op.sub (op.add (pricedAt op (970365/100000) (sharedCap j) (sharedPrice j) s u v p w)
    (op.mul (op.num (potential j)) (n p))) (op.mul (op.num (potential (j+1))) (n w))

abbrev Tag := Fin 6 ⊕ Fin 16
def test {T : Type} (op : Ops T) (k : Tag) (s u v : T) :=
  Sum.elim (fun i => expression op i s u v) (fun j => shared op j s u v) k
private def model (j : Tag) (b : Cell) :=
  test calcOps j (some (param b 0)) (some (param b 1)) (some (param b 2))

private def positive (j : Tag) (b : Cell) : Bool :=
  match model j b with
  | none => false
  | some a => decide (0 < max a.whole.lo (net b a).lo)

private theorem positive_sound (j : Tag) {s u v : ℝ} (b : Cell) (h : b.mem s u v)
    (hp : positive j b=true) : 0 < test realOps j s u v := by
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
  have cert : Sound t (model j b) (test realOps j s u v) :=
    by
      cases j with
      | inl k => exact (expression (certifiedOps t) k (z 0) (z 1) (z 2)).property
      | inr k => exact (shared (certifiedOps t) k (z 0) (z 1) (z 2)).property
  cases he : model j b with
  | none => simp [positive,he] at hp
  | some a =>
    rw [he] at cert
    obtain ⟨cw,ac,kc,hac,hkc,hval⟩ := cert
    have sp (i : Fin 3) : Contains (spread b i) (t i) := subBounds_contains (hr i) (pointBounds_contains _)
    have hn := addBounds_contains (addBounds_contains (addBounds_contains hac (prod_sound (hkc 0) (sp 0)))
      (prod_sound (hkc 1) (sp 1))) (prod_sound (hkc 2) (sp 2))
    have hn' : Contains (net b a) (test realOps j s u v) := hval.symm ▸ hn
    have hp' : (0:ℚ)<max a.whole.lo (net b a).lo := by simpa [positive,he] using hp
    exact (show (0:ℝ)<max (a.whole.lo:ℝ) ((net b a).lo:ℝ) by exact_mod_cast hp').trans_le
      (max_le cw.1 hn'.1)

private theorem checked : ∀ j : Tag, ∀ a b : Bool, walkWith (positive j) 33 .s (initial a b)=true := by
  native_decide

theorem full_support (j : Tag) {s u v : ℝ} (hs : s∈Set.Icc 0 1) (hu : u∈Set.Icc (-1) 1)
    (hv : v∈Set.Icc (-1) 1) (ho : u≤v) : 0 < test realOps j s u v := by
  obtain ⟨a,ha⟩ := mem_sign hu
  obtain ⟨b,hb⟩ := mem_sign hv
  exact walkWith_sound ho (positive j) (positive_sound j) 33 .s (initial a b)
    ⟨by simpa [initial,Contains] using hs,ha,hb⟩ (checked j a b)

private theorem arctan_remainder_mono : Monotone (fun x : ℝ => P x-Real.arctan x) := by
  apply monotone_of_hasDerivAt_nonneg (f' := fun x => x^6/(1+x^2)) _ (fun x => by positivity)
  intro x
  convert (deriv_P x).sub (Real.hasDerivAt_arctan x) using 1
  field_simp [show 1+x^2 ≠ 0 by positivity]
  ring

/-- The chord priced here is the same squared chord seen by the adjacent
original face. The fifth-order angle estimate uses monotonicity of its
remainder in the positive orientation of the actual owner edge. -/
theorem price (j : Fin 6) {n : ℕ} {d : Fin n → Point} (C : BoundaryCycle d)
    (hn : NormalizedCover d upperRadius) (i : Fin C.count) :
    ((priceData j).1:ℝ)*delta C i ≤ ((priceData j).2.1:ℝ) +
      cross (scaled upperRadius (d (C.owner i))) (scaled upperRadius (d (C.owner (C.next i))))/2 -
      ((priceData j).2.2:ℝ)*sqDist (scaled upperRadius (d (C.owner i)))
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
  have hp : 0 < expression realOps j K.s K.u K.v := full_support (.inl j) K.radius K.left K.right K.order
  unfold expression at hp
  rw [priced_value _ _ _ _ _ _ hx.ne' hy.ne'] at hp
  rw [turn,←K.area,←K.chord]
  change 0 < ((priceData j).2.1:ℝ)+cross a b/2 -
    ((priceData j).1:ℝ)*(P (b.2/b.1)-P (a.2/a.1)) -
    ((priceData j).2.2:ℝ)*sqDist a b at hp
  fin_cases j <;> norm_num [priceData] at hp ⊢ <;> linarith only [hp,happrox]

end
end DiskCovering.N28.Lower.Minimality.ThreeFanSecant16
