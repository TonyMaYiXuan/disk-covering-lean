module

public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxScalar
public import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxScalar
meta import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.FiveStar.Secant

open Exact.Interval OwnerEdgeTax.Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 16384

/-- The coefficients represent an exact finite difference from the anchor
point, with no smoothness hypothesis. -/
structure Model where
  center : Bounds
  whole : Bounds
  coeff : Vector Bounds 3

def prod (a b : Bounds) := rb (mulBounds a b)
theorem prod_sound {a b : Bounds} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (prod a b) (x*y) := Exact.Interval.Rounded.outward_contains _ _ (mulBounds_contains hx hy)

def point (q : ℚ) := rb (pointBounds q)
theorem point_sound (q : ℚ) : Contains (point q) (q:ℝ) := Exact.Interval.Rounded.outward_contains _ _ (pointBounds_contains q)

def constant (q : ℚ) : Model := ⟨point q,point q,Vector.replicate 3 (point 0)⟩
def plus (a b : Model) : Model :=
  ⟨addBounds a.center b.center,addBounds a.whole b.whole,
    Vector.ofFn fun i => addBounds (a.coeff.get i) (b.coeff.get i)⟩
def minus (a b : Model) : Model :=
  ⟨subBounds a.center b.center,subBounds a.whole b.whole,
    Vector.ofFn fun i => subBounds (a.coeff.get i) (b.coeff.get i)⟩
def times (a b : Model) : Model :=
  ⟨prod a.center b.center,prod a.whole b.whole,Vector.ofFn fun i =>
    addBounds (prod (a.coeff.get i) b.whole) (prod a.center (b.coeff.get i))⟩
def reciprocal (a : Model) : Option Model :=
  if 0 < a.center.lo ∧ 0 < a.whole.lo then
    let ce := rb (positiveInvBounds a.center)
    let va := rb (positiveInvBounds a.whole)
    let factor := negBounds (prod ce va)
    some ⟨ce,va,Vector.ofFn fun i => prod (a.coeff.get i) factor⟩
  else none

def calcOps : Ops (Option Model) :=
  ⟨fun q => some (constant q),fun a b => do return plus (←a) (←b),
    fun a b => do return minus (←a) (←b),fun a b => do return times (←a) (←b),
    fun a => a.bind reciprocal⟩

structure Encloses (t : Fin 3 → ℝ) (m : Model) (x : ℝ) : Prop where
  whole : Contains m.whole x
  data : ∃ c : ℝ, ∃ k : Fin 3 → ℝ, Contains m.center c ∧
    (∀ i, Contains (m.coeff.get i) (k i)) ∧ x=c+k 0*t 0+k 1*t 1+k 2*t 2

def Sound (t : Fin 3 → ℝ) : Option Model → ℝ → Prop
  | none,_ => True
  | some a,x => Encloses t a x

theorem num_ok (t : Fin 3 → ℝ) (q : ℚ) : Encloses t (constant q) (q:ℝ) := by
  refine ⟨point_sound q,q,fun _ => 0,point_sound q,?_,by ring⟩
  intro i
  simpa [constant,Vector.get] using point_sound (0 : ℚ)

private theorem plus_ok {t a b x y} (h : Encloses t a x) (g : Encloses t b y) :
    Encloses t (plus a b) (x+y) := by
  obtain ⟨c,k,hc,hk,hx⟩ := h.data
  obtain ⟨d,l,hd,hl,hy⟩ := g.data
  refine ⟨addBounds_contains h.whole g.whole,c+d,fun i => k i+l i,addBounds_contains hc hd,
    fun i => ?_,by rw [hx,hy]; ring⟩
  simpa only [plus, Exact.Certificate.FiniteTable.vector_get_ofFn] using addBounds_contains (hk i) (hl i)

private theorem minus_ok {t a b x y} (h : Encloses t a x) (g : Encloses t b y) :
    Encloses t (minus a b) (x-y) := by
  obtain ⟨c,k,hc,hk,hx⟩ := h.data
  obtain ⟨d,l,hd,hl,hy⟩ := g.data
  refine ⟨subBounds_contains h.whole g.whole,c-d,fun i => k i-l i,subBounds_contains hc hd,
    fun i => ?_,by rw [hx,hy]; ring⟩
  simpa only [minus, Exact.Certificate.FiniteTable.vector_get_ofFn] using subBounds_contains (hk i) (hl i)

private theorem times_ok {t a b x y} (h : Encloses t a x) (g : Encloses t b y) :
    Encloses t (times a b) (x*y) := by
  obtain ⟨c,k,hc,hk,hx⟩ := h.data
  obtain ⟨d,l,hd,hl,hy⟩ := g.data
  refine ⟨prod_sound h.whole g.whole,c*d,fun i => k i*y+c*l i,prod_sound hc hd,?_,?_⟩
  · intro i
    simpa only [times, Exact.Certificate.FiniteTable.vector_get_ofFn] using
      addBounds_contains (prod_sound (hk i) g.whole) (prod_sound hc (hl i))
  · rw [hx,hy]; ring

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
      simpa only [Exact.Certificate.FiniteTable.vector_get_ofFn, rb] using prod_sound (hk i) (negBounds_contains (prod_sound ic ix))
    · field_simp [hc0.ne',hx0.ne']
      nlinarith only [hx]
  next => trivial

abbrev Certified (t : Fin 3 → ℝ) := {v : ℝ × Option Model // Sound t v.2 v.1}
noncomputable def certifiedOps (t : Fin 3 → ℝ) : Ops (Certified t) where
  num q := ⟨(q,calcOps.num q),num_ok t q⟩
  add a b := ⟨(a.val.1+b.val.1,calcOps.add a.val.2 b.val.2),by
    obtain ⟨⟨x,_|a⟩,ha⟩ := a <;> obtain ⟨⟨y,_|b⟩,hb⟩ := b <;> first | exact trivial | exact plus_ok ha hb⟩
  sub a b := ⟨(a.val.1-b.val.1,calcOps.sub a.val.2 b.val.2),by
    obtain ⟨⟨x,_|a⟩,ha⟩ := a <;> obtain ⟨⟨y,_|b⟩,hb⟩ := b <;> first | exact trivial | exact minus_ok ha hb⟩
  mul a b := ⟨(a.val.1*b.val.1,calcOps.mul a.val.2 b.val.2),by
    obtain ⟨⟨x,_|a⟩,ha⟩ := a <;> obtain ⟨⟨y,_|b⟩,hb⟩ := b <;> first | exact trivial | exact times_ok ha hb⟩
  inv a := ⟨(a.val.1⁻¹,calcOps.inv a.val.2),by
    obtain ⟨⟨x,_|a⟩,ha⟩ := a <;> first | exact trivial | exact recip_ok ha⟩

/-- Radians slope, intercept compensation, and price of the actual squared chord. -/
def row (k : Fin 4) : ℚ × ℚ × ℚ :=
  ![(139286/10000,267285/100000,0),(139286/10000,281446/100000,5304/100000),
    (143735/10000,2858/1000,0),(143735/10000,347215/100000,21266/100000)] k

def expression {T : Type} (op : Ops T) (k : Fin 4) (s u v : T) :=
  pricedAt op (row k).1 ((row k).2.1-1/5000) (row k).2.2 s u v (site op s u) (site op s v)

def range (b : Cell) : Fin 3 → Bounds := ![b.s,b.u,b.v]
def anchor (b : Cell) : Fin 3 → ℚ := ![b.s.hi,(b.u.lo+b.u.hi)/2,(b.v.lo+b.v.hi)/2]
def param (b : Cell) (i : Fin 3) : Model :=
  ⟨pointBounds (anchor b i),range b i,Vector.ofFn fun j => pointBounds (if i=j then 1 else 0)⟩
def spread (b : Cell) (i : Fin 3) := subBounds (range b i) (pointBounds (anchor b i))
def net (b : Cell) (a : Model) : Bounds :=
  addBounds (addBounds (addBounds a.center (prod (a.coeff.get 0) (spread b 0)))
    (prod (a.coeff.get 1) (spread b 1))) (prod (a.coeff.get 2) (spread b 2))
def models (b : Cell) (k : Fin 4) :=
  expression calcOps k (some (param b 0)) (some (param b 1)) (some (param b 2))
def positive (b : Cell) (k : Fin 4) : Bool :=
  match models b k with
  | none => false
  | some a => decide (0 < max a.whole.lo (net b a).lo)

private theorem sound {b : Cell} {s u v : ℝ} (h : b.mem s u v) (k : Fin 4)
    (hp : positive b k=true) : 0 < expression realOps k s u v := by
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
  have cert : Sound t (models b k) (expression realOps k s u v) :=
    (expression (certifiedOps t) k (z 0) (z 1) (z 2)).property
  cases he : models b k with
  | none => simp [positive,he] at hp
  | some a =>
    rw [he] at cert
    obtain ⟨cw,ac,kc,hac,hkc,hval⟩ := cert
    have sp (i : Fin 3) : Contains (spread b i) (t i) := subBounds_contains (hr i) (pointBounds_contains _)
    have hn := addBounds_contains (addBounds_contains (addBounds_contains hac (prod_sound (hkc 0) (sp 0)))
      (prod_sound (hkc 1) (sp 1))) (prod_sound (hkc 2) (sp 2))
    have hn' : Contains (net b a) (expression realOps k s u v) := hval.symm ▸ hn
    have hp' : (0:ℚ)<max a.whole.lo (net b a).lo := by simpa [positive,he] using hp
    exact (show (0:ℝ)<max (a.whole.lo:ℝ) ((net b a).lo:ℝ) by exact_mod_cast hp').trans_le
      (max_le cw.1 hn'.1)

private theorem checked : ∀ (k : Fin 4) (a b : Bool),
    walkWith (fun cell => positive cell k) 33 .s (initial a b)=true := by native_decide

theorem positive_all (k : Fin 4) {s u v : ℝ} (hs : s∈Set.Icc 0 1) (hu : u∈Set.Icc (-1) 1)
    (hv : v∈Set.Icc (-1) 1) (ho : u≤v) : 0 < expression realOps k s u v := by
  obtain ⟨a,ha⟩ := mem_sign hu
  obtain ⟨b,hb⟩ := mem_sign hv
  exact walkWith_sound ho (fun cell => positive cell k) (fun _ hm h => sound hm k h)
    33 .s (initial a b) ⟨by simpa [initial,Contains] using hs,ha,hb⟩ (checked k a b)

end DiskCovering.N28.Lower.Minimality.FiveStar.Secant
