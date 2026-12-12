module

public import DiskCovering.N29.Lower.B17.K10.OrderedResponse
meta import DiskCovering.N29.Lower.B17.K10.OrderedResponse
public import DiskCovering.Energy.Analytic.RadianCosineEnvelope
public import DiskCovering.Exact.Interval.RationalTrig50
meta import DiskCovering.Exact.Interval.RationalTrig50
public import Mathlib.Analysis.Convex.Jensen
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered
open Geometry.Basic (length length_sq sqNorm)
open DiskCovering.Exact.Certificate
open Set
open scoped Fin.NatCast
noncomputable section

private def F (a x : ℝ) := 1-Real.cos x-Real.sin a*x

private theorem first_quadrant {a z x : ℝ} (z₁ : -(Real.pi/2)≤z) (z₂ : z≤Real.pi/2)
    (x₁ : -(Real.pi/2)≤x) (x₂ : x≤Real.pi/2) (align : 0≤(Real.sin z-Real.sin a)*(x-z)) :
    F a z≤F a x := by
  have support:=DiskCovering.Energy.Analytic.RadianCosineEnvelope.oneSubCos_ge_tangent_of_interval_curvature z₁ z₂ x₁ x₂
    (fun y hy=>Real.cos_nonneg_of_mem_Icc hy)
  unfold F
  nlinarith only [support,align]

private theorem final_quadrants (a : ℝ) :
    ConcaveOn ℝ (Icc (Real.pi/2) (Real.pi+Real.pi/2)) (F a) := by
  let fp:=fun x=>Real.sin x-Real.sin a
  have deriv (x : ℝ) : HasDerivAt (F a) (fp x) x := by
    have orig:=((hasDerivAt_const x (1:ℝ)).sub (Real.hasDerivAt_cos x)).sub ((hasDerivAt_id x).const_mul (Real.sin a))
    convert orig using 1
    · funext y
      rfl
    · dsimp only [fp]
      ring
  have der2 (x : ℝ) : HasDerivAt fp (Real.cos x) x := (Real.hasDerivAt_sin x).sub_const _
  exact concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (show Continuous (F a) from (show Differentiable ℝ (F a) from fun x=>(deriv x).differentiableAt).continuous).continuousOn
    (fun y _=>(deriv y).hasDerivWithinAt) (fun y _=>(der2 y).hasDerivWithinAt)
    (fun y hy=>Real.cos_nonpos_of_pi_div_two_le_of_le (interior_subset hy).1 (interior_subset hy).2)

/-- For a slope taken at a first-quadrant site, the affine chord deficit has
its minimum at a window endpoint or the site. This covers windows crossing
either inflection point of the ordered-circle energy. -/
private theorem radial_min {lo hi x a c : ℝ} (site : -(Real.pi/2)≤a ∧ a≤Real.pi/2)
    (l : 0≤lo) (h : hi≤Real.pi+Real.pi/2) (hit : x∈Icc lo hi)
    (left : c≤F a lo) (right : c≤F a hi) (mid : lo≤a→a≤hi→c≤F a a) : c≤F a x := by
  have first (t : ℝ) (lt' : lo≤t) (th : t≤hi) (tq : t≤Real.pi/2) : c≤F a t := by
    have minπ:-(Real.pi/2)≤lo:=by linarith [Real.pi_pos]
    by_cases below:a≤lo
    · have slope:=Real.sin_le_sin_of_le_of_le_pi_div_two site.1 (lt'.trans tq) below
      exact left.trans (first_quadrant minπ (lt'.trans tq) (minπ.trans lt') tq
        (mul_nonneg (sub_nonneg.mpr slope) (sub_nonneg.mpr lt')))
    by_cases above:hi≤a
    · have slope:=Real.sin_le_sin_of_le_of_le_pi_div_two ((minπ.trans lt').trans th) site.2 above
      exact right.trans (first_quadrant ((minπ.trans lt').trans th) (above.trans site.2) (minπ.trans lt') tq
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr slope) (sub_nonpos.mpr th)))
    exact (mid (le_of_not_ge below) (le_of_not_ge above)).trans
      (first_quadrant site.1 site.2 (minπ.trans lt') tq (by simp))
  by_cases low:x≤Real.pi/2
  · exact first x hit.1 hit.2 low
  let z:=max lo (Real.pi/2)
  have zx:z≤x:=max_le hit.1 (le_of_not_ge low)
  have zl:c≤F a z := by
    by_cases side:Real.pi/2≤lo
    · simpa [z,max_eq_left side] using left
    · simp only [z,max_eq_right (le_of_not_ge side)]
      exact first _ (le_of_not_ge side) ((le_of_not_ge low).trans hit.2) le_rfl
  exact (le_min zl right).trans ((final_quadrants a).min_le_of_mem_Icc
    ⟨le_max_right _ _,(zx.trans hit.2).trans h⟩ ⟨((le_of_not_ge low).trans hit.2),h⟩ ⟨zx,hit.2⟩)

def chordEnergy (x : ℝ) := 2*(1-Real.cos (2*Real.pi*x))
def chordSlope (s : ℝ) := 4*Real.pi*Real.sin (2*Real.pi*s)

theorem scalar_bound {lo hi t s c : ℝ} (site : -1/4≤s ∧ s≤1/4)
    (bounds : 0≤lo ∧ hi≤3/4) (hit : lo≤t ∧ t≤hi)
    (low : c≤chordEnergy lo-chordSlope s*lo) (high : c≤chordEnergy hi-chordSlope s*hi)
    (middle : lo≤s→s≤hi→c≤chordEnergy s-chordSlope s*s) :
    c+chordSlope s*t≤chordEnergy t := by
  have change_var (v : ℝ) : 2*F (2*Real.pi*s) (2*Real.pi*v)=chordEnergy v-chordSlope s*v := by
    dsimp [F,chordEnergy,chordSlope];ring
  have lift (u v : ℝ) (leq:u≤v) : 2*Real.pi*u≤2*Real.pi*v := mul_le_mul_of_nonneg_left leq (by positivity)
  have pi:0<2*Real.pi:=by positivity
  have z:=radial_min (a:=2*Real.pi*s) (c:=c/2)
    (lo:=2*Real.pi*lo) (hi:=2*Real.pi*hi) (x:=2*Real.pi*t)
    ⟨by linarith only [lift _ _ site.1],by linarith only [lift _ _ site.2]⟩
    (mul_nonneg pi.le bounds.1) (by linarith only [lift _ _ bounds.2])
    ⟨lift _ _ hit.1,lift _ _ hit.2⟩ (by linarith only [low,change_var lo])
    (by linarith only [high,change_var hi]) (by
      intro l h
      linarith only [middle ((mul_le_mul_iff_right₀ pi).mp l) ((mul_le_mul_iff_right₀ pi).mp h),change_var s])
  linarith only [z,change_var t]
open B17Unit22.SwitchMatrix
open Exact.Interval

structure Sample where
  t : ℚ
  cosUpper : ℚ
  sine : Bounds

instance : Inhabited Sample := ⟨⟨0,1,⟨0,0⟩⟩⟩

def Sample.valid (p : Sample) :=
  Exact.Interval.RationalTrig50.checkCosPi (2*p.t) ⟨-1,p.cosUpper⟩ && Exact.Interval.RationalTrig50.checkSinPi (2*p.t) p.sine
def Sample.floor (p : Sample) := 2*(1-p.cosUpper)
def Sample.slope (p : Sample) := scaleBounds (mulBounds Exact.Interval.RationalTrig50.piBounds p.sine) 4

theorem Sample.prices (p : Sample) (ok : p.valid=true) :
    (p.floor:ℝ)≤chordEnergy (p.t:ℝ) ∧ Contains p.slope (chordSlope (p.t:ℝ)) := by
  obtain ⟨cosine,sine⟩:=Bool.and_eq_true_iff.mp ok
  have c:=(Exact.Interval.RationalTrig50.checkCosPi_sound cosine).2
  have s:=Exact.Interval.RationalTrig50.checkSinPi_sound sine
  have ar : Real.pi*((2*p.t:ℚ):ℝ)=2*Real.pi*(p.t:ℝ) := by push_cast;ring
  rw [ar] at c s
  constructor
  · change Real.cos (2*Real.pi*(p.t:ℝ))≤(p.cosUpper:ℝ) at c
    dsimp [Sample.floor,chordEnergy];push_cast;linarith only [c]
  · have h:=scaleBounds_contains (mulBounds_contains Exact.Interval.RationalTrig50.piBounds_contains s) (4:ℚ)
    have eq : Real.pi * Real.sin (2 * Real.pi * (p.t : ℝ)) * ((4 : ℚ) : ℝ) = chordSlope (p.t : ℝ) := by
      unfold chordSlope
      rw [Rat.cast_ofNat]
      ring
    rw [eq] at h
    exact h

structure Window where
  lo : Sample
  hi : Sample
  site : Sample
  deriving Inhabited

def Window.offset (w : Window) (p : Sample) := p.floor-w.site.slope.hi*p.t
def Window.intercept (w : Window) :=
  let endpoints:=min (w.offset w.lo) (w.offset w.hi)
  if w.lo.t≤w.site.t ∧ w.site.t≤w.hi.t then min endpoints (w.offset w.site) else endpoints

def Window.inRange (w : Window) :=
  -1/4≤w.site.t ∧ w.site.t≤1/4 ∧ 0≤w.lo.t ∧ w.lo.t≤w.hi.t ∧ w.hi.t≤3/4

theorem Window.bound (w : Window) (low : w.lo.valid=true) (hi : w.hi.valid=true) (site : w.site.valid=true)
    (range : w.inRange) {t : ℝ} (span : (w.lo.t:ℝ)≤t ∧ t≤(w.hi.t:ℝ)) :
    (w.intercept:ℝ)+(w.site.slope.lo:ℝ)*t≤chordEnergy t := by
  obtain ⟨a, b, l, ord, h⟩ := range
  have S:=w.site.prices site
  have lower (p : Sample) (paid : p.valid=true) (zero : 0≤p.t) :
      (w.offset p:ℝ)≤chordEnergy (p.t:ℝ)-chordSlope (w.site.t:ℝ)*p.t := by
    have term:=mul_le_mul_of_nonneg_right S.2.2 (by exact_mod_cast zero : (0:ℝ)≤p.t)
    dsimp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Window.offset];push_cast;linarith only [term,(p.prices paid).1]
  have endA : w.intercept≤w.offset w.lo ∧ w.intercept≤w.offset w.hi := by
    unfold DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Window.intercept
    split <;> exact ⟨by grind,by grind⟩
  have sa : (-1 : ℝ) / 4 ≤ (w.site.t : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ) |>.mpr a)
  have sb : (w.site.t : ℝ) ≤ 1 / 4 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ) |>.mpr b)
  have sh : (w.hi.t : ℝ) ≤ 3 / 4 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ) |>.mpr h)
  have source:=scalar_bound (s:=(w.site.t:ℝ)) (c:=(w.intercept:ℝ))
    ⟨sa, sb⟩ ⟨by exact_mod_cast l, sh⟩ span
    ((by exact_mod_cast endA.1 : (w.intercept:ℝ)≤(w.offset w.lo:ℝ)).trans (lower w.lo low l))
    ((by exact_mod_cast endA.2 : (w.intercept:ℝ)≤(w.offset w.hi:ℝ)).trans (lower w.hi hi (l.trans ord)))
    (by
      intro x y
      have inside : w.lo.t≤w.site.t ∧ w.site.t≤w.hi.t:=⟨by exact_mod_cast x,by exact_mod_cast y⟩
      have leq:w.intercept≤w.offset w.site:=by simp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Window.intercept,inside]
      exact (by exact_mod_cast leq : (w.intercept:ℝ)≤(w.offset w.site:ℝ)).trans
        (lower w.site site (l.trans inside.1)))
  have term:=mul_le_mul_of_nonneg_right S.2.1 ((by exact_mod_cast l : (0:ℝ)≤w.lo.t).trans span.1)
  linarith only [term,source]

def forward (g : Fin 17→ℝ) (k : Nat) (i : Fin 17) := arc g k i/(2*Real.pi)

theorem physical_chord {p : Nat→Point} {g : Fin 17→ℝ} (G : PhysicalGaps p g) (k : Nat) (i : Fin 17) :
    chordEnergy (forward g k i)=length (Geometry.Basic.vsub (p i.val) (p (i+(k:Fin 17)).val))^2 := by
  rw [length_sq]
  have p0:=G.unit_length i
  have transported:=arc_transport G k i
  rw [transported]
  have tr:=Real.sin_sq_add_cos_sq (arc g k i)
  have θ:2*Real.pi*forward g k i=arc g k i := by unfold forward;field_simp [Real.pi_ne_zero]
  rw [chordEnergy,θ]
  dsimp [turnPoint,sqNorm,Geometry.Basic.vsub] at p0 ⊢
  linear_combination (1+Real.cos (arc g k i)^2+Real.sin (arc g k i)^2-2*Real.cos (arc g k i)) * (-p0) - tr

instance (w : Window) : Decidable w.inRange := by unfold DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Window.inRange;infer_instance
structure Code where
  lo : Nat
  hi : Nat
  site : Nat
  deriving Inhabited

structure Book where
  samples : Array Sample
  codes : Array Code
  ok : samples.toList.all Sample.valid=true

def readSample : CompactStream.Reader Sample := fun q => do
  let (x,q) ← CompactStream.readInt q
  let (c,q) ← CompactStream.readInt q
  let (l,q) ← CompactStream.readInt q
  let (h,q) ← CompactStream.readInt q
  return (⟨(x:ℚ)/10^6,(c:ℚ)/10^20,⟨(l:ℚ)/10^20,(h:ℚ)/10^20⟩⟩,q)

def readCode : CompactStream.Reader Code := fun q => do
  let (a,q) ← CompactStream.readNat q
  let (b,q) ← CompactStream.readNat q
  let (c,q) ← CompactStream.readNat q
  return (⟨a,b,c⟩,q)

def parseSamples (p : CompactStream.Payload) (n : Nat) := ((CompactStream.parse p (CompactStream.readMany readSample n)).getD []).toArray
def parseWindows (p : CompactStream.Payload) (n : Nat) := ((CompactStream.parse p (CompactStream.readMany readCode n)).getD []).toArray

def lookupSample (books : Array Book) (stride i : Nat) : Sample :=
  match books[i/stride]? with
  | none => default
  | some book => book.samples[i%stride]?.getD default

def lookupCode (books : Array Book) (stride i : Nat) : Code :=
  match books[i/stride]? with
  | none => default
  | some book => book.codes[i%stride]?.getD default

def fetchWindow (books : Array Book) (stride i : Nat) : Window :=
  let c:=lookupCode books stride i
  ⟨lookupSample books stride c.lo,lookupSample books stride c.hi,lookupSample books stride c.site⟩

theorem lookup_valid (books : Array Book) (stride i : Nat) : (lookupSample books stride i).valid=true := by
  have deflt : (default:Sample).valid=true:=by native_decide
  cases h:books[i/stride]? with
  | none => simpa only [lookupSample,h] using deflt
  | some row =>
    cases k:row.samples[i%stride]? with
    | none=>simpa only [lookupSample,h,k,Option.getD_none] using deflt
    | some s=>
      have m:=Array.mem_of_getElem? k
      simpa only [lookupSample,h,k,Option.getD_some] using
        (List.all_eq_true.mp row.ok s (by simpa using m))

theorem fetch_valid (books : Array Book) (stride i : Nat) :
    let w:=fetchWindow books stride i
    w.lo.valid=true ∧ w.hi.valid=true ∧ w.site.valid=true :=
  ⟨lookup_valid _ _ _,lookup_valid _ _ _,lookup_valid _ _ _⟩
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered
