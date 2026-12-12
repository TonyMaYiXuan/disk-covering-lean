module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Coordinates
public import DiskCovering.N25.Lower.Classification.BoundaryArcBounds
public import DiskCovering.Exact.Interval.HighPrecisionTrig
public import DiskCovering.Exact.Interval.IntervalPositiveInverse

@[expose] public section

/-! A single physical rod joins the repeated owner to the last exterior
face witness. Tangency at a rational ray bounds the entire closed cone;
rounding is charged against the full half-turn difference interval. -/
namespace DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqDist_eq)
open DiskCovering.Exact.Interval DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.Geometry.SupportCapacityGeometry DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.Energy.RadialLens

abbrev R : ℚ := 159/50
structure Row where
  anchor : ℚ
  slope : ℚ
  intercept : ℚ
  sn : Bounds
  cs : Bounds
  rootBox : Bounds

def rhoSin (d : Row) := scaleBounds d.sn R
def rhoCos (d : Row) := scaleBounds d.cs R
def radicand (d : Row) := subBounds (pointBounds 1) (mulBounds (rhoSin d) (rhoSin d))
def valueRange (d : Row) := subBounds (subBounds (rhoCos d) d.rootBox) (pointBounds R)
def slopeRange (d : Row) := mulBounds (scaleBounds DiskCovering.Exact.Interval.HighPrecisionTrig.piBounds 2)
  (mulBounds (rhoSin d) (subBounds (mulBounds (rhoCos d) (positiveInvBounds d.rootBox)) (pointBounds 1)))
def errorRange (d : Row) := mulBounds (subBounds (slopeRange d) (pointBounds d.slope)) ⟨-1/2,1/2⟩

def facts (d : Row) : Prop :=
  0≤d.anchor ∧ d.anchor<1/4 ∧ d.sn.hi<1/R ∧ CheckSqrt (radicand d) d.rootBox ∧
  0<d.rootBox.lo ∧ d.intercept+d.slope*d.anchor≤(valueRange d).lo+(errorRange d).lo
instance (d : Row) : Decidable (facts d) := by dsimp only [facts]; infer_instance

def check (d : Row) : Bool :=
  decide (facts d) && (DiskCovering.Exact.Interval.HighPrecisionTrig.checkSinPi (2*d.anchor) d.sn &&
    DiskCovering.Exact.Interval.HighPrecisionTrig.checkCosPi (2*d.anchor) d.cs)

theorem support (d : Row) (ok : check d=true) :
    let a := 2*Real.pi*(d.anchor:ℝ)
    Interior (R:ℝ) a ∧ ∀x : ℝ, |x|≤1/4 →
      (d.intercept:ℝ)+(d.slope:ℝ)*x ≤
        value R a-(R:ℝ)+angular R a*(2*Real.pi*x-a) := by
  obtain ⟨raw,trig⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨h0,h1,hs,hroot,rpos,hpaid⟩ := of_decide_eq_true raw
  obtain ⟨st,ct⟩ := Bool.and_eq_true_iff.mp trig
  let a := 2*Real.pi*(d.anchor:ℝ)
  have convertArg : Real.pi*((2*d.anchor:ℚ):ℝ)=a := by dsimp [a]; push_cast; ring
  have sn := DiskCovering.Exact.Interval.HighPrecisionTrig.checkSinPi_sound st
  have cs := DiskCovering.Exact.Interval.HighPrecisionTrig.checkCosPi_sound ct
  rw [convertArg] at sn cs
  have ha0 : (0:ℝ)≤(d.anchor:ℝ) := by exact_mod_cast h0
  have ha1 : (d.anchor:ℝ)<1/4 := by simpa using Rat.cast_lt (K := ℝ).mpr h1
  have apos : 0≤a := by dsimp [a]; positivity
  have ahi : a≤Real.pi/2 := by dsimp [a]; nlinarith [Real.pi_pos]
  have sh : Real.sin a<1/(R:ℝ) := sn.2.trans_lt (by exact_mod_cast hs)
  have inner : Interior (R:ℝ) a := by
    refine ⟨by norm_num [R],?_⟩
    rw [abs_of_nonneg apos]
    by_contra h
    have hh := Real.sin_le_sin_of_le_of_le_pi_div_two
      (Real.neg_pi_div_two_le_arcsin (1/(R:ℝ))) ahi (le_of_not_gt h)
    rw [Real.sin_arcsin (by norm_num [R]) (by norm_num [R])] at hh
    linarith
  have rr := scaleBounds_contains sn R
  have cc := scaleBounds_contains cs R
  have rad : Contains (radicand d) (1-(R:ℝ)^2*(Real.sin a)^2) := by
    dsimp only [radicand, rhoSin]
    convert subBounds_contains (pointBounds_contains 1) (mulBounds_contains rr rr) using 1
    push_cast; ring
  have rootBound : Contains d.rootBox (root R a) := DiskCovering.Exact.Interval.sqrt hroot rad
  have val : Contains (valueRange d) (value R a-(R:ℝ)) := by
    dsimp only [valueRange, rhoCos]
    convert subBounds_contains (subBounds_contains cc rootBound) (pointBounds_contains R) using 1
    dsimp [value]; ring
  have angleBound := subBounds_contains (mulBounds_contains cc (positiveInvBounds_contains rpos rootBound)) (pointBounds_contains 1)
  have sl : Contains (slopeRange d) ((2*Real.pi)*angular R a) := by
    dsimp only [slopeRange, rhoSin, rhoCos]
    convert mulBounds_contains (scaleBounds_contains DiskCovering.Exact.Interval.HighPrecisionTrig.piBounds_contains 2)
      (mulBounds_contains rr angleBound) using 1
    dsimp [angular]; push_cast; ring
  refine ⟨inner,?_⟩
  intro x xb
  obtain ⟨xl,xu⟩ := abs_le.mp xb
  have range : Contains ⟨-1/2,1/2⟩ (x-(d.anchor:ℝ)) := by
    constructor <;> push_cast <;> linarith
  have err := mulBounds_contains (subBounds_contains sl (pointBounds_contains d.slope)) range
  have paid : (d.intercept:ℝ)+(d.slope:ℝ)*(d.anchor:ℝ)≤((valueRange d).lo:ℝ)+((errorRange d).lo:ℝ) := by exact_mod_cast hpaid
  change _≤value R a-(R:ℝ)+angular R a*(2*Real.pi*x-a)
  have l : ((errorRange d).lo:ℝ)≤((2*Real.pi)*angular R a-(d.slope:ℝ))*(x-(d.anchor:ℝ)) := err.1
  have fact := val.1
  dsimp only [a] at l fact ⊢
  nlinarith only [paid,l,fact]

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
  {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)

theorem physical (d : Row) (ok : check d=true) (paired : g≠.distinct) :
    DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.radial (P:=P)-DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 15-
      (d.slope:ℝ)*(theta P g.gauge 15-1-DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.zeta H)≤-(d.intercept:ℝ) := by
  let w := DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.located H
  let p := DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.endpt H 15
  let x := DiskCovering.Geometry.Basic.SignedAngle.turn p w
  let γ := DiskCovering.Geometry.Basic.SignedAngle.value p w
  have act : DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.active 15 := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have delt := DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.calibrated_turn H paired 15 act
  have shift : DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.zeta H-(theta P g.gauge 15-1)=x := by
    dsimp only [x, p, w]
    simpa only [DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.wrap,show ((15:Fin 16):ℕ)=15 from rfl,
      show (8:ℕ)≤15 by decide,ite_true,Int.cast_neg,Int.cast_one,sub_eq_add_neg] using delt
  have dist : sqDist w p≤(1:ℝ)^2 := DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.actual_distance H paired 15 act
  have far : (R:ℝ)≤length w := by
    rw [show length w=DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.radial (P:=P) from DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.located_length H]
    exact (show (R:ℝ)≤1/U-1 from by norm_num [R,U,Residual.Capacity.upper,Classification.AngularCaps.upper]).trans (DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.radial_window (P:=P)).1
  have hR : (1:ℝ)<R := by norm_num [R]
  have hv := disk_center_view_bound (by norm_num : (0:ℝ)≤1) hR far dist
  change DiskCovering.Geometry.Basic.VectorAngle.angle w p/(2*Real.pi)≤_ at hv
  rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm] at hv
  have domain : Domain (R:ℝ) γ := by
    refine ⟨hR,?_⟩
    rw [show |γ|=DiskCovering.Geometry.Basic.VectorAngle.angle p w from DiskCovering.Geometry.Basic.SignedAngle.abs_value _ _]
    exact (div_le_div_iff_of_pos_right (by positivity : 0<2*Real.pi)).mp hv
  have gx : γ=2*Real.pi*x := by dsimp [x,γ,DiskCovering.Geometry.Basic.SignedAngle.turn]; field_simp [Real.pi_ne_zero]
  have bx : |x|≤1/4 := by
    dsimp only [x,DiskCovering.Geometry.Basic.SignedAngle.turn]
    rw [abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]
    apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
    linarith only [domain.2,Real.arcsin_le_pi_div_two (1/(R:ℝ))]
  have geom : (length p)^2+(length w)^2-2*length p*length w*Real.cos γ≤1 := by
    have eqn := DiskCovering.Geometry.Basic.SignedAngle.gram_value p w
    have rod : sqDist p w≤(1:ℝ)^2 := by rwa [sqDist_swap]
    rw [sqDist_eq,←length_sq,←length_sq,eqn] at rod
    dsimp only [γ]; nlinarith only [rod]
  have hh := support d ok
  have t := Classification.BoundaryArcBounds.lens_tangent_difference hh.1 domain far (length_nonneg p) geom
  rw [gx] at t
  have lower := (hh.2 x bx).trans t
  have pa : length p=DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 15 := place_length P _ _
  have wa : length w=DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.radial (P:=P) := DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.located_length H
  rw [pa,wa] at lower
  nlinarith only [lower,congrArg (fun z : ℝ=>(d.slope:ℝ)*z) shift]

end DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
