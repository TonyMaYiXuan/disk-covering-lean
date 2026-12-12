module

public import DiskCovering.N30.Lower.B17.Ears.EarGaps

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.EarRays
open Root (radius upperRadiusQ)
open DiskCovering.N30.Lower.B17.Ears.EarLens DiskCovering.N30.Lower.B17.Ears.EarGaps DiskCovering.N30.Lower.B17.Ears.EarTangent DiskCovering.N30.Lower.B17.Ears.EarContraction DiskCovering.N30.Lower.B17.Ears.EarBox DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Exact.Interval

structure Ray where
  lo : Sample
  hi : Sample
  near : Sample
  far : Sample
  deriving DecidableEq,Repr

def Ray.range (r : Ray) : Bounds := ⟨r.lo.turn,r.hi.turn⟩
def Ray.box (r : Ray) : Box := ⟨⟨r.far.cosine.lo,r.near.cosine.hi⟩,⟨r.lo.sine.lo,r.hi.sine.hi⟩⟩
def Ray.check (r : Ray) := r.lo.check && r.hi.check && r.near.check && r.far.check &&
  decide (-1/4≤r.lo.turn ∧ r.hi.turn≤1/4 ∧
    r.near.turn=off r.range (pointBounds 0) ∧ r.far.turn=absUpper r.range)

noncomputable section
private theorem sinMono {u v : ℝ} (lo : -(1/4)≤u) (le : u≤v) (hi : v≤1/4) :
    Real.sin (2*Real.pi*u)≤Real.sin (2*Real.pi*v) := by
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr lo)]
  · nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hi)]
  · exact mul_le_mul_of_nonneg_left le (by positivity)

private theorem cosAnti {u v : ℝ} (lo : 0≤u) (le : u≤v) (hi : v≤1/2) :
    Real.cos (2*Real.pi*v)≤Real.cos (2*Real.pi*u) := by
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hi)]
  · exact mul_le_mul_of_nonneg_left le (by positivity)

theorem Ray.sound (r : Ray) (ok : r.check=true) {u : ℝ} (h : Contains r.range u) :
    Has r.box (boundaryPoint u) := by
  simp only [Ray.check,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,facts⟩:=ok
  obtain ⟨lo,hi,near,far⟩:=of_decide_eq_true facts
  have l : -(1/4:ℝ)≤r.lo.turn:=by
    have hq : ((-1/4:ℚ):ℝ)≤r.lo.turn := by exact_mod_cast lo
    norm_num at hq; linarith only [hq]
  have m : (r.hi.turn:ℝ)≤1/4:=by
    have hq : (r.hi.turn:ℝ)≤((1/4:ℚ):ℝ) := by exact_mod_cast hi
    norm_num at hq; linarith only [hq]
  have hlo : (r.lo.turn:ℝ)≤u := h.1
  have hhi : u≤(r.hi.turn:ℝ) := h.2
  have dom : r.lo.turn≤r.hi.turn:=by exact_mod_cast hlo.trans hhi
  have endL : |r.lo.turn|≤1/4:=_root_.abs_le.mpr ⟨by linarith only [lo],dom.trans hi⟩
  have endR : |r.hi.turn|≤1/4:=_root_.abs_le.mpr ⟨by linarith only [lo,dom],hi⟩
  have F : r.far.turn≤1/4:=by rw [far];exact max_le endL endR
  have F' : (r.far.turn:ℝ)≤1/2:=by
    have hq : (r.far.turn:ℝ)≤((1/2:ℚ):ℝ) := by exact_mod_cast F.trans (by norm_num : (1/4:ℚ)≤1/2)
    norm_num at hq; linarith only [hq]
  have N : (0:ℝ)≤r.near.turn:=by rw [near];exact_mod_cast le_max_left (0:ℚ) _
  have nU : (r.near.turn:ℝ)≤|u|:=by rw [near];simpa using off_sound h (pointBounds_contains 0)
  have fU : |u|≤(r.far.turn:ℝ):=by rw [far];exact absUpper_sound h
  have cosAbs : Real.cos (2*Real.pi*|u|)=Real.cos (2*Real.pi*u):=by
    rcases le_total 0 u with p|p
    · rw [abs_of_nonneg p]
    · rw [abs_of_nonpos p,mul_neg,Real.cos_neg]
  have cL:=cosAnti (abs_nonneg u) fU F'
  have cR:=cosAnti N nU (fU.trans F')
  rw [cosAbs] at cL cR
  exact ⟨⟨(r.far.sound d).1.1.trans cL,cR.trans (r.near.sound c).1.2⟩,
    ⟨(r.lo.sound a).2.1.trans (sinMono l hlo (hhi.trans m)),
     (sinMono (l.trans hlo) hhi m).trans (r.hi.sound b).2.2⟩⟩

end

structure Angles where
  t : Bounds
  l : Bounds
  h : Bounds
  deriving DecidableEq,Repr

def Angles.has (p : Angles) (S : State) := Contains p.t S.t ∧ Contains p.l S.l ∧ Contains p.h S.h

structure Lens where
  l : Ray
  r : Ray
  a : Ray
  b : Ray
  depth : Nat
  deriving DecidableEq,Repr

def Lens.domain (z : Lens) : Domain :=
  let b:=max 0 z.r.box.y.lo
  ⟨z.l.box,z.r.box,z.a.box,z.b.box,upperRadiusQ,b,wallUp b⟩

def subset (a b : Bounds) : Bool := decide (b.lo≤a.lo ∧ a.hi≤b.hi)
theorem subset_sound {a b : Bounds} {x : ℝ} (hx : Contains a x) (h : subset a b=true) : Contains b x := by
  obtain ⟨l,r⟩:=of_decide_eq_true h
  exact ⟨(show (b.lo:ℝ)≤a.lo by exact_mod_cast l).trans hx.1,
    hx.2.trans (by exact_mod_cast r)⟩

def Lens.covers (z : Lens) (p : Angles) :=
  let t:=scaleBounds p.t (1/2)
  subset (negBounds t) z.l.range && subset t z.r.range &&
    subset (subBounds p.l t) z.a.range && subset (subBounds t p.h) z.b.range

def Lens.check (z : Lens) := z.l.check && z.r.check && z.a.check && z.b.check &&
  decide (fitsNumbers z.domain.radius z.domain.sine) &&
  (decide (2*z.domain.radius<z.domain.sine) ||
   DiskCovering.N30.Lower.B17.Ears.EarContraction.check z.domain (root z.r.box.x z.domain.radius z.domain.sine) z.depth)

theorem Lens.excluded (z : Lens) (p : Angles) (S : State) (hp : p.has S)
    (covers : z.covers p=true) (ok : z.check=true) : False := by
  simp only [Lens.check,Bool.and_eq_true_iff,Bool.or_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨l,r⟩,a⟩,b⟩,safe⟩,pay⟩:=ok
  simp only [Lens.covers,Bool.and_eq_true_iff] at covers
  obtain ⟨⟨⟨cl,cr⟩,ca⟩,cb⟩:=covers
  have t:=scaleBounds_contains hp.1 (1/2)
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at t
  change Contains (scaleBounds p.t (1/2)) (S.t*(1/2)) at t
  rw [show S.t*(1/2)=S.t/2 by ring] at t
  have hleft:=z.l.sound l (subset_sound (negBounds_contains t) cl)
  have hright:=z.r.sound r (subset_sound t cr)
  have ha:=z.a.sound a (subset_sound (subBounds_contains hp.2.1 t) ca)
  have hb:=z.b.sound b (subset_sound (subBounds_contains t hp.2.2) cb)
  have left : boundaryPoint (-(S.t/2))=(S.frame.cosine,-S.frame.sine):=by
    rw [S.cosine,S.sine];unfold boundaryPoint;rw [mul_neg,show 2*Real.pi*(S.t/2)=Real.pi*S.t by ring,Real.cos_neg,Real.sin_neg]
  have right : boundaryPoint (S.t/2)=(S.frame.cosine,S.frame.sine):=by
    rw [S.cosine,S.sine];unfold boundaryPoint;rw [show 2*Real.pi*(S.t/2)=Real.pi*S.t by ring]
  rw [left] at hleft;rw [right] at hright
  rw [←S.first] at ha;rw [←S.last] at hb
  have low : (z.domain.sine:ℝ)≤S.frame.sine:=by
    change ((max 0 z.r.box.y.lo:ℚ):ℝ)≤_
    rw [Rat.cast_max,Rat.cast_zero];exact max_le S.frame.sine0 hright.2.1
  have hi : S.frame.r≤(z.domain.radius:ℝ):=S.radius
  obtain ⟨hw,realizes⟩:=DiskCovering.N30.Lower.B17.Ears.EarLens.realize S.frame z.domain z.r.box.x hi low rfl
    (of_decide_eq_true safe) hright.1 hleft hright ha hb
  rcases pay with impossible|verified
  · have bound : 2*(z.domain.radius:ℝ)<(z.domain.sine:ℝ):=by exact_mod_cast of_decide_eq_true impossible
    have y:=S.frame.coordinates.2
    linarith only [bound,low,hi,S.frame.small,y,abs_nonneg S.frame.W.2]
  · exact check_sound realizes _ hw verified

end DiskCovering.N30.Lower.B17.Ears.EarRays
