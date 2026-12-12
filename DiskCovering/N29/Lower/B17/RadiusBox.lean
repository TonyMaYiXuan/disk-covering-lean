module

public import DiskCovering.N29.Lower.B17.VariablePins

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox
open Geometry.Basic (length length_nonneg length_sq sqDist_eq vsmul vsub)
open DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi

structure Band where
  lo : ℚ
  hi : ℚ
  deriving Inhabited,DecidableEq
def Inside (I : Band) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)
def value (x y c : ℚ) := x^2+y^2-2*c*x*y
def line (I : Band) (u z : ℚ) := 0≤z*(I.lo-u) ∧ 0≤z*(I.hi-u)
instance (I : Band) (u z : ℚ) : Decidable (line I u z) := by unfold line;infer_instance
structure Tariff where
  first : Band
  last : Band
  hops : Nat
  turn : ℚ
  deriving Inhabited,DecidableEq

def project (I : Band) (a : ℚ) := max I.lo (min I.hi a)
def options (g : Tariff) :=
  let c := cosine g.turn
  [(g.first.lo,project g.last (g.first.lo*c)),(g.first.hi,project g.last (g.first.hi*c)),
   (project g.first (g.last.lo*c),g.last.lo),(project g.first (g.last.hi*c),g.last.hi)]
def accept (g : Tariff) (p : ℚ×ℚ) :=
  let c := cosine g.turn
  decide (line g.first p.1 (p.1-c*p.2) ∧ line g.last p.2 (p.2-c*p.1) ∧
    ((g.hops:ℚ)*maxLeg)^2<value p.1 p.2 c)
def good (g : Tariff) := decide (0≤g.first.lo ∧ 0≤g.last.lo ∧ 0≤g.turn ∧ g.turn≤1/2 ∧ -1≤cosine g.turn) &&
  (options g).any (accept g)

private theorem line_nonnegative {I : Band} {u z : ℚ} (accept : line I u z) {x : ℝ} (atx : Inside I x) :
    0≤(z:ℝ)*(x-u) := by
  by_cases up : 0≤(z:ℝ)
  · have po : 0≤(z:ℝ)*(I.lo-u) := by exact_mod_cast accept.1
    exact po.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right atx.1 _) up)
  · have po : 0≤(z:ℝ)*(I.hi-u) := by exact_mod_cast accept.2
    exact po.trans (mul_le_mul_of_nonpos_left (sub_le_sub_right atx.2 _) (le_of_not_ge up))

theorem lower {I J : Band} {u v c : ℚ} (cl : -1≤c) (ch : c≤1)
    (le : line I u (u-c*v)) (ri : line J v (v-c*u)) {x y : ℝ} (atx : Inside I x) (aty : Inside J y) :
    (value u v c:ℝ)≤x^2+y^2-2*(c:ℝ)*x*y := by
  have a := line_nonnegative le atx
  have b := line_nonnegative ri aty
  have l : -1≤(c:ℝ) := by exact_mod_cast cl
  have h : (c:ℝ)≤1 := by exact_mod_cast ch
  have unit : 0≤1-(c:ℝ)^2 := by nlinarith only [mul_nonneg (by linarith only [l] : 0≤1+(c:ℝ)) (sub_nonneg.mpr h)]
  simp only [Rat.cast_sub,Rat.cast_mul] at a b
  unfold value
  push_cast
  nlinarith only [a,b,sq_nonneg ((x-u)-(c:ℝ)*(y-v)),mul_nonneg unit (sq_nonneg (y-v))]

theorem principal {g : Tariff} {α β rx ry : ℝ} {x y : Point} (ok : good g=true)
    (lx : Inside g.first rx) (ly : Inside g.last ry)
    (px : x=vsmul rx (boundaryPoint α)) (py : y=vsmul ry (boundaryPoint β))
    (d : length (vsub x y)≤(g.hops:ℝ)*(maxLeg:ℝ)) (half : |β-α|≤1/2) : |β-α|≤(g.turn:ℝ) := by
  obtain ⟨bounds,found⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a0,b0,t0,th,cl⟩ := of_decide_eq_true bounds
  obtain ⟨p,_,paid⟩ := List.any_eq_true.mp found
  obtain ⟨first,last,positive⟩ := of_decide_eq_true paid
  have realrx : 0≤rx := (show 0≤(g.first.lo:ℝ) by exact_mod_cast a0).trans lx.1
  have realry : 0≤ry := (show 0≤(g.last.lo:ℝ) by exact_mod_cast b0).trans ly.1
  have trig := Exact.Interval.RationalTrig.cosTurn_enclosed g.turn (show g.turn∈Set.Icc (0:ℚ) 1 by exact ⟨t0,by linarith only [th]⟩)
  have coslim : Real.cos (2*Real.pi*g.turn)≤(cosine g.turn:ℝ) := by
    unfold cosine;rw [Rat.cast_min,Rat.cast_one];exact le_min (Real.cos_le_one _) trig.2
  have fee := lower cl (min_le_left _ _) first last lx ly
  have sq := (sq_le_sq₀ (length_nonneg _) (mul_nonneg (Nat.cast_nonneg _) leg_nonnegative)).mpr d
  rw [length_sq] at sq
  change sqDist x y≤_ at sq
  change x=Geometry.Wheel.PolarChordDistance.polarPoint rx (2*Real.pi*α) at px
  change y=Geometry.Wheel.PolarChordDistance.polarPoint ry (2*Real.pi*β) at py
  rw [px,py,sqDist_eq,Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint,Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint,
    Geometry.Wheel.PolarChordDistance.dot_polarPoint,show 2*Real.pi*β-2*Real.pi*α=2*Real.pi*(β-α) by ring] at sq
  by_contra! far
  have mul0 : 0≤2*Real.pi := by positivity
  have cmp := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg mul0 (show 0≤(g.turn:ℝ) by exact_mod_cast t0))
      (show 2*Real.pi*|β-α|≤Real.pi by nlinarith only [mul_le_mul_of_nonneg_left half mul0]) (mul_le_mul_of_nonneg_left far.le mul0)
  have eq : 2*Real.pi*|β-α|=|2*Real.pi*(β-α)| := by rw [abs_mul,abs_of_nonneg mul0]
  rw [eq,Real.cos_abs] at cmp
  have scaled := mul_le_mul_of_nonneg_left (cmp.trans coslim) (mul_nonneg realrx realry)
  have realprice : ((g.hops:ℝ)*(maxLeg:ℝ))^2 < (value p.1 p.2 (cosine g.turn):ℝ) := by exact_mod_cast positive
  nlinarith only [sq,scaled,fee,realprice]

theorem modulo {g : Tariff} {α β rx ry : ℝ} {x y : Point} (ok : good g=true)
    (lx : Inside g.first rx) (ly : Inside g.last ry)
    (px : x=vsmul rx (boundaryPoint α)) (py : y=vsmul ry (boundaryPoint β))
    (d : length (vsub x y)≤(g.hops:ℝ)*(maxLeg:ℝ)) : ∃ k : ℤ, |β-α-k|≤(g.turn:ℝ) := by
  obtain ⟨k,half⟩ := nearest_integer (β-α)
  have shift : boundaryPoint (β-(k:ℝ))=boundaryPoint β := by
    simpa only [Int.cast_neg,sub_eq_add_neg] using Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency.boundaryPoint_int_shift β (-k)
  have move : β-(k:ℝ)-α=β-α-k := by ring
  have h := principal (α:=α) (β:=β-k) ok lx ly px (by rwa [shift]) d (by rwa [move])
  exact ⟨k,by rwa [move] at h⟩
end DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox
