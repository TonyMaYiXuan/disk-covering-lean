module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Diameter

@[expose] public section

/-! Intersect the earlier certified path bound with the actual endpoint
angle boxes and the two complementary sums of support caps. -/
namespace DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction.Diameter
open DiskCovering.Exact.Interval

def carry (i : Fin 8) (s : Nat) : ℚ := if i.val+s<8 then 0 else 1

def initial (i : Fin 8) (s : Nat) (left right : Bounds) : Bounds :=
  ⟨max (1-(8-(s:ℚ))*(75789/500000)) (right.lo+carry i s-left.hi),
   min ((s:ℚ)*(75789/500000)) (right.hi+carry i s-left.lo)⟩

def intersect (a b : Bounds) : Bounds := ⟨max a.lo b.lo,min a.hi b.hi⟩

def raw (i : Fin 8) (s : Nat) (left right : Bounds) : Option Bounds → Bounds
  | none => initial i s left right
  | some last => intersect (initial i s left right) last

def Previous (d : ℝ) : Option Bounds → Prop
  | none => True
  | some b => Contains b d

def fits (b : Bounds) (c : DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord) : Bool :=
  decide (c.lower≤b.lo ∧ b.hi≤c.upper)

theorem intersect_contains {a b : Bounds} {v : ℝ} (ha : Contains a v) (hb : Contains b v) :
    Contains (intersect a b) v := by
  simp only [Contains,intersect,Rat.cast_max,Rat.cast_min]
  exact ⟨max_le ha.1 hb.1,le_min ha.2 hb.2⟩

private theorem lift_eq (i : Fin 8) (s : Nat) : (carry i s:ℝ)=lift i s := by
  by_cases a : i.val+s<8 <;> simp [carry,lift,a]

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)

theorem valid (_H : Chart P g) (i : Fin 8) (s : Nat) (small : s≤8) (left right : Bounds) (old : Option Bounds)
    (a : Contains left (theta P g.gauge (2*i.val)))
    (b : Contains right (theta P g.gauge (2*(finish i s).val)))
    (prior : Previous (path P i s) old) :
    Contains (raw i s left right old) (path P i s) := by
  have gap := DiskCovering.N25.Lower.B16.Plane.Contraction.Diameter.lifted P i s small g.gauge
  have cap := DiskCovering.N25.Lower.B16.Plane.Contraction.Diameter.bounds P i s small
  have stage : Contains (initial i s left right) (path P i s) := by
    simp only [Contains,initial,Rat.cast_max,Rat.cast_min,Rat.cast_sub,Rat.cast_mul,
      Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,lift_eq]
    exact ⟨max_le cap.1 (by linarith only [gap,a.2,b.1]),le_min cap.2 (by linarith only [gap,a.1,b.2])⟩
  cases old with
  | none => exact stage
  | some prev => exact intersect_contains stage prior

theorem intoSine {b : Bounds} {c : DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord} {d : ℝ}
    (window : Contains b d) (fit : fits b c=true) : d∈Set.Icc (c.lower:ℝ) c.upper := by
  obtain ⟨a,z⟩ := of_decide_eq_true fit
  exact ⟨(show (c.lower:ℝ)≤(b.lo:ℝ) by exact_mod_cast a).trans window.1,
    window.2.trans (show (b.hi:ℝ)≤(c.upper:ℝ) by exact_mod_cast z)⟩

theorem radiusSum (i j : Fin 8) (a b : Bounds)
    (ai : Contains a (DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P (2*i.val))) (bj : Contains b (DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P (2*j.val))) :
    Contains (addBounds a b) (DiskCovering.N25.Lower.B16.Plane.Contraction.Diameter.radii (P:=P) i j) := addBounds_contains ai bj

end DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
