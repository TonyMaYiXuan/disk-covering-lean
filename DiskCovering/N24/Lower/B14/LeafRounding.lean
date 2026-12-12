module

public import DiskCovering.N24.Lower.B14.Leaf.Tables
public import DiskCovering.N24.Lower.B14.SharedPacket
public import Mathlib.Analysis.Real.Pi.Bounds
meta import DiskCovering.N24.Lower.B14.SharedPacket

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafRounding
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

def rate (i : Fin 6) : ℚ := (10+(i.val:ℚ))/2

def negTurnUpper (x : ℚ) : ℚ :=
  if 0≤x then -2*(314159265358979323846/10^20)*x else -2*(314159265358979323847/10^20)*x

theorem negTurn_le (x : ℚ) : -(x:ℝ)*(2*Real.pi)≤(negTurnUpper x:ℝ) := by
  by_cases h : 0≤x
  · simp only [negTurnUpper,ite_eq_left h]
    push_cast
    have e:=mul_le_mul_of_nonneg_right Real.pi_gt_d20.le (show 0≤(x:ℝ) by exact_mod_cast h)
    linarith only [e]
  · simp only [negTurnUpper,ite_eq_right h]
    push_cast
    have e:=mul_le_mul_of_nonpos_right Real.pi_lt_d20.le (show (x:ℝ)≤0 by exact_mod_cast (le_of_not_ge h))
    linarith only [e]

theorem rounding :
    (∀ i : Fin 6,negTurnUpper (rate i)≤(DiskCovering.N24.Lower.B14.Leaf.actual.circle i.val:ℚ)/10^12) ∧
    (∀ i : Fin 14,negTurnUpper (((i.val:ℚ)-4)/8)≤(DiskCovering.N24.Lower.B14.Leaf.actual.unary i.val:ℚ)/10^12) := by native_decide

noncomputable def weight (q : LeafRow) (i : Fin 10) : ℝ := DiskCovering.N24.Lower.B14.SharedPacket.price (q.index i)

noncomputable def slope (q : LeafRow) : ℝ := (10+(q.slopeIndex:ℝ))/2

/-- For a checked row the ten site prices and the circle slope have their
actual signs. Both directed roundings are paid by the tabulated integers. -/
theorem price_bounds (q : LeafRow) (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true) :
    (∀ j,-(weight q j*(2*Real.pi))*scale≤(DiskCovering.N24.Lower.B14.Leaf.actual.unary (q.index j):ℝ)) ∧
      -(slope q*(2*Real.pi))*scale≤(DiskCovering.N24.Lower.B14.Leaf.actual.circle q.slopeIndex:ℝ) := by
  obtain ⟨cs,ws,_⟩ := of_decide_eq_true ok
  constructor
  · intro j
    have bound := ws j
    let i : Fin 14 := ⟨q.index j,by split at bound <;> omega⟩
    have h := (negTurn_le (DiskCovering.N24.Lower.B14.SharedPacket.price (q.index j))).trans
      (show (negTurnUpper (DiskCovering.N24.Lower.B14.SharedPacket.price (q.index j)):ℝ)≤(DiskCovering.N24.Lower.B14.Leaf.actual.unary (q.index j):ℝ)/10^12 by
        simpa only [i, DiskCovering.N24.Lower.B14.SharedPacket.price, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
          Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (rounding.2 i))
    change -((DiskCovering.N24.Lower.B14.SharedPacket.price (q.index j):ℝ)*(2*Real.pi))*scale≤_
    unfold scale; linarith only [h]
  · let i : Fin 6 := ⟨q.slopeIndex,cs⟩
    have h := (negTurn_le (rate i)).trans
      (show (negTurnUpper (rate i):ℝ)≤(DiskCovering.N24.Lower.B14.Leaf.actual.circle q.slopeIndex:ℝ)/10^12 by
        exact_mod_cast rounding.1 i)
    have same : (rate i:ℝ)=slope q := by simp [rate,slope,i]
    rw [same] at h
    unfold scale; linarith only [h]

/-- Only geometric capacities remain once the indexed row and the ten
original interior centers have been fixed. -/
def Pays (q : LeafRow) : Prop :=
  ∀ {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (sites : Fin 10 → Fin D.m) (_inside : ∀ i,sites i∈DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center)
    (inner outer : ℝ),
    inner*scale≤(faceTotal DiskCovering.N24.Lower.B14.Leaf.actual q:ℝ) →
    ((ordinaryTotal DiskCovering.N24.Lower.B14.Leaf.actual q+capAdjustment DiskCovering.N24.Lower.B14.Leaf.actual q:ℤ):ℝ)+
      slope q*((2*Real.pi)*scale)≤outer*scale →
    outer+pricedStars D sites (weight q) ≤ inner → False

theorem pays (q : LeafRow) (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true) : Pays q := by
  intro n R D sites interior inner outer face owner balance
  obtain ⟨unary,circle⟩ := price_bounds q ok
  exact leafCheck_sound D DiskCovering.N24.Lower.B14.Leaf.actual q sites (fun i=>DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (interior i))
    (weight q) (slope q) inner outer ok face (by simpa only [physical_owner_turn D] using owner)
    balance unary circle

end DiskCovering.N24.Lower.B14.LeafRounding
