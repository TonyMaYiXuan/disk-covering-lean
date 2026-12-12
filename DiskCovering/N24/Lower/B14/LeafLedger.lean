module

public import DiskCovering.N24.Lower.B14.ShellArea
public import DiskCovering.Geometry.Radial.BoundaryCenterWinding
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N24.Lower.B14
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiPositiveStar
open scoped BigOperators

/-- A face term or a joint capacity for the two original triangles sharing
a shell edge. Sites 0,…,9 are nonowners. Site 10 is the zero-priced owner. -/
structure CapacityTerm where
  paired : Bool
  a : Fin 11
  b : Fin 11
  c : Fin 11

structure LeafRow where
  fan : Fin 10 → ℕ
  cap : Option (Fin 10)
  priceCode : ℕ
  terms : List CapacityTerm

def LeafRow.index (row : LeafRow) (i : Fin 10) : ℕ :=
  (row.priceCode / 16^i.val) % 16

def LeafRow.indexWithOwner (row : LeafRow) (i : Fin 11) : ℕ :=
  if h : i.val < 10 then row.index ⟨i.val,h⟩ else 4

def LeafRow.slopeIndex (row : LeafRow) : ℕ := row.priceCode / 16^10

/-- These values have the common integer scale 10^12. The finite table
interface separates the same-edge term from a single triangle term. -/
structure PriceTable where
  circle : ℕ → ℤ
  unary : ℕ → ℤ
  intercept : ℕ → ℕ → ℤ
  cut : ℕ → ℕ → ℤ
  triangle : ℕ → ℕ → ℕ → ℤ
  shared : ℕ → ℕ → ℕ → ℤ

def termValue (tab : PriceTable) (q : LeafRow) (t : CapacityTerm) : ℤ :=
  let a := q.indexWithOwner t.a
  let b := q.indexWithOwner t.b
  let c := q.indexWithOwner t.c
  if t.paired then tab.shared a b c else tab.triangle a b c

def faceTotal (tab : PriceTable) (q : LeafRow) : ℤ :=
  (q.terms.map (termValue tab q)).sum

def ordinaryTotal (tab : PriceTable) (q : LeafRow) : ℤ :=
  ∑ j, (q.fan j : ℤ) * tab.intercept q.slopeIndex (q.index j)

def capAdjustment (tab : PriceTable) (q : LeafRow) : ℤ :=
  match q.cap with
  | none => 0
  | some j => tab.cut q.slopeIndex (q.index j)-tab.intercept q.slopeIndex (q.index j)

def leafTotal (tab : PriceTable) (q : LeafRow) : ℤ :=
  faceTotal tab q + tab.circle q.slopeIndex + (∑ i, tab.unary (q.index i)) -
    ordinaryTotal tab q - capAdjustment tab q

def leafCheck (tab : PriceTable) (q : LeafRow) : Bool :=
  decide (q.slopeIndex < 6 ∧ (∀ i, q.index i < if i.val = 8 then 14 else 11) ∧ leafTotal tab q < 0)

def scale : ℝ := 1000000000000

noncomputable def pricedStars {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (nonowner : Fin 10 → Fin D.m) (p : Fin 10 → ℝ) : ℝ :=
  ∑ i, p i * ∑ f : IncidentFace D.center (nonowner i), faceAngle f

theorem actual_stars {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (nonowner : Fin 10 → Fin D.m) (p : Fin 10 → ℝ)
    (inside : ∀ i, nonowner i ∉ unitBoundaryCells D.center) :
    pricedStars D nonowner p = ∑ i,p i*(2*Real.pi) := by
  unfold pricedStars
  apply Finset.sum_congr rfl
  exact fun i _ => congrArg (fun x => p i*x) (angle_sum_eq_two_pi D.normalizedCover (inside i))

theorem physical_owner_turn {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (∑ i : Fin D.B, (2*Real.pi)*Geometry.Basic.SignedAngle.turn (D.center (D.boundary.owner i))
      (D.center (D.boundary.owner (D.boundary.next i)))) = 2*Real.pi := by
  rw [← Finset.mul_sum,Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half,mul_one]

/-- Soundness of the actual integer ledger. The first geometric inequality
charges the original interior faces or common-edge pairs; the second charges
the outer owner wedges. The root and leaf occurrences must use the same
ten nonowner prices in both inequalities. -/
theorem leafCheck_sound {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (tab : PriceTable) (q : LeafRow)
    (sites : Fin 10 → Fin D.m) (inside : ∀ i, sites i ∉ unitBoundaryCells D.center)
    (p : Fin 10 → ℝ) (C inner outer : ℝ)
    (accepted : leafCheck tab q = true)
    (faceCapacity : inner*scale ≤ (faceTotal tab q : ℝ))
    (ownerCapacity :
      ((ordinaryTotal tab q + capAdjustment tab q : ℤ) : ℝ) +
        C*((∑ j : Fin D.B,(2*Real.pi)*Geometry.Basic.SignedAngle.turn (D.center (D.boundary.owner j))
            (D.center (D.boundary.owner (D.boundary.next j))))*scale) ≤ outer*scale)
    (balance : outer + pricedStars D sites p ≤ inner)
    (priceBounds : ∀ j, -(p j*(2*Real.pi))*scale ≤ (tab.unary (q.index j) : ℝ))
    (circleBound : -(C*(2*Real.pi))*scale ≤ (tab.circle q.slopeIndex : ℝ)) : False := by
  have negative : leafTotal tab q < 0 := (of_decide_eq_true accepted).2.2
  have negativeR : (leafTotal tab q : ℝ) < 0 := by exact_mod_cast negative
  have hcharges := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => priceBounds j)
  rw [actual_stars D sites p inside] at balance
  rw [physical_owner_turn D] at ownerCapacity
  have hbalance := mul_le_mul_of_nonneg_right balance (show 0 ≤ scale by norm_num [scale])
  have hnormal : (∑ i, -(p i*(2*Real.pi))*scale) = -(∑ i,p i*(2*Real.pi))*scale := by
    rw [← Finset.sum_mul,Finset.sum_neg_distrib]
  rw [hnormal] at hcharges
  unfold leafTotal at negativeR
  push_cast at ownerCapacity negativeR
  nlinarith only [faceCapacity,ownerCapacity,hbalance,hcharges,circleBound,negativeR]

end DiskCovering.N24.Lower.B14
