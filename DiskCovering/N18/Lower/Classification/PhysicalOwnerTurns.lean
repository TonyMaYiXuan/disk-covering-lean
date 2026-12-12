module

public import DiskCovering.N18.Lower.Classification.PhysicalAngleBase
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-!
Integer-indexed lifts of the actual boundary owner cycle.

Both ends of every original responsibility arc retain the same actual
owner. A block of length s contains precisely the owners z,...,z+s-1 and
has extreme anchors ownerTurn z and ownerTurn (z+s). Thus a cap advancing
d owners uses d+1 full responsibilities, including the last owner.
-/

namespace DiskCovering.N18.Lower.Classification.StrictInput
open Root (arcCapA)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open scoped BigOperators
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency
open DiskCovering.N18.Lower.Classification.Census Census.PhysicalAngleBase

noncomputable section

variable {R : ℝ} (P : StrictInput R)

def ownerIndex (z : ℤ) : Fin P.boundary.count :=
  cyclicIndex P.boundary.count P.boundary.count_pos z

def ownerTurn (z : ℤ) : ℝ :=
  liftTurn P.boundary.count_pos (fun i => P.boundary.turns i.castSucc) z

@[simp] theorem ownerIndex_nat (i : Fin P.boundary.count) : P.ownerIndex (i.val : ℤ)=i :=
  cyclicIndex_nat P.boundary.count_pos i

@[simp] theorem ownerTurn_nat (i : Fin P.boundary.count) :
    P.ownerTurn (i.val : ℤ)=P.boundary.turns i.castSucc :=
  liftTurn_at_fin P.boundary.count_pos (fun i => P.boundary.turns i.castSucc) i

theorem ownerIndex_val_int (z : ℤ) :
    ((P.ownerIndex z).val : ℤ)=z%(P.boundary.count : ℤ) := by
  change ((z%(P.boundary.count : ℤ)).toNat : ℤ)=_
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt P.boundary.count_pos)

theorem ownerIndex_decompose (z : ℤ) :
    z=((P.ownerIndex z).val : ℤ)+(z/(P.boundary.count : ℤ))*(P.boundary.count : ℤ) := by
  rw [P.ownerIndex_val_int]
  have h := Int.emod_add_mul_ediv z (P.boundary.count : ℤ)
  nlinarith

theorem ownerIndex_succ (z : ℤ) :
    P.ownerIndex (z+1)=finRotate P.boundary.count (P.ownerIndex z) := by
  apply Fin.ext
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change ((z+1)%(P.boundary.count : ℤ)).toNat=((P.ownerIndex z).val+1)%P.boundary.count
  have hz := P.ownerIndex_decompose z
  have hz1 : z+1=(((P.ownerIndex z).val+1 : ℕ) : ℤ)+
      (z/(P.boundary.count : ℤ))*(P.boundary.count : ℤ) := by push_cast; linarith
  rw [hz1,Int.add_mul_emod_self_right,← Int.natCast_emod,Int.toNat_natCast]

theorem ownerTurn_add_periods (z n : ℤ) :
    P.ownerTurn (z+n*(P.boundary.count : ℤ))=P.ownerTurn z+(n : ℝ) :=
  liftTurn_add_periods P.boundary.count_pos
    (fun i => P.boundary.turns i.castSucc) z n

theorem ownerTurn_period (z : ℤ) :
    P.ownerTurn (z+(P.boundary.count : ℤ))=P.ownerTurn z+1 :=
  liftTurn_add_one_period P.boundary.count_pos
    (fun i => P.boundary.turns i.castSucc) z

theorem ownerTurn_of_nat_le (n : ℕ) (hn : n≤P.boundary.count) :
    P.ownerTurn (n : ℤ)=P.boundary.turns ⟨n,by omega⟩ := by
  by_cases hlt : n<P.boundary.count
  · exact P.ownerTurn_nat ⟨n,hlt⟩
  · have heq : n=P.boundary.count := by omega
    subst n
    have hz := P.ownerTurn_nat ⟨0,P.boundary.count_pos⟩
    change P.ownerTurn 0 = P.boundary.turns ⟨0,by omega⟩ at hz
    have hp := P.ownerTurn_period 0
    simp only [Int.zero_add] at hp
    rw [hz] at hp
    have hlast : (⟨P.boundary.count,by omega⟩ : Fin (P.boundary.count+1)) =
        Fin.last P.boundary.count := Fin.ext rfl
    rw [hlast]
    exact hp.trans P.boundary.period.symm

/-- The right endpoint remains in the same lifted copy of the same actual
responsibility arc, including the last-to-first seam. -/
theorem ownerTurn_succ_formula (z : ℤ) :
    P.ownerTurn (z+1)=P.boundary.turns (P.ownerIndex z).succ+
      ((z/(P.boundary.count : ℤ) : ℤ) : ℝ) := by
  let i := P.ownerIndex z
  let q : ℤ := z/(P.boundary.count : ℤ)
  have hz := P.ownerIndex_decompose z
  have hz1 : z+1=((i.val+1 : ℕ) : ℤ)+q*(P.boundary.count : ℤ) := by
    dsimp [i,q]
    linarith
  rw [hz1,P.ownerTurn_add_periods,
    P.ownerTurn_of_nat_le (i.val+1) (by have := i.isLt; omega)]
  rfl

theorem ownerTurn_succ_sub (z : ℤ) :
    P.ownerTurn (z+1)-P.ownerTurn z=P.arc (P.ownerIndex z) := by
  rw [P.ownerTurn_succ_formula]
  change P.boundary.turns (P.ownerIndex z).succ+
      ((z/(P.boundary.count : ℤ) : ℤ) : ℝ)-
      (P.boundary.turns (P.ownerIndex z).castSucc+
        ((z/(P.boundary.count : ℤ) : ℤ) : ℝ))=P.arc (P.ownerIndex z)
  dsimp [arc]
  ring

theorem ownerTurn_point (z : ℤ) :
    boundaryPoint (P.ownerTurn z)=
      boundaryPoint (P.boundary.turns (P.ownerIndex z).castSucc) :=
  boundaryPoint_int_shift _ _

theorem ownerTurn_start_cell (z : ℤ) :
    VoronoiCell P.diagram.center (P.boundary.owner (P.ownerIndex z))
      (boundaryPoint (P.ownerTurn z)) := by
  rw [P.ownerTurn_point]
  exact (P.boundary.arc_endpoints (P.ownerIndex z)).1

theorem ownerTurn_end_cell (z : ℤ) :
    VoronoiCell P.diagram.center (P.boundary.owner (P.ownerIndex z))
      (boundaryPoint (P.ownerTurn (z+1))) := by
  rw [P.ownerTurn_succ_formula,boundaryPoint_int_shift]
  exact (P.boundary.arc_endpoints (P.ownerIndex z)).2

/-- A cap with owner advance d has last owner z+d, and its last anchor is
the END of that owner's responsibility arc. -/
theorem ownerTurn_cap_end_cell (z : ℤ) (d : ℕ) :
    VoronoiCell P.diagram.center (P.boundary.owner (P.ownerIndex (z+(d : ℤ))))
      (boundaryPoint (P.ownerTurn (z+((d+1 : ℕ) : ℤ)))) := by
  have h := P.ownerTurn_end_cell (z+(d : ℤ))
  simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using h

def ownerBlock (z : ℤ) (span : ℕ) (i : Fin span) : Fin P.boundary.count :=
  P.ownerIndex (z+(i.val : ℤ))

def ownerBlockSet (z : ℤ) (span : ℕ) : Finset (Fin P.boundary.count) :=
  Finset.univ.image (P.ownerBlock z span)

/-- A block of at most one complete boundary period never repeats an
actual owner index. This includes negative starting indices. -/
theorem ownerBlock_injective (z : ℤ) (span : ℕ) (hspan : span≤P.boundary.count) :
    Function.Injective (P.ownerBlock z span) := by
  intro i j hij
  have hval := congrArg (fun t : Fin P.boundary.count => (t.val : ℤ)) hij
  change ((P.ownerIndex (z+(i.val : ℤ))).val : ℤ)=
    ((P.ownerIndex (z+(j.val : ℤ))).val : ℤ) at hval
  rw [P.ownerIndex_val_int,P.ownerIndex_val_int] at hval
  have hcancel : (i.val : ℤ)%(P.boundary.count : ℤ)=
      (j.val : ℤ)%(P.boundary.count : ℤ) := by
    calc
      _ = ((z+(i.val : ℤ))-z)%(P.boundary.count : ℤ) := by congr 1; ring
      _ = (((z+(i.val : ℤ))%(P.boundary.count : ℤ))-z)%(P.boundary.count : ℤ) :=
        (Int.emod_sub_emod _ _ _).symm
      _ = (((z+(j.val : ℤ))%(P.boundary.count : ℤ))-z)%(P.boundary.count : ℤ) := by rw [hval]
      _ = ((z+(j.val : ℤ))-z)%(P.boundary.count : ℤ) := Int.emod_sub_emod _ _ _
      _ = _ := by congr 1; ring
  have hiB : (i.val : ℤ)<(P.boundary.count : ℤ) := by
    exact_mod_cast (show i.val<P.boundary.count by omega)
  have hjB : (j.val : ℤ)<(P.boundary.count : ℤ) := by
    exact_mod_cast (show j.val<P.boundary.count by omega)
  rw [Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le i.val) hiB,
    Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le j.val) hjB] at hcancel
  apply Fin.ext
  exact_mod_cast hcancel

theorem ownerBlockSet_card (z : ℤ) (span : ℕ) (hspan : span≤P.boundary.count) :
    (P.ownerBlockSet z span).card=span := by
  simpa only [ownerBlockSet,Finset.card_univ,Fintype.card_fin] using
    Finset.card_image_of_injective Finset.univ (P.ownerBlock_injective z span hspan)

theorem ownerTurn_span_sum_range (z : ℤ) (span : ℕ) :
    P.ownerTurn (z+(span : ℤ))-P.ownerTurn z=
      ∑ i∈Finset.range span, P.arc (P.ownerIndex (z+(i : ℤ))) := by
  induction span with
  | zero => simp
  | succ s ih =>
      rw [Finset.sum_range_succ,← ih]
      have hstep := P.ownerTurn_succ_sub (z+(s : ℤ))
      have hindex : z+((s+1 : ℕ) : ℤ)=(z+(s : ℤ))+1 := by push_cast; ring
      rw [hindex]
      linarith

theorem ownerTurn_span_sum (z : ℤ) (span : ℕ) :
    P.ownerTurn (z+(span : ℤ))-P.ownerTurn z=
      ∑ i : Fin span, P.arc (P.ownerBlock z span i) := by
  rw [P.ownerTurn_span_sum_range]
  exact (Fin.sum_univ_eq_sum_range
    (fun i => P.arc (P.ownerIndex (z+(i : ℤ)))) span).symm

theorem ownerTurn_span_sum_set (z : ℤ) (span : ℕ) (hspan : span≤P.boundary.count) :
    P.ownerTurn (z+(span : ℤ))-P.ownerTurn z=
      ∑ b∈P.ownerBlockSet z span, P.arc b := by
  rw [P.ownerTurn_span_sum]
  symm
  exact Finset.sum_image (fun i _ j _ hij => P.ownerBlock_injective z span hspan hij)

theorem ownerTurn_span_bounds (z : ℤ) (span : ℕ) :
    0≤P.ownerTurn (z+(span : ℤ))-P.ownerTurn z ∧
      P.ownerTurn (z+(span : ℤ))-P.ownerTurn z≤(span : ℝ)*(arcCapA : ℝ) := by
  rw [P.ownerTurn_span_sum]
  constructor
  · exact Finset.sum_nonneg (fun i _ => (P.arc_pos _).le)
  · calc
      _ ≤ ∑ _i : Fin span, (arcCapA : ℝ) :=
        Finset.sum_le_sum (fun i _ => (P.arc_lt_cap _).le)
      _ = _ := by simp

/-- The natural package consumed by cap and fan bounds: a set of exactly
s distinct actual owners, both real extreme anchors, and their exact total
responsibility. -/
theorem owner_block_exact (z : ℤ) (span : ℕ) (hspan : span≤P.boundary.count) :
    (P.ownerBlockSet z span).card=span ∧
      P.ownerTurn (z+(span : ℤ))-P.ownerTurn z=
        ∑ b∈P.ownerBlockSet z span, P.arc b :=
  ⟨P.ownerBlockSet_card z span hspan,P.ownerTurn_span_sum_set z span hspan⟩

end
end DiskCovering.N18.Lower.Classification.StrictInput
