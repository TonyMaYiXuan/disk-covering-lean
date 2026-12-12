module

public import DiskCovering.N24.Lower.B14.NamedPins
public import DiskCovering.N24.Lower.Exact.Kernels.RodWindows
public import DiskCovering.N24.Lower.Minimality.SupportPrices

@[expose] public section

namespace DiskCovering.N24.Lower.B14.AnnularWindows
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N24.Lower.Exact.Kernels DiskCovering.N24.Lower.Exact.Kernels.SignedBudget DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators

abbrev cap : ℚ := 788871/10000000

def position (i : Fin 14) (k : ℕ) : Fin 14 :=
  ⟨(i.val+k)%14, Nat.mod_lt _ (by decide)⟩

def lower (k : ℕ) : ℚ := max 0 (1 - ((14-k : ℕ) : ℚ)*cap)
def upper (k : ℕ) : ℚ := min 1 ((k : ℚ)*cap)

/-- One original anchor pair and its complete feasible directed interval. -/
def accepts (a : B16.StressPacket.Axis) : Bool :=
  (List.finRange 14).any fun i => (List.range 8).any fun k =>
    decide (a.span.left = anchorPin i ∧ a.span.right = anchorPin (position i k) ∧
      a.bounds.lo ≤ lower k ∧ upper k ≤ a.bounds.hi)

noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

theorem arc_cap (hu : D.rho ≤ comparisonRadius) (i : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) i ≤ (cap:ℝ) := by
  apply ((Energy.Analytic.RadialStrictVoronoiCover.arc_le_arcsin_of_le D) hu i).trans
  apply Energy.SupportCapacity.ScalarPointCertificate.arc_cap_of_sin
    (by norm_num [comparisonRadius, comparisonQ]) (by norm_num [cap]) (by norm_num [cap])
  convert DiskCovering.N24.Lower.Exact.Kernels.RodWindows.cap_sine (2 : Fin 9) (by decide) using 1 <;>
    norm_num [DiskCovering.N24.Lower.Exact.Kernels.RodWindows.turnCap, DiskCovering.N24.Lower.Exact.Kernels.RodWindows.pathCap, DiskCovering.N24.Lower.Exact.Kernels.RodWindows.unit,
      comparisonRadius, comparisonQ, cap]

private theorem next_position (i : Fin 14) (k : ℕ) :
    position i (k+1) = finRotate 14 (position i k) := by
  apply Fin.ext
  simp only [position, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, Nat.mod_add_mod, Nat.add_assoc]

private theorem add_phase {u v : ℝ} (eq : boundaryPoint u = boundaryPoint v) (t : ℝ) :
    boundaryPoint (u+t) = boundaryPoint (v+t) := by
  rw [← rotatePoint_boundaryPoint, ← rotatePoint_boundaryPoint, eq]

private theorem view_neg (u : ℝ) : view true (boundaryPoint u) = boundaryPoint (-u) := by
  simp [view, boundaryPoint]

/-- The same relabeling that names the rods also fixes every arc orientation,
including the switch used by a reversed owner edge. -/
private theorem step (P : Placement D C) (i : Fin 14) (u : ℝ)
    (hu : view P.rev (D.boundary.switch (P.anchor i)) = boundaryPoint u) :
    view P.rev (D.boundary.switch (P.anchor (finRotate 14 i))) =
      boundaryPoint (u + (Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.O (finRotate 14 i))) := by
  let j := finRotate 14 i
  let a := P.O j
  have h₀ := P.owner_next i
  have h₁ := P.owner_next j
  cases e : P.rev
  · simp only [PlacedStress.Placement.anchor,e,Bool.false_eq_true,ite_false,view] at hu h₀ ⊢
    have hs := D.boundary.switch_eq_next_start (P.O i)
    rw [h₀] at hs
    have ph : boundaryPoint (D.boundary.turns a.castSucc) = boundaryPoint u := hs.symm.trans hu
    change boundaryPoint (D.boundary.turns a.succ) = boundaryPoint (u + (Energy.Analytic.RadialStrictVoronoiCover.arc D) a)
    rw [show D.boundary.turns a.succ = D.boundary.turns a.castSucc + (Energy.Analytic.RadialStrictVoronoiCover.arc D) a by
      dsimp [Energy.Analytic.RadialStrictVoronoiCover.arc]; ring]
    exact add_phase ph _
  · simp only [PlacedStress.Placement.anchor,e,ite_true] at hu h₁ ⊢
    have hs := D.boundary.switch_eq_next_start (P.O (finRotate 14 j))
    rw [h₁] at hs
    change view true (D.boundary.switch (P.O (finRotate 14 j))) = boundaryPoint (u + (Energy.Analytic.RadialStrictVoronoiCover.arc D) a)
    change view true (boundaryPoint (D.boundary.turns a.succ)) = boundaryPoint u at hu
    rw [view_neg] at hu
    rw [hs,view_neg]
    change boundaryPoint (-(D.boundary.turns a.castSucc)) = _
    rw [show -(D.boundary.turns a.castSucc) = -(D.boundary.turns a.succ) + (Energy.Analytic.RadialStrictVoronoiCover.arc D) a by
      dsimp [Energy.Analytic.RadialStrictVoronoiCover.arc]; ring]
    exact add_phase hu _

def gap (P : Placement D C) (i : Fin 14) (j : ℕ) : ℝ :=
  (Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.O (finRotate 14 (position i j)))

def arcSum (P : Placement D C) (i : Fin 14) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, gap P i j

theorem full (P : Placement D C) (i : Fin 14) : arcSum P i 14 = 1 := by
  let E := (Equiv.addLeft i).trans ((finRotate 14).trans P.O)
  rw [show arcSum P i 14 = ∑ j : Fin 14, gap P i j.val from
    (Fin.sum_univ_eq_sum_range (gap P i) 14).symm]
  change (∑ j : Fin 14, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (E j)) = 1
  exact (E.sum_comp (Energy.Analytic.RadialStrictVoronoiCover.arc D)).trans (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)

theorem tail_bound (P : Placement D C) (hu : D.rho ≤ comparisonRadius) (i : Fin 14)
    (a n : ℕ) : (∑ j ∈ Finset.range n, gap P i (a+j)) ≤ (n:ℝ)*(cap:ℝ) := by
  calc
    _ ≤ ∑ _j ∈ Finset.range n, (cap : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      change (Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.O (finRotate 14 (position i (a+j)))) ≤ (cap : ℝ)
      exact arc_cap hu _
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem add_prefix (P : Placement D C) (i : Fin 14) (a n : ℕ) :
    arcSum P i (a+n) = arcSum P i a + ∑ j ∈ Finset.range n, gap P i (a+j) :=
  Finset.sum_range_add (gap P i) a n

theorem lift_from (P : Placement D C) (i : Fin 14) :
    ∃ u : ℝ, view P.rev (D.boundary.switch (P.anchor i)) = boundaryPoint u ∧
      ∀ n : ℕ, view P.rev (D.boundary.switch (P.anchor (position i n))) =
        boundaryPoint (u + arcSum P i n) := by
  obtain ⟨u, start⟩ : ∃ u, view P.rev (D.boundary.switch (P.anchor i)) = boundaryPoint u := by
    cases e : P.rev
    · exact ⟨_, rfl⟩
    · exact ⟨_, view_neg _⟩
  refine ⟨u,start,?_⟩
  intro n
  induction n with
  | zero =>
    have p0 : position i 0 = i := Fin.ext (by
      change (i.val + 0) % 14 = i.val
      rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt])
    simpa only [p0, arcSum, Finset.range_zero, Finset.sum_empty, add_zero] using start
  | succ n ih =>
    rw [next_position]
    simpa only [arcSum, Finset.sum_range_succ, add_assoc, gap] using step P (position i n) _ ih

theorem prefix_bounds (P : Placement D C) (hu : D.rho ≤ comparisonRadius) (i : Fin 14)
    (k : ℕ) (hk : k ≤ 14) :
    (lower k : ℝ) ≤ arcSum P i k ∧ arcSum P i k ≤ (upper k : ℝ) := by
  have bound := tail_bound P hu i
  have cut : arcSum P i k + (∑ j ∈ Finset.range (14-k), gap P i (k+j)) = 1 := by
    have eq := add_prefix P i k (14-k)
    rw [Nat.add_sub_of_le hk] at eq
    exact eq.symm.trans (full P i)
  constructor
  · push_cast [lower]
    apply max_le
    · exact Finset.sum_nonneg fun j _ => ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le
    · have limit := bound k (14-k)
      norm_num [cap] at limit
      linarith only [cut, limit]
  · push_cast [upper]
    apply le_min
    · have htail : 0 ≤ ∑ j ∈ Finset.range (14-k), gap P i (k+j) :=
        Finset.sum_nonneg fun j _ => ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le
      linarith only [cut, htail]
    · simpa [arcSum] using bound 0 k

theorem span (P : Placement D C) (hu : D.rho ≤ comparisonRadius) (i : Fin 14)
    (k : ℕ) (hk : k ≤ 14) :
    ∃ u v : ℝ, view P.rev (D.boundary.switch (P.anchor i)) = boundaryPoint u ∧
      view P.rev (D.boundary.switch (P.anchor (position i k))) = boundaryPoint v ∧
      (lower k : ℝ) ≤ v-u ∧ v-u ≤ (upper k : ℝ) := by
  obtain ⟨u,first,last⟩ := lift_from P i
  obtain ⟨hl,hh⟩ := prefix_bounds P hu i k hk
  exact ⟨u,u+arcSum P i k,first,last k,by linarith,by linarith⟩

theorem sound (P : Placement D C) (L : Labels D C P.O P.S) (r : DiskCovering.N24.Lower.B14.StressPacket.Row)
    (hu : D.rho ≤ comparisonRadius) (a : B16.StressPacket.Axis)
    (check : a.check = true) (h : accepts a = true) :
    (a.span.lower:ℝ) ≤ projection (fun j => view P.rev (DiskCovering.N24.Lower.B14.NamedPins.coords P L r j)) a.span := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  obtain ⟨k,hk,hw⟩ := List.any_eq_true.mp hi
  obtain ⟨left,right,low,high⟩ := of_decide_eq_true hw
  obtain ⟨u,v,first,last,hl,hh⟩ := span P hu i k (by have := List.mem_range.mp hk; omega)
  apply axis_sound a check (u:=u) (v:=v)
  · rw [left, DiskCovering.N24.Lower.B14.NamedPins.anchor_coords P L r]; exact first
  · rw [right, DiskCovering.N24.Lower.B14.NamedPins.anchor_coords P L r]; exact last
  · exact ⟨le_trans (by exact_mod_cast low) hl, le_trans hh (by exact_mod_cast high)⟩

end
end DiskCovering.N24.Lower.B14.AnnularWindows
