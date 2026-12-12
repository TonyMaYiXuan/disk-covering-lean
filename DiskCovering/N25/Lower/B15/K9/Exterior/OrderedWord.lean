module

public import DiskCovering.N25.Lower.B15.K9.Exterior.PhysicalWord
public import DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.Lift
public import DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.FourSteps
public import DiskCovering.N25.Lower.Classification.BoundaryArcBounds

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary SupportOrder.NineExterior
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count = 15)

private theorem separation : SupportSeparation (supporter C D P hB) := by
  let e := edge C D P
  let s := supporter C D P hB
  let H := actual_support_separation C D
  have hp (i j : Fin 9) : SupportOrder.NineExterior.Arc.position (e i) (e j) = SupportOrder.NineExterior.Arc.position i j := by
    simp [e,edge,SupportOrder.NineExterior.Arc.position,Core.NineCore.Actual.boundary_size C D P]
  have ho (i j : Fin 9) : SupportOrder.NineExterior.Arc.position (C.centralSupporter D (e i)) (C.centralSupporter D (e j)) =
      SupportOrder.NineExterior.Arc.position (s i) (s j) := by
    simp [SupportOrder.NineExterior.Arc.position,s,supporter,e,hB]
  constructor
  · intro a b i j hi hj
    have h := H.outside_arc (e a) (e b) (e i) (e j) (by simpa only [ho] using hi)
      (by simpa only [ho] using hj)
    simpa only [hp] using h
  · intro a b i j hab hi hj
    have eqn (k l : Fin 9) : C.centralSupporter D (e k)=C.centralSupporter D (e l) ↔ s k=s l :=
      ⟨fun h => congrArg (Fin.cast hB) h,fun h => Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) h)⟩
    have h := H.repeated (e a) (e b) (e i) (e j) ((eqn a b).mpr hab)
      (fun x => hi ((eqn i a).mp x)) (fun x => hj ((eqn j a).mp x))
    simpa only [hp] using h

private theorem nonconstant : ∃ i : Fin 9, supporter C D P hB i ≠ supporter C D P hB 0 := by
  let : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩
  obtain ⟨j,hj⟩ := SupportOrder.NineExterior.Lift.nonconstant C D
  let i := Fin.cast (Core.NineCore.Actual.boundary_size C D P) j
  refine ⟨i,?_⟩
  intro he
  apply hj
  have heq : edge C D P i=j := Fin.ext rfl
  have he0 : edge C D P 0=0 := Fin.ext rfl
  have he' : C.centralSupporter D (edge C D P i)=C.centralSupporter D (edge C D P 0) :=
    Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) he)
  simpa only [heq,he0] using he'

private theorem next_previous (i : Fin 9) : finRotate 9 (prevShell i)=i := by
  apply Fin.ext
  have := i.isLt
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change ((i.val+8)%9+1)%9=i.val
  omega

theorem increment_word (s : Fin 9 → Fin 15) (L : SupportOrder.NineExterior.Lift.CyclicLift s)
    (nc : ∃ i, s i≠s 0) (j : Fin 9) : word s L.reverse j=L.increment (prevShell j) := by
  rw [L.increment_eq_position nc,next_previous]
  have := (s 8).isLt
  have := (s j).isLt
  have := (s (prevShell j)).isLt
  cases hr : L.reverse <;> simp [word,coordinate,SupportOrder.NineExterior.Arc.position] <;> omega

private theorem reversed_sum (f : Fin 9 → Nat) : (∑ j, f (prevShell j))=∑ j, f j := by
  have he (i : Fin 9) : (finRotate 9).symm i=prevShell i := by
    apply (finRotate 9).injective
    rw [Equiv.apply_symm_apply,next_previous]
  simpa only [he] using (Equiv.sum_comp (finRotate 9).symm f)

theorem total_word (s : Fin 9 → Fin 15) (L : SupportOrder.NineExterior.Lift.CyclicLift s) (nc : ∃ i, s i≠s 0) :
    (∑ j, word s L.reverse j)=15 := by
  simp only [increment_word s L nc,reversed_sum,L.increment_sum]

theorem two_step (i : Fin 9) :
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan (supporter C D P hB i)
      (supporter C D P hB (finRotate 9 i)) ≤ 4 := by
  let j := edge C D P i
  have next : edge C D P (finRotate 9 i) = finRotate D.size j := by
    apply Fin.ext
    simp only [edge,j,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,
      Core.NineCore.Actual.boundary_size C D P]
  let k := finRotate D.size j
  have ha := C.central_support_right_adj D j
  have hb := (C.central_support_left_adj D k).symm
  have ha' : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent C.center (C.boundary.owner (C.centralSupporter D j)) (D.vertex k) := by
    simpa only [C.centralSupporter_owner] using ha
  have hb' : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent C.center (D.vertex k) (C.boundary.owner (C.centralSupporter D k)) := by
    simpa only [C.centralSupporter_owner] using hb
  let p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.center).Walk
      (C.boundary.owner (C.centralSupporter D j)) (C.boundary.owner (C.centralSupporter D k)) :=
    .cons ha' (.cons hb' .nil)
  have span := Classification.BoundaryArcBounds.two_step_owner_span C p (show p.length ≤ 2 from le_refl 2)
  simp only [supporter,DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan,next,Fin.val_cast]
  simpa only [DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan,hB] using span

private theorem spread (q : Fin 15) (covers : ∀ j, SupportOrder.NineExterior.Arc.position q (supporter C D P hB j) ≤ 4) :
    False := by
  apply outside_four_steps C D (Fin.cast hB.symm q)
  intro i
  let j := Fin.cast (Core.NineCore.Actual.boundary_size C D P) i
  have he : edge C D P j = i := Fin.ext rfl
  have h := covers j
  simpa only [SupportOrder.NineExterior.Arc.position,supporter,Fin.val_cast,he,hB] using h

theorem bound_of_spread (s : Fin 9 → Fin 15)
    (spread : ∀q : Fin 15, (∀i, SupportOrder.NineExterior.Arc.position q (s i)≤4) → False)
    (L : SupportOrder.NineExterior.Lift.CyclicLift s) (nc : ∃ i, s i≠s 0)
    (hs : ∀i, DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan (s i) (s (finRotate 9 i))≤4)
    (j : Fin 9) : word s L.reverse j ≤ 4 := by
  let k := prevShell j
  let q : Fin 15 := if L.reverse then s k else s (finRotate 9 k)
  have ha (i : Fin 9) : SupportOrder.NineExterior.Arc.position q (s i) ≤ 15-L.increment k := by
    have h := L.complement_arc_bound k i
    cases hh : L.reverse <;> simpa only [q,hh,Bool.false_eq_true,ite_false,ite_true] using h
  have bound : L.increment k ≤ 10 := by
    by_contra h
    exact spread q (fun i => by have := ha i; omega)
  rw [increment_word s L nc]
  change L.increment k≤4
  rw [L.increment_eq_position nc] at bound ⊢
  have loc := hs k
  change min _ _ ≤ 4 at loc
  have := (s k).isLt
  have := (s (finRotate 9 k)).isLt
  cases hh : L.reverse <;> simp [hh,SupportOrder.NineExterior.Arc.position] at bound loc ⊢ <;> omega

/-- One orientation accounts for all fifteen original owners. A two-edge
walk forces a short gap or a short complementary arc. The antipodal
projected shell rules out the latter case. -/
theorem ordered_word :
    ∃ rev, (∑ i, word (supporter C D P hB) rev i)=15 ∧
      (∀i, word (supporter C D P hB) rev i≤4) ∧
      Nonempty (CoreLabels (original C D P hB rev)) := by
  let s := supporter C D P hB
  obtain ⟨L⟩ := SupportOrder.NineExterior.Lift.exists_cyclic_lift s (separation C D P hB) (nonconstant C D P hB)
  exact ⟨L.reverse,total_word s L (nonconstant C D P hB),
    fun i => bound_of_spread s (spread C D P hB) L (nonconstant C D P hB) (two_step C D P hB) i,
    ⟨labels C D P hB L.reverse⟩⟩

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord
