module

public import DiskCovering.N22.Lower.Classification.StarAngles
public import DiskCovering.N22.Lower.Classification.MarkedCapacity
public import DiskCovering.N22.Lower.Geometry.ChordAngleCone

@[expose] public section

/-! Exact angular widths of the actual supported segments, and the two
covering resources needed when a physical owner occurs twice.  The two
resources use the same owner fibers and the same physical arc variables. -/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (blend length vsmul)

open DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def edgeAngularCapacity (i : Fin C.cycle.length) : ℝ :=
  angle (C.edgeStart i) (C.edgeEnd i)/(2*Real.pi)

def edgeChordTurn (i : Fin C.cycle.length) : ℝ :=
  DiskCovering.N22.Lower.Geometry.CircleChordBudget.chordTurn DiskCovering.N22.Lower.Residual.U (C.edgeStart i) (C.edgeEnd i)

def edgeCapCenter (i : Fin C.cycle.length) : ℝ :=
  DiskCovering.Geometry.Rod.AngularSegment.segmentCapCenter (C.edgeStart i) (C.edgeEnd i)
    (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase (C.outsideWitness i))

def ownerEdgeCapacity (j : Fin C.K) : ℝ :=
  ∑ i ∈ C.supportFiber j, C.edgeAngularCapacity i

def ownerChordTurn (j : Fin C.K) : ℝ :=
  ∑ i ∈ C.supportFiber j, C.edgeChordTurn i

theorem edgeAngularCapacity_mem (i : Fin C.cycle.length) :
    C.edgeAngularCapacity i∈Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (angle_mem_Icc _ _).1 (by positivity), ?_⟩
  apply (div_le_one (by positivity : 0<2*Real.pi)).mpr
  linarith [(angle_mem_Icc (C.edgeStart i) (C.edgeEnd i)).2, Real.pi_pos]

theorem edgeCapCenter_mem (i : Fin C.cycle.length) :
    C.edgeCapCenter i∈Set.Icc (0:ℝ) 1 :=
  DiskCovering.Geometry.Rod.AngularSegment.segmentCapCenter_mem _ _ _

theorem edge_ray_cap (i : Fin C.cycle.length) {t «λ» u : ℝ}
    (ht0 : 0≤t) (ht1 : t≤1) («hλ» : 0<«λ»)
    (hp : blend t (C.edgeStart i) (C.edgeEnd i)=vsmul «λ» (boundaryPoint u)) :
    DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (C.edgeCapCenter i) (C.edgeAngularCapacity i) u := by
  have hR : 0≤DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hrods := C.outside_witness_rods i
  apply DiskCovering.N22.Lower.Geometry.ChordAngleCone.segment_cap_of_angle_le
    (DiskCovering.Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hR (C.outside_witness_avoids_origin i) hrods.1)
    (DiskCovering.Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hR (C.outside_witness_avoids_origin i) hrods.2.1)
    ht0 ht1 «hλ» hp
  dsimp [edgeAngularCapacity]
  have he : 2*Real.pi*(angle (C.edgeStart i) (C.edgeEnd i)/(2*Real.pi))=
      angle (C.edgeStart i) (C.edgeEnd i) := by field_simp [Real.pi_ne_zero]
  rw [he]

theorem one_le_sum_edgeAngularCapacity :
    1≤∑ i : Fin C.cycle.length, C.edgeAngularCapacity i := by
  apply DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths C.edgeCapCenter C.edgeAngularCapacity
    C.edgeCapCenter_mem C.edgeAngularCapacity_mem
  intro u _hu
  obtain ⟨i,t,«λ»,ht0,ht1,«hλ»,hp⟩ :=
    C.covers_every_direction (boundaryPoint u) (boundaryPoint_sqNorm u)
  exact ⟨i,C.edge_ray_cap i ht0 ht1 «hλ» hp⟩

theorem sum_support_fibers (f : Fin C.cycle.length → ℝ) :
    (∑ j : Fin C.K, ∑ i ∈ C.supportFiber j, f i)=∑ i : Fin C.cycle.length, f i := by
  classical
  have hrow (i : Fin C.cycle.length) :
      (∑ j : Fin C.K, if (C.support i).owner=C.usedOwner j then f i else 0)=f i := by
    obtain ⟨j,hj⟩ := C.support_owner_used i
    have hiff (k : Fin C.K) : (C.support i).owner=C.usedOwner k ↔ k=j := by
      constructor
      · intro hk
        exact C.usedOwner_injective (hk.symm.trans hj.symm)
      · rintro rfl
        exact hj.symm
    simp only [hiff]
    simp
  simp only [supportFiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => hrow i)

theorem ownerEdgeCapacity_sum :
    (∑ j : Fin C.K, C.ownerEdgeCapacity j)=
      ∑ i : Fin C.cycle.length, C.edgeAngularCapacity i :=
  C.sum_support_fibers C.edgeAngularCapacity

theorem ownerChordTurn_sum :
    (∑ j : Fin C.K, C.ownerChordTurn j)=
      ∑ i : Fin C.cycle.length, C.edgeChordTurn i :=
  C.sum_support_fibers C.edgeChordTurn

theorem supportFiber_eq_representative {j : Fin C.K}
    (hj : C.multiplicity j=1) : C.supportFiber j={C.representativeEdge j} := by
  classical
  ext i
  constructor
  · intro hi
    exact Finset.mem_singleton.mpr
      (C.edge_eq_representative_of_single hj ((C.mem_supportFiber i j).mp hi))
  · intro hi
    have he := Finset.mem_singleton.mp hi
    subst i
    exact (C.mem_supportFiber _ _).mpr (C.representativeEdge_owner j)

theorem ownerEdgeCapacity_single {j : Fin C.K} (hj : C.multiplicity j=1) :
    C.ownerEdgeCapacity j=C.edgeAngularCapacity (C.representativeEdge j) := by
  rw [ownerEdgeCapacity,C.supportFiber_eq_representative hj]
  simp

theorem ownerChordTurn_single {j : Fin C.K} (hj : C.multiplicity j=1) :
    C.ownerChordTurn j=C.edgeChordTurn (C.representativeEdge j) := by
  rw [ownerChordTurn,C.supportFiber_eq_representative hj]
  simp

theorem one_le_sum_ownerEdgeCapacity : 1≤∑ j : Fin C.K, C.ownerEdgeCapacity j := by
  rw [C.ownerEdgeCapacity_sum]
  exact C.one_le_sum_edgeAngularCapacity

/-- In the mixed resource the double owner's two actual segments are
covered by one disk cone at its physical owner center. Every remaining
owner contributes the exact angular width of its unique actual segment. -/
theorem one_le_sum_mixedOwnerCapacity (j : Fin C.K)
    (hsingle : ∀ k : Fin C.K, k≠j → C.multiplicity k=1) :
    1≤∑ k : Fin C.K, if k=j then DiskCovering.N22.Lower.Residual.capacity .repeated (C.arcPartition.usedArc k)
      else C.ownerEdgeCapacity k := by
  classical
  obtain ⟨a,ha,hw,hcap⟩ := C.repeated_owner_cap j
  let centers : Fin C.K → ℝ := fun k => if k=j then a else C.edgeCapCenter (C.representativeEdge k)
  let widths : Fin C.K → ℝ := fun k =>
    if k=j then DiskCovering.N22.Lower.Residual.capacity .repeated (C.arcPartition.usedArc k)
    else C.ownerEdgeCapacity k
  have hcenter (k : Fin C.K) : centers k∈Set.Icc (0:ℝ) 1 := by
    by_cases hk : k=j
    · simpa [centers,hk] using ha
    · simpa [centers,hk] using C.edgeCapCenter_mem (C.representativeEdge k)
  have hwidth (k : Fin C.K) : widths k∈Set.Icc (0:ℝ) 1 := by
    by_cases hk : k=j
    · subst k
      simpa [widths] using hw
    · simpa [widths,hk,C.ownerEdgeCapacity_single (hsingle k hk)] using
        C.edgeAngularCapacity_mem (C.representativeEdge k)
  apply DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths centers widths hcenter hwidth
  intro u _hu
  obtain ⟨i,t,«λ»,ht0,ht1,«hλ»,hp⟩ :=
    C.covers_every_direction (boundaryPoint u) (boundaryPoint_sqNorm u)
  obtain ⟨k,hk⟩ := C.support_owner_used i
  refine ⟨k,?_⟩
  by_cases hkj : k=j
  · subst k
    simpa [centers,widths] using hcap i hk.symm t «λ» u ht0 ht1 «hλ» hp
  · have he := C.edge_eq_representative_of_single (hsingle k hkj) hk.symm
    rw [he] at hp
    simpa [centers,widths,hkj,C.ownerEdgeCapacity_single (hsingle k hkj)] using
      C.edge_ray_cap (C.representativeEdge k) ht0 ht1 «hλ» hp

theorem one_le_sum_weightedOwnerCapacity (j : Fin C.K)
    (hsingle : ∀ k : Fin C.K, k≠j → C.multiplicity k=1) :
    1≤∑ k : Fin C.K, if k=j then
      (3/10:ℝ)*C.ownerEdgeCapacity k+
        (7/10:ℝ)*DiskCovering.N22.Lower.Residual.capacity .repeated (C.arcPartition.usedArc k)
      else C.ownerEdgeCapacity k := by
  have hE := C.one_le_sum_ownerEdgeCapacity
  have hG := C.one_le_sum_mixedOwnerCapacity j hsingle
  have heq : (∑ k : Fin C.K, if k=j then
      (3/10:ℝ)*C.ownerEdgeCapacity k+
        (7/10:ℝ)*DiskCovering.N22.Lower.Residual.capacity .repeated (C.arcPartition.usedArc k)
      else C.ownerEdgeCapacity k)=
      (3/10:ℝ)*(∑ k : Fin C.K,C.ownerEdgeCapacity k)+
      (7/10:ℝ)*(∑ k : Fin C.K,if k=j then
        DiskCovering.N22.Lower.Residual.capacity .repeated (C.arcPartition.usedArc k) else C.ownerEdgeCapacity k) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k=j <;> simp [hk]
    ring
  rw [heq]
  linarith

end StrictVoronoiCover.ActualAngularCycle


end
end DiskCovering.N22.Lower.Classification
