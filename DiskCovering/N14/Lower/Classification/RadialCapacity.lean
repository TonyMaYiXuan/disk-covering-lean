module

public import DiskCovering.N14.Lower.Classification.CoreFaces
public import DiskCovering.N14.Lower.Classification.OwnerFootprint
public import DiskCovering.N14.Lower.Classification.CapacityScalar
public import DiskCovering.Geometry.Radial.DiskRadialShadow
public import DiskCovering.Geometry.Radial.SmallCarrierRadial

@[expose] public section

/-! Capacity inputs are real BII faces of the original prepared covering.
Each edge and each repeated-owner block is contained in one actual disk;
the universal direction budget is proved from its radial cover. -/
namespace DiskCovering.N14.Lower.Classification
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open scoped BigOperators
open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.SmallCarrierRadial
noncomputable section

structure GuardedEdge {ρ : ℝ} (D : ActualBoundaryData ρ) where
  left : Fin D.prepared.m
  right : Fin D.prepared.m
  face : D.prepared.toPreparedCover.Face
  guard : Fin D.boundaryCount
  left_mem : left ∈ face.val
  right_mem : right ∈ face.val
  guard_mem : D.cycle.owner guard ∈ face.val

namespace GuardedEdge
variable {ρ : ℝ} {D : ActualBoundaryData ρ}

def edgePoint (E : GuardedEdge D) : Point × Point :=
  (D.prepared.center E.left,D.prepared.center E.right)
def witness (E : GuardedEdge D) : Point := D.prepared.toPreparedCover.faceWitness E.face
def owner (E : GuardedEdge D) : Point := D.prepared.center (D.cycle.owner E.guard)

theorem rods (E : GuardedEdge D) :
    sqDist E.witness (D.prepared.center E.left)≤ρ^2 ∧
    sqDist E.witness (D.prepared.center E.right)≤ρ^2 ∧
    sqDist E.witness E.owner≤ρ^2 :=
  ⟨D.actual_face_rods E.face E.left_mem,D.actual_face_rods E.face E.right_mem,
    D.actual_face_rods E.face E.guard_mem⟩

end GuardedEdge

namespace RadialCapacity
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
variable {ρ : ℝ} {D : ActualBoundaryData ρ}

theorem owner_norm_basic (D : ActualBoundaryData ρ) (j : Fin D.boundaryCount) :
    1-ρ≤length (D.prepared.center (D.cycle.owner j)) := by
  let q := boundaryPoint (D.cycle.turns j.castSucc)
  have hd := cell_distance_le D.prepared.cover (D.cycle.arc_endpoints j).1
  have hlen : length (vsub q (D.prepared.center (D.cycle.owner j)))≤ρ :=
    length_le_of_sq_le D.prepared.cover.1 hd
  have ht := length_vsub_triangle q (D.prepared.center (D.cycle.owner j)) (0,0)
  have hq : length (vsub q (0,0))=1 := by
    simp only [vsub,sub_zero,Prod.mk.eta]
    simp [q,length,boundaryPoint_sqNorm]
  rw [hq] at ht
  simp only [vsub,sub_zero,Prod.mk.eta] at ht
  dsimp only [vsub] at hlen
  linarith

theorem owner_outside (hρ : ρ<radiusMajorant) (j : Fin D.boundaryCount) :
    2*radiusMajorant<length (D.prepared.center (D.cycle.owner j)) := by
  have h := owner_norm_basic D j
  linarith [radiusMajorant_lt_one_third]

theorem witness_owner_distance (E : GuardedEdge D) :
    length E.owner≤length E.witness+ρ := by
  have hr : length (vsub E.witness E.owner)≤ρ :=
    length_le_of_sq_le D.prepared.cover.1 E.rods.2.2
  have ht := length_vsub_triangle E.owner E.witness (0,0)
  rw [length_vsub_swap E.owner E.witness] at ht
  simp only [vsub,sub_zero,Prod.mk.eta] at ht
  dsimp only [vsub] at hr
  linarith

theorem witness_outside (hρ : ρ<radiusMajorant) (E : GuardedEdge D) :
    radiusMajorant<length E.witness := by
  have h := witness_owner_distance E
  have ho := owner_outside hρ E.guard
  change 2*radiusMajorant<length E.owner at ho
  linarith

theorem witness_segment (hρ : ρ<radiusMajorant) (E : GuardedEdge D)
    {p : Point} (hp : OnSegment E.edgePoint.1 E.edgePoint.2 p) :
    sqDist p E.witness≤radiusMajorant^2 := by
  obtain ⟨s,hs,rfl⟩ := hp
  have hu : ρ^2≤radiusMajorant^2 := pow_le_pow_left₀ D.prepared.cover.1 hρ.le 2
  apply DiskCovering.Geometry.Radial.DiskRadialShadow.blend_in_disk hs.1 hs.2
  · have h := E.rods.1.trans hu
    convert! h using 1; simp only [DiskCovering.N14.Lower.Classification.GuardedEdge.edgePoint,sqDist]; ring
  · have h := E.rods.2.1.trans hu
    convert! h using 1; simp only [DiskCovering.N14.Lower.Classification.GuardedEdge.edgePoint,sqDist]; ring

theorem owner_segment (hρ : ρ<radiusMajorant) (E : GuardedEdge D)
    {p : Point} (hp : OnSegment E.edgePoint.1 E.edgePoint.2 p) :
    sqDist p E.owner≤(2*radiusMajorant)^2 := by
  obtain ⟨s,hs,rfl⟩ := hp
  have hu : ρ^2≤radiusMajorant^2 := pow_le_pow_left₀ D.prepared.cover.1 hρ.le 2
  have hl0 : sqDist (D.prepared.center E.left) E.witness≤ρ^2 := by
    convert E.rods.1 using 1; unfold sqDist; ring
  have hr0 : sqDist (D.prepared.center E.right) E.witness≤ρ^2 := by
    convert E.rods.2.1 using 1; unfold sqDist; ring
  have ho0 : sqDist E.owner E.witness≤ρ^2 := by
    convert E.rods.2.2 using 1; unfold sqDist; ring
  have hl := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hl0 ho0
  have hr := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hr0 ho0
  apply DiskCovering.Geometry.Radial.DiskRadialShadow.blend_in_disk hs.1 hs.2
  · change sqDist (D.prepared.center E.left) E.owner≤_
    have he : sqDist (D.prepared.center E.left) E.owner=
        sqDist E.owner (D.prepared.center E.left) := by unfold sqDist; ring
    nlinarith only [hl,hu,he]
  · change sqDist (D.prepared.center E.right) E.owner≤_
    have he : sqDist (D.prepared.center E.right) E.owner=
        sqDist E.owner (D.prepared.center E.right) := by unfold sqDist; ring
    nlinarith only [hr,hu,he]

/-- An edge uses its actual face witness; a block uses its one common
boundary owner. This datatype records precisely the F/G choice. -/
inductive Piece (D : ActualBoundaryData ρ) where
  | edge : GuardedEdge D → Piece D
  | guard : Fin D.boundaryCount → Piece D

def Piece.point : Piece D → Point
  | .edge E => E.witness
  | .guard j => D.prepared.center (D.cycle.owner j)
def Piece.diskRadius : Piece D → ℝ
  | .edge _ => radiusMajorant
  | .guard _ => 2*radiusMajorant
def Piece.supports : Piece D → GuardedEdge D → Prop
  | .edge E',E => E=E'
  | .guard j,E => E.guard=j
def Piece.capacity (P : Piece D) : ℝ :=
  Real.arcsin (P.diskRadius/length P.point)/Real.pi

theorem Piece.outside (P : Piece D) (hρ : ρ<radiusMajorant) :
    P.diskRadius<length P.point := by
  cases P with
  | edge E => exact witness_outside hρ E
  | guard j => exact owner_outside hρ j

theorem Piece.segment (P : Piece D) (hρ : ρ<radiusMajorant)
    (E : GuardedEdge D) (hs : P.supports E)
    {p : Point} (hp : OnSegment E.edgePoint.1 E.edgePoint.2 p) :
    sqDist p P.point≤P.diskRadius^2 := by
  cases P with
  | edge E' =>
    change E=E' at hs
    subst E'
    exact witness_segment hρ E hp
  | guard j =>
    change E.guard=j at hs
    have h := owner_segment hρ E hp
    simpa only [Piece.point,Piece.diskRadius,DiskCovering.N14.Lower.Classification.GuardedEdge.owner,hs] using h

/-- The finite disk family is proved to cover the radial directions from
the actual external edges. The radial cover itself has a geometric producer
in SmallCarrierRadial and SmallCore, rather than being a numerical field. -/
theorem piece_budget {n k : ℕ} (hρ : ρ<radiusMajorant)
    (E : Fin n → GuardedEdge D) (P : Fin k → Piece D)
    (hcover : RadialCover (List.ofFn (fun i => (E i).edgePoint)))
    (hassignment : ∀ i, ∃ j, (P j).supports (E i)) :
    1≤∑ j, (P j).capacity := by
  apply DiskCovering.Geometry.Radial.DiskRadialShadow.direction_budget (fun j => (P j).point)
    (fun j => (P j).diskRadius)
  · intro j
    cases P j with
    | edge E => exact radiusMajorant_pos.le
    | guard i => exact mul_nonneg (by norm_num) radiusMajorant_pos.le
  · exact fun j => (P j).outside hρ
  · intro e he
    obtain ⟨t,ht,edge,hedge,hsegment⟩ := hcover e he
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hedge
    obtain ⟨j,hj⟩ := hassignment i
    refine ⟨j,t,ht,?_⟩
    apply (P j).segment hρ (E i) hj
    simpa only [hi] using hsegment

theorem edge_budget {n : ℕ} (hρ : ρ<radiusMajorant)
    (E : Fin n → GuardedEdge D)
    (hcover : RadialCover (List.ofFn (fun i => (E i).edgePoint))) :
    1≤∑ i, (Piece.edge (E i)).capacity :=
  piece_budget hρ E (fun i => Piece.edge (E i)) hcover (fun i => ⟨i,rfl⟩)

theorem edge_capacity_le_F (hρ : ρ<radiusMajorant) (E : GuardedEdge D) :
    (Piece.edge E).capacity≤DiskCovering.N14.Lower.Classification.CapacityScalar.F radiusMajorant (D.responsibility E.guard) := by
  have ha := D.responsibility_physical_domain hρ E.guard
  have ht := D.owner_norm_lower hρ E.guard
  change DiskCovering.N14.Lower.Classification.CapacityScalar.t radiusMajorant (D.responsibility E.guard)≤length E.owner at ht
  have htwo := DiskCovering.N14.Lower.Classification.CapacityScalar.t_gt_two radiusMajorant_pos radiusMajorant_lt_one_third ha
  have hden : 0<DiskCovering.N14.Lower.Classification.CapacityScalar.t radiusMajorant (D.responsibility E.guard)-radiusMajorant := by
    linarith [radiusMajorant_pos]
  have hw : 0<length E.witness := radiusMajorant_pos.trans (witness_outside hρ E)
  have hlink := witness_owner_distance E
  have hlow : DiskCovering.N14.Lower.Classification.CapacityScalar.t radiusMajorant (D.responsibility E.guard)-radiusMajorant≤
      length E.witness := by linarith
  have hratio : radiusMajorant/length E.witness≤
      radiusMajorant/(DiskCovering.N14.Lower.Classification.CapacityScalar.t radiusMajorant (D.responsibility E.guard)-radiusMajorant) := by
    apply (div_le_div_iff₀ hw hden).mpr
    exact mul_le_mul_of_nonneg_left hlow radiusMajorant_pos.le
  exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hratio) Real.pi_pos.le

theorem guard_capacity_le_G (hρ : ρ<radiusMajorant) (j : Fin D.boundaryCount) :
    (Piece.guard j : Piece D).capacity≤DiskCovering.N14.Lower.Classification.CapacityScalar.G radiusMajorant (D.responsibility j) := by
  have ha := D.responsibility_physical_domain hρ j
  have ht := D.owner_norm_lower hρ j
  change DiskCovering.N14.Lower.Classification.CapacityScalar.t radiusMajorant (D.responsibility j)≤
    length (D.prepared.center (D.cycle.owner j)) at ht
  have htwo := DiskCovering.N14.Lower.Classification.CapacityScalar.t_gt_two radiusMajorant_pos radiusMajorant_lt_one_third ha
  have hden : 0<DiskCovering.N14.Lower.Classification.CapacityScalar.t radiusMajorant (D.responsibility j) := by linarith [radiusMajorant_pos]
  have hw := hden.trans_le ht
  have hratio : 2*radiusMajorant/length (D.prepared.center (D.cycle.owner j))≤
      2*radiusMajorant/DiskCovering.N14.Lower.Classification.CapacityScalar.t radiusMajorant (D.responsibility j) := by
    apply (div_le_div_iff₀ hw hden).mpr
    exact mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) radiusMajorant_pos.le)
  exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hratio) Real.pi_pos.le

theorem Piece.capacity_lt_half (P : Piece D) (hρ : ρ<radiusMajorant) : P.capacity<1/2 := by
  cases P with
  | edge E =>
    exact (edge_capacity_le_F hρ E).trans_lt
      (DiskCovering.N14.Lower.Classification.CapacityScalar.FG_range radiusMajorant_pos radiusMajorant_lt_one_third
        (D.responsibility_physical_domain hρ E.guard)).2.1
  | guard j =>
    exact (guard_capacity_le_G hρ j).trans_lt
      (DiskCovering.N14.Lower.Classification.CapacityScalar.FG_range radiusMajorant_pos radiusMajorant_lt_one_third
        (D.responsibility_physical_domain hρ j)).2.2.2

theorem two_guards_impossible {n : ℕ} (hρ : ρ<radiusMajorant)
    (E : Fin n → GuardedEdge D)
    (hcover : RadialCover (List.ofFn (fun i => (E i).edgePoint)))
    (a b : Fin D.boundaryCount) (hall : ∀ i, (E i).guard=a ∨ (E i).guard=b) : False := by
  let P : Fin 2 → Piece D := ![Piece.guard a,Piece.guard b]
  have hb := piece_budget hρ E P hcover (by
    intro i
    rcases hall i with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩)
  have ha := (Piece.guard a : Piece D).capacity_lt_half hρ
  have hc := (Piece.guard b : Piece D).capacity_lt_half hρ
  simp only [P,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,add_zero] at hb
  linarith

end RadialCapacity
end
end DiskCovering.N14.Lower.Classification
