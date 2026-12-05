module

public import DiskCovering.N25.Lower.B15.K9.Exterior.SectorWord
public import DiskCovering.N25.Lower.Classification.B16CandidateSource

@[expose] public section

/-! Signed halfsteps of the original nine-shell boundary. Both halves of
an edge use its actual OSS face and its original supporting boundary arc. -/

namespace DiskCovering.N25.B15.NineExterior.RimTurns

open Classification CentralPatchBoundary UnitDiskVoronoi SupportCapacityGeometry
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : NineCore.Actual.Parameters C)

abbrev shell (i : Fin 9) := D.vertex (PhysicalWord.edge C D P i)
abbrev owner (i : Fin 9) := C.centralSupporter D (PhysicalWord.edge C D P i)
abbrev face (i : Fin 9) := D.outsideFace (PhysicalWord.edge C D P i)
abbrev arc (i : Fin 9) := C.boundary.arcShare (owner C D P i)

theorem outside (i : Fin 9) : (face C D P i).val =
    {shell C D P i,shell C D P (nextShell i),C.boundary.owner (owner C D P i)} := by
  simp only [face,D.outside_vertices,owner,C.centralSupporter_owner,shell,PhysicalWord.edge_next]

theorem arc_physical (i : Fin 9) : arc C D P i∈SupportCapacity.physicalDomain Residual.Capacity.upper :=
  C.boundary.arcShare_physical C.normalizedCover (CapacityGeometry.radius_lt_half C)
    (CapacityGeometry.cover_upper C) _

def x (i : Fin 9) := SignedAngle.turn (C.center (shell C D P i)) (face C D P i).witness
def y (i : Fin 9) := SignedAngle.turn (face C D P i).witness (C.center (shell C D P (nextShell i)))
def side (i j : Fin 9) := SignedAngle.turn (C.center (shell C D P i)) (C.center (shell C D P j))

theorem edge_sum (i : Fin 9) : x C D P i+y C D P i=side C D P i (nextShell i) :=
  boundary_face_turn_add C.boundary C.normalizedCover (CapacityGeometry.radius_lt_half C)
    (CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq
    (owner C D P i) (face C D P i) (by rw [outside]; simp) _ _
    (by rw [outside]; simp) (by rw [outside]; simp)

theorem winding : (∑ i : Fin 9,(x C D P i+y C D P i))=1 := by
  let t := fun j : Fin D.size => SignedAngle.turn (C.center (D.vertex j))
    (C.center (D.vertex (finRotate D.size j)))
  calc
    _ = ∑ i : Fin 9,t (PhysicalWord.edge C D P i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [edge_sum]
      simp only [side,shell,t,PhysicalWord.edge_next]
    _ = ∑ i,t i := Equiv.sum_comp (finCongr (NineCore.Actual.boundary_size C D P).symm) t
    _ = 1 := C.central_boundary_turn_one D

theorem halfsteps (i : Fin 9) : |x C D P i|≤SupportCapacity.F Residual.Capacity.upper (arc C D P i)/2 ∧
    |y C D P i|≤SupportCapacity.F Residual.Capacity.upper (arc C D P i)/2 := by
  have hb (j : Fin C.m) (hj : j∈(face C D P i).val) :=
    boundary_face_half_F C.boundary C.normalizedCover (CapacityGeometry.radius_lt_half C)
      (CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq
      (owner C D P i) (face C D P i) (by rw [outside]; simp) j hj
  constructor
  · rw [x,SignedAngle.abs_turn,VectorAngle.angle_symm]
    exact hb _ (by rw [outside]; simp)
  · rw [y,SignedAngle.abs_turn]
    exact hb _ (by rw [outside]; simp)

theorem upper_half (i : Fin 9) : x C D P i≤19/250 ∧ y C D P i≤19/250 := by
  have f : SupportCapacity.F Residual.Capacity.upper (arc C D P i) ≤
      ((75789/500000 : ℚ) : ℝ)-((0 : ℚ) : ℝ)*arc C D P i :=
    B16CandidateSource.CatalogPlacement.envelope_line 0 (arc_physical C D P i)
  norm_num at f
  have h := halfsteps C D P i
  constructor <;> linarith only [f,(abs_le.mp h.1).2,(abs_le.mp h.2).2]

theorem shell_far (i : Fin 9) : Residual.Capacity.upper<length (C.center (shell C D P i)) := by
  let U := Residual.Capacity.upper
  let a := arc C D P i
  have ht : 3<SupportCapacity.radialT U a :=
    (SupportCapacity.radial_bounds Residual.Capacity.upper_pos Residual.Capacity.upper_sq
      (arc_physical C D P i)).2.2.2.2
  have hlow : U*(SupportCapacity.radialT U a-2)≤length (C.center (shell C D P i)) :=
    boundary_face_center_radial C.boundary (CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos
      C.general_position.no_three (owner C D P i) (face C D P i) (by rw [outside]; simp)
      _ (by rw [outside]; simp)
  change U<_
  nlinarith only [hlow,mul_pos (show 0<U from Residual.Capacity.upper_pos)
    (show 0<SupportCapacity.radialT U a-3 by linarith)]

theorem member {f : Finset Nat} {i : Fin 9} (h : i.val∈f) :
    shell C D P i∈NineCore.Actual.transport C D P f := by
  have m := (GeneralCentralCoreActual.mem_transport C D (NineCore.Actual.coreParameters C P)
    (NineCore.shellVertex i) f).mpr h
  change NineCore.Actual.label C D P (NineCore.shellVertex i)∈NineCore.Actual.transport C D P f at m
  rw [NineCore.Actual.label_shell] at m
  exact m

theorem face_side {f : Finset Nat} (hf : f∈NineCore.Actual.actualFaces C D P) {i j k : Fin 9}
    (hi : i.val∈f) (hj : j.val∈f) (hk : k.val∈f) :
    side C D P i j+side C D P j k=side C D P i k := by
  let g : VoronoiFace C.center :=
    ⟨_,(Finset.mem_filter.mp (NineCore.Actual.actual_face_transport C D P hf)).1⟩
  have pos (s : Fin 9) (m : s.val∈f) : 0<dot g.witness (C.center (shell C D P s)) :=
    SignedAngle.dot_pos_of_common_disk Residual.Capacity.upper_pos.le (shell_far C D P s)
      (g.witness_rod (CapacityGeometry.cover_upper C) C.general_position.no_three (member C D P m))
  exact SignedAngle.turn_add_of_halfPlane (pos i hi) (pos j hj) (pos k hk)

theorem chord_span {i j : Fin 9}
    (edge : VoronoiAdjacent C.center (shell C D P (nextShell i)) (shell C D P j)) :
    |y C D P i+side C D P (nextShell i) j+x C D P j|≤
      (SupportCapacity.C Residual.Capacity.upper (arc C D P i)+
        SupportCapacity.C Residual.Capacity.upper (arc C D P j))/2 := by
  have own (k : Fin 9) : C.boundary.owner (owner C D P k)∈(face C D P k).val := by rw [outside]; simp
  have l : shell C D P (nextShell i)∈(face C D P i).val := by rw [outside]; simp
  have r : shell C D P j∈(face C D P j).val := by rw [outside]; simp
  have ht := boundary_witness_chord_turn C.boundary C.normalizedCover (CapacityGeometry.radius_lt_half C)
    (CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq
    (owner C D P i) (owner C D P j) _ _ (own i) (own j) _ _ l r edge
  rw [y,side,x,ht,SignedAngle.abs_turn]
  exact boundary_witness_chord_C C.boundary C.normalizedCover (CapacityGeometry.radius_lt_half C)
    (CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq
    (owner C D P i) (owner C D P j) _ _ (own i) (own j) _ _ l r edge

theorem chord_upper {i j : Fin 9}
    (edge : VoronoiAdjacent C.center (shell C D P (nextShell i)) (shell C D P j)) :
    y C D P i+side C D P (nextShell i) j+x C D P j≤37/100 := by
  have cap (k : Fin 9) : SupportCapacity.C Residual.Capacity.upper (arc C D P k)≤
      ((369227/1000000 : ℚ) : ℝ)-((0 : ℚ) : ℝ)*arc C D P k :=
    B16CandidateSource.CatalogPlacement.envelope_line 16 (arc_physical C D P k)
  have ci := cap i
  have cj := cap j
  norm_num at ci cj
  linarith only [(abs_le.mp (chord_span C D P edge)).2,ci,cj]

end
end DiskCovering.N25.B15.NineExterior.RimTurns
