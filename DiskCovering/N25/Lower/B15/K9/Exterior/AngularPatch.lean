module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Pocket
public import DiskCovering.Geometry.Basic.SignedAnglePath

@[expose] public section

/-! The two OSS half-turns of each original shell edge and the same
boundary ownership shares serve every chord and each repeated-owner run. -/

namespace DiskCovering.N25.B15.NineExterior.AngularPatch

open Classification CentralPatchBoundary UnitDiskVoronoi SupportCapacityGeometry Pocket
open scoped BigOperators

def incident (i : Fin 9) (before : Bool) := if before then prevShell i else i

theorem next_prev (i : Fin 9) : nextShell (prevShell i)=i := by
  apply Fin.ext
  have := i.isLt
  change ((i.val+8)%9+1)%9=i.val
  omega

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock) (P : NineCore.Actual.Parameters C)
local notation "U" => Residual.Capacity.upper
local notation "own" => RimTurns.owner C D P
local notation "shellAt" => RimTurns.shell C D P
local notation "faceAt" => RimTurns.face C D P
local notation "arcAt" => RimTurns.arc C D P
local notation "X" => RimTurns.x C D P
local notation "Y" => RimTurns.y C D P

theorem support_left (i : Fin 9) : VoronoiAdjacent C.center (C.boundary.owner (own i)) (shellAt i) := by
  rw [RimTurns.owner,C.centralSupporter_owner]
  exact C.central_support_left_adj D _

theorem support_right (i : Fin 9) : VoronoiAdjacent C.center (C.boundary.owner (own i)) (shellAt (nextShell i)) := by
  rw [RimTurns.owner,C.centralSupporter_owner]
  simpa only [RimTurns.shell,PhysicalWord.edge_next] using C.central_support_right_adj D (PhysicalWord.edge C D P i)

theorem supported (i : Fin 9) (b : Bool) :
    VoronoiAdjacent C.center (C.boundary.owner (own (incident i b))) (shellAt i) := by
  cases b with
  | false => exact support_left C D P i
  | true => simpa only [incident,ite_true,next_prev] using support_right C D P (prevShell i)

theorem in_face (i : Fin 9) (b : Bool) : shellAt i ∈ (faceAt (incident i b)).val := by
  rw [RimTurns.outside]
  cases b <;> simp [incident,next_prev]

theorem witness_far (i : Fin 9) : U<length (faceAt i).witness := by
  have ht := (SupportCapacity.radial_bounds Residual.Capacity.upper_pos Residual.Capacity.upper_sq
    (RimTurns.arc_physical C D P i)).2.2.2.2
  have hw := boundary_face_witness_radial C.boundary (CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos C.general_position.no_three (own i) (faceAt i) (by rw [RimTurns.outside]; simp)
  nlinarith only [hw,mul_pos Residual.Capacity.upper_pos
    (show 0<SupportCapacity.radialT U (arcAt i)-2 by linarith)]

def incoming (i : Fin 9) (before : Bool) := if before then Y (prevShell i) else -X i

theorem reverse (i : Fin 9) (b : Bool) :
    SignedAngle.turn (C.center (shellAt i)) (faceAt (incident i b)).witness =
      - SignedAngle.turn (faceAt (incident i b)).witness (C.center (shellAt i)) :=
  SignedAngle.turn_antisymm_of_common_witness Residual.Capacity.upper_pos.le (RimTurns.shell_far C D P i)
    (witness_far C D P _) ((faceAt (incident i b)).witness_rod
      (CapacityGeometry.cover_upper C) C.general_position.no_three (in_face C D P i b))
    (by simp [sqDist]; positivity)

theorem incoming_eq (i : Fin 9) (b : Bool) :
    incoming C D P i b=SignedAngle.turn (faceAt (incident i b)).witness (C.center (shellAt i)) := by
  cases b with
  | true => simp only [incoming,incident,ite_true,RimTurns.y,next_prev]
  | false =>
    have h := reverse C D P i false
    change -SignedAngle.turn (C.center (shellAt i)) (faceAt i).witness =
      SignedAngle.turn (faceAt i).witness (C.center (shellAt i))
    change SignedAngle.turn (C.center (shellAt i)) (faceAt i).witness =
      -SignedAngle.turn (faceAt i).witness (C.center (shellAt i)) at h
    linarith only [h]

theorem outgoing_eq (i : Fin 9) (b : Bool) :
    -incoming C D P i b=SignedAngle.turn (C.center (shellAt i)) (faceAt (incident i b)).witness := by
  rw [incoming_eq,reverse]

theorem chord_caps (i j : Fin 9) (l r : Bool) (edge : VoronoiAdjacent C.center (shellAt i) (shellAt j)) :
    |RimTurns.side C D P i j| ≤ (SupportCapacity.H U (arcAt (incident i l))+
      SupportCapacity.H U (arcAt (incident j r)))/2 ∧
    |incoming C D P i l+RimTurns.side C D P i j-incoming C D P j r| ≤
      (SupportCapacity.C U (arcAt (incident i l))+SupportCapacity.C U (arcAt (incident j r)))/2 := by
  let f := faceAt (incident i l)
  let g := faceAt (incident j r)
  let u := own (incident i l)
  let v := own (incident j r)
  have a : C.boundary.owner u∈f.val := by dsimp only [f,u]; rw [RimTurns.outside]; simp
  have b : C.boundary.owner v∈g.val := by dsimp only [g,v]; rw [RimTurns.outside]; simp
  have H := boundary_chord_basic_H C.boundary C.normalizedCover (CapacityGeometry.radius_lt_half C)
    (CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq u v _ _
    (supported C D P i l) (supported C D P j r) edge
  have K := boundary_witness_chord_C C.boundary C.normalizedCover (CapacityGeometry.radius_lt_half C)
    (CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq u v f g
    a b _ _ (in_face C D P i l) (in_face C D P j r) edge
  have add := boundary_witness_chord_turn C.boundary C.normalizedCover (CapacityGeometry.radius_lt_half C)
    (CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq u v f g
    a b _ _ (in_face C D P i l) (in_face C D P j r) edge
  constructor
  · rw [RimTurns.side,SignedAngle.abs_turn]; exact H
  · rw [sub_eq_add_neg,incoming_eq,outgoing_eq,RimTurns.side,add,SignedAngle.abs_turn]; exact K

theorem pocket_caps (s : Fin 9) (n : Nat) (hn : 2≤n) (hi : n≤7)
    (faces : folds (NineCore.Actual.actualFaces C D P) s 0 n 6=true) (l r : Bool) :
    let i := atStep s 0
    let j := atStep s n
    let turn := «prefix» C D P s n-«prefix» C D P s 0
    |turn| ≤ (SupportCapacity.H U (arcAt (incident i l))+SupportCapacity.H U (arcAt (incident j r)))/2 ∧
    |incoming C D P i l+turn-incoming C D P j r| ≤
      (SupportCapacity.C U (arcAt (incident i l))+SupportCapacity.C U (arcAt (incident j r)))/2 := by
  dsimp only
  rw [triangulated C D P s 6 0 n faces]
  exact chord_caps C D P _ _ l r (closing_edge C D P hn hi faces)

def share (i : Fin C.boundary.count) := C.boundary.arcShare i

theorem share_box (i : Fin C.boundary.count) : 0≤share C i ∧ share C i≤768676/10000000 := by
  have h := C.boundary.arcShare_physical C.normalizedCover (CapacityGeometry.radius_lt_half C)
    (CapacityGeometry.cover_upper C) i
  exact ⟨h.1,h.2.trans (by have hm := Residual.CentralSevenCapacity.maxArc_le; norm_num [Residual.CapacityWheel.arcCap,Classification.AngularCaps.cap] at hm ⊢; exact hm)⟩

theorem budget (hB : C.boundary.count=15) (labels : Finset (Fin C.boundary.count)) :
    1-(15-(labels.card:ℝ))*(768676/10000000)≤∑i∈labels,share C i := by
  have h := C.boundary.subset_arc_lower labels (fun i _ => (share_box C i).2)
  simpa only [share,hB,Nat.cast_ofNat] using h

def point (s : Fin 9) (t : Nat) : Point :=
  if t%2=0 then C.center (shellAt (atStep s (t/2))) else (faceAt (atStep s (t/2))).witness

def half (s : Fin 9) (t : Nat) : ℝ :=
  if t%2=0 then X (atStep s (t/2)) else Y (atStep s (t/2))

theorem half_step (s : Fin 9) (t : Nat) : half C D P s t=
    SignedAngle.turn (point C D P s t) (point C D P s (t+1)) := by
  by_cases even : t%2=0
  · have odd : ¬(t+1)%2=0 := by omega
    have same : (t+1)/2=t/2 := by omega
    simp only [half,point,even,odd,ite_true,ite_false,same,RimTurns.x]
  · have flip : (t+1)%2=0 := by omega
    have step : (t+1)/2=t/2+1 := by omega
    simp only [half,point,even,flip,ite_false,ite_true,step,←next_step,RimTurns.y]

def run (s : Fin 9) (offset count : Nat) : ℝ :=
  ∑ k∈Finset.range count,half C D P s (offset+k)

theorem path (s : Fin 9) (offset count : Nat) (v : Point)
    (positive : ∀ t,t≤count → 0<dot v (point C D P s (offset+t))) :
    run C D P s offset count=SignedAngle.turn (point C D P s offset) (point C D P s (offset+count)) := by
  have h := SignedAngle.turn_sum_of_halfPlane (fun k => point C D P s (offset+k)) v count positive
  simpa only [run,half_step,Nat.add_assoc,Nat.add_zero] using h

theorem face_cell (i : Fin 9) : VoronoiCell C.center (C.boundary.owner (own i)) (faceAt i).witness :=
  (faceAt i).witness_mem C.general_position.no_three _ (by rw [RimTurns.outside]; simp)

theorem witness_pos (i : Fin 9) :
    0<dot (C.center (C.boundary.owner (own i))) (faceAt i).witness :=
  SignedAngle.dot_pos_of_common_disk Residual.Capacity.upper_pos.le (witness_far C D P i)
    (by simpa only [sqDist_swap] using cell_distance_le (CapacityGeometry.cover_upper C) (face_cell C D P i))

theorem repeated_caps (s : Fin 9) (n : Nat) (nz : 0<n) (u : Fin C.boundary.count)
    (one : ∀ k,k<n → own (atStep s k)=u) :
    |run C D P s 0 (2*n)|≤SupportCapacity.G U (share C u) ∧
    |run C D P s 1 (2*n-2)|≤SupportCapacity.D U (share C u) := by
  have left (k : Nat) (hk : k<n) : VoronoiAdjacent C.center (C.boundary.owner u) (shellAt (atStep s k)) := by
    simpa only [one k hk] using support_left C D P (atStep s k)
  have right : VoronoiAdjacent C.center (C.boundary.owner u) (shellAt (atStep s n)) := by
    have h := support_right C D P (atStep s (n-1))
    rwa [one _ (by omega),next_step,show n-1+1=n by omega] at h
  have pos (k : Nat) (hk : k≤2*n) : 0<dot (C.center (C.boundary.owner u)) (point C D P s k) := by
    by_cases e : k%2=0
    · rw [point,ite_eq_left e]
      apply boundary_neighbor_dot_pos C.boundary C.normalizedCover (CapacityGeometry.radius_lt_half C)
        (CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq u
      by_cases lt : k/2<n
      · exact left _ lt
      · rwa [show k/2=n by omega]
    · rw [point,ite_eq_right e]
      simpa only [one _ (show k/2<n by omega)] using witness_pos C D P (atStep s (k/2))
  have h₀ := path C D P s 0 (2*n) (C.center (C.boundary.owner u)) (by simpa using pos)
  have h₁ := path C D P s 1 (2*n-2) (C.center (C.boundary.owner u))
    (fun t ht => pos (1+t) (by omega))
  have d₀ : point C D P s 0=C.center (shellAt (atStep s 0)) := rfl
  have d₂ : point C D P s (2*n)=C.center (shellAt (atStep s n)) := by
    rw [point,ite_eq_left (show (2*n)%2=0 by omega),show 2*n/2=n by omega]
  have d₁ : point C D P s 1=(faceAt (atStep s 0)).witness := rfl
  have df : point C D P s (1+(2*n-2))=(faceAt (atStep s (n-1))).witness := by
    rw [point,ite_eq_right (show ¬(1+(2*n-2))%2=0 by omega),show (1+(2*n-2))/2=n-1 by omega]
  have l := face_cell C D P (atStep s 0)
  have r := face_cell C D P (atStep s (n-1))
  rw [one 0 nz] at l
  rw [one _ (by omega)] at r
  constructor
  · rw [h₀,Nat.zero_add,d₀,d₂,SignedAngle.abs_turn]
    exact boundary_neighbors_G C.boundary C.normalizedCover (CapacityGeometry.radius_lt_half C)
      (CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq u _ _ (left 0 nz) right
  · rw [h₁,d₁,df,SignedAngle.abs_turn]
    exact boundary_cell_D C.boundary C.normalizedCover (CapacityGeometry.radius_lt_half C)
      (CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq u l r

end
end DiskCovering.N25.B15.NineExterior.AngularPatch
