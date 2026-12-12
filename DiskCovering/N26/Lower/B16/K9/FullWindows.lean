module

public import DiskCovering.N26.Lower.B16.K9.Screen
public import DiskCovering.N26.Lower.B16.Ring.Metric

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Uniform.Residual.B16Uniform.Census DiskCovering.N26.Lower.Candidate Candidate.Response
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary)
    (s9 : A.rim.size=9) (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center)

/-- Every boundary owner seen by the open exterior star in the original cover. -/
def starOwners (i : Shell) : Finset Anchor :=
  Finset.univ.image fun u : Fin (A.advance (Fin.cast s9.symm i)+1) =>
    (pinMap A s9 hb).symm (A.ownerAt full (Fin.cast s9.symm i) u)

def starPins (i : Shell) : Finset Anchor :=
  starOwners A s9 hb full i ∪ (starOwners A s9 hb full i).image (finRotate 16).symm

def ordinaryOwners (start : Anchor) (step : Nat) : Finset Anchor :=
  Finset.univ.image fun i : Fin (step+1) => (finRotate 16)^[i.val] start

def ordinaryPins (start : Anchor) (step : Nat) : Finset Anchor :=
  ordinaryOwners start step ∪ (ordinaryOwners start step).image (finRotate 16).symm

theorem uncapped_owners (noEar : IsEmpty (OwnerFace D.center)) (i : Shell) :
    starOwners A s9 hb full i =
      ordinaryOwners (position A s9 hb i) (A.advance (Fin.cast s9.symm i)) := by
  apply Finset.image_congr
  intro u _
  apply (pinMap A s9 hb).injective
  rw [Equiv.apply_symm_apply,A.ownerAt_iterate full noEar]
  have f : Function.Semiconj (pinMap A s9 hb) (finRotate 16) D.boundary.next :=
    pinMap_forward A s9 hb
  rw [f.iterate_right u.val (position A s9 hb i),position,Equiv.apply_symm_apply]

theorem uncapped_pins (noEar : IsEmpty (OwnerFace D.center)) (i : Shell) :
    starPins A s9 hb full i =
      ordinaryPins (position A s9 hb i) (A.advance (Fin.cast s9.symm i)) := by
  rw [starPins,ordinaryPins,uncapped_owners A s9 hb full noEar i]

theorem starOwner_face (i : Shell) {j : Anchor} (h : j∈starOwners A s9 hb full i) :
    ∃ f : D.Face, outerSite A s9 hb j∈f.val ∧ physicalSite A s9 i∈f.val := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
  let v := Fin.cast s9.symm i
  let P := A.star v
  let k : Fin (P.length-1) := ⟨u.val,by
    have hu := u.isLt
    change u.val < (A.star v).length-3+1 at hu
    change u.val < (A.star v).length-1
    have := A.star_three v
    omega⟩
  refine ⟨P.face k,?_,?_⟩
  · simp only [outerSite,Equiv.apply_symm_apply,A.ownerAt_eq,P.face_vertices]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · rw [P.face_vertices]
    exact Finset.mem_insert_self _ _

theorem starPin_near (i : Shell) {j : Anchor} (h : j∈starPins A s9 hb full i) :
    length (vsub (actualPin A s9 hb j) (D.center (physicalSite A s9 i)))≤3*D.rho := by
  rcases Finset.mem_union.mp h with ha|ha
  · obtain ⟨f,h1,h2⟩ := starOwner_face A s9 hb full i ha
    exact pin_by_face A s9 hb i j j (Or.inl rfl) f h1 h2
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f,h1,h2⟩ := starOwner_face A s9 hb full i hk
    exact pin_by_face A s9 hb i _ k (Or.inr ((finRotate 16).apply_symm_apply k).symm) f h1 h2

def fullWindow (g : Shell → Finset Anchor) (c : Nat) : Prop :=
  (∀ i,∀a∈g i,∀b∈g i,¬long a b) ∧
  ∀ i j,i≠j → shellEdge c i j=true → ∀a∈g i,∀b∈g j,(relative a b).val≠8

/-- The central code and all physical pin windows come from the same cover.
This includes intermediate sector owners in a capped exterior star. -/
theorem actual_full_window (cap : R≤workingUpper) :
    fullWindow (starPins A s9 hb full) (code (actualFaces A s9)) := by
  refine ⟨fun i a ha b hb' => same_shell_cut_of_dist A s9 hb cap i a b
    (starPin_near A s9 hb full i ha) (starPin_near A s9 hb full i hb'),?_⟩
  intro i j ne edge a ha b hj
  exact two_shell_cut_of_dist A s9 hb cap i j a b (starPin_near A s9 hb full i ha)
    (starPin_near A s9 hb full j hj) (adjacent_of_code A s9 ne edge)

def samePinGroup (g : Shell → Finset Anchor) (a b : Anchor) : Bool :=
  (List.finRange 9).any fun i => decide (a∈g i ∧ b∈g i)

def adjacentPinGroups (g : Shell → Finset Anchor) (c : Nat) (a b : Anchor) : Bool :=
  (List.finRange 9).any fun i => (List.finRange 9).any fun j =>
    decide (i≠j ∧ a∈g i ∧ b∈g j) && shellEdge c i j

/-- Integer full-sector winding bound on the *ordered* arc between two pins. -/
def arcLimit (g : Shell → Finset Anchor) (c : Nat) (a b : Anchor) : Nat :=
  let k := (Candidate.Response.relative a b).val
  let d := min Ring.Residual.B16Ring.Metric.D0 (k*Ring.Residual.B16Ring.Metric.fee 0)
  if k≤8 then
    let six := if samePinGroup g a b then min d (Ring.Residual.B16Ring.Metric.fee 2) else d
    if adjacentPinGroups g c a b then min six (Ring.Residual.B16Ring.Metric.fee 3) else six
  else d

def windowMatrix (g : Shell → Finset Anchor) (c : Nat) :=
  DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixOfFn (B:=16) fun a b =>
    (arcLimit g c a b : ℤ)-(if b<a then Ring.Residual.B16Ring.Metric.D0 else 0)

def windowCost (g : Shell → Finset Anchor) (c : Nat) (a b : Anchor) :=
  DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet Ring.Residual.B16Ring.Metric.D0
    (DiskCovering.Exact.Root.IntegerDifferenceClosure.closeFrom 16 Ring.Residual.B16Ring.Metric.D0 (windowMatrix g c)) a b

theorem actual_window_cost (cap : R≤workingUpper) :
    ∃ θ : Anchor → ℝ, Candidate.Response.PhysicalGaps θ ∧
      (∀a,actualPin A s9 hb a=DiskCovering.N26.Lower.Candidate.unitAt (θ a)) ∧
      ∀ a b, Ring.Residual.B16Ring.Metric.D0*(θ b/(2*Real.pi)-θ a/(2*Real.pi)) ≤
        (windowCost (starPins A s9 hb full) (code (actualFaces A s9)) a b:ℝ) := by
  obtain ⟨θ,hθ,pts⟩ := physical_pin A s9 hb cap
  refine ⟨θ,hθ,pts,?_⟩
  let g := starPins A s9 hb full
  let c := code (actualFaces A s9)
  let X := fun k : Nat => (Ring.Residual.B16Ring.Metric.D0:ℝ)*(θ ⟨k%16,by omega⟩/(2*Real.pi))
  have atX (a : Anchor) : X a.val=(Ring.Residual.B16Ring.Metric.D0:ℝ)*(θ a/(2*Real.pi)) := by
    simp [X,Nat.mod_eq_of_lt a.isLt]
  have initial (a b : Anchor) : X b.val-X a.val≤
      (DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet Ring.Residual.B16Ring.Metric.D0 (windowMatrix g c) a b:ℝ) := by
    let t := Candidate.Response.turnBetween θ a b
    have arcBound : ((Candidate.Response.arc (Candidate.Response.relative a b)).2:ℝ)≤
        (min Ring.Residual.B16Ring.Metric.D0 ((Candidate.Response.relative a b).val*Ring.Residual.B16Ring.Metric.fee 0):Nat)/
          (Ring.Residual.B16Ring.Metric.D0:ℝ) := by
      have h := (Rat.cast_le (K:=ℝ)).2 (Ring.Residual.B16Ring.Metric.base (Candidate.Response.relative a b)).1
      simpa only [Rat.cast_div,Rat.cast_natCast] using h
    have base := (Candidate.Response.physical_cut hθ a b).1.2.trans arcBound
    have rho : D.rho≤workingUpper := D.rho_lt.le.trans cap
    have den : (Ring.Residual.B16Ring.Metric.D0:ℝ)>0 := by norm_num [Ring.Residual.B16Ring.Metric.D0]
    have raw := (le_div_iff₀ den).mp base
    have bound : (Ring.Residual.B16Ring.Metric.D0:ℝ)*t≤(arcLimit g c a b:ℝ) := by
      unfold arcLimit
      have six (short : (Candidate.Response.relative a b).val≤8) (same : samePinGroup g a b=true) :
          (Ring.Residual.B16Ring.Metric.D0:ℝ)*t ≤ (Ring.Residual.B16Ring.Metric.fee 2:ℝ) := by
          have h := List.any_eq_true.mp same
          obtain ⟨i,_,h⟩ := h
          obtain ⟨ha,hb'⟩ := of_decide_eq_true h
          have da := starPin_near A s9 hb full i ha
          have db := starPin_near A s9 hb full i hb'
          rw [length_vsub_swap] at db
          have tri := length_vsub_triangle (actualPin A s9 hb a) (D.center (physicalSite A s9 i)) (actualPin A s9 hb b)
          have nd : length (vsub (DiskCovering.N26.Lower.Candidate.unitAt (θ a)) (DiskCovering.N26.Lower.Candidate.unitAt (θ b)))≤(2*((2 : Fin 4).val:ℝ)+2)*workingUpper := by
            rw [←pts,←pts]; norm_num [workingUpper] at rho ⊢; linarith only [da,db,tri,rho]
          have angle := Ring.Residual.B16Ring.Metric.angle_of_chord (2 : Fin 4) a b short hθ nd
          change t≤(Ring.Residual.B16Ring.Metric.amount 2:ℝ) at angle
          simp only [Ring.Residual.B16Ring.Metric.amount,Rat.cast_div,Rat.cast_natCast] at angle
          exact (mul_comm _ _).trans_le ((le_div_iff₀ den).mp angle)
      have eight (short : (Candidate.Response.relative a b).val≤8) (adj : adjacentPinGroups g c a b=true) :
          (Ring.Residual.B16Ring.Metric.D0:ℝ)*t ≤ (Ring.Residual.B16Ring.Metric.fee 3:ℝ) := by
          obtain ⟨i,_,hit⟩ := List.any_eq_true.mp adj
          obtain ⟨j,_,e⟩ := List.any_eq_true.mp hit
          obtain ⟨loc,hc⟩ := Bool.and_eq_true_iff.mp e
          obtain ⟨neq,ha,hb'⟩ := of_decide_eq_true loc
          obtain ⟨_,z,zi,zj⟩ := adjacent_of_code A s9 neq hc
          have chord := Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
            (cell_distance_le D.covering zi) (cell_distance_le D.covering zj)
          change length (vsub _ _)≤2*D.rho at chord
          have da := starPin_near A s9 hb full i ha
          have db := starPin_near A s9 hb full j hb'
          rw [length_vsub_swap] at db
          have tri := length_vsub_triangle (actualPin A s9 hb a) (D.center (physicalSite A s9 i)) (D.center (physicalSite A s9 j))
          have tri' := length_vsub_triangle (actualPin A s9 hb a) (D.center (physicalSite A s9 j)) (actualPin A s9 hb b)
          have nd : length (vsub (DiskCovering.N26.Lower.Candidate.unitAt (θ a)) (DiskCovering.N26.Lower.Candidate.unitAt (θ b)))≤(2*((3 : Fin 4).val:ℝ)+2)*workingUpper := by
            rw [←pts,←pts]; norm_num [workingUpper] at rho ⊢; linarith only [da,db,tri,tri',chord,rho]
          have angle := Ring.Residual.B16Ring.Metric.angle_of_chord (3 : Fin 4) a b short hθ nd
          change t≤(Ring.Residual.B16Ring.Metric.amount 3:ℝ) at angle
          simp only [Ring.Residual.B16Ring.Metric.amount,Rat.cast_div,Rat.cast_natCast] at angle
          exact (mul_comm _ _).trans_le ((le_div_iff₀ den).mp angle)
      by_cases short : (Candidate.Response.relative a b).val≤8
      · have baseline := (mul_comm (Ring.Residual.B16Ring.Metric.D0:ℝ) t).trans_le raw
        by_cases same : samePinGroup g a b=true
        · by_cases adj : adjacentPinGroups g c a b=true
          · simpa only [short,same,adj,ite_true,Nat.cast_min] using
              le_min (le_min (by simpa only [Nat.cast_min] using baseline) (six short same)) (eight short adj)
          · simpa only [short,same,adj,Bool.false_eq_true,ite_true,ite_false,Nat.cast_min] using
              le_min (by simpa only [Nat.cast_min] using baseline) (six short same)
        · by_cases adj : adjacentPinGroups g c a b=true
          · simpa only [short,same,adj,Bool.false_eq_true,ite_true,ite_false,Nat.cast_min] using
              le_min (by simpa only [Nat.cast_min] using baseline) (eight short adj)
          · simpa only [short,same,adj,Bool.false_eq_true,ite_false,ite_true] using baseline
      · simpa only [short,ite_false] using (mul_comm _ _).trans_le raw
    rw [atX,atX,windowMatrix,DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]
    push_cast
    dsimp only [t,Candidate.Response.turnBetween] at bound
    split_ifs at bound ⊢ <;> linarith only [bound]
  intro a b
  have h := DiskCovering.Exact.Root.IntegerDifferenceClosure.closeFrom_sound Ring.Residual.B16Ring.Metric.D0 (windowMatrix g c) X initial a b
  rw [atX,atX] at h
  unfold windowCost
  convert h using 1; ring

end
end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
