module

public import DiskCovering.N25.Lower.B15.K8.One.Wheel.Block000
public import DiskCovering.N25.Lower.B16.Plane.Short.Model

@[expose] public section

/-! A full wheel uses eight different original triangular faces at its
hub. The sum of their chord phases is bounded by the budget of that
same physical star, including when the central patch is not the entire interior. -/

namespace DiskCovering.N25.Lower.B15.K8.One.Wheel.EightOne
open DiskCovering.Geometry.Basic (length length_vsub_swap vsub)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity DiskCovering.N25.Lower.Geometry.SupportCapacityGeometry DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators Classical

noncomputable section

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15}
    {frame : Classification.EightHub.Source C 15} (P : CatalogPlacement C hB frame)

private theorem hub_ne (i : Fin 8) : P.site 8 ≠ P.shell i := by
  have hh : P.site 8=C.originSite.val := B16.Plane.Short.hub_site P
  have hm := (Finset.mem_inter.mp (C.centralBoundary.vertex_mem (frame.index (P.shellIndex i)))).2
  intro he
  rw [←show P.shell i=C.centralBoundary.vertex (frame.index (P.shellIndex i)) from rfl,
    ←he,hh] at hm
  exact (Finset.mem_sdiff.mp C.originSite_deep).2 hm

private theorem ne_next (i : Fin 8) : i≠nextShell i := by
  intro eqn
  have h := congrArg Fin.val eqn
  change i.val=(i.val+1)%8 at h
  have := i.isLt
  omega

private theorem consecutiveFace (key : P.row=21) (i : Fin 8) :
    ∃ F : IncidentFace C.center (P.site 8),
      F.val.val={P.site 8,P.shell i,P.shell (nextShell i)} := by
  let row : Finset Nat := {8,i.val,(nextShell i).val}
  have listed : row∈Classification.B16CoreModel.catalogFaces Classification.B16CoreData.actual P.row := by
    rw [key]
    fin_cases i <;> decide +kernel
  obtain ⟨F,_,hm⟩ := P.originalFace row listed
  have hhub : P.site 8∈F.val := hm 8 (by simp [row])
  have h₁ : P.shell i∈F.val := by
    rw [←P.site_shell i]
    exact hm _ (by simp [row,Classification.B16CoreModel.shellVertex])
  have h₂ : P.shell (nextShell i)∈F.val := by
    rw [←P.site_shell (nextShell i)]
    exact hm _ (by simp [row,Classification.B16CoreModel.shellVertex])
  refine ⟨⟨F,hhub⟩,?_⟩
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · rw [F.card]
    simp [hub_ne P i,hub_ne P (nextShell i),P.shell_injective.ne (ne_next i)]

private def triangle (key : P.row=21) (i : Fin 8) :=
  Classical.choose (consecutiveFace P key i)

private theorem vertices (key : P.row=21) (i : Fin 8) :
    (triangle P key i).val.val={P.site 8,P.shell i,P.shell (nextShell i)} :=
  Classical.choose_spec (consecutiveFace P key i)

private theorem triangle_injective (key : P.row=21) : Function.Injective (triangle P key) := by
  intro i j eqn
  have h := congrArg (fun f : IncidentFace C.center (P.site 8) => f.val.val) eqn
  rw [vertices,vertices] at h
  have member (v : Fin 8) (hv : v=i ∨ v=nextShell i) : v=j ∨ v=nextShell j := by
    have m : P.shell v∈({P.site 8,P.shell i,P.shell (nextShell i)} : Finset (Fin C.m)) := by
      rcases hv with rfl | rfl <;> simp
    rw [h] at m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    exact (m.resolve_left (Ne.symm (hub_ne P v))).imp (fun e => P.shell_injective e) (fun e => P.shell_injective e)
  obtain hi | hi := member i (Or.inl rfl)
  · exact hi
  obtain hj | hj := member (nextShell i) (Or.inr rfl)
  · have h₁:=congrArg Fin.val hi
    have h₂:=congrArg Fin.val hj
    change i.val=(j.val+1)%8 at h₁
    change (i.val+1)%8=j.val at h₂
    have := i.isLt
    have := j.isLt
    omega
  · exact (ne_next i (hi.trans hj.symm)).elim

private theorem length_on_rim (key : P.row=21) (i : Fin 8) :
    oppositeLength (triangle P key i)=edgeLength (C.center (P.shell i))
      (C.center (P.shell (nextShell i))) := by
  let f:=triangle P key i
  have endpoint (v : Fin 2) : other f v=P.shell i ∨ other f v=P.shell (nextShell i) := by
    have h := other_mem f v
    rw [show f.val.val=_ from vertices P key i] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    exact h.resolve_left (other_ne f v)
  have hne:=other_distinct f
  change length (vsub (C.center (other f 0)) (C.center (other f 1)))=_
  obtain a | a := endpoint 0 <;> obtain b | b := endpoint 1
  · exact (hne (a.trans b.symm)).elim
  · rw [a,b]; rfl
  · rw [a,b]; exact length_vsub_swap _ _
  · exact (hne (a.trans b.symm)).elim

private def phase (key : P.row=21) (i : Fin 8) : ℝ :=
  Real.arcsin (oppositeLength (triangle P key i)/(2*Residual.Capacity.upper))/Real.pi

private theorem phase_sum (key : P.row=21) : (∑ i,phase P key i)≤2 := by
  let W := fun f : IncidentFace C.center (P.site 8) =>
    Real.arcsin (oppositeLength f/(2*Residual.Capacity.upper))/Real.pi
  have hsum := phase_budget C.normalizedCover Residual.Capacity.upper_pos
    (C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper).le (P.site 8)
  have sub : (∑ f∈Finset.univ.image (triangle P key),W f)≤∑ f,W f :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun f _ _ =>
      (phase_mem C.normalizedCover Residual.Capacity.upper_pos
        (C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper).le f).1)
  rw [Finset.sum_image (triangle_injective P key).injOn] at sub
  exact sub.trans hsum

private theorem winding_le (key : P.row=21) :
    1≤∑ i,chordCapacity .E Residual.Capacity.upper (P.arc i) (phase P key i) := by
  rw [←P.xy_winding]
  apply Finset.sum_le_sum
  intro i _
  let U:=Residual.Capacity.upper
  have phys:=boundary_face_capacity C.boundary C.normalizedCover (Classification.CapacityGeometry.radius_lt_half C)
    (Classification.CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq
    (P.ownerIndex i) (P.outside i) (by rw [P.outside_vertices]; simp)
    (P.shell i) (P.shell (nextShell i)) (by rw [P.outside_vertices]; simp)
    (by rw [P.outside_vertices]; simp) .E
  have len:=normalized_length_mem C.normalizedCover Residual.Capacity.upper_pos
    (C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper).le (triangle P key i)
  rw [length_on_rim P key i] at len
  dsimp only [normalizedLength] at phys
  rw [lengthCapacity_eq_chord .E _ len] at phys
  have angle : P.X i+P.Y i ≤ viewShare (C.center (P.shell i)) (C.center (P.shell (nextShell i))) := by
    dsimp only [Classification.B16CandidateSource.CatalogPlacement.X,Classification.B16CandidateSource.CatalogPlacement.Y]
    rw [←mul_add,show P.A i+P.B i=_ from P.halfsteps_eq i]
    cases h : P.reversed
    · simpa only [Classification.B16CandidateSource.CatalogPlacement.orientation,h,Bool.false_eq_true,ite_false,one_mul,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,viewShare]
        using le_abs_self (DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (C.center (P.shell (nextShell i))))
    · simpa only [Classification.B16CandidateSource.CatalogPlacement.orientation,h,ite_true,neg_one_mul,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,viewShare]
        using neg_le_abs (DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (C.center (P.shell (nextShell i))))
  apply angle.trans
  dsimp only [phase,chordCapacity]
  rw [length_on_rim P key i]
  simpa only [Classification.B16CandidateSource.CatalogPlacement.arc,normalizedLength,div_div,mul_comm] using phys

theorem distinct_impossible (key : P.row=21) (distinct : P.repeats=∅) : False := by
  apply DiskCovering.N25.Lower.Energy.SupportCapacity.WheelCertificate.sound Block000.actual_check Residual.Capacity.upper_sq P.arc (phase P key)
    (fun i => P.arc_physical i) (fun i => phase_mem C.normalizedCover Residual.Capacity.upper_pos
      (C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper).le (triangle P key i))
  · have budget:=P.original_all_budget distinct
    rw [hB] at budget
    norm_num [Block000.data] at budget ⊢
    exact budget
  · exact phase_sum P key
  · exact winding_le P key

end
end DiskCovering.N25.Lower.B15.K8.One.Wheel.EightOne
