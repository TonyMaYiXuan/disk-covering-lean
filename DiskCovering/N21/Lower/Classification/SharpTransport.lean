module

public import DiskCovering.N21.Lower.Candidate.LowerBound
meta import DiskCovering.N21.Lower.Candidate.LowerBound
public import DiskCovering.N21.Lower.Classification.CyclicBoundary
meta import DiskCovering.N21.Lower.Classification.CyclicBoundary

@[expose] public section

/-! The actual regular, uncapped seven-wheel is transported to the same-root
68-rod theorem.  Fields below are only original site labels and actual face
membership.  All radius bounds, anchor distances, angular-domain conditions,
and physical rod inequalities are theorems of the original strict cover. -/

namespace DiskCovering.N21.Lower.Classification.SharpTransport
open Energy.Graph (weightedEnergy)

open scoped BigOperators
open DiskCovering.N21.Lower.Candidate
open DiskCovering.N21.Lower.Classification.CyclicBoundary

noncomputable section
variable {R : ℝ} (D : StrictVoronoiCover R) (hB : D.B=13)
    (offset : Fin 13) (reversed : Bool)

private theorem gap_domain (hR : R ≤ (upperRadius : ℝ)) (o : Fin 13) (r : Bool) :
    Candidate.Hessian.Domain (gap D hB o r) := by
  refine ⟨?_, gap_sum D hB o r⟩
  intro i
  refine ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le, ?_⟩
  exact (D.arc_lt_cap hR _).le.trans
    (by norm_num [boundaryArcCap, Candidate.AngleDomain.cap, Candidate.AngleDomain.capQ])

private theorem anchor_distance_span (o : Fin 13) (r : Bool) (e : Fin 78) :
    sqDist (actualAnchor D hB o r (Candidate.Hessian.pairs e).1)
      (actualAnchor D hB o r (Candidate.Hessian.pairs e).2) =
      2*(1-Real.cos (2*Real.pi*Candidate.Hessian.span (gap D hB o r) e)) := by
  rw [actualAnchor_distances]
  exact Candidate.ResponseGeometry.anchor_distance _ (gap_sum D hB o r) e

structure Incidences where
  site : Fin 21 → Fin D.m
  owner_binding : ∀ i, site (Candidate.Data.outerOrder i)=owner D hB offset reversed i
  face : Fin 27 → D.Face
  face_mem : ∀ f h, site (Candidate.Data.fullFace f h) ∈ (face f).val

namespace Incidences
variable {D hB offset reversed} (L : Incidences D hB offset reversed)

noncomputable def centers (i : Fin 21) : Point := D.center (L.site i)
noncomputable def witnesses (f : Fin 27) : Point := D.witness (L.face f)

theorem face_rods (f : Fin 27) (h : Fin 3) :
    sqDist (L.centers (Candidate.Data.fullFace f h)) (L.witnesses f) ≤ D.rho^2 := by
  rw [DiskCovering.N21.Lower.Classification.PhysicalVertex.sqDist_swap]
  exact D.witness_rods _ (L.face_mem f h)

theorem next_rod (j : Fin 13) :
    sqDist (L.centers (Candidate.Data.outerOrder j)) (actualAnchor D hB offset reversed j) ≤ D.rho^2 := by
  rw [DiskCovering.N21.Lower.Classification.PhysicalVertex.sqDist_swap]
  simp only [centers, L.owner_binding]
  exact (owner_rods D hB offset reversed j).1

theorem previous_rod (j : Fin 13) :
    sqDist (L.centers (Candidate.Data.outerOrder (Candidate.Data.previous j)))
      (actualAnchor D hB offset reversed j) ≤ D.rho^2 := by
  have hn : Candidate.Data.previous j+1=j := by
    have h : ∀ j : Fin 13, Candidate.Data.previous j+1=j := by native_decide
    exact h j
  rw [DiskCovering.N21.Lower.Classification.PhysicalVertex.sqDist_swap]
  simp only [centers, L.owner_binding]
  simpa only [hn] using (owner_rods D hB offset reversed (Candidate.Data.previous j)).2

/-- One actual 47-point placement is shared by every rod and every
response distance.  In particular retained witnesses are the original
Voronoi witnesses, not independently chosen points for different edges. -/
noncomputable def realization : Fin 47 → Point :=
  Candidate.Bridge.realization L.centers (actualAnchor D hB offset reversed)
    (Candidate.Bridge.retainedWitness L.witnesses)

@[simp] theorem realization_anchor (j : Fin 13) :
    L.realization (Candidate.Data.anchorNode j) = actualAnchor D hB offset reversed j := by
  exact Candidate.Bridge.realization_anchor _ _ _ j

@[simp] theorem realization_center (i : Fin 20) :
    L.realization (Candidate.Data.centerNode i) = D.center (L.site (Candidate.Data.supportedCenter i)) := by
  exact Candidate.Bridge.realization_center _ _ _ i

@[simp] theorem realization_witness (f : Fin 14) :
    L.realization (Candidate.Data.witnessNode f) = D.witness (L.face (Candidate.Data.activeToFull f)) := by
  exact Candidate.Bridge.realization_witness _ _ _ f

theorem realization_rods (k : Fin 68) :
    sqDist (L.realization (Candidate.Data.rod k).1) (L.realization (Candidate.Data.rod k).2) ≤ D.rho^2 :=
  Candidate.Bridge.rods_of_complete_wheel L.centers (actualAnchor D hB offset reversed) L.witnesses D.rho
    (Candidate.Bridge.boundary_pairs_of_responsibility L.centers (actualAnchor D hB offset reversed)
      D.rho L.previous_rod L.next_rod) L.face_rods k

theorem realization_anchor_distances (e : Fin 78) :
    sqDist (L.realization (Candidate.Data.anchorNode (Candidate.Hessian.pairs e).1))
      (L.realization (Candidate.Data.anchorNode (Candidate.Hessian.pairs e).2)) =
        2*(1-Real.cos (2*Real.pi*Candidate.Hessian.span (gap D hB offset reversed) e)) := by
  rw [L.realization_anchor, L.realization_anchor]
  exact anchor_distance_span D hB offset reversed e

/-- All three energy comparisons are now instantiated on the physical cover,
including the same source face at every retained contact. -/
theorem energy_chain (hR : R ≤ (upperRadius : ℝ)) :
    radius^2 ≤ Energy.Graph.networkEnergy Candidate.Response.realResult L.realization ∧
      Energy.Graph.networkEnergy Candidate.Response.realResult L.realization ≤
        weightedEnergy Candidate.Data.rod Candidate.Stress.weight L.realization ∧
      weightedEnergy Candidate.Data.rod Candidate.Stress.weight L.realization ≤ D.rho^2 :=
  DiskCovering.N21.Lower.Candidate.candidate_energy_chain D.rho L.realization (gap D hB offset reversed)
    (gap_domain D hB hR offset reversed) L.realization_anchor_distances L.realization_rods

include L in
/-- The sharp radius follows from actual coverage and actual face labels;
no rod, root-stationarity, response-energy or angular hypothesis remains. -/
theorem radius_le (hR : R ≤ (upperRadius : ℝ)) : radius ≤ D.rho :=
  DiskCovering.N21.Lower.Candidate.lower_bound_for_anchor_distances D.rho D.radius_nonneg L.realization
    (gap D hB offset reversed) (gap_domain D hB hR offset reversed)
    L.realization_anchor_distances L.realization_rods

end Incidences
end

/-- Geometric regular-wheel faces, written using exactly the abstract centre
labels fixed by the independent 27-face/68-rod checker. -/
def starLabels (j : Fin 7) : Finset (Fin 21) :=
  {Candidate.Data.deepCenter, Candidate.Data.circleOrder j, Candidate.Data.circleOrder (j+1)}

def supportLabels (j : Fin 7) : Finset (Fin 21) :=
  {Candidate.Data.outerOrder ⟨2*j.val,by omega⟩, Candidate.Data.circleOrder j, Candidate.Data.circleOrder (j+1)}

def fanStart (j : Fin 7) : Fin 13 := ⟨2*((j.val+6)%7),by omega⟩
def fanSteps (j : Fin 7) : ℕ := if j=0 then 1 else 2

def fanLabels (j : Fin 7) (k : Fin 2) : Finset (Fin 21) :=
  {Candidate.Data.circleOrder j, Candidate.Data.outerOrder (fanStart j+⟨k.val,by omega⟩),
    Candidate.Data.outerOrder (fanStart j+⟨k.val,by omega⟩+1)}

def fullLabels (f : Fin 27) : Finset (Fin 21) :=
  Finset.univ.image (Candidate.Data.fullFace f)

def faceCheck : Bool := decide (∀ f : Fin 27,
  (∃ j, fullLabels f=starLabels j) ∨
  (∃ j, fullLabels f=supportLabels j) ∨
  (∃ j k, k.val<fanSteps j ∧ fullLabels f=fanLabels j k))

theorem actual_faceCheck : faceCheck=true := by native_decide

noncomputable section
variable {R : ℝ} (D : StrictVoronoiCover R) (hB : D.B=13)
    (offset : Fin 13) (reversed : Bool)

/-- Actual central faces, actual support faces and every surviving ordinary
fan face construct all 27 common witnesses.  This uses equality of complete
physical face labels, rather than three unrelated distance witnesses. -/
theorem incidences_of_actual_faces
    (site : Fin 21 → Fin D.m)
    (howner : ∀ i, site (Candidate.Data.outerOrder i)=owner D hB offset reversed i)
    (hstar : ∀ j : Fin 7, ∃ f : D.Face, f.val=(starLabels j).image site)
    (hsupport : ∀ j : Fin 7, ∃ f : D.Face, f.val=(supportLabels j).image site)
    (hfan : ∀ (j : Fin 7) (k : Fin 2), k.val<fanSteps j →
      ∃ f : D.Face, f.val=(fanLabels j k).image site) :
    Nonempty (Incidences D hB offset reversed) := by
  classical
  have hall : ∀ f : Fin 27,
      (∃ j, fullLabels f = starLabels j) ∨
      (∃ j, fullLabels f = supportLabels j) ∨
      (∃ j k, k.val < fanSteps j ∧ fullLabels f = fanLabels j k) := by
    exact of_decide_eq_true actual_faceCheck
  have hex (f : Fin 27) : ∃ g : D.Face, g.val=(fullLabels f).image site := by
    have hf := hall f
    rcases hf with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,k,hk,hj⟩
    · simpa only [hj] using hstar j
    · simpa only [hj] using hsupport j
    · simpa only [hj] using hfan j k hk
  let face (f : Fin 27) : D.Face := Classical.choose (hex f)
  refine ⟨⟨site,howner,face,?_⟩⟩
  intro f h
  rw [Classical.choose_spec (hex f)]
  apply Finset.mem_image.mpr
  refine ⟨Candidate.Data.fullFace f h, ?_, rfl⟩
  exact Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩

/-- The final regular/no-cap branch contradicts an actual strict competitor
below the exact root's radius. -/
theorem impossible (D : StrictVoronoiCover radius) (hB : D.B=13)
    (offset : Fin 13) (reversed : Bool)
    (L : Incidences D hB offset reversed) : False := by
  have hR : radius ≤ (upperRadius : ℝ) := by
    exact Root.root_radius_bounds.2.le.trans
      (by norm_num [Root.radiusUpper, upperRadius])
  exact (not_lt_of_ge (L.radius_le hR)) D.rho_lt

end
end DiskCovering.N21.Lower.Classification.SharpTransport
