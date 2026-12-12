module

public import DiskCovering.N26.Lower.B16.K9.PocketTurns
public import DiskCovering.N26.Lower.B16.Ring.Profile
public import DiskCovering.N26.Lower.Residual.ShellTurns

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.PocketTurns DiskCovering.N26.Lower.Classification Classification.ActualCentral Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.N26.Lower.Candidate
open scoped BigOperators Classical
noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
variable (A : Frame D.center D.rho D.boundary) (s9 : A.rim.size=9)

def face (i : Shell) := A.rim.outsideFace (Fin.cast s9.symm i)
def owner (i : Shell) := A.supportOwner (Fin.cast s9.symm i)
def share (i : Shell) := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) (owner A s9 i)
def first (i : Shell) := DiskCovering.Geometry.Basic.SignedAngle.turn (site A s9 i) (face A s9 i).witness
def second (i : Shell) := DiskCovering.Geometry.Basic.SignedAngle.turn (face A s9 i).witness (site A s9 (finRotate 9 i))

def touches (g i : Shell) : Prop := g=i ∨ finRotate 9 g=i

theorem shell_in (g i : Shell) (hi : touches g i) : physicalSite A s9 i∈(face A s9 g).val := by
  rcases hi with rfl|rfl
  · simp [physicalSite,face,A.rim.outside_vertices]
  · have step : Fin.cast s9.symm (finRotate 9 g)=finRotate A.rim.size (Fin.cast s9.symm g) :=
      DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate s9.symm g
    unfold physicalSite face
    rw [A.rim.outside_vertices,step]
    simp

theorem owner_in (g : Shell) : D.boundary.owner (owner A s9 g)∈(face A s9 g).val := by
  simp [owner,face,A.supportOwner_eq,A.rim.outside_vertices]

theorem owner_adj (g i : Shell) (h : touches g i) :
    VoronoiAdjacent D.center (D.boundary.owner (owner A s9 g)) (physicalSite A s9 i) := by
  apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover (face A s9 g) _ (owner_in A s9 g) (shell_in A s9 g i h)
  intro eq
  have inner := (originalBlock_subset A.root) (Finset.mem_inter.mp (A.rim.vertex_mem (Fin.cast s9.symm i))).1
  have onBoundary : physicalSite A s9 i∈unitBoundaryCells D.center :=
    eq ▸ D.boundary.owner_boundary _
  exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp inner onBoundary

theorem boundU : 17*workingUpper^2≤1 := by norm_num [workingUpper]

theorem edge_steps (cap : R≤workingUpper) (i : Shell) :
    first A s9 i+second A s9 i=turn A s9 i (finRotate 9 i) :=
  boundary_face_turn_add D.boundary D.normalizedCover D.rho_half
    (DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering (D.rho_lt.le.trans cap)) workingUpper_pos boundU
    (owner A s9 i) (face A s9 i) (owner_in A s9 i) _ _
    (shell_in A s9 _ _ (Or.inl rfl)) (shell_in A s9 _ _ (Or.inr rfl))

theorem signed_winding (cap : R≤workingUpper) (hm : D.m=26) (hb : D.B=16) :
    1≤∑ i, (first A s9 i+second A s9 i) := by
  obtain ⟨X⟩ := original_cycle D cap
  obtain ⟨e,corr⟩ := Ring.Residual.B16Ring.rim_equiv_labels D A hb cap hm X
  let E := e.trans (finCongr s9)
  have id (i : Fin X.cycle.length) : turn A s9 (E i) (finRotate 9 (E i))=
      DiskCovering.Geometry.Basic.SignedAngle.turn (DiskCovering.N26.Lower.Residual.ShellTurns.site X i) (DiskCovering.N26.Lower.Residual.ShellTurns.site X (finRotate _ i)) := by
    have a : Fin.cast s9.symm (E i)=e i := by simp [E]
    have b : Fin.cast s9.symm (finRotate 9 (E i))=finRotate A.rim.size (e i) := by
      calc
        _ = finRotate A.rim.size (Fin.cast s9.symm (E i)) := DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate s9.symm (E i)
        _ = _ := congrArg (finRotate A.rim.size) a
    simp only [turn,site,physicalSite,a,b,(corr i).1,(corr i).2.1,DiskCovering.N26.Lower.Residual.ShellTurns.site,atCap]
  have W := DiskCovering.N26.Lower.Residual.ShellTurns.winding X
  simp_rw [DiskCovering.N26.Lower.Residual.ShellTurns.adds] at W
  simp_rw [edge_steps A s9 cap]
  rw [←E.sum_comp (fun i => turn A s9 i (finRotate 9 i))]
  simp_rw [id]
  exact W

def pays (kind : BasicKind) (a x : ℝ) (k : Fin 8) : Prop :=
  let cert := match kind with
    | .F => Classification.SupportTangents.linesF k
    | .G => Classification.SupportTangents.linesG k
    | .D => Classification.SupportTangents.linesD k
    | .H => Classification.SupportTangents.linesH k
    | .C => Classification.SupportTangents.linesC k
  x+(cert.price:ℝ)*a≤(cert.intercept:ℝ)

theorem priced (kind : BasicKind) (a : ℝ) (ha : a∈physicalDomain workingUpper) (k : Fin 8) :
    pays kind a (basicCapacity kind workingUpper a) k := by
  have hr : (Classification.SupportTangents.r:ℝ)=workingUpper := by norm_num [Classification.SupportTangents.r,workingUpper]
  have h17 : 17*(Classification.SupportTangents.r:ℝ)^2≤1 := hr.symm ▸ boundU
  have hcap : maxArc (Classification.SupportTangents.r:ℝ)≤(Classification.SupportTangents.arcCap:ℝ) := hr.symm ▸ Classification.SupportTangents.max_arc_le
  have localBounds := Classification.SupportTangents.all_checked k
  have use (cert : Energy.SupportCapacity.TangentCertificate.Certificate) (h : Energy.SupportCapacity.TangentCertificate.check Classification.SupportTangents.r Classification.SupportTangents.arcCap cert=true) :
      basicCapacity cert.kind workingUpper a+(cert.price:ℝ)*a≤(cert.intercept:ℝ) := by
    have b := Energy.SupportCapacity.TangentCertificate.sound h h17 hcap (hr.symm ▸ ha)
    rw [hr] at b
    linarith only [b]
  cases kind <;> unfold pays <;> dsimp only
  · have h := use _ localBounds.1
    have eq : (Classification.SupportTangents.linesF k).kind=.F := by fin_cases k <;> rfl
    rwa [eq] at h
  · have h := use _ localBounds.2.2.1
    have eq : (Classification.SupportTangents.linesC k).kind=.C := by fin_cases k <;> rfl
    rwa [eq] at h
  · have h := use _ localBounds.2.1
    have eq : (Classification.SupportTangents.linesG k).kind=.G := by fin_cases k <;> rfl
    rwa [eq] at h
  · have h := use _ localBounds.2.2.2.1
    have eq : (Classification.SupportTangents.linesD k).kind=.D := by fin_cases k <;> rfl
    rwa [eq] at h
  · have h := use _ localBounds.2.2.2.2
    have eq : (Classification.SupportTangents.linesH k).kind=.H := by fin_cases k <;> rfl
    rwa [eq] at h

private theorem value {x y : Point} : |DiskCovering.Geometry.Basic.SignedAngle.turn x y|=viewShare x y := DiskCovering.Geometry.Basic.SignedAngle.abs_turn _ _

theorem half_bounds (cap : R≤workingUpper) (g : Shell) :
    |first A s9 g|≤F workingUpper (share A s9 g)/2 ∧
      |second A s9 g|≤F workingUpper (share A s9 g)/2 := by
  have half := boundary_face_half_F D.boundary D.normalizedCover D.rho_half
    (DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering (D.rho_lt.le.trans cap))
    workingUpper_pos boundU (owner A s9 g) (face A s9 g) (owner_in A s9 g)
  constructor
  · rw [first,value,viewShare,DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
    exact half _ (shell_in A s9 _ _ (Or.inl rfl))
  · exact (value.trans_le (half _ (shell_in A s9 _ _ (Or.inr rfl))))

/-- All five actual capacities are evaluated on the same two support faces.
The last equality fixes the principal-turn branch at both witnesses. -/
structure Rows (i j g h : Shell) : Prop where
  halves : |first A s9 g|≤F workingUpper (share A s9 g)/2 ∧ |second A s9 g|≤F workingUpper (share A s9 g)/2
  spoke : |turn A s9 i j|≤(H workingUpper (share A s9 g)+H workingUpper (share A s9 h))/2
  witnesses : |DiskCovering.Geometry.Basic.SignedAngle.turn (face A s9 g).witness (face A s9 h).witness|≤
    (Energy.SupportCapacity.C workingUpper (share A s9 g)+Energy.SupportCapacity.C workingUpper (share A s9 h))/2
  extendedArc : DiskCovering.Geometry.Basic.SignedAngle.turn (face A s9 g).witness (site A s9 i)+turn A s9 i j+
    DiskCovering.Geometry.Basic.SignedAngle.turn (site A s9 j) (face A s9 h).witness=
      DiskCovering.Geometry.Basic.SignedAngle.turn (face A s9 g).witness (face A s9 h).witness
  repeated : owner A s9 g=owner A s9 h →
    |turn A s9 i j|≤G workingUpper (share A s9 g) ∧
    |DiskCovering.Geometry.Basic.SignedAngle.turn (face A s9 g).witness (face A s9 h).witness|≤Energy.SupportCapacity.D workingUpper (share A s9 g)
  prices : ∀ t k,pays t (share A s9 g) (basicCapacity t workingUpper (share A s9 g)) k

theorem actual_rows (cap : R≤workingUpper) {i j g h : Shell} (ig : touches g i) (jh : touches h j)
    (adj : VoronoiAdjacent D.center (physicalSite A s9 i) (physicalSite A s9 j)) : Rows A s9 i j g h := by
  let cov := DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering (D.rho_lt.le.trans cap)
  have physical := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical D.boundary) D.normalizedCover D.rho_half cov (owner A s9 g)
  have lb := owner_in A s9 g
  have rb := owner_in A s9 h
  have ig' := shell_in A s9 _ _ ig
  have jh' := shell_in A s9 _ _ jh
  have half := boundary_face_half_F D.boundary D.normalizedCover D.rho_half cov workingUpper_pos boundU
    (owner A s9 g) (face A s9 g) lb
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,fun t k => priced t _ physical k⟩
  · rw [first,value,viewShare,DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
    exact half _ (shell_in A s9 _ _ (Or.inl rfl))
  · exact (value.trans_le (half _ (shell_in A s9 _ _ (Or.inr rfl))))
  · rw [turn,value]
    exact boundary_chord_basic_H D.boundary D.normalizedCover D.rho_half cov workingUpper_pos boundU
      _ _ _ _ (owner_adj A s9 _ _ ig) (owner_adj A s9 _ _ jh) adj
  · rw [value]
    exact boundary_witness_chord_C D.boundary D.normalizedCover D.rho_half cov workingUpper_pos boundU
      _ _ _ _ lb rb _ _ ig' jh' adj
  · exact boundary_witness_chord_turn D.boundary D.normalizedCover D.rho_half cov workingUpper_pos boundU
      _ _ _ _ lb rb _ _ ig' jh' adj
  · intro same
    constructor
    · rw [turn,value]
      apply boundary_neighbors_G D.boundary D.normalizedCover D.rho_half cov workingUpper_pos boundU
      · exact owner_adj A s9 _ _ ig
      · simpa only [same] using owner_adj A s9 _ _ jh
    · rw [value]
      apply boundary_cell_D D.boundary D.normalizedCover D.rho_half cov workingUpper_pos boundU
      · exact (face A s9 g).witness_mem D.normalizedCover.no_three_collinear _ lb
      · rw [same]
        exact (face A s9 h).witness_mem D.normalizedCover.no_three_collinear _ rb

theorem pocket_rows (cap : R≤workingUpper) (hm : D.m=26) (hb : D.B=16)
    (ten : (originalBlock A.root).card=10) (i n g h : Shell)
    (span : gap (neighborMask (actualFaces A s9)) i n.val=true)
    (left : touches g i) (right : touches h (walk i n.val)) :
    Rows A s9 i (walk i n.val) g h ∧ along A s9 i n.val=turn A s9 i (walk i n.val) := by
  have bounds : 2≤n.val ∧ n.val<9 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp span).1).1).1
  have unique : ∀ a b : Shell, 2≤b.val → a≠walk a b.val := by decide
  have edge := gap_edge (classified A s9 hm hb ten).1 span
  exact ⟨actual_rows A s9 cap left right (adjacent_of_code A s9 (unique i n bounds.1) edge),
    actual_turn A s9 hm hb ten cap i n span⟩

end
end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding
