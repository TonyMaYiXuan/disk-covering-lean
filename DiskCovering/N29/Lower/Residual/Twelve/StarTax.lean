module

public import DiskCovering.N29.Lower.Residual.Twelve.IrregularRealAll
public import DiskCovering.N29.Lower.Classification.OriginalSmallStar

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.StarTax
open Bridge.Receiver.BridgeLeaf (Slot ownerAt rim17 rimTriple supportTri)
open DiskCovering.N29.Lower.Residual.Receiver (deep shellDegree)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen Classification.OriginalArea Classification.OriginalScaled Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9}

def incident (F : FaceSet n) (z : Fin n) := F.filter (fun f => z∈f)

/-- Interior links remain cyclic on the fixed original face labels. In
particular the count of incident triangles of a weak-limit disk equals
its true (selected-triangulation) degree. -/
theorem cardinal (A : PhysicalDiagram d mark r) (z : Fin n) (no : z∉positiveOwners d) :
    (incident A.labels.1 z).card=DiskCovering.N29.Lower.Residual.Receiver.shellDegree A.labels z := by
  obtain ⟨_,_,_,e,C,H,hr,F,_⟩ := A.incidences.recurs 1 zero_lt_one
  let E : IncidentFace e z≃↥(incident A.labels.1 z) := {
    toFun := fun f => ⟨f.val.val,Finset.mem_filter.mpr ⟨F ▸ f.val.property,f.property⟩⟩
    invFun := fun f => ⟨⟨f.val,F.symm ▸ (Finset.mem_filter.mp f.property).1⟩,(Finset.mem_filter.mp f.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have count := Fintype.card_congr E
  rw [Fintype.card_coe,incident_card_eq_neighbor_card H.normalized (by simpa only [H.boundary_labels] using no)] at count
  rw [←count]
  unfold DiskCovering.N29.Lower.Residual.Receiver.shellDegree
  apply congrArg Finset.card
  ext i
  simp only [Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors,Finset.mem_filter,Finset.mem_univ,true_and]
  have eq : VoronoiAdjacent e z i ↔ ({z,i}:Finset (Fin n))∈diskEdges A.labels.1 := by
    rw [←F,normalized_edges C H.normalized hr]
    exact (pair_mem_voronoiEdges_iff _ z i).symm
  rw [eq]
  constructor
  · intro hit
    refine ⟨?_,hit⟩
    intro same
    subst i
    exact not_self A.labels.1 z (mem_neighbors.mpr hit)
  · exact And.right

/-- Subtract the same 27/100 radius-squared loss in any actual face union
that contains the complete interior low-degree star. -/
theorem contained (M : CappedMinimum 29 n r d) (T : Orientation A.labels)
    (positive : ∀ f,0<tripleArea d (T.val f)) (z : Fin n) (no : z∉positiveOwners d)
    (deg : DiskCovering.N29.Lower.Residual.Receiver.shellDegree A.labels z≤5) (F : FaceSet n) (allowed : F⊆A.labels.1)
    (full : incident A.labels.1 z⊆F) :
    (∑ f∈F,raw T d f)≤((F.card:ℝ)*(faceCap:ℝ)-27/100)*r^2 := by
  have same := (cardinal A z no).symm.trans (B18.Classification.Eighteen.Chord.original_degree A no).2
  exact Classification.SmallStar.contained M T positive z no (same ▸ deg) F allowed full

private theorem lies_in_block (Y : Worded A Q hb P hs) {z : Fin n} (deep : z∈Q \ Finset.univ.image P.vertices)
    (no : z∉positiveOwners d) : incident A.labels.1 z⊆onBlock A.labels.1 Q := by
  have sh (i : Fin P.size) : z≠P.vertices i :=
    fun eq => (Finset.mem_sdiff.mp deep).2 (eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have ow (i : Slot) : z≠ownerAt A hb i := fun eq => no (eq ▸ ((rim17 A hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  intro f hf
  obtain ⟨face,mem⟩ := Finset.mem_filter.mp hf
  rcases (Y.exterior.allFaces f).mp face with yes|⟨j,rfl⟩|⟨i,rfl⟩
  · exact yes
  · have notO : z≠P.supporter j := fun eq => no (eq ▸ P.genuine_owner j)
    simp [supportTri,sh,notO] at mem
  · have notS : z≠Y.exterior.w i := fun eq => (Finset.mem_sdiff.mp deep).2 (eq ▸ Y.exterior.shell i)
    simp [rimTriple,notS,ow] at mem

def Budget (_Y : Worded A Q hb P hs) : Prop :=
  ∃ T : Orientation A.labels,(∀ f,0<tripleArea d (T.val f)) ∧
    ∀ F : FaceSet n,onBlock A.labels.1 Q⊆F → F⊆A.labels.1 →
      (∑ f∈F,raw T d f)≤((F.card:ℝ)*(faceCap:ℝ)-27/100)*r^2

theorem original (Y : Worded A Q hb P hs) (M : CappedMinimum 29 n r d) (dis : Disjoint Q (positiveOwners d))
    (low : ∃ z∈Q \ Finset.univ.image P.vertices,DiskCovering.N29.Lower.Residual.Receiver.shellDegree A.labels z≤5) : Budget Y := by
  obtain ⟨z,deep,deg⟩ := low
  have no : z∉positiveOwners d := Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp deep).1
  obtain ⟨T,pos⟩ := A.incidences.recurs.original_orientation M
  exact ⟨T,pos,fun F inside allowed => contained M T pos z no deg F allowed ((lies_in_block Y deep no).trans inside)⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.StarTax
