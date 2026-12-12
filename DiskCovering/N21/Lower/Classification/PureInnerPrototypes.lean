module

public import DiskCovering.N21.Lower.Classification.InnerTopology
public import DiskCovering.N21.Lower.Classification.SevenShapes
public import DiskCovering.N21.Lower.Classification.OctagonSeparator

@[expose] public section

/-!
Actual pure inner polygons and the original finite certificate prototypes.

The finite input is the complete family of original III faces, pulled back
by one embedding of the supported cycle.  Its face count, edge incidences
and completeness are proved from the same strict covering.  The seven-site
case retains all five physical faces; the eight-site case supplies the one
real separator face selected by the original three source prototypes.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.CentralPatch.CentralPatchIncidence Geometry.CentralPatch.CentralPatchBoundary
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

/-- When the actual inner count equals the actual cycle length, the cycle
itself labels every inner site, with no extra or forgotten site. -/
def pureInnerLabeling {n : ℕ} (hk : C.cycle.length=n) (hI : D.I=n) :
    C.InnerLabeling n where
  label := ⟨fun i=>C.cycle.vertex ((finCongr hk).symm i),
    C.cycle.vertex_injective.comp (finCongr hk).symm.injective⟩
  image := by
    classical
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior _⟩
    · intro hv
      rw [←C.vertices_eq_interior (hI.trans hk.symm)] at hv
      obtain ⟨i,hi⟩ := (C.mem_vertices v).mp hv
      exact Finset.mem_image.mpr
        ⟨finCongr hk i,Finset.mem_univ _,by simpa using hi⟩
  ring := (finCongr hk).toEmbedding
  ring_val := fun _=>rfl
  ring_eq := by intro i; simp

namespace InnerLabeling

variable {C} {n : ℕ} (L : C.InnerLabeling n)

theorem actual_faces_image :
    L.faceFamily.image (fun T=>T.image L.label)=(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D).image Subtype.val := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨f,hf,hfe⟩ := L.face_of_mem hT
    exact Finset.mem_image.mpr ⟨f,hf,hfe⟩
  · intro hs
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_image.mpr
      ⟨L.code ⟨f,hf⟩,Finset.mem_image.mpr ⟨⟨f,hf⟩,Finset.mem_univ _,rfl⟩,?_⟩
    exact L.code_image ⟨f,hf⟩

theorem pair_faces_incidence (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    (i j : Fin n) (hij : L.graph i j=true) :
    (L.faceFamily.filter (fun T=>i∈T ∧ j∈T)).card=
      if (i.val<C.cycle.length ∧ j.val=(i.val+1)%C.cycle.length) ∨
        (j.val<C.cycle.length ∧ i.val=(j.val+1)%C.cycle.length) then 1 else 2 := by
  rw [L.pair_faces_count]
  have hadj := (L.graph_iff i j).mp hij
  obtain ⟨f,hif,hjf,hf⟩ := C.actual_inner_edge_has_face hR hB
    (L.label_inner i) (L.label_inner j) hadj
  have hne : (pairFaces D.center D.interiorSites (L.label i) (L.label j)).Nonempty :=
    ⟨f,mem_pairFaces.mpr ⟨(D.mem_IIIfaces_iff_subset f).mp hf,hif,hjf⟩⟩
  rw [pair_card D.normalizedCover hadj.1 hne,←D.III_boundary_eq_rim]
  conv_lhs => rw [C.inner_patch_complete hR hB]
  simp only [L.boundary_dir_iff]

private theorem cyclic_index_gate {n : ℕ} [NeZero n] (hn : n=7 ∨ n=8) :
    ∀ i j : Fin n,j=i+1 ↔ j.val=(i.val+1)%n := by
  rcases hn with rfl | rfl <;> intro i j <;>
    simp only [Fin.ext_iff,Fin.val_add,Fin.val_one]

theorem pure_boundary_incidence [NeZero n] (hn : n=7 ∨ n=8)
    (hk : C.cycle.length=n) (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) (i : Fin n) :
    (L.faceFamily.filter (fun T=>i∈T ∧ i+1∈T)).card=1 := by
  have hdir : i.val<C.cycle.length ∧ (i+1).val=(i.val+1)%C.cycle.length := by
    rw [hk]
    exact ⟨i.isLt,(cyclic_index_gate hn i (i+1)).mp rfl⟩
  have hmem := (L.boundary_dir_iff i (i+1)).mpr hdir
  have hadj : L.graph i (i+1)=true := (L.graph_iff _ _).mpr
    ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_actual_edge D) _ (C.cycle.edges_subset hmem))
  rw [L.pair_faces_incidence hR hB i (i+1) hadj,ite_eq_left (Or.inl hdir)]

theorem pure_internal_incidence [NeZero n] (hn : n=7 ∨ n=8)
    (hk : C.cycle.length=n) (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    (i j : Fin n) (hne : i≠j) (hforward : j≠i+1) (hbackward : i≠j+1) :
    (L.faceFamily.filter (fun T=>i∈T ∧ j∈T)).card=0 ∨
      (L.faceFamily.filter (fun T=>i∈T ∧ j∈T)).card=2 := by
  by_cases hg : L.graph i j=true
  · right
    rw [L.pair_faces_incidence hR hB i j hg]
    apply ite_eq_right
    rw [hk]
    rintro (⟨_,hij⟩ | ⟨_,hji⟩)
    · exact hforward ((cyclic_index_gate hn i j).mpr hij)
    · exact hbackward ((cyclic_index_gate hn j i).mpr hji)
  · left
    have hfalse : L.graph i j=false := by cases he : L.graph i j <;> simp_all
    exact L.pair_faces_zero hne hfalse

theorem seven_compatible (hk : C.cycle.length=7)
    (L : C.InnerLabeling 7) (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) : DiskCovering.N21.Lower.Classification.SevenShapes.Compatible L.faceFamily := by
  constructor
  · exact L.pure_boundary_incidence (Or.inl rfl) hk hR hB
  · exact L.pure_internal_incidence (Or.inl rfl) hk hR hB

theorem octagon_compatible (hk : C.cycle.length=8)
    (L : C.InnerLabeling 8) (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) : DiskCovering.N21.Lower.Classification.OctagonSeparator.Compatible L.faceFamily := by
  constructor
  · exact L.pure_boundary_incidence (Or.inr rfl) hk hR hB
  · intro i j hij
    exact L.pure_internal_incidence (Or.inr rfl) hk hR hB i j hij.1 hij.2.1 hij.2.2

end InnerLabeling

/-- One common dihedral relabeling sends the original five-face kernel to
the entire actual III family.  Every premise of the finite checker has
already been proved from the actual strict competitor. -/
theorem b14_actual_seven_kernel (hR : R≤(upperRadius : ℝ))
    (hB : D.B=14) (hk : C.cycle.length=7) :
    ∃ g : Fin 4,∃ offset : Fin 7,∃ reversed : Bool,
      (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D).image Subtype.val=
        (DiskCovering.N21.Lower.Classification.SevenShapes.originalKernel g).image (fun T=>T.image
          (fun i=>C.cycle.vertex ((finCongr hk).symm
            (DiskCovering.N21.Lower.Classification.SevenShapes.relabel offset reversed i)))) := by
  classical
  have hI := (C.b14_exact_counts hR hB).1
  let L := C.pureInnerLabeling hk hI
  have hB' : D.B=12 ∨ D.B=13 ∨ D.B=14 := Or.inr (Or.inr hB)
  have hfc : L.faceFamily.card=5 := by
    rw [L.faceFamily_card]
    have hh := C.actual_inner_face_count hR hB'
    omega
  have htri : ∀ T∈L.faceFamily,T.card=3 :=
    fun T hT=>((L.mem_faceFamily T).mp hT).1
  obtain ⟨g,offset,reversed,he⟩ := DiskCovering.N21.Lower.Classification.SevenShapes.classify_original
    L.faceFamily hfc htri (InnerLabeling.seven_compatible hk L hR hB')
  refine ⟨g,offset,reversed,?_⟩
  calc
    (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D).image Subtype.val =
        L.faceFamily.image (fun T=>T.image L.label) := L.actual_faces_image.symm
    _ = (DiskCovering.N21.Lower.Classification.SevenShapes.relabelFamily (DiskCovering.N21.Lower.Classification.SevenShapes.originalKernel g) offset reversed).image
        (fun T=>T.image L.label) :=
      congrArg (fun faces : Finset (Finset (Fin 7))=>
        faces.image (fun T=>T.image L.label)) he
    _ = _ := by
      rw [DiskCovering.N21.Lower.Classification.SevenShapes.relabelFamily,Finset.image_image]
      apply Finset.image_congr
      intro T _
      exact Finset.image_image

/-- Each original seven-kernel triangle obtains its actual common witness
through one and the same relabeling of the physical cycle. -/
theorem b14_actual_seven_source_faces (hR : R≤(upperRadius : ℝ))
    (hB : D.B=14) (hk : C.cycle.length=7) :
    ∃ g : Fin 4,∃ offset : Fin 7,∃ reversed : Bool,
      ∀ f : Fin 5,∃ F : D.Face,F∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) ∧
        F.val=Finset.univ.image (fun h : Fin 3=>
          C.cycle.vertex ((finCongr hk).symm (DiskCovering.N21.Lower.Classification.SevenShapes.relabel offset reversed
            (Residual.B14K7Data.innerVertex g f.val h.val)))) := by
  classical
  obtain ⟨g,offset,reversed,he⟩ := C.b14_actual_seven_kernel hR hB hk
  refine ⟨g,offset,reversed,?_⟩
  intro f
  let T : Finset (Fin 7) := Finset.univ.image
    (fun h : Fin 3=>Residual.B14K7Data.innerVertex g f.val h.val)
  have hT : T∈DiskCovering.N21.Lower.Classification.SevenShapes.originalKernel g :=
    Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩
  have hs : T.image (fun i=>C.cycle.vertex ((finCongr hk).symm
      (DiskCovering.N21.Lower.Classification.SevenShapes.relabel offset reversed i)))∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D).image Subtype.val := by
    rw [he]
    exact Finset.mem_image.mpr ⟨T,hT,rfl⟩
  obtain ⟨F,hF,hval⟩ := Finset.mem_image.mp hs
  exact ⟨F,hF,by simpa only [T,Finset.image_image,Function.comp_def] using hval⟩

/-- In the eight-site pure inner case an original separator face is an
actual member of the same covering's face family. -/
theorem b13_actual_octagon_separator (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13) (hk : C.cycle.length=8) :
    ∃ g : Fin 3,∃ offset : Fin 8,∃ reversed : Bool,
      ∃ F : D.Face,F∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) ∧
        F.val=(DiskCovering.N21.Lower.Classification.OctagonSeparator.originalSeed g).image (fun i=>
          C.cycle.vertex ((finCongr hk).symm (DiskCovering.N21.Lower.Classification.OctagonSeparator.relabel offset reversed i))) := by
  classical
  have hI := (C.b13_exact_counts hR hB).1
  let L := C.pureInnerLabeling hk hI
  have hB' : D.B=12 ∨ D.B=13 ∨ D.B=14 := Or.inr (Or.inl hB)
  have hfc : L.faceFamily.card=6 := by
    rw [L.faceFamily_card]
    have hh := C.actual_inner_face_count hR hB'
    omega
  have htri : ∀ T∈L.faceFamily,T.card=3 :=
    fun T hT=>((L.mem_faceFamily T).mp hT).1
  obtain ⟨g,offset,reversed,hsep⟩ := DiskCovering.N21.Lower.Classification.OctagonSeparator.classify_original
    L.faceFamily hfc htri (InnerLabeling.octagon_compatible hk L hR hB')
  obtain ⟨F,hF,hval⟩ := L.face_of_mem hsep
  refine ⟨g,offset,reversed,F,hF,?_⟩
  rw [hval,Finset.image_image]
  rfl

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N21.Lower.Classification
