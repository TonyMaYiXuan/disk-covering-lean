module

public import DiskCovering.N23.Lower.Residual.B14InverseSplit
public import DiskCovering.N23.Lower.Residual.B14UniformSources
public import DiskCovering.N23.Lower.Residual.B14ActualAnnulus

@[expose] public section

/-! Actual consumption of all thirty original full uniform B14 area
certificates.  The central disk is obtained by deep-edge contraction and
inverse splitting; the annulus and the circle chart retain the same
original cover labels.  A dihedral action on the central disk is extended
to the fourteen original owners before any certificate is consumed. -/
namespace DiskCovering.N23.Lower.Residual.B14ActualUniform
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue DiskCovering.N23.Lower.Residual.B14UniformSources
open scoped Classical
noncomputable section

structure Data (D : StrictVoronoiCover) where
  annulus : DiskCovering.N23.Lower.Residual.B14ActualAnnulus.Data D
  core : DiskCovering.N23.Lower.Residual.B14DoubleCore.Data D
  uniform : ∀ i,annulus.fan i=2

namespace Data
variable {D : StrictVoronoiCover} (P : Data D)

theorem fan_eq : P.annulus.fan=uniformFan := funext P.uniform

def baseLabel (v : ℕ) : Fin D.m :=
  if v<21 then P.annulus.label v else if v=21 then P.core.x else P.core.y

theorem baseLabel_annulus {v : ℕ} (hv : v<21) :
    P.baseLabel v=P.annulus.label v := by simp only [baseLabel,ite_eq_left hv]

theorem baseLabel_central (i : Fin 9) :
    P.baseLabel (14+i.val)=P.core.vertex i := by
  fin_cases i <;>
    simp [baseLabel,B14ActualAnnulus.Data.label,B14DoubleCore.Data.vertex,
      B14ActualAnnulus.Data.rimIndex,B14DoubleCore.Data.rimIndex]

def sourceLabel (a : Symmetry) (swap : Bool) (v : ℕ) : Fin D.m :=
  P.baseLabel (DiskCovering.N23.Lower.Residual.B14UniformSources.label a swap v)

theorem sourceLabel_central (a : Symmetry) (swap : Bool) (i : Fin 9) :
    P.sourceLabel a swap (14+i.val)=
      P.core.vertex (DiskCovering.N23.Lower.Residual.B14CentralCatalogue.label a.shift a.reversed swap i) := by
  rw [sourceLabel,DiskCovering.N23.Lower.Residual.B14UniformSources.label_central,P.baseLabel_central]

theorem sourceLabel_owner (a : Symmetry) (swap : Bool) (i : Fin 14) :
    P.sourceLabel a swap i.val=
      D.framedOwner (P.annulus.frame a) (Fin.cast P.annulus.boundary.symm i) := by
  rw [sourceLabel,DiskCovering.N23.Lower.Residual.B14UniformSources.label_outer a swap i.isLt,←P.fan_eq]
  have hh : a.label P.annulus.fan i.val<21 := by
    rw [B14AnnulusCatalogue.Symmetry.label,dite_eq_left i.isLt]
    have h14 : outerMap (a.boundaryShift P.annulus.fan) a.reversed i.val<14 := by
      unfold outerMap
      split_ifs <;> exact Nat.mod_lt _ (by decide)
    omega
  rw [P.baseLabel_annulus hh,P.annulus.label_source_owner]

variable {q : DiskCovering.N23.Lower.Residual.B14CentralCatalogue.Diagram} {s : Source} {a : Symmetry} {swap : Bool}
  (M : DiskCovering.N23.Lower.Residual.B14UniformSources.Matching q s)
  (hq : DiskCovering.N23.Lower.Residual.B14CentralCatalogue.relabel a.shift a.reversed swap q=P.core.originalDisk)

include M hq in
/-- Every source face is an original face.  The central equality is a
theorem of the actual contraction, and the annulus transport is a small
literal face identity independent of all numerical certificates. -/
theorem face_exists (t : Face) (ht : t∈s.faces) :
    ∃ f : D.Face,f.val=(vertices t).image (P.sourceLabel a swap) := by
  rcases (M.face t ht).2.2.2 with ⟨r,hr,he⟩ | ⟨u,hu,he⟩
  · obtain ⟨r',hr',hmap⟩:=DiskCovering.N23.Lower.Residual.B14UniformSources.role_transport a swap hr
    have hv : r'.Valid P.annulus.fan := by
      rw [P.fan_eq]
      exact role_valid_of_mem hr'
    refine ⟨P.annulus.roleFace r' hv,?_⟩
    have htransport : (vertices t).image (P.sourceLabel a swap)=
        (vertices (r'.face uniformFan)).image P.baseLabel := by
      change (vertices t).image (P.baseLabel ∘ DiskCovering.N23.Lower.Residual.B14UniformSources.label a swap)=_
      rw [←Finset.image_image,he,hmap]
    rw [htransport,P.annulus.role_vertices,P.fan_eq]
    apply Finset.image_congr
    intro v hv
    exact (P.baseLabel_annulus (DiskCovering.N23.Lower.Residual.B14UniformSources.role_bound r' hr' v hv)).symm
  · let u' := u.image (DiskCovering.N23.Lower.Residual.B14CentralCatalogue.label a.shift a.reversed swap)
    have hu' : u'∈P.core.originalDisk := by
      rw [←hq]
      exact Finset.mem_image.mpr ⟨u,hu,rfl⟩
    obtain ⟨z,hz,hzval⟩:=Finset.mem_image.mp hu'
    obtain ⟨f,hf⟩:=(P.core.mem_slots z).mp hz
    have hactual : u'.image P.core.vertex=f.val.val := by
      rw [←hzval,←hf,P.core.slot_image]
    have htransport : (vertices t).image (P.sourceLabel a swap)=u'.image P.core.vertex := by
      rw [he,centralVertices,Finset.image_image]
      change u.image (fun v=>P.sourceLabel a swap (14+v.val))=
        (u.image (DiskCovering.N23.Lower.Residual.B14CentralCatalogue.label a.shift a.reversed swap)).image P.core.vertex
      rw [Finset.image_image]
      apply Finset.image_congr
      intro v _
      exact P.sourceLabel_central a swap v
    exact ⟨f.val,hactual.symm.trans htransport.symm⟩

def sourceCenter (i : Fin s.centers) : Fin D.m := P.sourceLabel a swap i.val

def sourceFace (k : Fin s.faces.length) : D.Face :=
  Classical.choose (P.face_exists M hq s.faces[k] (List.getElem_mem k.isLt))

theorem sourceFace_vertices (k : Fin s.faces.length) :
    (P.sourceFace M hq k).val=(vertices s.faces[k]).image (P.sourceLabel a swap) :=
  Classical.choose_spec (P.face_exists M hq s.faces[k] (List.getElem_mem k.isLt))

theorem source_owner_label (i : Fin s.boundary) :
    P.sourceCenter (s:=s) (a:=a) (swap:=swap)
      ⟨i.val,by have hi:=i.isLt;simp only [M.boundary] at hi;rw [M.centers];omega⟩=
      D.framedOwner (P.annulus.frame a)
        (Fin.cast (M.boundary.trans P.annulus.boundary.symm) i) := by
  let j : Fin 14:=Fin.cast M.boundary i
  simpa only [sourceCenter,j,Fin.val_cast,Fin.cast_cast] using! P.sourceLabel_owner a swap j

theorem source_face_vertices (k : Fin s.faces.length) (v : ℕ)
    (hv : v∈[s.faces[k].1,s.faces[k].2.1,s.faces[k].2.2]) :
    ∃ hvlt : v<s.centers,
      P.sourceCenter (a:=a) (swap:=swap) ⟨v,hvlt⟩∈(P.sourceFace M hq k).val := by
  have hh:=M.face s.faces[k] (List.getElem_mem k.isLt)
  have hvlt : v<s.centers := by
    rw [M.centers]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2.1
  refine ⟨hvlt,?_⟩
  rw [P.sourceFace_vertices M hq]
  refine Finset.mem_image.mpr ⟨v,?_,rfl⟩
  simpa only [vertices,Finset.mem_insert,Finset.mem_singleton,
    List.mem_cons,List.not_mem_nil,or_false] using hv

def sourceBinding : DiskCovering.N23.Lower.Candidate.PhysicalSourceBinding D s where
  boundary_eq:=M.boundary.trans P.annulus.boundary.symm
  boundary_le_centers:=by rw [M.boundary,M.centers];omega
  frame:=P.annulus.frame a
  centerLabel:=P.sourceCenter (a:=a) (swap:=swap)
  owner_label:=P.source_owner_label M
  faceLabel:=P.sourceFace M hq
  face_vertices:=P.source_face_vertices M hq

include P in
theorem excludes : False := by
  obtain ⟨q₀,hq₀,shift,rev,sw,hcore⟩:=P.core.original_representative
  let a₀ : Symmetry:=⟨shift,rev⟩
  obtain ⟨s₀,hs₀,M₀⟩:=DiskCovering.N23.Lower.Residual.B14UniformSources.matched q₀ hq₀
  obtain ⟨record,hcheck,hsource⟩:=DiskCovering.N23.Lower.Residual.Directory.all_sources_certified s₀ hs₀
  apply DiskCovering.N23.Lower.Residual.excludes record hcheck D.radius_nonneg D.rho_lt.le
  rw [hsource]
  exact (P.sourceBinding (a:=a₀) (swap:=sw) M₀ hcore).geometry

end Data

end
end DiskCovering.N23.Lower.Residual.B14ActualUniform

namespace DiskCovering.N23.Lower.Residual.B14ActualAnnulus.Data
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue
open scoped Classical
noncomputable section
variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.B14ActualAnnulus.Data D)

/-- All thirty uniform full-central rows have now been consumed on the
actual cover.  The fourteen original unsafe nonuniform DBM words remain
explicit; none is converted to an exclusion merely by being listed. -/
theorem nonuniform_remaining (hz : D.centralDeep.card=2) :
    (selectSymmetry P.fan).word P.fan∈unclosedWords := by
  rcases P.remaining_word with hu | h
  · have hs : D.centralShell.card=7:=D.centralBoundary_size.symm.trans P.rim
    obtain ⟨C⟩:=DiskCovering.N23.Lower.Residual.B14DoubleCore.data_exists D P.boundary hs hz
    exact (B14ActualUniform.Data.excludes (⟨P,C,hu⟩ : DiskCovering.N23.Lower.Residual.B14ActualUniform.Data D)).elim
  · exact h

end
end DiskCovering.N23.Lower.Residual.B14ActualAnnulus.Data
