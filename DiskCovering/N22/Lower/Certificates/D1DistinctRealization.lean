module

public import DiskCovering.N22.Lower.Certificates.D1DistinctNetwork
public import DiskCovering.N22.Lower.Certificates.BoundaryPinTransport
meta import DiskCovering.N22.Lower.Certificates.D1DistinctNetwork
meta import DiskCovering.N22.Lower.Certificates.BoundaryPinTransport

@[expose] public section

/-! A real D1 annulus with eight distinct supports, zero/one omitted-owner
gaps and one real inner ear contains one of the nine retained networks.
Only original faces and endpoints are used by the realization. -/

namespace DiskCovering.N22.Lower.Certificates.D1DistinctNetwork

open scoped BigOperators
open DiskCovering.N22.Lower.Certificates.ActualNetworkTransport DiskCovering.N22.Lower.Certificates.ArcCertificateTransport DiskCovering.N22.Lower.Certificates.CombinatorialCoverage
open DiskCovering.N22.Lower.Classification Geometry.UnitDiskVoronoi
noncomputable section

structure Physical (D : StrictVoronoiCover) where
  boundary_count : D.B=13
  inner : Fin 8 → Fin D.m
  gap : Fin 8 → Fin 2
  gap_sum : (∑ i,(gap i).val)=5
  base : Fin 13
  supportFace : Fin 8 → D.Face
  support_eq : ∀ i,(supportFace i).val=
    {D.boundary.owner (Fin.cast boundary_count.symm (owner base gap i)),
      inner i,inner (next8 i)}
  ear : Fin 8
  earFace : D.Face
  ear_eq : earFace.val={inner (previous8 ear),inner ear,inner (next8 ear)}
  zeroFace : ∀ i,gap i=0 → D.Face
  zero_eq : ∀ i h,(zeroFace i h).val=
    {inner i,D.boundary.owner (Fin.cast boundary_count.symm (owner base gap (previous8 i))),
      D.boundary.owner (Fin.cast boundary_count.symm (owner base gap i))}

namespace Physical

variable {D : StrictVoronoiCover} (E : Physical D)

def eval : SiteLabel → Fin D.m
  | .inner i => E.inner i
  | .outer o => D.boundary.owner (Fin.cast E.boundary_count.symm o)

def faceOf : FaceSource → D.Face
  | .support i => E.supportFace i
  | .ear => E.earFace
  | .zeroFan i => if h:E.gap i=0 then E.zeroFace i h else E.supportFace 0

theorem faceOf_nodes (s : FaceSource) (h : faceAvailable E.gap s) :
    (E.faceOf s).val=(faceNodes E.base E.gap E.ear s).image E.eval := by
  cases s with
  | support i =>
      simpa [faceOf,faceNodes,eval] using E.support_eq i
  | ear =>
      simpa [faceOf,faceNodes,eval,Finset.insert_comm] using E.ear_eq
  | zeroFan i =>
      change E.gap i=0 at h
      simpa [faceOf,h,faceNodes,eval] using E.zero_eq i h

def actualData (row : Fin 9) (offset : Fin 8) (reverse : Bool)
    (hzero : selectedZeros row offset reverse E.gap)
    (hear : action8 offset reverse (d1Ear row)=E.ear) :
    ActualData D (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)) where
  site := fun i => E.eval (site row E.base E.gap offset reverse i)
  face := fun f => E.faceOf (source row offset reverse f)
  pin := fun i => Fin.cast (congrArg Nat.succ E.boundary_count.symm)
    (pin row E.base E.gap offset reverse i)
  face_mem := by
    intro f j
    have hg := good_of_selected row E.base E.gap offset reverse E.gap_sum hzero
    rw [E.faceOf_nodes _ (hg.2.1 f)]
    apply Finset.mem_image.mpr
    refine ⟨site row E.base E.gap offset reverse
      ((DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).face.face f j),?_,rfl⟩
    rw [← hear]
    exact hg.2.2.1 f j
  endpoint := by
    intro e
    have hg := (good_of_selected row E.base E.gap offset reverse E.gap_sum hzero).2.2.2 e
    cases hs : site row E.base E.gap offset reverse
        ((DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).face.boundary e).2 with
    | inner i => simp [hs,endpointGood] at hg
    | outer o =>
        simp only [eval]
        apply DiskCovering.N22.Lower.Certificates.BoundaryPinTransport.endpoint_of_residue
        simpa only [hs,endpointGood,Fin.val_cast,E.boundary_count] using hg

theorem actualData_layout (row : Fin 9) (offset : Fin 8) (reverse : Bool)
    (hzero : selectedZeros row offset reverse E.gap)
    (hear : action8 offset reverse (d1Ear row)=E.ear) :
    incidenceCheck (E.actualData row offset reverse hzero hear)
      (DiskCovering.N22.Lower.Certificates.ArcSelections.get (.d1Distinct row))
      (castLayout E.boundary_count.symm (layout row E.base E.gap offset reverse))=true := by
  change DiskCovering.N22.Lower.Certificates.ArcCertificateTransport.layoutCheck
    (fun i => Fin.cast (congrArg Nat.succ E.boundary_count.symm)
      (pin row E.base E.gap offset reverse i))
    (DiskCovering.N22.Lower.Certificates.ArcSelections.get (.d1Distinct row))
    (castLayout E.boundary_count.symm (layout row E.base E.gap offset reverse))=true
  rw [layoutCheck_cast]
  exact (good_of_selected row E.base E.gap offset reverse E.gap_sum hzero).1

theorem three_zero_gaps :
    (Finset.univ.filter (fun i => E.gap i=0)).card=3 := by
  have h : ∀ gap : Fin 8 → Fin 2,(∑ i,(gap i).val)=5 →
      (Finset.univ.filter (fun i => gap i=0)).card=3 := by native_decide
  exact h E.gap E.gap_sum

/-- The whole K=8 D1 family is excluded once its true annular faces and
one true inner ear have been derived. No energy-domain input remains. -/
theorem excludes (E : Physical D) : False := by
  obtain ⟨row,offset,reverse,hear,hzeros⟩ := d1_distinct_complete
    (Finset.univ.filter (fun i => E.gap i=0)) E.ear
    (by rw [E.three_zero_gaps])
  have hz : selectedZeros row offset reverse E.gap := by
    intro i hi
    exact (Finset.mem_filter.mp (hzeros i hi)).2
  exact DiskCovering.N22.Lower.Certificates.ArcSelections.d1Distinct_excludes row (E.actualData row offset reverse hz hear)
    (castLayout E.boundary_count.symm (layout row E.base E.gap offset reverse))
    (E.actualData_layout row offset reverse hz hear)

end Physical
end
end DiskCovering.N22.Lower.Certificates.D1DistinctNetwork
