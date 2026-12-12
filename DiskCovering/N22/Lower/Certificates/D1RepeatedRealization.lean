module

public import DiskCovering.N22.Lower.Certificates.D1RepeatedNetwork
public import DiskCovering.N22.Lower.Certificates.BoundaryPinTransport

@[expose] public section

/-! Realization of all five D1 repeated-owner ear interfaces using the
same physical repeated owner, its seven distinct original responsibility
arcs, and their complete six-owner omitted resource. -/

namespace DiskCovering.N22.Lower.Certificates.D1RepeatedNetwork

open scoped BigOperators
open DiskCovering.N22.Lower.Certificates.ActualNetworkTransport DiskCovering.N22.Lower.Certificates.ArcCertificateTransport DiskCovering.N22.Lower.Certificates.CombinatorialCoverage
open DiskCovering.N22.Lower.Classification Geometry.UnitDiskVoronoi DiskCovering.N22.Lower.Certificates.D1DistinctNetwork
noncomputable section

structure Physical (D : StrictVoronoiCover) where
  boundary_count : D.B=13
  inner : Fin 8 → Fin D.m
  gap : Fin 7 → Fin 2
  gap_sum : (∑ i,(gap i).val)=6
  base : Fin 13
  supportFace : Fin 8 → D.Face
  support_eq : ∀ i,(supportFace i).val=
    {D.boundary.owner (Fin.cast boundary_count.symm (owner7 base gap (edgeOwnerIndex i))),
      inner i,inner (next8 i)}
  ear : Fin 8
  earFace : D.Face
  ear_eq : earFace.val={inner (previous8 ear),inner ear,inner (next8 ear)}

namespace Physical

variable {D : StrictVoronoiCover} (E : Physical D)

def eval : SiteLabel → Fin D.m
  | .inner i => E.inner i
  | .outer o => D.boundary.owner (Fin.cast E.boundary_count.symm o)

def faceOf : FaceSource → D.Face
  | .support i => E.supportFace i
  | .ear => E.earFace
  | .zeroFan _ => E.earFace

theorem faceOf_nodes (s : FaceSource) (hs : ∀ i,s≠.zeroFan i) :
    (E.faceOf s).val=(faceNodes E.base E.gap E.ear s).image E.eval := by
  cases s with
  | support i => simpa [faceOf,faceNodes,eval] using E.support_eq i
  | ear => simpa [faceOf,faceNodes,eval,Finset.insert_comm] using E.ear_eq
  | zeroFan i => exact False.elim (hs i rfl)

theorem source_not_zero (row : Fin 5) (reverse : Bool)
    (f : Fin (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).faces) (i : Fin 8) :
    source row reverse f≠.zeroFan i := by
  unfold source
  split <;> simp

def actualData (row : Fin 5) (reverse : Bool)
    (hear : action8 0 reverse (repeatedEar row)=E.ear) :
    ActualData D (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)) where
  site := fun i => E.eval (site row E.base E.gap reverse i)
  face := fun f => E.faceOf (source row reverse f)
  pin := fun i => Fin.cast (congrArg Nat.succ E.boundary_count.symm)
    (pin row E.base E.gap reverse i)
  face_mem := by
    intro f j
    rw [E.faceOf_nodes _ (source_not_zero row reverse f)]
    apply Finset.mem_image.mpr
    refine ⟨site row E.base E.gap reverse
      ((DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).face.face f j),?_,rfl⟩
    rw [← hear]
    exact (good_of_sum row E.base E.gap reverse E.gap_sum).2.1 f j
  endpoint := by
    intro e
    have hg := (good_of_sum row E.base E.gap reverse E.gap_sum).2.2 e
    cases hs : site row E.base E.gap reverse
        ((DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).face.boundary e).2 with
    | inner i => simp [hs,endpointGood] at hg
    | outer o =>
        simp only [eval]
        apply DiskCovering.N22.Lower.Certificates.BoundaryPinTransport.endpoint_of_residue
        simpa only [hs,endpointGood,Fin.val_cast,E.boundary_count] using hg

theorem actualData_layout (row : Fin 5) (reverse : Bool)
    (hear : action8 0 reverse (repeatedEar row)=E.ear) :
    incidenceCheck (E.actualData row reverse hear) (DiskCovering.N22.Lower.Certificates.ArcSelections.get (.d1Repeated row))
      (castLayout E.boundary_count.symm (layout row E.base E.gap reverse))=true := by
  change DiskCovering.N22.Lower.Certificates.ArcCertificateTransport.layoutCheck
    (fun i => Fin.cast (congrArg Nat.succ E.boundary_count.symm)
      (pin row E.base E.gap reverse i))
    (DiskCovering.N22.Lower.Certificates.ArcSelections.get (.d1Repeated row))
    (castLayout E.boundary_count.symm (layout row E.base E.gap reverse))=true
  rw [layoutCheck_cast]
  exact (good_of_sum row E.base E.gap reverse E.gap_sum).1

theorem excludes (E : Physical D) : False := by
  obtain ⟨row,reverse,hear⟩ := d1_repeated_complete E.ear
  exact DiskCovering.N22.Lower.Certificates.ArcSelections.d1Repeated_excludes row (E.actualData row reverse hear)
    (castLayout E.boundary_count.symm (layout row E.base E.gap reverse))
    (E.actualData_layout row reverse hear)

end Physical
end
end DiskCovering.N22.Lower.Certificates.D1RepeatedNetwork
