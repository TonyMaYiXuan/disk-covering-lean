module

public import DiskCovering.N28.Lower.B17.OneEar.Routes
meta import DiskCovering.N28.Lower.B17.OneEar.Routes

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Core
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open K10.TenChart K10.TenBodies K10.TenOrientation DiskCovering.N28.Lower.B17.OneEar.Core.Routes
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.AnnularReading
open B16.LowDegree.DeepPayment (outerArea)
open Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open scoped Classical BigOperators

private def group (j : Fin 20):=(K10.TenBodies.Original.bodies.extract (4*j.val) (4*j.val+4)).toList
private theorem splitBodies : (List.ofFn group).flatten=K10.TenBodies.Original.bodies.toList:=by native_decide
private theorem validated (j : Fin 20):(group j).all cover=true:=by revert j; native_decide
theorem supports {b : Body} (h:b∈K10.TenBodies.Original.bodies.toList):cover b=true:=by
  rw [←splitBodies] at h
  obtain ⟨l,hl,hb⟩:=List.mem_flatten.mp h
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hl
  exact List.all_eq_true.mp (validated j) _ hb

noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
theorem double (h17 : C.count=17) (h10 : A.rim.size=10) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (degree : 4≤(neighbors d A.root.val).card ∧ (neighbors d A.root.val).card≤8)
    (paid : (20*Geometry.UnitDiskVoronoi.VoronoiStarArea.A-493/1000)*upperRadius^2<outerArea A+∑i,area (A.rim.outsideFace i)):False:=by
  obtain ⟨M⟩:=actual h17 h10 hu hn degree
  obtain ⟨f⟩:=K10.TenCarrier.actual A h17 h10 hu hn hp
  obtain ⟨F⟩:=lift_origin M f
  have q:qualifies 0 ∅:=Or.inl ⟨rfl,rfl⟩
  let hit:=applicable M F (by decide : 0<11) q (supports M.inventory)
  exact reject_at M F hn (fun j hj=>False.elim (Finset.notMem_empty j hj)) hit
    (by
      have eq : Routes.cap 0 false = (493/1000 : ℚ) := rfl
      rw [eq, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
      exact paid) (by intro h;exact False.elim (h rfl))

theorem single (h17 : C.count=17) (h10 : A.rim.size=10) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (one : Fintype.card (OwnerFace d)=1) :
    ∃M : Model A, ¬ ∃J : Marks,qualifies (count M) J ∧ count M≠0 ∧ Equal M J :=by
  obtain ⟨Q,D⟩:=K10.TenCarrier.saturated A h17 h10
  obtain ⟨E⟩:=Fintype.card_pos_iff.mp (show 0<Fintype.card (OwnerFace d) by omega)
  obtain ⟨T⟩:=Classification.OuterEar.original_reading A (Or.inl h17) Q E one
  have deg:=degree T h17 one hn hp (z:=A.root.val) (by rw [D];simp)
  obtain ⟨M⟩:=actual h17 h10 hu hn deg
  obtain ⟨f⟩:=K10.TenCarrier.actual A h17 h10 hu hn hp
  obtain ⟨F⟩:=lift_origin M f
  refine ⟨M,?_⟩
  rintro ⟨J,q,nz,join⟩
  have n:count M≤10:=by
    have h:=Finset.card_image_le (s:=(Finset.univ : Finset (Fin 10))) (f:=fun i=>A.supportOwner (M.S.edge i))
    simpa [count] using h
  have hit:=applicable M F (by omega) q (supports M.inventory)
  apply reject_at M F hn join hit
  · have eq : Routes.cap (count M) false = (36/25 : ℚ) := by simp [Routes.cap, nz]
    rw [eq, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
    exact twenty T h17 one hn
  · intro _ K incl sm
    have eq : Routes.cap (count M) true = DiskCovering.N28.Lower.B17.OneEar.Moment.cutoff (count M) := by simp [Routes.cap, nz]
    rw [eq]
    exact jointly M T K sm (fun i hi => join i (incl hi)) h17 h10 one hn
end
end DiskCovering.N28.Lower.B17.OneEar.Core
