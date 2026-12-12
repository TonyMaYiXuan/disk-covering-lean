module

public import DiskCovering.N18.Lower.Classification.ActualFanLedger
public import DiskCovering.N18.Lower.Classification.CapFanRootCaps
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
public import DiskCovering.N18.Lower.Geometry.FiniteWalkRowsCycle

@[expose] public section

/-!
All BBI roots, in one closed actual owner word.

The word is the concatenation of the actual fan owner paths in the fixed
inner-label order.  Empty fans contribute no edge and retain their cursor.
Every actual BBI face occurs exactly once.  Prefix positions are retained
so the later cap substitution can attach every original owner interval to
its literal fan and its literal BBI root.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators Classical
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

def actualBBIRun (L : RawInnerLabeling P) (i : Fin L.branch.k) : List (BBIFace P) :=
  List.ofFn (fun j : Fin ((actualMixedFan P L i).bbi P).length =>
    ⟨(actualMixedFan P L i).bbiFace P j,(actualMixedFan P L i).bbiFace_BBI P j⟩)

theorem actualBBIRun_length (L : RawInnerLabeling P) (i : Fin L.branch.k) :
    (actualBBIRun P L i).length=((actualMixedFan P L i).bbi P).length := by
  simp [actualBBIRun]

theorem actualBBIRun_get (L : RawInnerLabeling P) (i : Fin L.branch.k)
    (j : Fin ((actualMixedFan P L i).bbi P).length) :
    (actualBBIRun P L i).get ⟨j.val,by simpa only [actualBBIRun_length] using j.isLt⟩ =
      ⟨(actualMixedFan P L i).bbiFace P j,(actualMixedFan P L i).bbiFace_BBI P j⟩ := by
  simp [actualBBIRun]

theorem actualBBIRun_mem_iff (L : RawInnerLabeling P) (i : Fin L.branch.k) (f : BBIFace P) :
    f∈actualBBIRun P L i ↔ f.val∈(actualMixedFan P L i).bbi P := by
  constructor
  · intro hf
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hf
    have hjval := congrArg Subtype.val hj
    change (actualMixedFan P L i).bbiFace P j = f.val at hjval
    rw [ActualMixedFan.bbiFace_eq_get] at hjval
    exact hjval ▸ List.get_mem _ j
  · intro hf
    obtain ⟨j,hj⟩ := (List.exists_mem_iff_get (p := fun q : MixedFace P => q=f.val)).mp
      ⟨f.val,hf,rfl⟩
    apply List.mem_ofFn.mpr
    refine ⟨j,Subtype.ext ?_⟩
    change (actualMixedFan P L i).bbiFace P j = f.val
    rw [ActualMixedFan.bbiFace_eq_get]
    exact hj

theorem actualBBIRun_nodup (L : RawInnerLabeling P) (i : Fin L.branch.k) :
    (actualBBIRun P L i).Nodup := by
  apply List.nodup_ofFn.mpr
  intro j k hjk
  have h := congrArg Subtype.val hjk
  simp only [ActualMixedFan.bbiFace_eq_get] at h
  exact List.nodup_iff_injective_get.mp ((actualMixedFan P L i).bbi_nodup P) h

structure BBIWalkStep where
  face : BBIFace P
  source : Fin P.boundary.count
  target : Fin P.boundary.count
  root_eq : face.root P=s(P.boundary.owner source,P.boundary.owner target)

namespace ActualMixedFan

variable {L : RawInnerLabeling P} {i : Fin L.branch.k} (A : ActualMixedFan P L i)

def ownerStep (j : Fin (A.bbi P).length) : BBIWalkStep P where
  face := ⟨A.bbiFace P j,A.bbiFace_BBI P j⟩
  source := A.ownerPath P j.castSucc
  target := A.ownerPath P j.succ
  root_eq := by
    symm
    apply DiskCovering.N18.Lower.Classification.ActualDisk.BBIFace.root_unique P
    · apply (pair_incident_iff P _ _ _).2
      refine ⟨P.boundary.owner_injective.ne (A.ownerPath_step_ne P j),?_,?_⟩
      all_goals rw [A.bbiFace_vertices P j]; simp
    · intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
        exact (P.boundary.owner_range _).2 ⟨_,rfl⟩

def ownerSteps : List (BBIWalkStep P) := List.ofFn (A.ownerStep P)

theorem ownerSteps_length : (A.ownerSteps P).length=(A.bbi P).length := by
  simp [ownerSteps]

end ActualMixedFan



/-- The concrete closed word consumed by cap substitution. -/
structure ActualBBIOwnerCycle (L : RawInnerLabeling P) where
  count : Nat
  count_pos : 0<count
  index : Fin count ≃ BBIFace P
  owner : Fin count→Fin P.boundary.count
  root_pair : ∀ j, (index j).root P=
    s(P.boundary.owner (owner j),P.boundary.owner (owner (finRotate count j)))
  «prefix» : Nat→Nat
  prefix_zero : «prefix» 0=0
  prefix_succ : ∀ i : Fin L.branch.k,
    «prefix» (i.val+1)=«prefix» i.val+((actualMixedFan P L i).bbi P).length
  prefix_last : «prefix» L.branch.k=count
  globalIndex : (i : Fin L.branch.k)→
    Fin ((actualMixedFan P L i).bbi P).length→Fin count
  globalIndex_val : ∀ i j, (globalIndex i j).val=«prefix» i.val+j.val
  index_global : ∀ i j, index (globalIndex i j)=
    ⟨(actualMixedFan P L i).bbiFace P j,(actualMixedFan P L i).bbiFace_BBI P j⟩
  owner_global : ∀ i j, owner (globalIndex i j)=
    (actualMixedFan P L i).ownerPath P j.castSucc
  owner_prefix : ∀ i : Fin L.branch.k,
    owner ⟨«prefix» i.val%count,Nat.mod_lt _ count_pos⟩=
      (actualMixedFan P L i).ownerPath P ⟨0,by omega⟩

end
end DiskCovering.N18.Lower.Classification.ActualDisk
