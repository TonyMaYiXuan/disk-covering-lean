module

public import DiskCovering.N18.Lower.Classification.ActualCapPlacement
public import DiskCovering.N18.Lower.Classification.PhysicalCapFanBounds
public import DiskCovering.N18.Lower.Classification.CapFanLiteralTable
public import DiskCovering.N18.Lower.Classification.CapFanFinalLedger

@[expose] public section

/-!
The unconditional actual cap/fan producer.

The sole inputs are the prepared competitor and its already proved whole
inner disk.  The actual BBI root cycle produces every cap letter, its
orientation, and its location on the original owner ring.  The complete
physical footprints give the parameter bounds, and the complete actual
face partition gives the literal all-face table identity.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators Classical
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

namespace ActualCapPlacement

variable {L : RawInnerLabeling P} (A : ActualCapPlacement P L)

def ownerOrder : Fin L.branch.B ≃ Fin P.boundary.count :=
  L.capOwnerOrder P (A.start P) (A.reversed P)

def siteLabels : Fin 18 ≃ Vertex P := L.siteLabel (A.ownerOrder P)

theorem all_caps : ∀ fan∈A.fans P, ∀ c∈fan,
    DiskCovering.N18.Lower.Classification.Census.CapDissection (L.branch.B-11) c := by
  intro fan hfan
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hfan
  simpa only [L.boundary_count] using A.fan_caps P i

theorem all_fan_bounds : ∀ fan∈A.fans P, DiskCovering.N18.Lower.Classification.Census.fanWeight fan≤L.branch.B-9 := by
  intro fan hfan
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hfan
  simpa only [L.boundary_count] using A.fan_bound P i

theorem total_branch : DiskCovering.N18.Lower.Classification.Census.totalWeight (A.fans P)=L.branch.B :=
  (A.total P).trans L.boundary_count

theorem guards : DiskCovering.N18.Lower.Classification.Census.minimumGuards L.branch≤DiskCovering.N18.Lower.Classification.Census.guardCount (A.fans P) := by
  apply L.placed_guard_count P (A.fans P) (A.fans_length P) (A.total_branch P)
    (A.start P) (A.reversed P)
  intro i
  have h := A.owner_position P i (⟨0,by omega⟩ :
    Fin (((actualMixedFan P L i).bbi P).length+1))
  simpa only [Fin.val_zero,DiskCovering.N18.Lower.Classification.Census.capPrefix_zero,Nat.add_zero] using h

theorem fan_run_lengths (i : Fin L.branch.k) :
    ((A.fans P).getD i.val []).length=((actualMixedFan P L i).bbi P).length := by
  rw [A.fans_getD P,A.fan_length P]

theorem all_positive (hp : DiskCovering.N18.Lower.Classification.Census.positiveBranch L.branch=true) :
    ∀ fan∈A.fans P, fan≠[] :=
  L.placed_positive P (A.fans P) (A.fans_length P) (A.fan_run_lengths P) hp

theorem degree : DiskCovering.N18.Lower.Classification.Census.degreeCheck ⟨L.branch,L.core P⟩ (A.fans P)=true :=
  L.fan_degree_check P (A.fans P) (A.fan_run_lengths P)

theorem physical_fan_table (i : Fin L.branch.k) :
    (physicalFanFaces P L i).image
      (fun f => f.image (fun v => ((A.siteLabels P).symm v).val))=
      DiskCovering.N18.Lower.Classification.Census.tableSets (DiskCovering.N18.Lower.Classification.Census.fanAttachment L.branch.B L.branch.k i.val
        (Census.CapFanGuardCount.fanPrefix (A.fans P) i.val)
        ((A.fans P).getD i.val [])) := by
  rw [A.fans_getD P]
  apply L.physical_fan_code P i (A.start P) (A.reversed P)
    (Census.CapFanGuardCount.fanPrefix (A.fans P) i.val) (A.fan P i)
  · exact A.fan_ofFn P i
  · exact A.owner_position P i
  · intro j
    simpa only [ActualCapPlacement.decoration,Nat.add_assoc] using A.cap_first P i j

theorem full_faces :
    DiskCovering.N18.Lower.Classification.Census.finiteFaceTable (actualFaceSets P (A.siteLabels P))=
      rawModelFaces L.branch.B L.branch.k (L.core P) (A.fans P) :=
  L.literal_full_face_table P (A.ownerOrder P) (A.fans P)
    (A.all_caps P) (A.fans_length P) (A.total_branch P) (A.physical_fan_table P)

def toRawCapFanLabeling : RawCapFanLabeling P L where
  fans := A.fans P
  label := A.siteLabels P
  ownerOrder := A.ownerOrder P
  reversed := A.reversed P
  B_le := L.boundary_le_eighteen
  inner_le := L.inner_labels_le_eighteen
  owner_labels := L.siteLabel_owner (A.ownerOrder P)
  owner_next := L.capOwnerOrder_next P (A.start P) (A.reversed P)
  inner_labels := L.siteLabel_inner (A.ownerOrder P)
  caps := A.all_caps P
  fan_bound := A.all_fan_bounds P
  positive := A.all_positive P
  length := A.fans_length P
  total := A.total_branch P
  guards := A.guards P
  degree := A.degree P
  full_faces := A.full_faces P

end ActualCapPlacement

/-- No annulus, cap family, fan bound, face matching, or classification
oracle is assumed.  Every component of this witness is extracted from the
same original prepared competitor. -/
theorem actual_raw_cap_fan_labeling (L : RawInnerLabeling P) :
    Nonempty (RawCapFanLabeling P L) :=
  ⟨(actualCapPlacement P L).toRawCapFanLabeling P⟩


end
end DiskCovering.N18.Lower.Classification.ActualDisk
