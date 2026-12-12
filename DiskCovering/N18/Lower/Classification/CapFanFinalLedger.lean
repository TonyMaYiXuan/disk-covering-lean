module

public import DiskCovering.N18.Lower.Classification.CapFanPhysicalRows

@[expose] public section

/-! Count the guards of the placed actual fan row.  Zero fans, including
zero fans adjacent to the cyclic seam, are handled by the proved prefix
image theorem. -/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

namespace RawInnerLabeling

variable (L : RawInnerLabeling P)

theorem placed_guard_count (fans : DiskCovering.N18.Lower.Classification.Census.Fans)
    (hlen : fans.length=L.branch.k) (htotal : DiskCovering.N18.Lower.Classification.Census.totalWeight fans=L.branch.B)
    (start : Fin P.boundary.count) (reverse : Bool)
    (hstart : ∀ i : Fin L.branch.k,
      (actualMixedFan P L i).ownerPath P ⟨0,by omega⟩=
        P.ownerIndex (ownerPosition P start reverse
          (Census.CapFanGuardCount.fanPrefix fans i.val))) :
    DiskCovering.N18.Lower.Classification.Census.minimumGuards L.branch≤DiskCovering.N18.Lower.Classification.Census.guardCount fans := by
  have hB : 0<L.branch.B := by rw [← L.boundary_count]; exact P.boundary.count_pos
  let O := L.capOwnerOrder P start reverse
  let guard : Fin fans.length→Fin L.branch.B :=
    Census.CapFanGuardCount.prefixGuardFin hB fans
  have himage :
      Finset.univ.image (fun i : Fin L.branch.k =>
        (actualMixedFan P L i).ownerPath P ⟨0,by omega⟩)=
      (Finset.univ.image guard).image O := by
    ext owner
    constructor
    · intro ho
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ho
      let j : Fin fans.length := ⟨i.val,by omega⟩
      refine Finset.mem_image.mpr ⟨guard j,Finset.mem_image.mpr
        ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
      rw [hstart i] at hi
      exact (L.capOwnerOrder_position P start reverse
        (Census.CapFanGuardCount.fanPrefix fans i.val)).trans hi
    · intro ho
      obtain ⟨b,hb,hbo⟩ := Finset.mem_image.mp ho
      obtain ⟨j,_,hjb⟩ := Finset.mem_image.mp hb
      let i : Fin L.branch.k := ⟨j.val,by omega⟩
      refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
      rw [hstart i]
      have hp := L.capOwnerOrder_position P start reverse
        (Census.CapFanGuardCount.fanPrefix fans j.val)
      exact hp.symm.trans ((congrArg O hjb).trans hbo)
  have hc := L.incoming_guard_minimum P
  rw [himage,Finset.card_image_of_injective _ O.injective] at hc
  have hg := Census.CapFanGuardCount.prefix_guard_fin_card hB fans htotal
  change (Finset.univ.image guard).card=DiskCovering.N18.Lower.Classification.Census.guardCount fans at hg
  rwa [hg] at hc

theorem placed_positive (fans : DiskCovering.N18.Lower.Classification.Census.Fans) (hlen : fans.length=L.branch.k)
    (hrun : ∀ i : Fin L.branch.k,
      (fans.getD i.val []).length=((actualMixedFan P L i).bbi P).length)
    (hp : DiskCovering.N18.Lower.Classification.Census.positiveBranch L.branch=true) : ∀ fan∈fans, fan≠[] := by
  intro fan hf hempty
  obtain ⟨n,hn,hget⟩ := List.getElem_of_mem hf
  let i : Fin L.branch.k := ⟨n,by omega⟩
  have hi := hrun i
  have hfan : fans.getD i.val []=fan := by
    rw [← List.getElem_eq_getD (h:=hn) []]
    exact hget
  rw [hfan,hempty,List.length_nil] at hi
  exact L.positive_fan_nonempty P hp i (List.length_eq_zero_iff.mp hi.symm)

end RawInnerLabeling
end
end DiskCovering.N18.Lower.Classification.ActualDisk
