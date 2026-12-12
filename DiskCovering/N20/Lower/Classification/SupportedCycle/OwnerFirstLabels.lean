module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.ActualCoreState

@[expose] public section

/-! The actual original boundary order comes first, followed by the actual
supported cycle order and the possible unique deep site.  This bijection
is constructed before any cap or fan normal form is assumed.
-/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle.GuardedCycle
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

variable {R : ℝ} {D : Data R} (E : GuardedCycle D)

def ownerFirstNat (v : Fin D.prepared.m) : ℕ := by
  classical
  exact if h : ∃ i : Fin D.cycle.count,D.cycle.owner i=v then (Classical.choose h).val
    else D.cycle.count+E.coreLabel v

theorem ownerFirstNat_owner (i : Fin D.cycle.count) :
    E.ownerFirstNat (D.cycle.owner i)=i.val := by
  classical
  have h : ∃ j : Fin D.cycle.count,D.cycle.owner j=D.cycle.owner i := ⟨i,rfl⟩
  have he : Classical.choose h=i := D.cycle.owner_injective (Classical.choose_spec h)
  simp only [ownerFirstNat,dite_eq_left h]
  exact congrArg Fin.val he

theorem ownerFirstNat_inner (v : Fin D.prepared.m) (hv : v ∈ interiorSites D.prepared.center) :
    E.ownerFirstNat v=D.cycle.count+E.coreLabel v := by
  classical
  have hn : ¬∃ i : Fin D.cycle.count,D.cycle.owner i=v := by
    intro h
    exact mem_interiorSites.mp hv ((D.cycle.owner_range v).2 h)
  simp [ownerFirstNat,hn]

include E in
theorem actual_total (hRU : R ≤ radiusUpper) :
    D.cycle.count+(interiorSites D.prepared.center).card=20 := by
  have h := boundary_card_add_interior_card D.prepared.center
  rw [← D.cycle.count_eq_boundary_card] at h
  exact h.trans (E.count_twenty hRU).1

theorem ownerFirstNat_lt (hRU : R ≤ radiusUpper) (v : Fin D.prepared.m) :
    E.ownerFirstNat v<20 := by
  by_cases hv : v ∈ unitBoundaryCells D.prepared.center
  · obtain ⟨i,rfl⟩ := (D.cycle.owner_range v).1 hv
    rw [E.ownerFirstNat_owner]
    have hi := i.isLt
    have hb := D.owners_upper
    omega
  · have hinner := mem_interiorSites.mpr hv
    rw [E.ownerFirstNat_inner v hinner]
    have hl := E.coreLabel_inner_lt v hinner
    have ht := E.actual_total hRU
    omega

theorem ownerFirstNat_injective (hRU : R ≤ radiusUpper) : Function.Injective E.ownerFirstNat := by
  classical
  intro v w h
  by_cases hv : v ∈ unitBoundaryCells D.prepared.center
  · obtain ⟨i,rfl⟩ := (D.cycle.owner_range v).1 hv
    rw [E.ownerFirstNat_owner] at h
    by_cases hw : w ∈ unitBoundaryCells D.prepared.center
    · obtain ⟨j,rfl⟩ := (D.cycle.owner_range w).1 hw
      rw [E.ownerFirstNat_owner] at h
      exact congrArg D.cycle.owner (Fin.ext h)
    · rw [E.ownerFirstNat_inner w (mem_interiorSites.mpr hw)] at h
      have hi := i.isLt
      omega
  · rw [E.ownerFirstNat_inner v (mem_interiorSites.mpr hv)] at h
    by_cases hw : w ∈ unitBoundaryCells D.prepared.center
    · obtain ⟨j,rfl⟩ := (D.cycle.owner_range w).1 hw
      rw [E.ownerFirstNat_owner] at h
      have hj := j.isLt
      omega
    · rw [E.ownerFirstNat_inner w (mem_interiorSites.mpr hw)] at h
      exact E.coreLabel_injective hRU (by omega)

def ownerFirstMap (hRU : R ≤ radiusUpper) (v : Fin D.prepared.m) : Fin 20 :=
  ⟨E.ownerFirstNat v,E.ownerFirstNat_lt hRU v⟩

theorem ownerFirstMap_injective (hRU : R ≤ radiusUpper) :
    Function.Injective (E.ownerFirstMap hRU) := by
  intro v w h
  exact E.ownerFirstNat_injective hRU (congrArg Fin.val h)

theorem ownerFirstMap_surjective (hRU : R ≤ radiusUpper) :
    Function.Surjective (E.ownerFirstMap hRU) := by
  let hm := (E.count_twenty hRU).1
  let f : Fin 20 → Fin 20 := fun v => E.ownerFirstMap hRU (Fin.cast hm.symm v)
  have hf : Function.Injective f := by
    intro v w h
    have he := E.ownerFirstMap_injective hRU h
    exact Fin.ext (congrArg (fun v : Fin D.prepared.m => v.val) he)
  have hs : Function.Surjective f := Finite.injective_iff_surjective.mp hf
  intro v
  obtain ⟨w,hw⟩ := hs v
  exact ⟨Fin.cast hm.symm w,hw⟩

def ownerFirstLabels (hRU : R ≤ radiusUpper) : Fin D.prepared.m ≃ Fin 20 :=
  Equiv.ofBijective (E.ownerFirstMap hRU)
    ⟨E.ownerFirstMap_injective hRU,E.ownerFirstMap_surjective hRU⟩

@[simp] theorem ownerFirstLabels_val (hRU : R ≤ radiusUpper) (v : Fin D.prepared.m) :
    (E.ownerFirstLabels hRU v).val=E.ownerFirstNat v := rfl

@[simp] theorem ownerFirstLabels_owner (hRU : R ≤ radiusUpper) (i : Fin D.cycle.count) :
    (E.ownerFirstLabels hRU (D.cycle.owner i)).val=i.val := E.ownerFirstNat_owner i

theorem ownerFirstLabels_inner (hRU : R ≤ radiusUpper) (v : Fin D.prepared.m)
    (hv : v ∈ interiorSites D.prepared.center) :
    (E.ownerFirstLabels hRU v).val=D.cycle.count+E.coreLabel v := E.ownerFirstNat_inner v hv

@[simp] theorem ownerFirstLabels_cycle (hRU : R ≤ radiusUpper) (j : Fin E.k) :
    (E.ownerFirstLabels hRU (E.vertex j)).val=D.cycle.count+j.val := by
  rw [E.ownerFirstLabels_inner hRU _ (E.vertex_inner j),E.coreLabel_cycle]

theorem ownerFirstLabels_deep (hRU : R ≤ radiusUpper) (v : Fin D.prepared.m)
    (hv : v ∈ interiorSites D.prepared.center)
    (hoff : ∀ j : Fin E.k,E.vertex j≠v) :
    (E.ownerFirstLabels hRU v).val=D.cycle.count+E.k := by
  rw [E.ownerFirstLabels_inner hRU v hv,E.coreLabel_off_inner v hv hoff]

theorem ownerFirstLabels_boundary_iff (hRU : R ≤ radiusUpper) (v : Fin D.prepared.m) :
    v ∈ unitBoundaryCells D.prepared.center ↔ (E.ownerFirstLabels hRU v).val<D.cycle.count := by
  constructor
  · intro hv
    obtain ⟨i,rfl⟩ := (D.cycle.owner_range v).1 hv
    rw [E.ownerFirstLabels_owner]
    exact i.isLt
  · intro hv
    by_contra hn
    rw [E.ownerFirstLabels_inner hRU v (mem_interiorSites.mpr hn)] at hv
    omega

end
end DiskCovering.N20.Lower.Classification.SupportedCycle.GuardedCycle
