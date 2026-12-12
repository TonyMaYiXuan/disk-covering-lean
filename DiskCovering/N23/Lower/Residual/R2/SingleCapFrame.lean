module

public import DiskCovering.N23.Lower.Residual.R2.CapPhase
public import DiskCovering.N23.Lower.Classification.B15PeeledFans
public import DiskCovering.N23.Lower.Classification.B15CapSupport
public import DiskCovering.N23.Lower.Classification.IsolatedNonneighborPatch
meta import DiskCovering.N23.Lower.Residual.R2.CapPhase
meta import DiskCovering.N23.Lower.Classification.IsolatedNonneighborPatch

@[expose] public section

/-! The actual unit-base frame of the remaining single cap. Its base is
proved for both six and seven root neighbors, without importing the
retired selected-charge transition branches. -/
namespace DiskCovering.N23.Lower.Residual.R2
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.B15ShortEars
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

structure SingleCapFrame {D : StrictVoronoiCover} (P : D.B15Ear) where
  base : Fin D.centralBoundary.size
  first : P.fanOwner (D.fifteen_owner_central_counts P.boundary).2.2 base 0=0
  base_length : D.fanLength base=1
  deriving DecidableEq

namespace SingleCapFrame
variable {D : StrictVoronoiCover} {P : D.B15Ear} (F : SingleCapFrame P)

abbrev outside (_F : SingleCapFrame P) : D.outsideCentral.card=0 := (D.fifteen_owner_central_counts P.boundary).2.2
abbrev deep (_F : SingleCapFrame P) : D.centralDeep.card=1 := (D.fifteen_owner_central_counts P.boundary).2.1

theorem rim_size (_F : SingleCapFrame P) : D.centralBoundary.size=7 :=
  D.centralBoundary_size.trans (D.fifteen_owner_central_counts P.boundary).1

def shift (b i : Fin 7) : Fin 7 := ⟨(b.val+i.val)%7,Nat.mod_lt _ (by decide)⟩

theorem shift_bijective (b : Fin 7) : Function.Bijective (shift b) := by
  have h : ∀ b : Fin 7,Function.Bijective (shift b) := by native_decide
  exact h b

private theorem shift_zero (b : Fin 7) : shift b 0=b := by
  apply Fin.ext
  simp only [shift,Fin.val_zero,Nat.add_zero,Nat.mod_eq_of_lt b.isLt]

private theorem shift_next (b i : Fin 7) :
    shift b (finRotate 7 i)=finRotate 7 (shift b i) := by
  have h : ∀ b i : Fin 7,shift b (finRotate 7 i)=finRotate 7 (shift b i) := by native_decide
  exact h b i

def rimEquiv : Fin 7 ≃ Fin D.centralBoundary.size :=
  (Equiv.ofBijective (shift (Fin.cast F.rim_size F.base))
    (shift_bijective (Fin.cast F.rim_size F.base))).trans (finCongr F.rim_size.symm)

abbrev rimIndex (i : Fin 7) : Fin D.centralBoundary.size := F.rimEquiv i

def fan (i : Fin 7) : ℕ := D.fanLength (F.rimIndex i)

theorem rimIndex_zero : F.rimIndex 0=F.base := by
  change Fin.cast F.rim_size.symm (shift (Fin.cast F.rim_size F.base) 0)=F.base
  rw [shift_zero]
  rfl

theorem rimIndex_next (i : Fin 7) :
    finRotate D.centralBoundary.size (F.rimIndex i)=F.rimIndex (finRotate 7 i) := by
  apply Fin.ext
  have h:=congrArg Fin.val (shift_next (Fin.cast F.rim_size F.base) i)
  change (finRotate D.centralBoundary.size
      (Fin.cast F.rim_size.symm (shift (Fin.cast F.rim_size F.base) i))).val=
    (Fin.cast F.rim_size.symm (shift (Fin.cast F.rim_size F.base) (finRotate 7 i))).val
  simpa only [Fin.val_cast,finRotate_val,F.rim_size] using h.symm

theorem rimIndex_previous (i : Fin 7) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary (F.rimIndex i)=F.rimIndex ((finRotate 7).symm i) := by
  apply (finRotate D.centralBoundary.size).injective
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous,F.rimIndex_next,Equiv.apply_symm_apply]

theorem rimIndex_succ (i : Fin 6) :
    F.rimIndex i.succ=finRotate D.centralBoundary.size (F.rimIndex i.castSucc) := by
  rw [F.rimIndex_next]
  congr 1
  apply Fin.ext
  rw [finRotate_val]
  exact (Nat.mod_eq_of_lt (show i.val+1<7 by omega)).symm

theorem fan_zero : F.fan 0=1 := by rw [fan,F.rimIndex_zero];exact F.base_length

theorem fan_sum : (∑ i,F.fan i)=14 :=
  (Equiv.sum_comp F.rimEquiv D.fanLength).trans (P.fanLength_sum F.outside)

theorem fan_positive (i : Fin 7) : 1≤F.fan i := D.b15_all_fans_positive P.boundary (F.rimIndex i)

theorem fan_bound (i : Fin 7) : F.fan i≤4 := by
  have h:=D.fanLength_bound F.outside (F.rimIndex i)
  simpa only [fan, P.boundary, Nat.reduceSub] using h

theorem cap_start (_F : SingleCapFrame P) : P.index 0∈D.shortEarStarts :=
  (D.mem_shortEarStarts _).mpr ⟨P.cap,P.cap_outer,P.capOwners_indices.symm.trans P.capOwners_window⟩

theorem cap_endpoint_pair : ({P.index 0,P.index 2} : Finset (Fin D.B))=
    {D.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary F.base),D.supportOwner F.base} := by
  have hlast : P.fanOwner F.outside F.base (Fin.last (D.fanLength F.base))=1 := by
    rw [P.fanOwner_iterate, Fin.val_last, F.first]
    simp only [F.base_length]
    rfl
  have h₀:=P.original_fanOwner F.outside F.base 0
  have h₁:=P.original_fanOwner F.outside F.base (Fin.last (D.fanLength F.base))
  rw [F.first,D.fanOwner_first] at h₀
  rw [hlast,D.fanOwner_last] at h₁
  change D.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary F.base)=P.index 0 at h₀
  change D.supportOwner F.base=P.index 2 at h₁
  rw [h₀,h₁]

end SingleCapFrame

theorem single_cap_frame_exists {D : StrictVoronoiCover} (P : D.B15Ear) :
    Nonempty (SingleCapFrame P) := by
  let hq:=(D.fifteen_owner_central_counts P.boundary).2.2
  have ha : P.index 0∈D.shortEarStarts :=
    (D.mem_shortEarStarts _).mpr ⟨P.cap,P.cap_outer,P.capOwners_indices.symm.trans P.capOwners_window⟩
  obtain ⟨i,k,hi,hpair⟩:=short_cap_unit_fan D P.boundary ha
  have hk : k.val=0 := by have h:=k.isLt;omega
  have hk0 : k.castSucc=0 := Fin.ext hk
  have hn : P.index 2=advance (P.index 0) 2 := by
    have h₁:=P.index_next 0
    have h₂:=P.index_next 1
    change P.index 1=finRotate D.B (P.index 0) at h₁
    change P.index 2=finRotate D.B (P.index 1) at h₂
    rw [h₂,h₁]
    rfl
  have he : ({0,finRotate 14 0} : Finset (Fin 14))=
      {P.fanOwner hq i k.castSucc,finRotate 14 (P.fanOwner hq i k.castSucc)} := by
    apply Finset.image_injective P.owner_injective
    have hh:=congrArg (Finset.image D.boundary.owner) hpair
    simp only [Finset.image_insert,Finset.image_singleton] at hh ⊢
    rw [←P.fanOwner_next hq i k,P.fanOwner_label,P.fanOwner_label]
    change {(D.boundary.owner (P.index 0)), (D.boundary.owner (P.index 2))} = _ at ⊢
    simpa only [hn] using hh
  have hcheck : ∀ a b : Fin 14,
      ({a,finRotate 14 a} : Finset (Fin 14))={b,finRotate 14 b} → a=b := by native_decide
  refine ⟨⟨i,?_,hi⟩⟩
  rw [←hk0]
  exact (hcheck _ _ he).symm

end
end DiskCovering.N23.Lower.Residual.R2
