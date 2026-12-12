module

public import DiskCovering.N28.Lower.B17.K8.Annulus

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightSaturation
open Root (upperRadius)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral
open scoped Classical
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
theorem injective (h17 : C.count=17) (h8 : A.rim.size=8) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) : Function.Injective A.supportOwner :=by
  have none:=(DiskCovering.N28.Lower.B17.K8.EightAnnulus.support_rows _ (Classification.SupportPrice.survivors A (by decide) (by omega) hu hn) h17 h8).2
  intro i j e
  by_contra ne
  have subset:({i,j}:Finset _)⊆A.fiber (A.supportOwner i) :=by
    intro x h; rcases Finset.mem_insert.mp h with eq|eq
    · subst x; simp [Classification.ActualCentral.Frame.fiber]
    · have xx:=Finset.mem_singleton.mp eq; subst x; simp [Classification.ActualCentral.Frame.fiber,e]
  have count:=Finset.card_le_card subset
  rw [Finset.card_pair ne] at count
  have hm:A.supportOwner i∈Finset.univ.filter (fun a=>2≤A.multiplicity a):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,count⟩
  have pos:=Finset.card_pos.mpr ⟨_,hm⟩
  change (Finset.univ.filter (fun a=>2≤A.multiplicity a)).card=0 at none
  omega

end
end DiskCovering.N28.Lower.B17.K8.EightSaturation
