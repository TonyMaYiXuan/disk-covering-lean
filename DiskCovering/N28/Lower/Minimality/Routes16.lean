module

public import DiskCovering.N28.Lower.Minimality.Central27
public import DiskCovering.N28.Lower.Classification.SupportTable

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Central27
open Root (upperRadius)
open Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open scoped Classical
noncomputable section
variable {d : Fin 27 → Point} {σ : ℝ} {C : BoundaryCycle d}

private theorem tabulate : ∀ t ∈ Classification.SupportPrice.originalRows, t.1=16 → t.2.1≤10 →
    (t.2.1=9 ∧ ((t.2.2.1=7 ∧ t.2.2.2=1) ∨ (t.2.2.1=9 ∧ t.2.2.2=0))) ∨
    (t.2.1=10 ∧ ((t.2.2.1=4 ∧ t.2.2.2=3) ∨ (t.2.2.1=6 ∧ t.2.2.2=2) ∨
      (t.2.2.1=7 ∧ t.2.2.2=1) ∨ (t.2.2.1=8 ∧ t.2.2.2=1) ∨ (t.2.2.1=10 ∧ t.2.2.2=0))) := by
  decide +kernel

/-- All possibilities for the true eleven interior sites, with every remote
site and every support multiplicity counted on the very same central frame. -/
structure Routes16 (A : Frame d σ C) : Prop where
  supports :
    (A.rim.size=9 ∧ ((Classification.SupportPrice.single A=7 ∧ Classification.SupportPrice.multiple A=1) ∨
                      (Classification.SupportPrice.single A=9 ∧ Classification.SupportPrice.multiple A=0))) ∨
    (A.rim.size=10 ∧ ((Classification.SupportPrice.single A=4 ∧ Classification.SupportPrice.multiple A=3) ∨
      (Classification.SupportPrice.single A=6 ∧ Classification.SupportPrice.multiple A=2) ∨
      (Classification.SupportPrice.single A=7 ∧ Classification.SupportPrice.multiple A=1) ∨
      (Classification.SupportPrice.single A=8 ∧ Classification.SupportPrice.multiple A=1) ∨
      (Classification.SupportPrice.single A=10 ∧ Classification.SupportPrice.multiple A=0)))
  layers :
    ((originalBlock A.root).card=10 ∧
      (interiorSites d \ originalBlock A.root).card=1 ∧ A.rim.size=9 ∧ (deepSites d).card=1) ∨
    (originalBlock A.root=interiorSites d ∧ (originalBlock A.root).card=11 ∧
      ((A.rim.size=9 ∧ (deepSites d).card=2) ∨ (A.rim.size=10 ∧ (deepSites d).card=1)))

theorem routes16 (A : Frame d σ C) (h16 : C.count=16) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) : Routes16 A := by
  have h := counts A
  have hi := h.interior
  have hq := Finset.card_le_card (originalBlock_subset A.root)
  have hr := A.root_off_rim
  have rows := Classification.SupportPrice.survivors A (by decide : 27≤28) ⟨by omega,by omega⟩ hu hn
  have supp := tabulate (C.count,A.rim.size,Classification.SupportPrice.single A,Classification.SupportPrice.multiple A) rows h16 (by dsimp; omega)
  refine ⟨supp,?_⟩
  have hs : A.rim.size=9 ∨ A.rim.size=10 := supp.imp And.left And.left
  have hd := h.layers
  rcases attachments16 A h16 with ⟨hq',hat⟩|⟨hall,hq'⟩
  · have h9 : A.rim.size = 9 := by omega
    exact Or.inl ⟨hq',hat,h9,by omega⟩
  · refine Or.inr ⟨hall,hq',?_⟩
    rcases hs with h9 | h10
    · exact Or.inl ⟨h9,by omega⟩
    · exact Or.inr ⟨h10,by omega⟩

end
end DiskCovering.N28.Lower.Minimality.Central27
