module

public import DiskCovering.N24.Lower.B16.CoreCatalogue
public import DiskCovering.N24.Lower.B16.ProfileDirectory
public import DiskCovering.N24.Lower.B16.Profiles.Families
meta import DiskCovering.N24.Lower.B16.CoreCatalogue
meta import DiskCovering.N24.Lower.B16.ProfileDirectory
meta import DiskCovering.N24.Lower.B16.Profiles.Families

@[expose] public section

namespace DiskCovering.N24.Lower.B16.CoreFamilies
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B16.CoreCatalogue

def source : Fin 12 → DiskCovering.N24.Lower.B16.Profile.Family :=
  ![Profiles.Family00.source,Profiles.Family01.source,Profiles.Family02.source,Profiles.Family03.source,
    Profiles.Family04.source,Profiles.Family05.source,Profiles.Family06.source,Profiles.Family07.source,
    Profiles.Family08.source,Profiles.Family09.source,Profiles.Family10.source,Profiles.Family11.source]
def onSites (f : DiskCovering.N24.Lower.B16.Profile.Face) : Finset (Fin 8) := {f.a,f.b,f.c}
def faces (f : DiskCovering.N24.Lower.B16.Profile.Family) := (f.faces.map onSites).toFinset
def degree (i : Fin 12) := ((pattern i 0).filter (fun f=>7∈f)).card

theorem roster : ∀ i,degree i=4 ∨ degree i=5 ∨ degree i=6 ∨ degree i=7 := by native_decide
theorem covered : ∀ (i : Fin 12) (e : Fin 3),5≤degree i → (degree i=5 → e.val≤1) →
    ∃ j : Fin 12,(source j).core=i.val ∧ (source j).ears=e.val ∧ faces (source j)=pattern i 0 := by
  native_decide

theorem identity (v : Fin 8) : act 0 v=v := by
  apply Fin.ext
  by_cases h : v.val<7
  · simp [act,h,Nat.mod_eq_of_lt h]
  · simp [act,h]

theorem transport (i : Fin 12) (a : Fin 14) :
    pattern i a=(pattern i 0).image (fun f=>f.image (act a)) := by
  simp [pattern,identity,Finset.image_image,Function.comp_def]

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : ActualAnnulus D)

/-- The representatives used by the face search and by the price tables
are identified by equality of every labelled triangle. -/
theorem actual (hu : R≤comparisonRadius) (hb : D.B=16) :
    ∃ (L : DiskCovering.N24.Lower.B16.CoreLabels.Labels D C) (i : Fin 12) (a : Fin 14),
      (DiskCovering.N24.Lower.B16.CoreLabels.family D C L).image vertices=pattern i a ∧
      ((degree i=4) ∨ (∀ e : Fin 3,(degree i=5 → e.val≤1) →
          ∃ j : Fin 12,(source j).ears=e.val ∧
            (DiskCovering.N24.Lower.B16.CoreLabels.family D C L).image vertices=(faces (source j)).image (fun f=>f.image (act a)))) := by
  obtain ⟨L,i,a,eq⟩:=DiskCovering.N24.Lower.B16.CoreCatalogue.actual D C hu hb
  refine ⟨L,i,a,eq,?_⟩
  rcases roster i with h|h
  · exact Or.inl h
  · right
    intro e allowed
    have d : 5≤degree i := by rcases h with h|h|h <;> omega
    obtain ⟨j,_,size,matchFaces⟩:=covered i e d allowed
    exact ⟨j,size,by rw [eq,matchFaces,←transport]⟩

end DiskCovering.N24.Lower.B16.CoreFamilies
