module

public import DiskCovering.N30.Lower.Classification.TwoFanResidual
meta import DiskCovering.N30.Lower.Classification.TwoFanResidual

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanNormalized
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.TwoFanProjection DiskCovering.N30.Lower.Classification.TwoFanTours TwoFan.Prices
open scoped BigOperators
noncomputable section

def short (q : Fin 4) : Fin 2 := ⟨if q.val<2 then q.val else 3-q.val,by split <;> omega⟩
def baseShift (a : Fin 9) (q : Fin 4) : Fin 9 :=
  if q.val<2 then a else a+Fin.ofNat 9 (q.val+3)

def siteMap (a : Fin 9) (q : Fin 4) (i : Fin 11) : Fin 11 :=
  if h : i.val<9 then shellIndex (baseShift a q + (⟨i.val,h⟩:Fin 9))
  else if q.val<2 then i else if i=9 then 10 else 9

/-- Only the nine cyclic labels and the two actual shared joints are renamed.
The cone or its pricing operator is never reevaluated under rotations. -/
private theorem face_labels (a : Fin 9) (q : Fin 4) (j : Fin 11) :
    ∃ f : Fin 11, ∀ t : Fin 3, ∃ u : Fin 3,
      siteMap a q (zeroFace 0 ((short q).val+3) j t) = zeroFace a (q.val+3) f u := by
  have all : ∀ q : Fin 4, ∀ a : Fin 9, ∀ j : Fin 11, ∃ f : Fin 11, ∀ t : Fin 3, ∃ u : Fin 3,
      siteMap a q (zeroFace 0 ((short q).val+3) j t) = zeroFace a (q.val+3) f u := by
    native_decide
  exact all q a j

private theorem index_comp {k : ℕ} (hk : k=9) (b : Fin k) (u i : Fin 9) :
    index hk (index hk b u) i = index hk b (u+i) := by
  subst k
  simp [index,add_assoc]

theorem canonical {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {B : Finset (Fin D.m)}
    (P : Data D.center B) (hk : P.size=9) (b : Fin P.size) (a : Fin 9) (q : Fin 4)
    (H : Marking P hk b (zeroFace a (q.val+3))) :
    Marking P hk (index hk b (baseShift a q)) (zeroFace 0 ((short q).val+3)) := by
  obtain ⟨site,hs,hf⟩ := H
  refine ⟨site ∘ siteMap a q,?_,?_⟩
  · intro i
    change site (siteMap a q (shellIndex i))=_
    have he : siteMap a q (shellIndex i)=shellIndex (baseShift a q+i) := by
      simp [siteMap,shellIndex,i.isLt]
    rw [he,hs]
    exact congrArg P.vertex (index_comp hk b (baseShift a q) i).symm
  · intro j
    obtain ⟨f,he⟩ := face_labels a q j
    obtain ⟨face,hface⟩ := hf f
    refine ⟨face,fun t => ?_⟩
    obtain ⟨u,hu⟩ := he t
    change site (siteMap a q _)∈face.val
    rw [hu]
    exact hface u

end
end DiskCovering.N30.Lower.Classification.TwoFanNormalized
