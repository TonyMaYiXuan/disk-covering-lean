module

public import DiskCovering.N24.Lower.B16.RoutedFans

@[expose] public section

namespace DiskCovering.N24.Lower.B16.RoutedIncidence
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B16.RoutedFans DiskCovering.N24.Lower.B16.OriginalRodLabels

variable {N : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover N R)

def FaceMatch (s : ℕ→Fin D.m) (fs : List (List ℕ)) : Prop :=
  ∀ face∈fs,∃ g : D.Face,∀ v∈face,s v∈g.val

theorem choose_faces (es : List (V×V)) (s : ℕ→Fin D.m) (filler : D.Face)
    (matched : FaceMatch D s (rodFaces es)) :
    ∃ g : Face→D.Face,∀ f j,(faceNode f,siteNode j)∈es → s j.val∈(g f).val := by
  classical
  have get (f : Face) : ∃ g : D.Face,∀ j∈slot es f,s j∈g.val := by
    by_cases h : slot es f=[]
    · exact ⟨filler,by simp [h]⟩
    · exact matched _ (List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨f,List.mem_finRange _,rfl⟩,by cases e : slot es f <;> simp_all⟩)
  choose g hg using get
  refine ⟨g,?_⟩
  intro f j he
  exact hg f _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨he,by simp [faceNode]⟩,rfl⟩)

theorem filler {r : ℝ} (A : RadialStrictVoronoiCover 24 r) (C : ActualAnnulus A) : Nonempty A.Face := by
  have h:=C.face_count
  have pos : 0<(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets A.center (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock C.root)).card := by omega
  obtain ⟨f,hf⟩:=Finset.card_pos.mp pos
  exact ⟨⟨f,(Finset.mem_filter.mp hf).1⟩⟩

theorem matching {f p k a t} (fit : Fits f p k a t) (s : ℕ→Fin D.m)
    (actual : ∀ tri∈full f p k,∃ g : D.Face,∀ j∈tri,s j∈g.val) :
    FaceMatch D (fun j=>s (permute a j)) t.faces :=
  on_original D fit s actual

end DiskCovering.N24.Lower.B16.RoutedIncidence
