module

public import DiskCovering.N16.Lower.Classification.CanonicalFaceBinding

@[expose] public section

/-! Shared-edge orientation for the canonical actual-face rows. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular cross vsub)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem canonicalFaces_shared_edge_opposite {centers : Fin 16 → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f : Face) (hfmem : f ∈ canonicalFaces centers)
    (g : Face) (hgmem : g ∈ canonicalFaces centers) (hfg : f ≠ g)
    (a b c d : Fin 16) (hf : faceVertices f = {a.val,b.val,c.val})
    (hg : faceVertices g = {a.val,b.val,d.val}) :
    cross (vsub (centers b) (centers a)) (vsub (centers c) (centers a)) *
      cross (vsub (centers b) (centers a)) (vsub (centers d) (centers a)) < 0 := by
  classical
  have hfact := (canonicalFaces_complete centers f).mp hfmem
  have hgact := (canonicalFaces_complete centers g).mp hgmem
  have hfb := actualFace_bounds hfact
  have hgb := actualFace_bounds hgact
  have hfcard : (faceVertices f).card = 3 := by
    have h01 : f.1 ≠ f.2.1 := by omega
    have h02 : f.1 ≠ f.2.2 := by omega
    have h12 : f.2.1 ≠ f.2.2 := by omega
    simp [faceVertices, h01, h02, h12]
  have hgcard : (faceVertices g).card = 3 := by
    have h01 : g.1 ≠ g.2.1 := by omega
    have h02 : g.1 ≠ g.2.2 := by omega
    have h12 : g.2.1 ≠ g.2.2 := by omega
    simp [faceVertices, h01, h02, h12]
  rw [hf] at hfcard
  rw [hg] at hgcard
  have hfd := Finset.card_triple_eq_three_iff.mp hfcard
  have hgd := Finset.card_triple_eq_three_iff.mp hgcard
  have hab : a ≠ b := fun h => hfd.1 (congrArg Fin.val h)
  have hac : a ≠ c := fun h => hfd.2.1 (congrArg Fin.val h)
  have hbc : b ≠ c := fun h => hfd.2.2 (congrArg Fin.val h)
  have had : a ≠ d := fun h => hgd.2.1 (congrArg Fin.val h)
  have hbd : b ≠ d := fun h => hgd.2.2 (congrArg Fin.val h)
  let F : VoronoiFace centers := ⟨rowSites f, actualFace_sites_mem hfact⟩
  let G : VoronoiFace centers := ⟨rowSites g, actualFace_sites_mem hgact⟩
  have hfaces : F ≠ G := by
    intro heq
    apply hfg
    apply sorted_rows_eq_of_sites hfb hgb
    exact congrArg Subtype.val heq
  have hfm (i : Fin 16) (hi : i.val ∈ faceVertices f) : i ∈ F.val :=
    (rowSites_mem_iff f (by omega) (by omega) hfb.2.2 i).mpr hi
  have hgm (i : Fin 16) (hi : i.val ∈ faceVertices g) : i ∈ G.val :=
    (rowSites_mem_iff g (by omega) (by omega) hgb.2.2 i).mpr hi
  exact F.distinct_shared_pair_opposite hinj hnoThree hnoFour hnoBoundary G hfaces
    hab hac hbc had hbd
    (hfm a (by rw [hf]; simp)) (hfm b (by rw [hf]; simp))
    (hfm c (by rw [hf]; simp)) (hgm a (by rw [hg]; simp))
    (hgm b (by rw [hg]; simp)) (hgm d (by rw [hg]; simp))

end
end DiskCovering.N16.Lower.Classification
