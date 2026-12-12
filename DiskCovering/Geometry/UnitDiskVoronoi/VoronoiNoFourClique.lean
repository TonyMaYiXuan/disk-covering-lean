module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle



@[expose] public section

/-!
A nonredundant normalized planar Voronoi graph has no four-clique.
Every three-clique would be an original face. The four faces of a
tetrahedron have no free edge, contradicting the free-edge theorem for
the original finite Voronoi face family. All labels remain original.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open scoped Classical
noncomputable section

theorem no_four_clique {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) (hp : PrivateWitnesses c r)
    (v : Fin 4 ↪ Fin n)
    (hcomplete : ∀ i j : Fin 4,i≠j → VoronoiAdjacent c (v i) (v j)) : False := by
  have htriple (k : Fin 4) :
      ((Finset.univ.erase k).image v)∈voronoiFaces c := by
    have hh : ∀ k : Fin 4,∃ a b d : Fin 4,
        a≠b ∧ b≠d ∧ a≠d ∧ Finset.univ.erase k={a,b,d} := by decide +kernel
    obtain ⟨a,b,d,hab,hbd,had,he⟩ := hh k
    rw [he,Finset.image_insert,Finset.image_insert,Finset.image_singleton]
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces h hp
      (hcomplete a b hab) (hcomplete b d hbd) (hcomplete d a had.symm)
  let face : Fin 4→VoronoiFace c := fun k =>
    ⟨(Finset.univ.erase k).image v,htriple k⟩
  have hmem (i k : Fin 4) : v i∈(face k).val ↔ i≠k := by
    change v i∈(Finset.univ.erase k).image v ↔ i≠k
    constructor
    · intro hh
      obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hh
      have he : j=i := v.injective hji
      simpa only [he] using (Finset.mem_erase.mp hj).1
    · intro hik
      exact Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨hik,Finset.mem_univ _⟩,rfl⟩
  have hinj : Function.Injective face := by
    intro i j hij
    by_contra hne
    have hm := (hmem i j).mpr hne
    rw [←hij] at hm
    exact (hmem i i).mp hm rfl
  let S : Finset (VoronoiFace c) := Finset.univ.image face
  have hS : S.Nonempty := ⟨face 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨e,he⟩ := free_edge h S hS
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0<(S.filter (fun f=>touch f e)).card by omega)
  have hfm := Finset.mem_filter.mp hf
  obtain ⟨k,hk,hkf⟩ := Finset.mem_image.mp hfm.1
  have hs : e.src∈(face k).val := by
    rw [hkf]
    exact ((touch_iff f e).mp hfm.2).1
  have hd : e.dst∈(face k).val := by
    rw [hkf]
    exact ((touch_iff f e).mp hfm.2).2
  obtain ⟨a,ha,has⟩ := Finset.mem_image.mp hs
  obtain ⟨b,hb,hbd⟩ := Finset.mem_image.mp hd
  have hab : a≠b := by
    intro hab
    exact e.src_ne_dst ((has.symm.trans (congrArg v hab)).trans hbd)
  have hset : S.filter (fun f=>touch f e)=
      (Finset.univ.filter (fun j : Fin 4=>a≠j ∧ b≠j)).image face := by
    ext g
    constructor
    · intro hg
      have hgm := Finset.mem_filter.mp hg
      obtain ⟨j,hj,hjg⟩ := Finset.mem_image.mp hgm.1
      apply Finset.mem_image.mpr
      refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,hjg⟩
      · apply (hmem a j).mp
        rw [has,hjg]
        exact ((touch_iff g e).mp hgm.2).1
      · apply (hmem b j).mp
        rw [hbd,hjg]
        exact ((touch_iff g e).mp hgm.2).2
    · intro hg
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
      have hjm := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
      apply (touch_iff (face j) e).mpr
      rw [←has,←hbd]
      exact ⟨(hmem a j).mpr hjm.1,(hmem b j).mpr hjm.2⟩
  have htwo : (Finset.univ.filter (fun j : Fin 4=>a≠j ∧ b≠j)).card=2 := by
    have hh : ∀ a b : Fin 4,a≠b →
        (Finset.univ.filter (fun j : Fin 4=>a≠j ∧ b≠j)).card=2 := by decide +kernel
    exact hh a b hab
  rw [hset,Finset.card_image_of_injective _ hinj,htwo] at he
  omega

theorem not_four_adjacent {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) (hp : PrivateWitnesses c r) {a b d e : Fin n}
    (hab : VoronoiAdjacent c a b) (had : VoronoiAdjacent c a d)
    (hae : VoronoiAdjacent c a e) (hbd : VoronoiAdjacent c b d)
    (hbe : VoronoiAdjacent c b e) (hde : VoronoiAdjacent c d e) : False := by
  have symm {u v : Fin n} (huv : VoronoiAdjacent c u v) : VoronoiAdjacent c v u := by
    obtain ⟨hne,p,hu,hv⟩ := huv
    exact ⟨hne.symm,p,hv,hu⟩
  have hba := symm hab
  have hda := symm had
  have hea := symm hae
  have hdb := symm hbd
  have heb := symm hbe
  have hed := symm hde
  let v : Fin 4→Fin n := ![a,b,d,e]
  have hc : ∀ i j : Fin 4,i≠j → VoronoiAdjacent c (v i) (v j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v]
  have hi : Function.Injective v := by
    intro i j hij
    by_contra hne
    exact (hc i j hne).1 hij
  exact no_four_clique h hp ⟨v,hi⟩ hc


end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
