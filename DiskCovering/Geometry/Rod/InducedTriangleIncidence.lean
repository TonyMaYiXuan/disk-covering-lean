module

public import DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle

@[expose] public section

/-! Counting actual faces by their third ORIGINAL label.  Both directions
use the entire induced vertex set: a three-clique gives a real face by
nonredundancy, and every original incident face supplies its unique third
label.  No guessed triangle list or cardinality-only relabeling is used. -/

namespace DiskCovering.Geometry.Rod.InducedTriangleIncidence
open DiskCovering.Geometry.UnitDiskVoronoi (PrivateWitnesses)

open DiskCovering.Geometry.UnitDiskVoronoi Radial.RadialNormalization CentralPatch.CentralPatchIncidence
open scoped Classical
noncomputable section

theorem common_neighbors_card {n k : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) (hprivate : PrivateWitnesses c r)
    (Q : Finset (Fin n)) (label : Fin k ↪ Fin n)
    (himage : Finset.univ.image label=Q) {a b : Fin k}
    (hab : VoronoiAdjacent c (label a) (label b)) :
    (Finset.univ.filter (fun v : Fin k=>
      VoronoiAdjacent c (label a) (label v) ∧
      VoronoiAdjacent c (label b) (label v))).card=
        (pairFaces c Q (label a) (label b)).card := by
  classical
  let T : Finset (Fin k):=Finset.univ.filter (fun v=>
    VoronoiAdjacent c (label a) (label v) ∧ VoronoiAdjacent c (label b) (label v))
  let triple : Fin k→Finset (Fin n):=fun v=>{label a,label b,label v}
  have hlabel (v : Fin k) : label v∈Q := by
    rw [←himage]
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
  have hinj : Set.InjOn triple T := by
    intro v hv w hw he
    have hv':=(Finset.mem_filter.mp hv).2
    have hmem : label v∈({label a,label b,label w} : Finset (Fin n)) := by
      change label v∈triple w
      rw [←he]
      simp [triple]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with hva | hvb | hvw
    · exact False.elim (hv'.1.1 hva.symm)
    · exact False.elim (hv'.2.1 hvb.symm)
    · exact label.injective hvw
  have hfaces : T.image triple=
      (pairFaces c Q (label a) (label b)).image Subtype.val := by
    ext s
    constructor
    · intro hs
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hs
      have hv':=(Finset.mem_filter.mp hv).2
      have hva : VoronoiAdjacent c (label v) (label a) := by
        obtain ⟨hne,w,hwa,hwv⟩:=hv'.1
        exact ⟨hne.symm,w,hwv,hwa⟩
      have hf : triple v∈voronoiFaces c :=
        UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
          h hprivate hab hv'.2 hva
      let f : VoronoiFace c:=⟨triple v,hf⟩
      apply Finset.mem_image.mpr
      refine ⟨f,?_,rfl⟩
      apply mem_pairFaces.mpr
      refine ⟨?_,by simp [f,triple],by simp [f,triple]⟩
      intro i hi
      change i∈({label a,label b,label v} : Finset (Fin n)) at hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> exact hlabel _
    · intro hs
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hs
      change VoronoiFace c at f
      have hh:=mem_pairFaces.mp hf
      obtain ⟨d,hd,hda,hdb⟩:=face_exists_third_label f (label a) (label b)
      have hdQ:=hh.1 hd
      rw [←himage] at hdQ
      obtain ⟨v,hv,hvd⟩:=Finset.mem_image.mp hdQ
      have hav : VoronoiAdjacent c (label a) (label v) := by
        refine ⟨?_,f.witness,f.witness_mem h.no_three_collinear _ hh.2.1,?_⟩
        · rw [hvd]
          exact hda.symm
        · rw [hvd]
          exact f.witness_mem h.no_three_collinear _ hd
      have hbv : VoronoiAdjacent c (label b) (label v) := by
        refine ⟨?_,f.witness,f.witness_mem h.no_three_collinear _ hh.2.2,?_⟩
        · rw [hvd]
          exact hdb.symm
        · rw [hvd]
          exact f.witness_mem h.no_three_collinear _ hd
      apply Finset.mem_image.mpr
      refine ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hav,hbv⟩,?_⟩
      have hface:=UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three h f hab.1
        hav.1 hbv.1 hh.2.1 hh.2.2 (by simpa only [hvd] using hd)
      exact hface.symm
  calc
    _ = T.card := rfl
    _ = (T.image triple).card := (Finset.card_image_of_injOn hinj).symm
    _ = ((pairFaces c Q (label a) (label b)).image Subtype.val).card := by rw [hfaces]
    _ = _ := Finset.card_image_of_injective _ Subtype.val_injective


end
end DiskCovering.Geometry.Rod.InducedTriangleIncidence
