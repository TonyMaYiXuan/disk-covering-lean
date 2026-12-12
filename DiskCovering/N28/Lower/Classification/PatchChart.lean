module

public import DiskCovering.N28.Lower.Classification.AnnularReading
public import DiskCovering.N28.Lower.Classification.PatchSearch

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OneDeepPatch
open DiskCovering.N28.Lower.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.Classification.AnnularReading
open scoped Classical

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

def label (A : Frame d σ C) {k : ℕ} {rev : Bool} (S : Reading k A.rim.size rev) (i : Fin k) := A.rim.vertex (S.map i)

structure Chart (A : Frame d σ C) (size : Nat) where
  node : Fin size ↪ Fin 28
  image : Finset.univ.map node=originalBlock A.root

/-- Enumerate the original shell vertices in archive order and append
the unique deep site. -/
def chart {k : Nat} [NeZero k] {rev : Bool} (S : Reading k A.rim.size rev) {z : Fin 28} (deep : deepSites d={z}) : Chart A (k+1) := by
  let v (i : Fin (k+1)) := if h : i.val<k then label A S ⟨i.val,h⟩ else z
  have not_shell (j : Fin k) : label A S j≠z := by
    intro eq
    have h : z∈deepSites d := by simp [deep]
    exact (Finset.mem_sdiff.mp h).2 (eq ▸ (Finset.mem_inter.mp (A.rim.vertex_mem (S.map j))).2)
  have label_of_lt (i : Fin (k+1)) (hi : i.val < k) : v i = label A S ⟨i.val, hi⟩ :=
    dite_eq_left hi
  have label_of_ge (i : Fin (k+1)) (hi : ¬i.val < k) : v i = z :=
    dite_eq_right hi
  have One : Function.Injective v := by
    intro i j eq
    by_cases a : i.val<k <;> by_cases b : j.val<k
    · have h : Function.Injective (label A S) := A.rim.vertex.injective.comp S.map.injective
      have e : (⟨i.val, a⟩ : Fin k) = ⟨j.val, b⟩ :=
        h ((label_of_lt i a).symm.trans (eq.trans (label_of_lt j b)))
      exact Fin.ext (congrArg (fun a : Fin k => a.val) e)
    · exact False.elim (not_shell ⟨i.val,a⟩
        ((label_of_lt i a).symm.trans (eq.trans (label_of_ge j b))))
    · exact False.elim (not_shell ⟨j.val,b⟩
        ((label_of_lt j b).symm.trans (eq.symm.trans (label_of_ge i a))))
    · apply Fin.ext; have hi:=i.isLt; have hj:=j.isLt; omega
  refine ⟨⟨v,One⟩,?_⟩
  ext x
  constructor
  · rintro hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
    change v i∈_
    by_cases a : i.val<k
    · rw [label_of_lt i a]
      exact (Finset.mem_inter.mp (A.rim.vertex_mem (S.map ⟨i.val,a⟩))).1
    · rw [label_of_ge i a]
      exact A.deep (show z∈deepSites d by simp [deep])
  · intro hx
    by_cases sh : x∈shellSites d
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (A.rim.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨hx,sh⟩)
      let i:=S.map.symm j
      refine Finset.mem_map.mpr ⟨⟨i.val,by have:=i.isLt; omega⟩,Finset.mem_univ _,?_⟩
      change v _=_
      rw [label_of_lt _ i.isLt]
      change A.rim.vertex (S.map (S.map.symm j)) = A.rim.vertex j
      rw [Equiv.apply_symm_apply]
    · have vz : x∈deepSites d:=Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root hx,sh⟩
      have eq : x=z:=by simpa only [deep,Finset.mem_singleton] using vz
      refine Finset.mem_map.mpr ⟨⟨k,by omega⟩,Finset.mem_univ _,?_⟩
      simpa [v] using eq.symm

namespace Chart
variable {size : Nat} (T : Chart A size)
def push (f : Finset (Fin size)) := f.map T.node
def pull (l : Finset (Fin 28)) := Finset.univ.filter (fun i=>T.node i∈l)
def patch := ((Finset.univ : Finset (Fin size)).powersetCard 3).filter fun t=>T.push t∈faceSets d (originalBlock A.root)

theorem push_pull {f : Finset (Fin 28)} (h : f⊆originalBlock A.root) : T.push (T.pull f)=f := by
  ext x
  constructor
  · rintro h
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h
    exact (Finset.mem_filter.mp hi).2
  · intro hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp (T.image.symm ▸ h hx)
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩

theorem push_inj : Function.Injective T.push := by
  intro a b h
  exact Finset.map_injective _ h

theorem push_patch : T.patch.image T.push=faceSets d (originalBlock A.root) := by
  ext f
  constructor
  · rintro hm
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hm
    exact (Finset.mem_filter.mp ht).2
  · intro hf
    have eq:=T.push_pull (Finset.mem_filter.mp hf).2
    have three : (T.pull f).card=3 := by
      rw [←Finset.card_map T.node]
      change (T.push (T.pull f)).card=_
      rw [eq]; exact face_card_three hf
    exact Finset.mem_image.mpr ⟨T.pull f,Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,three⟩,eq.symm ▸ hf⟩,eq⟩

theorem count :
    T.patch.card+A.rim.size+2=2*(originalBlock A.root).card := by
  rw [←Finset.card_image_of_injective T.patch T.push_inj,T.push_patch]
  have h := A.faces
  omega

theorem subset_push {e f : Finset (Fin size)} : T.push e⊆T.push f ↔ e⊆f := by
  constructor
  · intro h u hu
    have v:=h (Finset.mem_map.mpr ⟨u,hu,rfl⟩)
    obtain ⟨j,hj,eq⟩:=Finset.mem_map.mp v
    exact (T.node.injective eq) ▸ hj
  · intro h; exact Finset.map_subset_map.mpr h

def cofaces (X : Finset (Finset (Fin size))) (e : Finset (Fin size)) := X.filter (e⊆·)

theorem mapped_incidence (e : Finset (Fin size)) :
    (cofaces T.patch e).image T.push=(faceSets d (originalBlock A.root)).filter (T.push e⊆·) := by
  rw [←T.push_patch]
  ext f
  constructor
  · rintro h
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨hx,he⟩:=Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t,hx,rfl⟩,T.subset_push.mpr he⟩
  · intro h
    obtain ⟨hm,he⟩:=Finset.mem_filter.mp h
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,T.subset_push.mp he⟩,rfl⟩

theorem incidence (e : Finset (Fin size)) (hedge : T.push e∈edges d (originalBlock A.root)) :
    (cofaces T.patch e).card=if T.push e∈boundaryPairs d (originalBlock A.root) then 1 else 2 := by
  rw [←Finset.card_image_of_injective (cofaces T.patch e) T.push_inj,T.mapped_incidence]
  exact original_edge_incidence A.diagram.normalized A.root A.rootDeep A.deep
    (by have:=A.ten; omega) _ hedge

/-- All cofaces of an integer-labeled edge of the real patch. This does
not require assuming in advance that the edge is realized. -/
theorem physical_edge (e : Finset (Fin size)) (h2 : e∈(Finset.univ : Finset (Fin size)).powersetCard 2)
    (active : T.push e∈boundaryPairs d (originalBlock A.root) ∨ 0<(cofaces T.patch e).card) :
    T.push e∈edges d (originalBlock A.root) := by
  rcases active with he|hc
  · exact boundaryPairs_subset A.diagram.normalized (originalBlock A.root) he
  · obtain ⟨f,hf⟩:=Finset.card_pos.mp hc
    obtain ⟨inPatch,sub⟩:=Finset.mem_filter.mp hf
    exact face_pair_mem_edges (Finset.mem_filter.mp inPatch).2 _ (T.subset_push.mpr sub)
      (by simpa only [push,Finset.card_map] using (Finset.mem_powersetCard.mp h2).2)

end Chart
end
end DiskCovering.N28.Lower.Classification.OneDeepPatch
