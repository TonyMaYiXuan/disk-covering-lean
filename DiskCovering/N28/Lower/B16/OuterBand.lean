module

public import DiskCovering.N28.Lower.B16.FlatLayers
public import DiskCovering.N28.Lower.Classification.ActualWord

@[expose] public section

namespace DiskCovering.N28.Lower.B16.Classification.ActualCentral
open DiskCovering.N28.Lower.Classification.ActualCentral (Frame)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical

noncomputable section
variable {n : ℕ} {d : Fin n → Point} {C : BoundaryCycle d} {σ : ℝ} (F : Frame d σ C)

/-- The actual owner neighbors of a shell site are precisely the interior
entries of its positive exterior link path. Owner ears are allowed. -/
theorem Frame.owner_neighbors (hQ : originalBlock F.root = interiorSites d) (i : Fin F.rim.size) :
    neighbors d (F.rim.vertex i) ∩ unitBoundaryCells d =
      Finset.univ.image (fun j : Fin (F.advance i+1) => C.owner (F.ownerAt hQ i j)) := by
  let P := F.star i
  have interior (a : Fin F.rim.size) : F.rim.vertex a ∈ interiorSites d :=
    originalBlock_subset F.root (Finset.mem_inter.mp (F.rim.vertex_mem a)).1
  have internal {a : Fin P.length} (ha : P.vertex a ∈ unitBoundaryCells d) :
      ∃ j : Fin (F.advance i+1), P.vertex a = C.owner (F.ownerAt hQ i j) := by
    have hfirst : a.val ≠ 0 := by
      intro h
      have e : a = ⟨0,by have := P.length_ge_two; omega⟩ := Fin.ext h
      rw [e,P.first_eq] at ha
      exact mem_interiorSites.mp (interior _) ha
    have hlast : a.val+1 < P.length := by
      by_contra! h
      have e : a = ⟨P.length-1,by have := P.length_ge_two; omega⟩ := Fin.ext (by
        change a.val=P.length-1
        have := a.isLt
        omega)
      rw [e,P.last_eq] at ha
      exact mem_interiorSites.mp (interior _) ha
    let j : Fin (F.advance i+1) := ⟨a.val-1,by
      have := F.star_three i
      change _ < P.length-3+1
      change 3 ≤ P.length at this
      omega⟩
    refine ⟨j,?_⟩
    rw [F.ownerAt_eq]
    exact congrArg P.vertex (Fin.ext (by change a.val=a.val-1+1; omega))
  ext x
  constructor
  · rintro hx
    obtain ⟨hna,hxo⟩ := Finset.mem_inter.mp hx
    obtain ⟨f,hv,hx⟩ := neighbor_has_face F.diagram.normalized (mem_interiorSites.mp (interior i)) hna
    have hf : ¬ f.val ⊆ originalBlock F.root := fun h =>
      mem_interiorSites.mp (originalBlock_subset F.root (h hx)) hxo
    obtain ⟨k,hk⟩ := P.face_complete f hf hv
    rw [←hk,P.face_vertices] at hx
    rcases Finset.mem_insert.mp hx with rfl|hr
    · exact (mem_interiorSites.mp (interior i) hxo).elim
    · have provide {a : Fin P.length} (e : x=P.vertex a) :
          x ∈ Finset.univ.image (fun j : Fin (F.advance i+1) => C.owner (F.ownerAt hQ i j)) := by
        obtain ⟨j,hj⟩ := internal (e ▸ hxo)
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj.symm.trans e.symm⟩
      rcases Finset.mem_insert.mp hr with h|h
      · exact provide h
      · exact provide (Finset.mem_singleton.mp h)
  · rintro hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    let a := F.slot i j
    have ha : a.val+1<P.length := by
      have hj := j.isLt
      have hlen := F.star_three i
      change j.val < P.length-3+1 at hj
      change 3 ≤ P.length at hlen
      change j.val+1+1 < P.length
      omega
    let k : Fin (P.length-1) := ⟨a.val,by omega⟩
    refine Finset.mem_inter.mpr ⟨?_,C.owner_boundary _⟩
    rw [F.ownerAt_eq,mem_neighbors]
    refine ⟨(P.vertex_ne a).symm,(P.face k).witness,?_,?_⟩
    · exact (P.face k).witness_mem F.diagram.normalized.no_three_collinear _ (by rw [P.face_vertices]; simp)
    · exact (P.face k).witness_mem F.diagram.normalized.no_three_collinear _ (by
        change P.vertex a ∈ (P.face k).val
        rw [P.face_vertices]
        simp [k])

/-- The complete shell degree splits into the degree inside the original
block and one actual owner for each vertex of the exterior path. -/
theorem Frame.shell_degree (hQ : originalBlock F.root = interiorSites d) (i : Fin F.rim.size) :
    (neighbors d (F.rim.vertex i)).card =
      (neighbors d (F.rim.vertex i) ∩ originalBlock F.root).card + F.advance i+1 := by
  let N := neighbors d (F.rim.vertex i)
  have h := Finset.card_sdiff_add_card_inter N (unitBoundaryCells d)
  have sdiff : N \ unitBoundaryCells d = N ∩ originalBlock F.root := by
    rw [hQ]
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_inter,mem_interiorSites]
  rw [sdiff,(Frame.owner_neighbors F) hQ] at h
  have inj : Function.Injective (fun j : Fin (F.advance i+1) => C.owner (F.ownerAt hQ i j)) := by
    intro a b hab
    change C.owner (F.ownerAt hQ i a)=C.owner (F.ownerAt hQ i b) at hab
    rw [F.ownerAt_eq,F.ownerAt_eq] at hab
    have e := congrArg Fin.val ((F.star i).vertex.injective hab)
    change a.val+1=b.val+1 at e
    exact Fin.ext (by omega)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at h
  change N.card=(N ∩ originalBlock F.root).card+F.advance i+1
  omega

end
end DiskCovering.N28.Lower.B16.Classification.ActualCentral

namespace DiskCovering.N28.Lower.B16.FlatLayers
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral
open scoped Classical

/-- With ten shell sites the exterior word is forced by the actual inner
degree at every shell position, since the original complete degree is six. -/
theorem advances_of_ten {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (F : Frame d σ C)
    (hb : C.count = 16) (hQ : originalBlock F.root = interiorSites d) (h10 : F.rim.size = 10)
    (hd : ∀ x ∉ unitBoundaryCells d,6 ≤ (neighbors d x).card) (i : Fin F.rim.size) :
    (neighbors d (F.rim.vertex i) ∩ originalBlock F.root).card + F.advance i = 5 := by
  have hi : F.rim.vertex i ∈ interiorSites d :=
    originalBlock_subset F.root (Finset.mem_inter.mp (F.rim.vertex_mem i)).1
  have h := six F hb hQ h10 hd _ hi
  rw [(DiskCovering.N28.Lower.B16.Classification.ActualCentral.Frame.shell_degree F) hQ i] at h
  omega

private theorem cycle_triangle_free : ∀ a b c : Fin 16,
    (b=a+1 ∨ a=b+1) → (c=a+1 ∨ a=c+1) → (c=b+1 ∨ b=c+1) → False := by decide +kernel

/-- All exterior owner edges at ten shell sites are consecutive edges;
there can be no original pure-owner face. -/
theorem no_ear_of_ten {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (F : Frame d σ C)
    (hb : C.count = 16) (hQ : originalBlock F.root = interiorSites d) (h10 : F.rim.size = 10)
    (hd : ∀ x ∉ unitBoundaryCells d,6 ≤ (neighbors d x).card) : IsEmpty (OwnerFace d) := by
  have hlimit := owner_chord_budget F hb hQ hd
  have hz : (edges d (unitBoundaryCells d) \ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C)).card=0 := by omega
  have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hz)
  refine ⟨fun t => ?_⟩
  let port := finCongr hb.symm
  have step (a : Fin 16) : port (a+1)=C.next (port a) := by
    apply Fin.ext
    change (a.val+1)%16=(a.val+1)%C.count
    rw [hb]
  obtain ⟨x,y,z,hxy,hxz,hyz,hxyz⟩ := Finset.card_eq_three.mp t.val.card
  have mx : x∈t.val.val := by rw [hxyz]; simp
  have my : y∈t.val.val := by rw [hxyz]; simp
  have mz : z∈t.val.val := by rw [hxyz]; simp
  obtain ⟨a,ha⟩ := (C.owner_range x).mp (t.prop mx)
  obtain ⟨b,hb'⟩ := (C.owner_range y).mp (t.prop my)
  obtain ⟨c,hc⟩ := (C.owner_range z).mp (t.prop mz)
  have link {x y : Fin 28} {a b : Fin C.count} (hxy : x≠y) (hx : x∈t.val.val) (hy : y∈t.val.val)
      (ha : C.owner a=x) (hb : C.owner b=y) :
      port.symm b=port.symm a+1 ∨ port.symm a=port.symm b+1 := by
    have he := hsub (face_pair_mem_edges (Finset.mem_filter.mpr ⟨t.val.prop,t.prop⟩)
      {x,y} (Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩) (by simp [hxy]))
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp he
    have h' : x∈(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) k := hk.symm ▸ Finset.mem_insert_self x {y}
    have h'' : y∈(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) k := hk.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    simp only [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,Finset.mem_insert,Finset.mem_singleton] at h' h''
    rw [←ha] at h'
    rw [←hb] at h''
    rcases h' with h'|h' <;> rcases h'' with h''|h''
    · exact (hxy (ha.symm.trans (h'.trans (h''.symm.trans hb)))).elim
    · rw [C.owner_injective h',C.owner_injective h'']
      exact Or.inl (port.symm_apply_eq.mpr (by rw [step,port.apply_symm_apply]))
    · rw [C.owner_injective h',C.owner_injective h'']
      exact Or.inr (port.symm_apply_eq.mpr (by rw [step,port.apply_symm_apply]))
    · exact (hxy (ha.symm.trans (h'.trans (h''.symm.trans hb)))).elim
  exact cycle_triangle_free _ _ _ (link hxy mx my ha hb') (link hxz mx mz ha hc) (link hyz my mz hb' hc)

end DiskCovering.N28.Lower.B16.FlatLayers
