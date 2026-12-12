module

public import DiskCovering.N28.Lower.B17.Sectors.Filling
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Sectors
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Geometry.Radial.BoundaryFaceOrientation DiskCovering.N28.Lower.B17.FanSpan Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

private theorem window :
    (∀ (i : Fin 17) (m : Fin 6),i=8+(Fin.ofNat 17 m.val) ∨ 8=i+(Fin.ofNat 17 m.val) → 2 ≤ i.val ∧ i.val≤14) ∧
    (∀ i j : Fin 17,2 ≤ i.val → i.val≤8 → i≤j → j≠i →
      j=i+1 ∨ i=j+1 ∨ j=i+1+1 ∨ i=j+1+1 → j=i+1 ∨ j=i+1+1) :=by decide +kernel

include A in
/-- The two original faces on an interior-to-owner edge have distinct third
labels. Both could be owners only if the incident nonowner had another
interior neighbor, since the leftmost two-step fan would close an outer triangle. -/
theorem interior_neighbor (h : C.count=17) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    {y : Fin 28} (yi : y∉unitBoundaryCells d) (o : Fin C.count) (yo : VoronoiAdjacent d y (C.owner o)) :
    ∃ z∈interiorSites d,VoronoiAdjacent d y z :=by
  by_contra none
  have own {z : Fin 28} (near : VoronoiAdjacent d y z) : z∈unitBoundaryCells d:=by
    by_contra zi
    exact none ⟨z,mem_interiorSites.mpr zi,near⟩
  let e : Fin 17≃Fin C.count:=(Equiv.addRight (-8:Fin 17)).trans (DiskCovering.N28.Lower.B17.FanSpan.rotate h o)
  let v:=fun j=>C.owner (e j)
  have eight : e 8=o:=by simp [e,DiskCovering.N28.Lower.B17.OneEar.rotate_zero]
  have step (j : Fin 17) : C.next (e j)=e (j+1):=by
    change C.next (DiskCovering.N28.Lower.B17.FanSpan.rotate h o (j + (-8)))=DiskCovering.N28.Lower.B17.FanSpan.rotate h o (j+1 + (-8))
    rw [DiskCovering.N28.Lower.B17.FanSpan.rotate_next]
    exact congrArg (DiskCovering.N28.Lower.B17.FanSpan.rotate h o) (by abel)
  have walk (j : Fin 17) (n : Nat) : visit (e j) n=e (j+Fin.ofNat 17 n) := by
    induction n with
    | zero => simp only [visit, Function.iterate_zero_apply, show Fin.ofNat 17 0 = 0 from rfl, add_zero]
    | succ n ih =>
      have next : Fin.ofNat 17 (n+1) = Fin.ofNat 17 n + 1 := by
        apply Fin.ext
        simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one]
        omega
      rw [visit_succ, ih, step, next, add_assoc]
  let J:=Finset.univ.filter (fun i : Fin 17=>VoronoiAdjacent d y (v i))
  have jm:(8:Fin 17)∈J:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [v,eight] using yo⟩
  let i:=J.min' ⟨8,jm⟩
  have im : i∈J:=Finset.min'_mem _ _
  have low {j} (jmem:j∈J) : i≤j:=Finset.min'_le _ _ jmem
  have ix:=Finset.mem_filter.mp im |>.2
  have place : 2 ≤ i.val ∧ i.val≤14:=by
    by_cases eq:i=8
    · rw [eq];decide
    have eo:e 8≠e i:=e.injective.ne (Ne.symm eq)
    obtain ⟨m,_,up,hit⟩:=short_side hn h eo (x:=y) (by rw [eight];exact yo.symm) ix.symm
    apply window.1 i ⟨m,by omega⟩
    simp only [walk,e.injective.eq_iff] at hit
    exact hit.elim (fun z=>Or.inl z.symm) (fun z=>Or.inr z.symm)
  let a:=e i
  let x:=v i
  have i8 : i.val≤8:=low jm
  have vertex (f : VoronoiFace d) (fy:y∈f.val) (fx:x∈f.val) :
      ∃ j : Fin 17,(j=i+1 ∨ j=i+1+1) ∧ f.val={y,x,v j}:=by
    obtain ⟨t,ft,ty,tx⟩:=face_exists_third_label f y x
    have yt : VoronoiAdjacent d y t:=⟨ty.symm,f.witness,f.witness_mem hn.no_three_collinear _ fy,f.witness_mem hn.no_three_collinear _ ft⟩
    obtain ⟨b,bv⟩:=(C.owner_range t).mp (own yt)
    let j:=e.symm b
    have label : v j=t:=by dsimp only [v,j];rw [e.apply_symm_apply,bv]
    have ji:j≠i:=fun eq=>tx (label.symm.trans (congrArg v eq))
    have fj : C.owner (e j) ∈ f.val := by change v j ∈ f.val; rwa [label]
    have near:=DiskCovering.N28.Lower.B17.Several.near hn h f (e i) (e j) (e.injective.ne ji.symm) fx fj
    simp only [Classification.OwnerEarPairs.Near,step,e.injective.eq_iff] at near
    have mem:j∈J:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,label.symm ▸ yt⟩
    exact ⟨j,window.2 i j place.1 i8 (low mem) ji near,by rw [label];exact face_vertices_of_three hn f ix.1 ty.symm tx.symm fy fx ft⟩
  obtain ⟨f,g,ne,pair⟩:=Finset.card_eq_two.mp (interior_pair_faces_card hn yi ix)
  have incident {u : VoronoiFace d} (hu : u ∈ ({f,g} : Finset (VoronoiFace d))) :
      y ∈ u.val ∧ x ∈ u.val := by
    have mem : u ∈ Finset.univ.filter (fun f : VoronoiFace d => y ∈ f.val ∧ x ∈ f.val) := pair.symm ▸ hu
    exact (Finset.mem_filter.mp mem).2
  have fm := incident (show f ∈ ({f,g} : Finset (VoronoiFace d)) by simp)
  have gm := incident (show g ∈ ({f,g} : Finset (VoronoiFace d)) by simp)
  obtain ⟨j,js,jf⟩:=vertex f fm.1 fm.2
  obtain ⟨k,ks,kg⟩:=vertex g gm.1 gm.2
  have jk : j≠k:=fun eq=>ne (Subtype.ext (jf.trans ((congrArg (fun u=>({y,x,v u}:Finset _)) eq).trans kg.symm)))
  have first : ∃ l : VoronoiFace d,l.val={y,x,v (i+1)}:=by
    rcases js with j1|j2 <;> rcases ks with k1|k2
    · exact (jk (j1.trans k1.symm)).elim
    · exact ⟨f,j1 ▸ jf⟩
    · exact ⟨g,k1 ▸ kg⟩
    · exact (jk (j2.trans k2.symm)).elim
  have second : ∃ l : VoronoiFace d,l.val={y,x,v (i+1+1)}:=by
    rcases js with j1|j2 <;> rcases ks with k1|k2
    · exact (jk (j1.trans k1.symm)).elim
    · exact ⟨g,k2 ▸ kg⟩
    · exact ⟨f,j2 ▸ jf⟩
    · exact (jk (j2.trans k2.symm)).elim
  obtain ⟨l,vl⟩:=first
  obtain ⟨s,vs⟩:=second
  have circle (u : Fin 17) : VoronoiAdjacent d (v u) (v (u+1)):=by
    have h := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent C) (by omega) (e u)
    change VoronoiAdjacent d (C.owner (e u)) (C.owner (C.next (e u))) at h
    rwa [step] at h
  have nx : v (i+1+1)≠x:= (C.owner_injective.comp e.injective).ne ((show ∀ u:Fin 17,u+1+1≠u by decide) i)
  have seam : VoronoiAdjacent d (v (i+1+1)) x:=⟨nx,s.witness,
    s.witness_mem hn.no_three_collinear _ (by rw [vs];simp),s.witness_mem hn.no_three_collinear _ (by rw [vs];simp)⟩
  obtain ⟨f',vertices⟩:=Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face A.diagram.normalized hp
    (circle i) (circle _) seam
  have edgeface (g : VoronoiFace d) (left:x∈g.val) (right:v (i+1)∈g.val) :=
    boundary_face_directed C hn (by norm_num [upperRadius,upperRadiusQ]) (e i) g left
      (by rw [step];exact right)
  have eq:=directed_edge_unique hn l f' _ (edgeface l (by rw [vl];simp) (by rw [vl];simp))
    (edgeface f' (by rw [vertices];simp [x]) (by rw [vertices];simp))
  have hit : y∈f'.val:=eq ▸ (show y∈l.val by rw [vl];simp)
  rw [vertices] at hit
  simp only [Finset.mem_insert,Finset.mem_singleton] at hit
  exact hit.elim (fun z=>yi (z.symm ▸ C.owner_boundary _))
    (fun fix=>fix.elim (fun z=>yi (z.symm ▸ C.owner_boundary _)) (fun z=>yi (z.symm ▸ C.owner_boundary _)))

/-- The unique interior label outside a ten-site block is physically adjacent
to the original central block; it cannot form a separate interior component. -/
theorem touches (h : C.count=17) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (missing : originalBlock A.root≠interiorSites d) :
    ∃ y∈interiorSites d, y∉originalBlock A.root ∧ ∃ z∈originalBlock A.root, VoronoiAdjacent d z y:=by
  let Q:=originalBlock A.root
  have sub : Q⊆interiorSites d:=originalBlock_subset A.root
  have count:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h] at count
  have small:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,missing⟩)
  have ten:=A.ten
  have size:(interiorSites d \ Q).card=1:=by rw [Finset.card_sdiff_of_subset sub];dsimp only [Q] at *;omega
  obtain ⟨y,id⟩:=Finset.card_eq_one.mp size
  have ymem : y∈interiorSites d \ Q:=by rw [id];simp
  obtain ⟨yi,yq⟩:=Finset.mem_sdiff.mp ymem
  have shell:y∈shellSites d:=by
    by_contra off;exact yq (A.deep (Finset.mem_sdiff.mpr ⟨yi,off⟩))
  obtain ⟨_,o,om,adj⟩:=Finset.mem_filter.mp shell
  obtain ⟨a,eq⟩:=(C.owner_range o).mp om
  obtain ⟨z,zi,close⟩:=interior_neighbor A h hn hp (mem_interiorSites.mp yi) a (eq.symm ▸ adj)
  refine ⟨y,yi,yq,z,?_,close.symm⟩
  by_contra out
  have zm:z∈interiorSites d \ Q:=Finset.mem_sdiff.mpr ⟨zi,out⟩
  exact close.1 (Finset.mem_singleton.mp (id ▸ zm)).symm

end
end DiskCovering.N28.Lower.B17.Sectors
