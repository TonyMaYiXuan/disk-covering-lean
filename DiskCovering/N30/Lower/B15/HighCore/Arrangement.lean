module

public import DiskCovering.N30.Lower.B15.HighCore.Layout

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighCore
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree PositiveCells.FourCensus HighDeep.NeighborWord
open scoped BigOperators
open Fin.NatCast

def encode (p : Fin 4→Bool) : Mask := ((∑ i : Fin 4,if p i then 2^i.val else 0 : ℕ):Fin 16)
theorem bit_encode : ∀ (p : Fin 4→Bool) (i : Fin 4),bit (encode p) i=p i := by
  intro p i
  have c0 : (2^((0:Fin 4).val):ℕ)=1 := rfl
  have c1 : (2^((1:Fin 4).val):ℕ)=2 := rfl
  have c2 : (2^((2:Fin 4).val):ℕ)=4 := rfl
  have c3 : (2^((3:Fin 4).val):ℕ)=8 := rfl
  have e : encode p=(((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0):ℕ):Fin 16) := by
    dsimp [encode];rw [Fin.sum_univ_four,c0,c1,c2,c3]
  rw [e]
  have h : ∀ b0 b1 b2 b3 : Bool,∀ j : Fin 4,
      bit (((if b0 then 1 else 0)+(if b1 then 2 else 0)+(if b2 then 4 else 0)+(if b3 then 8 else 0):ℕ):Fin 16) j=
        match j with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 := by decide +kernel
  have peq : p i=match i with | ⟨0,_⟩=>p 0 | ⟨1,_⟩=>p 1 | ⟨2,_⟩=>p 2 | ⟨3,_⟩=>p 3 := by
    match i with | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl
  exact (h (p 0) (p 1) (p 2) (p 3) i).trans peq.symm

noncomputable section
open scoped Classical
variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} (X : Frame D)

def mask (i : Fin 11) := encode (fun d=>decide (VoronoiAdjacent D.center (X.deep d) (X.shell i)))
theorem deep_shell (d : Fin 4) (i : Fin 11) :
    VoronoiAdjacent D.center (X.deep d) (X.shell i) ↔ bit (mask X i) d=true := by simp [mask,bit_encode]
theorem shell_deep (i : Fin 11) (d : Fin 4) :
    VoronoiAdjacent D.center (X.shell i) (X.deep d) ↔ bit (mask X i) d=true :=
  (show _ ↔ VoronoiAdjacent D.center (X.deep d) (X.shell i) from
    ⟨Classification.TwoDeepEdge.symmetry,Classification.TwoDeepEdge.symmetry⟩).trans (deep_shell X d i)

structure Arrangement (m : Mode) (tip : Fin 11) : Prop where
  shell_graph : shellGraph X=Layout.graph m tip
  deep_graph : ∀ i j,VoronoiAdjacent D.center (X.deep i) (X.deep j) ↔ dd m i j=true
  full_degree : ∀ i,6≤(neighbors D.center (X.deep i)).card ∧ (neighbors D.center (X.deep i)).card≤m.maximum

theorem Arrangement.shell {m : Mode} {tip : Fin 11} (H : Arrangement X m tip) (i j : Fin 11) :
    VoronoiAdjacent D.center (X.shell i) (X.shell j) ↔ Layout.ss m tip i j=true:=by
  rw [←shell_edge,H.shell_graph,Layout.ss,decide_eq_true_eq]

theorem mapped_rim (i j : Fin 11) :
    {X.shell i,X.shell j}∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs D.center (interiorSites D.center) ↔ {i,j}∈perimeter:=by
  rw [X.rim,Finset.mem_image]
  constructor
  · rintro ⟨s,hs,e⟩
    have eqn : s={i,j}:=Finset.map_injective X.shell (by simpa only [Finset.map_insert,Finset.map_singleton] using e)
    exact eqn ▸ hs
  · intro h;exact ⟨_,h,by simp⟩

theorem deep_not_rim (d : Fin 4) (x : Fin D.m) :
    {X.deep d,x}∉DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs D.center (interiorSites D.center):=by
  intro h
  rw [X.rim] at h
  obtain ⟨s,_,eq⟩:=Finset.mem_image.mp h
  have hit : X.deep d∈s.map X.shell:=eq.symm ▸ (show X.deep d∈({X.deep d,x}:Finset _) by simp)
  obtain ⟨i,_,ei⟩:=Finset.mem_map.mp hit
  exact X.separate d i ei.symm

private theorem degree_ceiling (a : Fin 4→ℕ) (h : ∀ i,6≤a i) (i : Fin 4) : 18+a i≤∑ j,a j := by
  have le:=Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _=>h j)
  have eqn:=Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
  have ct : (Finset.univ.erase i).card=3:=by simp
  simp only [Finset.sum_const,ct,nsmul_eq_mul] at le
  omega

theorem arrangement {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15) (hn : M.count=30)
    (P : Data M.diagram.center (originalBlock M.root)) (sz : P.size=11) (b : ℕ) (rev : Bool)
    {v : Fin 4 ↪ Fin M.diagram.m} (A : MotherProfile M.diagram v) :
    let full:=Classification.ShortCaps.fifteen_block M hB (M.same_count.trans hn).le
    ∃ (m : Mode) (tip : Fin 11), Arrangement (frame M P sz b rev full A) m tip := by
  let full:=Classification.ShortCaps.fifteen_block M hB (M.same_count.trans hn).le
  let X:=frame M P sz b rev full A
  have shape:=prepared M hB hn P sz b rev A
  have bounds (i : Fin 4) := degree_ceiling (fun j=>(neighbors M.diagram.center (v j)).card) A.high (A.rename i)
  rcases A.options with ⟨e,t,zero,deg⟩|⟨e,t,zero,deg⟩|⟨e,t,one,deg⟩
  · have s := (shape.resolve_right (fun h=>by have bad:=h.1;omega)).2
    refine ⟨.paw,0,⟨s,fun i j=>?_,fun i=>⟨A.high _,?_⟩⟩⟩
    · simpa [X,frame,dd,e] using A.graph_eq i j
    · change (neighbors M.diagram.center (v (A.rename i))).card≤6
      have h:=bounds i;omega
  · have s := (shape.resolve_right (fun h=>by have bad:=h.1;omega)).2
    refine ⟨.diamond,0,⟨s,fun i j=>?_,fun i=>⟨A.high _,?_⟩⟩⟩
    · simpa [X,frame,dd,e] using A.graph_eq i j
    · change (neighbors M.diagram.center (v (A.rename i))).card≤7
      have h:=bounds i;omega
  · obtain ⟨tip,side⟩:=(shape.resolve_left (fun h=>by have bad:=h.1;omega)).2
    refine ⟨.ear,tip,⟨side,fun i j=>?_,fun i=>⟨A.high _,?_⟩⟩⟩
    · simpa [X,frame,dd,e] using A.graph_eq i j
    · change (neighbors M.diagram.center (v (A.rename i))).card≤6
      have h:=bounds i;omega

end
end DiskCovering.N30.Lower.B15.HighCore
