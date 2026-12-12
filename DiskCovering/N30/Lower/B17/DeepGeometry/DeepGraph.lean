module

public import DiskCovering.N30.Lower.B17.Cuts.CutPrices
public import DiskCovering.N30.Lower.B17.Leaf.DeepSplit

@[expose] public section

namespace DiskCovering.N30.Lower.B17.DeepGeometry.DeepGraph
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Cuts.CutGeometry
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def marked (A : Finset (Fin D.m)) (f : D.Face) := ∃x∈A,x∈f.val
def region (A : Finset (Fin D.m)) (f : D.Face) := marked D A f ∨
  ∃(W : ShellSide D) (b : D.Face),marked D A b ∧ touch b W.base ∧ W.contains f

/-- A connected component of the deep graph propagates across every original
central edge. Crossing a shell chord from its star enters a deep-free cap.
The only central edge through which that cap can be left is its own base. -/
theorem propagate (upper : D.B≤18) (cap : ShortCapacity D) (hU : D.rho<upperRadius)
    (A : Finset (Fin D.m)) (sub : A⊆deepSites D.center)
    (next : ∀x∈A,∀y∈deepSites D.center,VoronoiAdjacent D.center x y → y∈A)
    {f g : D.Face} (cf : f.val⊆Q D) (cg : g.val⊆Q D) {v w : Fin D.m} (vw : v≠w)
    (vf : v∈f.val) (wf : w∈f.val) (vg : v∈g.val) (wg : w∈g.val) (hit : region D A f) : region D A g:=by
  by_cases eq : f=g
  · exact eq ▸ hit
  let adj:=Classification.ShortCaps.original_pair D vw vf wf
  let e:=edgeOfAdjacent adj
  have pair {s : D.Face} (v0 : v∈s.val) (w0 : w∈s.val) : touch s e:=
    Finset.insert_subset_iff.mpr ⟨v0,Finset.singleton_subset_iff.mpr w0⟩
  have iq : e.val⊆Q D:=(pair vf wf).trans cf
  rcases hit with ⟨x,ax,xf⟩|⟨W,b,mb,tb,inside⟩
  · by_cases va : v∈A
    · exact Or.inl ⟨v,va,vg⟩
    by_cases wa : w∈A
    · exact Or.inl ⟨w,wa,wg⟩
    have shell {t : Fin D.m} (tf : t∈f.val) (outA : t∉A) : t∈shellSites D.center:=by
      by_contra no
      have ne : x≠t:=fun h=>outA (h ▸ ax)
      exact outA (next x ax t (Finset.mem_sdiff.mpr ⟨cf tf,no⟩) (Classification.ShortCaps.original_pair D ne xf tf))
    obtain ⟨W,base⟩:=shell_side D upper cap hU (shell vf va) (shell wf wa) adj eq cf cg (pair vf wf) (pair vg wg)
    have bf : touch f W.base:=base.symm ▸ pair vf wf
    have bg : touch g W.base:=base.symm ▸ pair vg wg
    exact Or.inr ⟨W,f,⟨x,ax,xf⟩,bf,W.opposite eq bf bg (fun hc=>W.excludes hc xf (sub ax))⟩
  · by_cases base : e=W.base
    · obtain ⟨x,ax,xb⟩:=mb
      have fb : f≠b:=fun h=>W.excludes inside (h.symm ▸ xb) (sub ax)
      have mem : b∈Finset.univ.filter (fun s : D.Face=>touch s e):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,base.symm ▸ tb⟩
      rw [two_touch D eq (pair vf wf) (pair vg wg),Finset.mem_insert,Finset.mem_singleton] at mem
      exact Or.inl ⟨x,ax,mem.resolve_left fb.symm ▸ xb⟩
    · exact Or.inr ⟨W,b,mb,tb,W.across e iq base (pair vf wf) (pair vg wg) inside⟩

theorem incident_deep {x : Fin D.m} (dx : x∈deepSites D.center) : ∃f : D.Face,x∈f.val ∧ f.val⊆Q D:=by
  obtain ⟨iq,ns⟩:=Finset.mem_sdiff.mp dx
  have bound:=interior_degree_at_least_four D.normalizedCover D.prepared.private_points x (mem_interiorSites.mp iq)
  obtain ⟨z,zx⟩:=Finset.card_pos.mp (show 0<(neighbors D.center x).card by omega)
  obtain ⟨f,xf,_⟩:=neighbor_has_face D.normalizedCover (mem_interiorSites.mp iq) zx
  refine ⟨f,xf,?_⟩
  intro y yf
  by_cases h : x=y
  · exact h ▸ iq
  · exact deep_neighbor_interior iq ns (Classification.ShortCaps.original_pair D h xf yf)

variable {ρ : ℝ} (M : StrictModel ρ)

def DeepConnected := ∀ A : Finset (Fin M.diagram.m), A⊆deepSites M.diagram.center → A.Nonempty →
    (∀x∈A,∀y∈deepSites M.diagram.center,VoronoiAdjacent M.diagram.center x y → y∈A) →
    A=deepSites M.diagram.center

/-- Deep-star connectivity is internal to the original block even when a pendant site is present. -/
theorem connected (hm : M.diagram.m ≤ 30) (hb : M.diagram.B = 17) : DeepConnected M := by
  let D := M.diagram
  intro A sub hA next
  obtain ⟨x, ax⟩ := hA
  obtain ⟨f, xf, _⟩ := incident_deep D (sub ax)
  have deep : deepSites D.center ⊆ originalBlock M.root :=
    Classification.PhysicalRim.deep_in_block M.diagram M.root (by have h := M.block_size; omega)
  have big : 3 ≤ (originalBlock M.root).card := by have h := M.block_size; omega
  have cf := DiskCovering.N30.Lower.B17.Leaf.star_in_core M hm hb (sub ax) ((B16.StarFaceGeometry.mem_star f x).mpr xf)
  apply Finset.Subset.antisymm sub
  intro y dy
  obtain ⟨g, yg, _⟩ := incident_deep D dy
  have cg := DiskCovering.N30.Lower.B17.Leaf.star_in_core M hm hb dy ((B16.StarFaceGeometry.mem_star g y).mpr yg)
  have hDB : D.B = 17 := hb
  have result := DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation.all_faces D.normalizedCover M.root M.deep deep big (region D A)
    (fun u cu v cv i j ij iu ju iv jv =>
      propagate D (by omega) (Cuts.CutPrices.seventeen M hm hb)
        (D.rho_lt.trans radius_lt_upperRadius) A sub next
        (cu.trans (originalBlock_subset M.root)) (cv.trans (originalBlock_subset M.root)) ij iu ju iv jv)
    f g (Finset.mem_filter.mp cf).2 (Finset.mem_filter.mp cg).2 (Or.inl ⟨x,ax,xf⟩)
  rcases result with ⟨a, aa, ag⟩ | ⟨W, b, _, _, inside⟩
  · by_cases e : a = y
    · exact e ▸ aa
    · exact next a aa y dy (Classification.ShortCaps.original_pair D e ag yg)
  · exact (W.excludes inside yg dy).elim

theorem two_adjacent (conn : DeepConnected M) {x y : Fin M.diagram.m} (ne : x≠y)
    (pair : deepSites M.diagram.center={x,y}) : VoronoiAdjacent M.diagram.center x y:=by
  by_contra no
  have dx : x∈deepSites M.diagram.center:=by rw [pair];simp
  have alone:=conn {x} (Finset.singleton_subset_iff.mpr dx) (Finset.singleton_nonempty _) (by
    intro a ha b hb ab
    rw [Finset.mem_singleton] at ha;subst a
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at hb
    exact Finset.mem_singleton.mpr (hb.resolve_right (fun h=>no (h ▸ ab))))
  have yx : y∈({x}:Finset _):=alone.symm ▸ (show y∈deepSites M.diagram.center by rw [pair];simp)
  exact ne (Finset.mem_singleton.mp yx).symm

end
end DiskCovering.N30.Lower.B17.DeepGeometry.DeepGraph
