module

public import DiskCovering.N28.Lower.Classification.RimSpan

import DiskCovering.N28.Lower.Classification.ShortSpans

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OneDeepPatch
open Root (upperRadius)
open DiskCovering.N28.Lower.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.Classification.AnnularReading

variable {k : Nat} [NeZero k]

def subsets {size : Nat} : List (Fin size) → List (Finset (Fin size))
  | [] => [∅]
  | v::l => let r:=subsets l; r++r.map (insert v)

theorem subsets_complete {size : Nat} {f : Finset (Fin size)} {l : List (Fin size)} (h : ∀ v∈f,v∈l) : f∈subsets l := by
  induction l generalizing f with
  | nil =>
    have eq : f=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun v hv=>List.not_mem_nil (h v hv))
    simp [subsets,eq]
  | cons a l ih =>
    by_cases yes : a∈f
    · apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨f.erase a,ih (fun v hv=>?_),Finset.insert_erase yes⟩
      obtain ⟨ne,hm⟩:=Finset.mem_erase.mp hv
      exact (List.mem_cons.mp (h v hm)).resolve_left ne
    · apply List.mem_append_left
      exact ih (fun v hv=>(List.mem_cons.mp (h v hv)).resolve_left (fun eq=>yes (eq ▸ hv)))

abbrev Node (k : Nat):=Fin (k+1)
abbrev Tile (k : Nat):=Finset (Node k)
def shell (i : Fin k) : Node k := i.castSucc
def shortSide (f : Tile k) := decide (∀ i j : Fin k,shell i∈f → shell j∈f → i.val<j.val →
  7≤j.val-i.val ∨ 7≤k+i.val-j.val)
def shortFace (f : Tile k) := decide (∀ i j l : Fin k,shell i∈f → shell j∈f → shell l∈f →
  i.val<j.val → j.val<l.val → 7≤j.val-i.val ∨ 7≤l.val-j.val ∨ 7≤k+i.val-l.val)
@[no_expose] def shortSideCached (f : Tile k) : Bool := DiskCovering.N28.Lower.Classification.ShortSpans.side shell f
@[no_expose] def shortFaceCached (f : Tile k) : Bool := DiskCovering.N28.Lower.Classification.ShortSpans.face shell f

@[csimp] theorem shortSide_eq_cached : @shortSide = @shortSideCached := by
  funext k f
  exact (DiskCovering.N28.Lower.Classification.ShortSpans.side_eq shell f).symm

@[csimp] theorem shortFace_eq_cached : @shortFace = @shortFaceCached := by
  funext k f
  exact (DiskCovering.N28.Lower.Classification.ShortSpans.face_eq shell f).symm

def ringEdge (e : Tile k) := decide (∃ i : Fin k,e={shell i,shell (i+1)})
def faceList (k : Nat):=subsets (List.finRange (k+1))
def admissible (f : Tile k):=decide (f.card=3) && shortSide f && shortFace f
def space (k : Nat) [NeZero k] : Space (Tile k) (Tile k):=⟨(faceList k).filter admissible,(faceList k).filter (fun e=>decide (e.card=2)),
  fun e f=>decide (e⊆f),ringEdge,fun e=>if ringEdge e then 1 else 2,fun _=>true⟩

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {rev : Bool} (S : Reading k A.rim.size rev) (D : deepSites d={A.root.val})

theorem onShell (i : Fin k) : (chart S D).node (shell i)=label A S i:=by
  change (if h : i.val < k then label A S ⟨i.val, h⟩ else A.root.val) = label A S i
  exact dite_eq_left i.isLt

theorem rim_pair (j : Fin k) : ({label A S j,label A S (j+1)}:Finset _)∈boundaryPairs d (originalBlock A.root) := by
  have edge (v : Fin A.rim.size) : ({A.rim.vertex v,A.rim.vertex (finRotate _ v)}:Finset _)∈boundaryPairs d (originalBlock A.root) :=
    Finset.mem_image.mpr ⟨_,Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem A.rim v,rfl⟩
  cases rev
  · have eq : S.map (j+1)=finRotate _ (S.map j) := by simpa [finRotate_apply] using S.step j
    simpa only [label,eq] using edge (S.map j)
  · have eq : finRotate _ (S.map (j+1))=S.map j := by simpa [finRotate_apply] using S.step j
    simpa only [label,eq,Finset.pair_comm] using edge (S.map (j+1))

private theorem rim_map (e : Tile k) : ringEdge e=true ↔
    (chart S D).push e∈boundaryPairs d (originalBlock A.root) := by
  let T:=(chart S D)
  have eq (i : Fin k) : T.push {shell i,shell (i+1)}={label A S i,label A S (i+1)} := by
    simp [T,Chart.push,onShell S D]
  constructor
  · intro yes
    obtain ⟨i,rfl⟩:=of_decide_eq_true yes
    rw [eq]
    exact rim_pair S i
  · intro he
    obtain ⟨edge,hm,hh⟩:=Finset.mem_image.mp he
    rw [A.rim.rim_complete] at hm
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hm
    cases rev
    · let i:=S.map.symm j
      have st : S.map (i+1)=finRotate _ j := by simpa [finRotate_apply, i] using S.step i
      apply decide_eq_true
      refine ⟨i,T.push_inj ?_⟩
      rw [eq,←hh]
      simp only [label,i,Equiv.apply_symm_apply,st]
    · let i:=(finRotate k).symm (S.map.symm j)
      have nx : S.map (i+1)=j := by
        rw [← finRotate_apply]
        change S.map ((finRotate k) ((finRotate k).symm (S.map.symm j))) = j
        simp only [Equiv.apply_symm_apply]
      have st : finRotate _ j=S.map i := by simpa [finRotate_apply, nx] using S.step i
      apply decide_eq_true
      refine ⟨i,T.push_inj ?_⟩
      rw [eq,←hh]
      simp only [label,nx,←st,Finset.pair_comm]

theorem original_spans (hk : A.rim.size=k) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (t : Tile k) (ht : t∈(chart S D).patch) : shortSide t=true ∧ shortFace t=true := by
  have hp : (chart S D).push t∈faceSets d (originalBlock A.root):=(Finset.mem_filter.mp ht).2
  let f : VoronoiFace d:=⟨(chart S D).push t,(Finset.mem_filter.mp hp).1⟩
  have on (i : Fin k) (hi : shell i∈t) : label A S i∈f.val:=Finset.mem_map.mpr ⟨shell i,hi,onShell S D i⟩
  refine ⟨decide_eq_true (fun i j hi hj ij=>?_),
    decide_eq_true (fun i j l hi hj hl ij jl=>span_gap S hk hu hn f (on i hi) (on j hj) (on l hl) ij jl)⟩
  exact side_gap S hk hu hn f (on i hi) (on j hj) ij

theorem represents (hk : A.rim.size=k) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    (space k).Represents (chart S D).patch :=by
  let T:=chart S D
  have guard {e : Tile k} (h : e.card=2) (active : ringEdge e=true ∨ 0<(Chart.cofaces T.patch e).card) :
      (Chart.cofaces T.patch e).card=if ringEdge e then 1 else 2 :=by
    have cond:=rim_map S D e
    have phys:=T.physical_edge e (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩) (active.imp cond.mp id)
    have hinc := T.incidence e phys
    by_cases hRing : ringEdge e = true
    · rw [ite_eq_left hRing]
      rwa [ite_eq_left (cond.mp hRing)] at hinc
    · rw [ite_eq_right hRing]
      rwa [ite_eq_right (fun h => hRing (cond.mpr h))] at hinc
  refine ⟨?_,fun _ _=>rfl,?_,?_⟩
  · intro t ht
    have spans:=original_spans S D hk hu hn t ht
    exact List.mem_filter.mpr ⟨subsets_complete (fun i _=>List.mem_finRange i),by
      simp only [admissible,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2,spans.1⟩,spans.2⟩⟩
  · intro e he
    have h2 : e.card=2:=of_decide_eq_true (List.mem_filter.mp he).2
    by_cases pos : 0<(Chart.cofaces T.patch e).card
    · exact (guard h2 (Or.inr pos)).le
    · have zero : (Chart.cofaces T.patch e).card=0:=by omega
      change (Chart.cofaces T.patch e).card≤_
      rw [zero]; exact Nat.zero_le _
  · intro e he active
    exact guard (of_decide_eq_true (List.mem_filter.mp he).2) active

theorem count (n : Nat) (hs : (Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock A.root)).card=n) :
    (chart S D).patch.card=n := by
  rw [←Finset.card_image_of_injective (chart S D).patch (chart S D).push_inj,(chart S D).push_patch,hs]

end
end DiskCovering.N28.Lower.Classification.OneDeepPatch
