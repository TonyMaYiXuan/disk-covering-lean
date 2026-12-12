module

public import DiskCovering.N28.Lower.Classification.PatchDegrees
public import DiskCovering.N28.Lower.Classification.PatchBits

import DiskCovering.N28.Lower.Classification.ShortSpans

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.ManyPatch
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open DiskCovering.N28.Lower.Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open DiskCovering.N28.Lower.Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.Classification.OneDeepPatch

variable {k : Nat} [NeZero k]

abbrev Node (n : Nat) := Fin (n+1)
abbrev Tile (n : Nat) := Finset (Node n)
def sh (n : Nat) (i : Fin k) : Node n := Fin.ofNat (n+1) i.val
def shortSide {n : Nat} (k : Nat) (f : Tile n) := decide (∀ i j : Fin k,sh n i∈f → sh n j∈f → i.val<j.val →
  7≤j.val-i.val ∨ 7≤k+i.val-j.val)
def shortFace {n : Nat} (k : Nat) (f : Tile n) := decide (∀ i j l : Fin k,sh n i∈f → sh n j∈f → sh n l∈f →
  i.val<j.val → j.val<l.val → 7≤j.val-i.val ∨ 7≤l.val-j.val ∨ 7≤k+i.val-l.val)
@[no_expose] def shortSideCached {n : Nat} (k : Nat) (f : Tile n) : Bool :=
  DiskCovering.N28.Lower.Classification.ShortSpans.side (sh n (k:=k)) f

@[no_expose] def shortFaceCached {n : Nat} (k : Nat) (f : Tile n) : Bool :=
  DiskCovering.N28.Lower.Classification.ShortSpans.face (sh n (k:=k)) f

@[csimp] theorem shortSide_eq_cached : @shortSide = @shortSideCached := by
  funext n k f
  exact (DiskCovering.N28.Lower.Classification.ShortSpans.side_eq (sh n) f).symm

@[csimp] theorem shortFace_eq_cached : @shortFace = @shortFaceCached := by
  funext n k f
  exact (DiskCovering.N28.Lower.Classification.ShortSpans.face_eq (sh n) f).symm

def ringEdge {n : Nat} (k : Nat) [NeZero k] (e : Tile n) := decide (∃ i : Fin k,e={sh n i,sh n (i+1)})
def admissible {n : Nat} (k : Nat) (f : Tile n):=decide (f.card=3) && shortSide k f && shortFace k f
def space (n k : Nat) [NeZero k] : Space (Tile n) (Tile n):=⟨(DiskCovering.N28.Lower.Classification.OneDeepPatch.faceList n).filter (admissible k),
  (DiskCovering.N28.Lower.Classification.OneDeepPatch.faceList n).filter (fun e=>decide (e.card=2)),fun e f=>decide (e⊆f),
  ringEdge k,fun e=>if ringEdge k e then 1 else 2,fun _=>true⟩

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {rev : Bool} (S : Reading k A.rim.size rev)

structure FrameSites (n : Nat) {rev : Bool} (S : Reading k A.rim.size rev) where
  T : Chart A (n+1)
  onShell : ∀ i,T.node (sh n i)=label A S i
  inDeep : ∀ i : Node n,k ≤ i.val → T.node i∈deepSites d

def chart {n : Nat} (hk : A.rim.size=k) (Q : originalBlock A.root=interiorSites d)
    (size : (originalBlock A.root).card=n+1) : FrameSites n S := by
  have inside : originalBlock A.root ∩ shellSites d = shellSites d :=
    Q ▸ Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  have rim := A.rim.size_eq_shell_card.trans (congrArg Finset.card inside)
  have layers:=shell_card_add_deep_card d
  rw [←Q] at layers
  have count : (deepSites d).card=n+1-k:=by omega
  have less : k≤n+1 := by omega
  let D:=(deepSites d).orderEmbOfFin count
  let index (i : Node n) (hi : ¬i.val < k) : Fin (n+1-k) :=
    ⟨i.val-k, by have := i.isLt; omega⟩
  let v (i : Node n) := if h : i.val<k then label A S ⟨i.val,h⟩ else D (index i h)
  have shell_value (i : Node n) (hi : i.val < k) : v i = label A S ⟨i.val,hi⟩ :=
    dite_eq_left hi
  have deep_value (i : Node n) (hi : ¬i.val < k) : v i = D (index i hi) :=
    dite_eq_right hi
  have dmem (j : Fin (n+1-k)) : D j∈deepSites d:=Finset.orderEmbOfFin_mem _ _ j
  have sep (i : Fin k) (j : Fin (n+1-k)) : label A S i≠D j:=fun e=>(Finset.mem_sdiff.mp (dmem j)).2
    (e ▸ (Finset.mem_inter.mp (A.rim.vertex_mem (S.map i))).2)
  have inj : Function.Injective v := by
    intro i j e
    by_cases h : i.val<k <;> by_cases g : j.val<k
    · have label_injective : Function.Injective (label A S) :=
        A.rim.vertex.injective.comp S.map.injective
      have eq := label_injective ((shell_value i h).symm.trans (e.trans (shell_value j g)))
      exact Fin.ext (congrArg (fun i : Fin k => i.val) eq)
    · exact (sep _ _ ((shell_value i h).symm.trans (e.trans (deep_value j g)))).elim
    · exact (sep _ _ ((shell_value j g).symm.trans (e.symm.trans (deep_value i h)))).elim
    · have eq := congrArg Fin.val (D.injective ((deep_value i h).symm.trans (e.trans (deep_value j g))))
      change i.val-k=j.val-k at eq
      apply Fin.ext
      omega
  let e : Node n ↪ Fin 28:=⟨v,inj⟩
  have on (i : Fin k) : e (sh n i)=label A S i:=by
    have bound : i.val<n+1:=by have:=i.isLt; omega
    simp [e,v,sh,Fin.ofNat,Nat.mod_eq_of_lt bound,i.isLt]
  have indeep (i : Node n) (hi : k ≤ i.val) : e i∈deepSites d:=by
    change v i ∈ deepSites d
    rw [deep_value i (not_lt.mpr hi)]
    exact dmem _
  refine ⟨⟨e,Finset.eq_of_subset_of_card_le ?_ ?_⟩,on,indeep⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hu
    by_cases hi : i.val<k
    · have he : sh n (⟨i.val,hi⟩:Fin k)=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [←he,on]
      exact (Finset.mem_inter.mp (A.rim.vertex_mem _)).1
    · exact A.deep (indeep i (by omega))
  · simp [size]

variable {n : Nat} (L : FrameSites n S)
private theorem rim_map (e : Tile n) : ringEdge k e=true ↔
    L.T.push e∈boundaryPairs d (originalBlock A.root) := by
  let T:=L.T
  have eq (i : Fin k) : T.push {sh n i,sh n (i+1)}={label A S i,label A S (i+1)} := by
    simp [T,OneDeepPatch.Chart.push,L.onShell]
  constructor
  · intro yes
    unfold ringEdge at yes
    obtain ⟨i,rfl⟩:=of_decide_eq_true yes
    rw [eq]
    exact DiskCovering.N28.Lower.Classification.OneDeepPatch.rim_pair S i
  · intro he
    obtain ⟨edge,hm,hh⟩:=Finset.mem_image.mp he
    rw [A.rim.rim_complete] at hm
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hm
    cases rev
    · let i:=S.map.symm j
      have st : S.map (i+1)=finRotate _ j := by
        simpa only [finRotate_apply,i,Equiv.apply_symm_apply,Bool.false_eq_true,ite_false] using S.step i
      apply decide_eq_true
      refine ⟨i,T.push_inj ?_⟩
      rw [eq,←hh]
      simp only [label,i,Equiv.apply_symm_apply,st]
    · let i:=(finRotate k).symm (S.map.symm j)
      have nx : S.map (i+1)=j := by
        rw [←finRotate_apply]
        change S.map (finRotate k ((finRotate k).symm (S.map.symm j))) = j
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have st : finRotate _ j=S.map i := by
        simpa [finRotate_apply,nx] using S.step i
      apply decide_eq_true
      refine ⟨i,T.push_inj ?_⟩
      rw [eq,←hh]
      simp only [label,nx,←st,Finset.pair_comm]

omit [NeZero k] in
theorem original_spans (hk : A.rim.size=k) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (t : Tile n) (ht : t∈L.T.patch) : shortSide k t=true ∧ shortFace k t=true := by
  have hp : L.T.push t∈faceSets d (originalBlock A.root):=(Finset.mem_filter.mp ht).2
  let f : VoronoiFace d:=⟨L.T.push t,(Finset.mem_filter.mp hp).1⟩
  have on (i : Fin k) (hi : sh n i∈t) : label A S i∈f.val:=Finset.mem_map.mpr ⟨sh n i,hi,L.onShell i⟩
  refine ⟨decide_eq_true (fun i j hi hj ij=>?_),
    decide_eq_true (fun i j l hi hj hl ij jl=>DiskCovering.N28.Lower.Classification.OneDeepPatch.span_gap S hk hu hn f (on i hi) (on j hj) (on l hl) ij jl)⟩
  exact DiskCovering.N28.Lower.Classification.OneDeepPatch.side_gap S hk hu hn f (on i hi) (on j hj) ij

theorem represents (hk : A.rim.size=k) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    (space n k).Represents L.T.patch :=by
  let T:=L.T
  have guard {e : Tile n} (h : e.card=2) (active : ringEdge k e=true ∨ 0<(OneDeepPatch.Chart.cofaces T.patch e).card) :
      (OneDeepPatch.Chart.cofaces T.patch e).card=if ringEdge k e then 1 else 2 :=by
    have cond:=rim_map S L e
    have phys:=T.physical_edge e (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩) (active.imp cond.mp id)
    rw [show (if ringEdge k e then 1 else 2) = (if T.push e ∈ boundaryPairs d (originalBlock A.root) then 1 else 2) by
      by_cases hring : ringEdge k e = true
      · rw [ite_eq_left hring, ite_eq_left (cond.mp hring)]
      · rw [ite_eq_right hring, ite_eq_right (fun he => hring (cond.mpr he))]]
    exact T.incidence e phys
  refine ⟨?_,fun _ _=>rfl,?_,?_⟩
  · intro t ht
    have spans:=original_spans S L hk hu hn t ht
    exact List.mem_filter.mpr ⟨subsets_complete (fun i _=>List.mem_finRange i),by
      simp only [admissible,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2,spans.1⟩,spans.2⟩⟩
  · intro e he
    have h2 : e.card=2:=of_decide_eq_true (List.mem_filter.mp he).2
    by_cases pos : 0<(OneDeepPatch.Chart.cofaces T.patch e).card
    · exact (guard h2 (Or.inr pos)).le
    · have zero : (OneDeepPatch.Chart.cofaces T.patch e).card=0:=by omega
      change (OneDeepPatch.Chart.cofaces T.patch e).card≤_
      rw [zero]; exact Nat.zero_le _
  · intro e he active
    exact guard (of_decide_eq_true (List.mem_filter.mp he).2) active

omit [NeZero k] in
theorem deepDegrees (hp : PrivateWitnesses d σ) : ∀ i : Node n,k ≤ i.val → 4≤DiskCovering.N28.Lower.Classification.OneDeepPatch.internal L.T.patch i:=by
  intro i hi
  rw [L.T.degree_inside,B16.LowDegree.InsideDegree.deep_count A _ (L.inDeep i hi)]
  exact Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four A.diagram.normalized hp _
    (mem_interiorSites.mp (Finset.mem_sdiff.mp (L.inDeep i hi)).1)

omit [NeZero k] in
theorem count (hk : A.rim.size=k) : L.T.patch.card=2*n-k := by
  have hex := congrArg Finset.card L.T.image
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at hex
  have h := L.T.count
  omega

end
end DiskCovering.N28.Lower.Classification.ManyPatch
