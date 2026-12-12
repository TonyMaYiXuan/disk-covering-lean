module

public import DiskCovering.N28.Lower.B17.Several.Residual
public import DiskCovering.N28.Lower.Classification.PatchBits
public import DiskCovering.N28.Lower.Classification.PatchDegrees
public import DiskCovering.N28.Lower.Classification.AnnularOrbit
public import DiskCovering.N28.Lower.B16.LowDegree.EarTip

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.NineChart
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open B16.LowDegree.UnmarkedRing Classification.AnnularReading Classification.OneDeepPatch

variable {k : Nat} [NeZero k]

abbrev Node := Fin 11
abbrev Tile := Finset Node
def sh (i : Fin k) : Node := Fin.ofNat 11 i.val
def shortSide (k : Nat) (f : Tile) := decide (∀ i j : Fin k,sh i∈f → sh j∈f → i.val<j.val →
  7≤j.val-i.val ∨ 7≤k+i.val-j.val)
def shortFace (k : Nat) (f : Tile) := decide (∀ i j l : Fin k,sh i∈f → sh j∈f → sh l∈f →
  i.val<j.val → j.val<l.val → 7≤j.val-i.val ∨ 7≤l.val-j.val ∨ 7≤k+i.val-l.val)
def ringEdge (k : Nat) [NeZero k] (e : Tile) := decide (∃ i : Fin k,e={sh i,sh (i+1)})
def admissible (k : Nat) (f : Tile):=decide (f.card=3) && shortSide k f && shortFace k f
def space (k : Nat) [NeZero k] : Space Tile Tile:=⟨(Classification.OneDeepPatch.faceList 10).filter (admissible k),
  (Classification.OneDeepPatch.faceList 10).filter (fun e=>decide (e.card=2)),fun e f=>decide (e⊆f),
  ringEdge k,fun e=>if ringEdge k e then 1 else 2,fun _=>true⟩

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {rev : Bool} (S : Reading k A.rim.size rev)

structure FrameSites {rev : Bool} (S : Reading k A.rim.size rev) where
  T : Chart A 11
  onShell : ∀ i,T.node (sh i)=label A S i
  inDeep : ∀ i : Node,k ≤ i.val → T.node i∈deepSites d

def chart (h17 : C.count=17) (hk : A.rim.size=k) (Q : originalBlock A.root=interiorSites d) : FrameSites S := by
  have total:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h17,←Q] at total
  have eleven : (originalBlock A.root).card=11:=by omega
  have flat : originalBlock A.root ∩ shellSites d = shellSites d :=
    (congrArg (· ∩ shellSites d) Q).trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
  have rim : A.rim.size = (shellSites d).card :=
    A.rim.size_eq_shell_card.trans (congrArg Finset.card flat)
  have layers:=shell_card_add_deep_card d
  rw [←Q] at layers
  have count : (deepSites d).card=11-k:=by omega
  have less : k≤11 := by omega
  let D:=(deepSites d).orderEmbOfFin count
  let v (i : Node) := if h : i.val<k then label A S ⟨i.val,h⟩ else D ⟨i.val-k,by have:=i.isLt; omega⟩
  have dmem (j : Fin (11-k)) : D j∈deepSites d:=Finset.orderEmbOfFin_mem _ _ j
  have sep (i : Fin k) (j : Fin (11-k)) : label A S i≠D j:=fun e=>(Finset.mem_sdiff.mp (dmem j)).2
    (e ▸ (Finset.mem_inter.mp (A.rim.vertex_mem (S.map i))).2)
  have inj : Function.Injective v := by
    intro i j e
    dsimp only [v] at e
    by_cases h : i.val < k <;> by_cases g : j.val < k
    · rw [dite_eq_left h, dite_eq_left g] at e
      have same : (⟨i.val,h⟩ : Fin k) = ⟨j.val,g⟩ :=
        (A.rim.vertex.injective.comp S.map.injective) e
      exact Fin.ext (congrArg (fun t : Fin k => t.val) same)
    · rw [dite_eq_left h, dite_eq_right g] at e
      exact (sep ⟨i.val,h⟩ _ e).elim
    · rw [dite_eq_right h, dite_eq_left g] at e
      exact (sep ⟨j.val,g⟩ _ e.symm).elim
    · rw [dite_eq_right h, dite_eq_right g] at e
      have same := congrArg (fun t : Fin (11-k) => t.val) (D.injective e)
      change i.val-k = j.val-k at same
      apply Fin.ext
      omega
  let e : Node ↪ Fin 28:=⟨v,inj⟩
  have on (i : Fin k) : e (sh i)=label A S i:=by
    have bound : i.val<11:=by have:=i.isLt; omega
    simp [e,v,sh,Fin.ofNat,Nat.mod_eq_of_lt bound,i.isLt]
  have indeep (i : Node) (hi : k ≤ i.val) : e i∈deepSites d:=by
    change v i ∈ deepSites d
    unfold v
    rw [dite_eq_right (not_lt.mpr hi)]
    exact dmem _
  refine ⟨⟨e,Finset.eq_of_subset_of_card_le ?_ ?_⟩,on,indeep⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hu
    by_cases hi : i.val<k
    · have he : sh (⟨i.val,hi⟩:Fin k)=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [←he,on]
      exact (Finset.mem_inter.mp (A.rim.vertex_mem _)).1
    · exact A.deep (indeep i (by omega))
  · simp [eleven]

variable (L : FrameSites S)
private theorem rim_map (e : Tile) : ringEdge k e=true ↔
    L.T.push e∈boundaryPairs d (originalBlock A.root) := by
  let T:=L.T
  have eq (i : Fin k) : T.push {sh i,sh (i+1)}={label A S i,label A S (i+1)} := by
    simp [T,Classification.OneDeepPatch.Chart.push,L.onShell]
  constructor
  · intro yes
    obtain ⟨i,rfl⟩:=of_decide_eq_true yes
    rw [eq]
    exact Classification.OneDeepPatch.rim_pair S i
  · intro he
    obtain ⟨edge,hm,hh⟩:=Finset.mem_image.mp he
    rw [A.rim.rim_complete] at hm
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hm
    cases rev
    · let i:=S.map.symm j
      have st : S.map (i+1)=finRotate _ j := by simpa only [finRotate_apply, i, Equiv.apply_symm_apply, Bool.false_eq_true, ite_false] using S.step i
      apply decide_eq_true
      refine ⟨i,T.push_inj ?_⟩
      rw [eq,←hh]
      simp only [label,i,Equiv.apply_symm_apply,st]
    · let i:=(finRotate k).symm (S.map.symm j)
      have nx : S.map (i+1)=j := by
        rw [← finRotate_apply]
        change S.map (finRotate k ((finRotate k).symm (S.map.symm j))) = j
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have st : finRotate _ j=S.map i := by simpa only [finRotate_apply, nx, ite_true] using S.step i
      apply decide_eq_true
      refine ⟨i,T.push_inj ?_⟩
      rw [eq,←hh]
      simp only [label,nx,←st,Finset.pair_comm]

omit [NeZero k] in
theorem original_spans (hk : A.rim.size=k) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (t : Tile) (ht : t∈L.T.patch) : shortSide k t=true ∧ shortFace k t=true := by
  have hp : L.T.push t∈faceSets d (originalBlock A.root):=(Finset.mem_filter.mp ht).2
  let f : VoronoiFace d:=⟨L.T.push t,(Finset.mem_filter.mp hp).1⟩
  have on (i : Fin k) (hi : sh i∈t) : label A S i∈f.val:=Finset.mem_map.mpr ⟨sh i,hi,L.onShell i⟩
  refine ⟨decide_eq_true (fun i j hi hj ij=>?_),
    decide_eq_true (fun i j l hi hj hl ij jl=>Classification.OneDeepPatch.span_gap S hk hu hn f (on i hi) (on j hj) (on l hl) ij jl)⟩
  exact Classification.OneDeepPatch.side_gap S hk hu hn f (on i hi) (on j hj) ij

theorem represents (hk : A.rim.size=k) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    (space k).Represents L.T.patch :=by
  let T:=L.T
  have guard {e : Tile} (h : e.card=2) (active : ringEdge k e=true ∨ 0<(Classification.OneDeepPatch.Chart.cofaces T.patch e).card) :
      (Classification.OneDeepPatch.Chart.cofaces T.patch e).card=if ringEdge k e then 1 else 2 :=by
    have cond:=rim_map S L e
    have phys:=T.physical_edge e (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩) (active.imp cond.mp id)
    have inc := T.incidence e phys
    change (Classification.OneDeepPatch.Chart.cofaces T.patch e).card =
      (if T.push e ∈ boundaryPairs d (originalBlock A.root) then 1 else 2) at inc
    by_cases yes : ringEdge k e = true
    · have hits : T.push e ∈ boundaryPairs d (originalBlock A.root) := cond.mp yes
      rw [ite_eq_left hits] at inc
      simpa only [ite_eq_left yes] using inc
    · have miss : T.push e ∉ boundaryPairs d (originalBlock A.root) := fun he => yes (cond.mpr he)
      rw [ite_eq_right miss] at inc
      simpa only [ite_eq_right yes] using inc
  refine ⟨?_,fun _ _=>rfl,?_,?_⟩
  · intro t ht
    have spans:=original_spans S L hk hu hn t ht
    exact List.mem_filter.mpr ⟨subsets_complete (fun i _=>List.mem_finRange i),by
      simp only [admissible,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2,spans.1⟩,spans.2⟩⟩
  · intro e he
    have h2 : e.card=2:=of_decide_eq_true (List.mem_filter.mp he).2
    by_cases pos : 0<(Classification.OneDeepPatch.Chart.cofaces T.patch e).card
    · exact (guard h2 (Or.inr pos)).le
    · have zero : (Classification.OneDeepPatch.Chart.cofaces T.patch e).card=0:=by omega
      change (Classification.OneDeepPatch.Chart.cofaces T.patch e).card≤_
      rw [zero]; exact Nat.zero_le _
  · intro e he active
    exact guard (of_decide_eq_true (List.mem_filter.mp he).2) active

omit [NeZero k] in
theorem deepDegrees (h17 : C.count=17) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (many : 2≤Fintype.card (OwnerFace d)) (hp : PrivateWitnesses d σ) (i : Node) (hi : k ≤ i.val) :
    5≤Classification.OneDeepPatch.internal L.T.patch i ∧ Classification.OneDeepPatch.internal L.T.patch i≤7:=by
  rw [L.T.degree_inside,B16.LowDegree.InsideDegree.deep_count A _ (L.inDeep i hi)]
  exact DiskCovering.N28.Lower.B17.Several.degree (A:=A) h17 hu hn many hp (L.inDeep i hi)

omit [NeZero k] in
theorem count (h17 : C.count=17) (hk : A.rim.size=k) (Q : originalBlock A.root=interiorSites d) :
    L.T.patch.card=20-k :=by
  have count:=A.faces
  have total:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h17,←Q] at total
  rw [←Finset.card_image_of_injective L.T.patch L.T.push_inj,L.T.push_patch]
  omega

end
end DiskCovering.N28.Lower.B17.Several.NineChart
