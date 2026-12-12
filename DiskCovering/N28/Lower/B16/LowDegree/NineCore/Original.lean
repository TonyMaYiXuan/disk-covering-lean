module

public import DiskCovering.N28.Lower.B16.LowDegree.NineCore.Search

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.NineCore
open Root (upperRadius)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.CentralPorts
open B18.SingleDeep.Links (site near near_of_adjacent maskOf neighbor_maskOf neighbor)
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {rev : Bool} (S : Reading 9 A.rim.size rev)

theorem three (A : Frame d σ C) (h16 : C.count=16) (h9 : A.rim.size=9) (Q : originalBlock A.root=interiorSites d) :
    (deepSites d).card=3 := by
  have h:=DiskCovering.N28.Lower.B16.DeepCount.count_patch A
  have q:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h16,←Q] at q
  omega

structure Labels (A : Frame d σ C) where
  deep : Deep ↪ Fin 28
  image : Finset.univ.image deep=deepSites d

def labels (A : Frame d σ C) (h : (deepSites d).card=3) : Labels A := by
  let D:=(deepSites d).orderEmbOfFin h
  refine ⟨D.toEmbedding,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · rintro _ hx
    obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.orderEmbOfFin_mem _ _ c
  · rw [h,Finset.card_image_of_injective _ D.toEmbedding.injective]; simp

namespace Labels
variable (D : Labels A)
theorem deep_mem (c : Deep) : D.deep c∈deepSites d := by
  rw [←D.image]; exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩

def ears := maskOf (fun i => decide (VoronoiAdjacent d (label A S i) (label A S (i+2))))
def deepEdges := encode (fun c => if c=0 then decide (VoronoiAdjacent d (D.deep 0) (D.deep 1))
  else if c=1 then decide (VoronoiAdjacent d (D.deep 0) (D.deep 2)) else decide (VoronoiAdjacent d (D.deep 1) (D.deep 2)))
def slots (i : Shell) := encode (fun c => decide (VoronoiAdjacent d (label A S i) (D.deep c)))

theorem symm (u v : Fin 28) : VoronoiAdjacent d u v ↔ VoronoiAdjacent d v u := ⟨DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.symm,DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.symm⟩
@[simp] theorem E (i : Shell) : neighbor (ears S) i=true ↔ VoronoiAdjacent d (label A S i) (label A S (i+2)) := by simp [ears,neighbor_maskOf]
@[simp] theorem M (i : Shell) (c : Deep) : bit (D.slots S i) c=true ↔ VoronoiAdjacent d (label A S i) (D.deep c) := by simp [slots,bit_encode]
@[simp] theorem Dd (c b : Deep) : ds D.deepEdges c b=true ↔ VoronoiAdjacent d (D.deep c) (D.deep b) := by
  have self (a : Fin 28) : ¬VoronoiAdjacent d a a := fun h=>h.1 rfl
  fin_cases c <;> fin_cases b <;> simp [ds,deepEdges,bit_encode,self] <;> exact symm _ _

private theorem near_read (h9 : A.rim.size=9) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    {i j : Shell} (h : VoronoiAdjacent d (label A S i) (label A S j)) : near i j := by
  let E:=S.map.trans (finCongr h9)
  have h' : VoronoiAdjacent d (site A h9 (E i)) (site A h9 (E j)) := h
  have n:=near_of_adjacent A h9 hu hn h'
  have idx (x : Fin A.rim.size) : Fin.cast h9 (finRotate A.rim.size x)=finRotate 9 (Fin.cast h9 x) := by
    apply Fin.ext; simp only [Fin.val_cast,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,h9]
  cases rev
  · have f (x : Shell) : E (x+1)=E x+1 := by
      change Fin.cast h9 (S.map (x+1))=_
      have step : S.map (finRotate 9 x) = finRotate A.rim.size (S.map x) := S.step x
      rw [←finRotate_apply x,step,idx,finRotate_apply]
      rfl
    have ff (x : Shell) : E (x+2)=E x+2 := by
      rw [show x+2=x+1+1 by rw [add_assoc,show (2:Shell)=1+1 by decide +kernel], f (x+1), f x,add_assoc]
      rfl
    simpa only [near,←f,←ff,E.injective.eq_iff] using n
  · have f (x : Shell) : E (x+1)+1=E x := by
      have eq : finRotate A.rim.size (S.map (finRotate 9 x)) = S.map x := S.step x
      have h := congrArg (Fin.cast h9) eq
      rw [idx,finRotate_apply,finRotate_apply] at h
      exact h
    have ff (x : Shell) : E (x+2)+2=E x := by
      have split (y : Shell) : y+2=y+1+1 := by rw [add_assoc,show (2:Shell)=1+1 by decide +kernel]
      rw [split x, split (E (x+1+1)), f (x+1), f x]
    have a (x y : Shell) (q : E y=E x+1) : x=y+1 := E.injective (add_right_cancel (q.symm.trans (f y).symm))
    have b (x y : Shell) (q : E y=E x+2) : x=y+2 := E.injective (add_right_cancel (q.symm.trans (ff y).symm))
    rcases n with ht|ht|ht|ht
    · exact Or.inr (Or.inl (a _ _ ht))
    · exact Or.inl (a _ _ ht)
    · exact Or.inr (Or.inr (Or.inr (b _ _ ht)))
    · exact Or.inr (Or.inr (Or.inl (b _ _ ht)))

theorem shell_iff (h9 : A.rim.size=9) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (i j : Shell) :
    ss (ears S) i j=true ↔ VoronoiAdjacent d (label A S i) (label A S j) := by
  simp only [ss,around,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,E]
  constructor
  · rintro ((adj | ⟨step,h⟩) | ⟨step,h⟩)
    · rcases adj with step | step
      · rw [←step]; exact DiskCovering.N28.Lower.B16.LowDegree.LocalPort.next S i
      · rw [←step]; exact DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.symm (DiskCovering.N28.Lower.B16.LowDegree.LocalPort.next S j)
    · rw [←step]; exact h
    · rw [←step]; exact DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.symm h
  · intro h
    rcases near_read S h9 hu hn h with he|he|he|he
    · exact Or.inl (Or.inl (Or.inl he.symm))
    · exact Or.inl (Or.inl (Or.inr he.symm))
    · exact Or.inl (Or.inr ⟨he.symm,by simpa only [←he] using h⟩)
    · exact Or.inr ⟨he.symm,by simpa only [←he] using DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.symm h⟩

theorem rim_iff {i j : Shell} (hd : i≠j) :
    {label A S i,label A S j}∈boundaryPairs d (originalBlock A.root) ↔ around i j=true := by
  have edge (a : Fin A.rim.size) : {A.rim.vertex a,A.rim.vertex (finRotate _ a)}∈boundaryPairs d (originalBlock A.root) :=
    Finset.mem_image.mpr ⟨_,Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem A.rim a,rfl⟩
  have inject:=S.map.injective
  have neq:=inject.ne hd
  cases rev
  · have eq (i : Shell) : S.map (i+1)=finRotate _ (S.map i) := by simpa only [Bool.false_eq_true,ite_false,ite_true,finRotate_apply] using S.step i
    constructor
    · intro hm
      obtain h|h:=K9.NineShell.rim_step A.rim neq hm
      · exact decide_eq_true (Or.inl (inject ((eq i).trans h.symm)))
      · exact decide_eq_true (Or.inr (inject ((eq j).trans h.symm)))
    · intro h
      rcases of_decide_eq_true h with e|e
      · simpa only [label,←e,eq] using edge (S.map i)
      · simpa only [label,←e,eq,Finset.pair_comm] using edge (S.map j)
  · have eq (i : Shell) : finRotate _ (S.map (i+1))=S.map i := by simpa only [Bool.false_eq_true,ite_false,ite_true,finRotate_apply] using S.step i
    constructor
    · intro hm
      obtain h|h:=K9.NineShell.rim_step A.rim neq hm
      · exact decide_eq_true (Or.inr (inject ((finRotate _).injective ((eq j).trans h))))
      · exact decide_eq_true (Or.inl (inject ((finRotate _).injective ((eq i).trans h))))
    · intro h
      rcases of_decide_eq_true h with e|e
      · simpa only [label,←e,eq,Finset.pair_comm] using edge (S.map (i+1))
      · simpa only [label,←e,eq] using edge (S.map (j+1))

theorem partition (P : Fin 28→Prop) [DecidablePred P] :
    ((originalBlock A.root).filter P).card=(Finset.univ.filter (fun i=>P (label A S i))).card+
      (Finset.univ.filter (fun c=>P (D.deep c))).card := by
  let f (v : Fin 28) := if P v then 1 else 0
  have h:=DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.split_block A f
  rw [←D.image,Finset.sum_image (fun i _ j _ he=>D.deep.injective he),
    ←S.map.sum_comp (fun i=>f (A.rim.vertex i))] at h
  simp only [Finset.card_filter]
  exact h

theorem no_rim (c : Deep) (v : Fin 28) : ({D.deep c,v}:Finset _)∉boundaryPairs d (originalBlock A.root) :=
  fun h=>(Finset.mem_sdiff.mp (D.deep_mem c)).2 (DiskCovering.N28.Lower.B16.DeepCount.boundary_shell A h (by simp))

end Labels
end
end DiskCovering.N28.Lower.B16.LowDegree.NineCore
