module

public import DiskCovering.N28.Lower.B16.K10.Core.Labels
meta import DiskCovering.N28.Lower.B16.K10.Core.Labels

@[expose] public section

/-! Filter the actual two-deep patch by its original triangle incidences.
The local equalities count the other ends of faces containing each edge. -/
namespace DiskCovering.N28.Lower.B16.K10.Core.TenCore
open DiskCovering.N28.Lower.B16.K10.TenCore (common_count)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Basic.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators

private theorem decode_encode : ∀ m : Mask,encodeMask (has m)=m := by native_decide
private theorem mask_ext {u v : Mask} (h : ∀ i,has u i=has v i) : u=v :=
  (decode_encode u).symm.trans ((congrArg encodeMask (funext h)).trans (decode_encode v))

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

private theorem symm_iff (u v : Fin 28) : VoronoiAdjacent d u v ↔ VoronoiAdjacent d v u := by
  constructor <;> rintro ⟨h,p,hu,hv⟩ <;> exact ⟨h.symm,p,hv,hu⟩

private theorem noSelf (u : Fin 28) : ¬VoronoiAdjacent d u u := fun h => h.1 rfl

def inside (A : Frame d σ C) (i : Fin 28) := ((neighbors d i)∩originalBlock A.root).card

private theorem deep_count (A : Frame d σ C) (z : Fin 28) (hz : z∈deepSites d) : inside A z=(neighbors d z).card := by
  have eq : neighbors d z⊆originalBlock A.root := by
    intro v hv
    exact block_deep_neighbors A.root (deep_bypass A.diagram.normalized) (A.deep hz)
      (Finset.mem_sdiff.mp hz).2 (mem_neighbors.mp hv)
  simp only [inside,Finset.inter_eq_left.mpr eq]

/-- The same two interior labels occur in every test and every graph edge. -/
structure Original (L : Layer A) (s : CoreGraph) : Prop where
  ss : ∀ i j,shellAdj s.cs i j=true ↔ VoronoiAdjacent d (L.shell i) (L.shell j)
  sd : ∀ c i,has (s.mask c) i=true ↔ VoronoiAdjacent d (L.deep c) (L.shell i)
  dd : s.dd=true ↔ VoronoiAdjacent d (L.deep 0) (L.deep 1)
  degree : ∀ i,s.degree i=inside A (L.shell i)

/-- Split an original neighbor count directly into ten shell bits and the
two remaining original labels. -/
private theorem inside_count (L : Layer A) (h2 : (deepSites d).card=2) (v : Fin 28) :
    inside A v=
      (Finset.univ.filter (fun i : Shell => VoronoiAdjacent d v (L.shell i))).card+
      bit (decide (VoronoiAdjacent d v (L.deep 0)))+
      bit (decide (VoronoiAdjacent d v (L.deep 1))) := by
  have e : neighbors d v ∩ originalBlock A.root=(originalBlock A.root).filter (VoronoiAdjacent d v) := by
    ext x; simp only [Finset.mem_inter,Finset.mem_filter,mem_neighbors,and_comm]
  rw [inside,e,L.filter_count h2]

private theorem no_rim_deep (L : Layer A) (c : Fin 2) (v : Fin 28) :
    ({L.deep c,v}:Finset _)∉boundaryPairs d (originalBlock A.root) := fun h =>
  (Finset.mem_sdiff.mp (L.deep_mem c)).2 (DiskCovering.N28.Lower.B16.DeepCount.boundary_shell A h (by simp))

private theorem bit_of_iff {b : Bool} {P : Prop} [Decidable P] (h : b=true ↔ P) : decide P=b := by
  cases b <;> simp_all

theorem source (L : Layer A) (h16 : C.count=16) (Q : originalBlock A.root=interiorSites d)
    (h10 : A.rim.size=10) (h2 : (deepSites d).card=2)
    (hd : ∀ z∉unitBoundaryCells d,6≤(neighbors d z).card) (hp : PrivateWitnesses d σ) :
    ∃ s : CoreGraph, Original L s ∧ admissible s := by
  obtain ⟨cs,hcs,hm⟩ := L.list_chords h10 h2 hd
  let s : CoreGraph := ⟨cs,L.dd,L.mask 0,L.mask 1⟩
  have ss := L.shell_iff hm
  have sm (c : Fin 2) : s.mask c=L.mask c := by fin_cases c <;> rfl
  have adjS (i : Shell) (c : Fin 2) :
      decide (VoronoiAdjacent d (L.shell i) (L.deep c))=has (L.mask c) i :=
    bit_of_iff ((L.mask_has c i).trans (symm_iff _ _))
  have deg (i : Shell) : s.degree i=inside A (L.shell i) := by
    rw [inside_count L h2,adjS,adjS]
    simp only [s,CoreGraph.degree,shellDeg,ss]
  have dd : decide (VoronoiAdjacent d (L.deep 1) (L.deep 0))=L.dd :=
    bit_of_iff (L.dd_iff.trans (symm_iff _ _))
  have self (c : Fin 2) : decide (VoronoiAdjacent d (L.deep c) (L.deep c))=false :=
    decide_eq_false (noSelf (L.deep c))
  have labels : ∀ c : Fin 2, c=0 ∨ c=1 := by decide
  have deep6 (c : Fin 2) : size (L.mask c)+bit L.dd=6 := by
    have h := inside_count L h2 (L.deep c)
    rw [deep_count A _ (L.deep_mem c),
      DiskCovering.N28.Lower.B16.FlatLayers.six A h16 Q h10 hd _ (Finset.mem_sdiff.mp (L.deep_mem c)).1] at h
    rcases labels c with rfl|rfl
    · simpa only [size,L.mask_has,Layer.dd,self,show bit false=0 by rfl,Nat.add_zero] using h.symm
    · simpa only [size,L.mask_has,dd,self,show bit false=0 by rfl,Nat.add_zero] using h.symm
  have comDeep (hdd : L.dd=true) : size (overlap (L.mask 0) (L.mask 1))=2 := by
    have h := common_count A hp (A.deep (L.deep_mem 0)) (A.deep (L.deep_mem 1)) (L.dd_iff.mp hdd)
    rw [L.filter_count h2,ite_eq_right (no_rim_deep L 0 _)] at h
    simpa [size,L.mask_has,bit,noSelf] using h
  have localCount (c : Fin 2) (i : Shell) (ht : has (L.mask c) i=true) :
      link cs (L.mask c) i+bit (L.dd && has (L.mask (finRotate 2 c)) i)=2 := by
    have h := common_count A hp (A.deep (L.deep_mem c)) (L.shell_mem i).1 ((L.mask_has c i).mp ht)
    rw [L.filter_count h2,ite_eq_right (no_rim_deep L c _)] at h
    have split (j : Fin 2) :
        decide (VoronoiAdjacent d (L.deep c) (L.deep j) ∧ VoronoiAdjacent d (L.shell i) (L.deep j))=
          (decide (VoronoiAdjacent d (L.deep c) (L.deep j)) && has (L.mask j) i) := by
      simp only [Bool.decide_and,adjS]
    rw [split,split] at h
    have core : (Finset.univ.filter (fun j : Shell => VoronoiAdjacent d (L.deep c) (L.shell j) ∧
        VoronoiAdjacent d (L.shell i) (L.shell j))).card=link cs (L.mask c) i := by
      simp only [link,L.mask_has,ss,and_comm]
    rw [core] at h
    rcases labels c with rfl|rfl
    · simpa [Layer.dd,self,bit,show finRotate 2 0=1 by decide +kernel] using h
    · simpa [dd,self,bit,show finRotate 2 1=0 by decide +kernel] using h
  have one (c : Fin 2) : single cs L.dd (L.mask c)=true := by
    apply decide_eq_true
    refine ⟨deep6 c,fun i hi => ?_⟩
    have h := localCount c i hi
    cases e : L.dd <;> cases f : has (L.mask (finRotate 2 c)) i <;>
      simp only [e,f,Bool.false_and,Bool.true_and,bit,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> omega
  have need (c : Fin 2) (hdd : L.dd=true) :
      overlap (L.mask c) (L.mask (finRotate 2 c))=needed cs (L.mask c) := by
    apply mask_ext
    intro i
    rw [has_overlap,needed,encode_has]
    cases e : has (L.mask c) i with
    | false => rfl
    | true =>
      have h := localCount c i e
      rw [hdd,Bool.true_and] at h
      cases f : has (L.mask (finRotate 2 c)) i with
      | false =>
        rw [f] at h
        have hno : link cs (L.mask c) i≠1 := by change link cs (L.mask c) i+0=2 at h; omega
        simp [hno]
      | true =>
        rw [f] at h
        have hy : link cs (L.mask c) i=1 := by change link cs (L.mask c) i+1=2 at h; omega
        simp [hy]
  have pair : compatible L.dd (L.mask 0) (L.mask 1) (needed cs (L.mask 0)) (needed cs (L.mask 1))=true := by
    cases hdd : L.dd with
    | false => rfl
    | true =>
      have na := need 0 hdd
      have nb := need 1 hdd
      rw [show finRotate 2 0=1 by decide +kernel] at na
      rw [show finRotate 2 1=0 by decide +kernel] at nb
      have comm (u v : Mask) : overlap u v=overlap v u := by apply mask_ext; simp [Bool.and_comm]
      rw [comm] at nb
      exact decide_eq_true ⟨na,nb,comDeep hdd⟩
  have check : finalCheck s=true := by
    apply decide_eq_true
    constructor
    · intro i
      have h := DiskCovering.N28.Lower.B16.FlatLayers.advances_of_ten A h16 Q h10 hd (L.read i)
      rw [deg]
      exact (Nat.le_add_right _ _).trans_eq h
    · intro i j he
      have had := (ss i j).mp he
      have h := common_count A hp (L.shell_mem i).1 (L.shell_mem j).1 had
      rw [L.filter_count h2] at h
      have hn : i≠j := fun e => had.1 (congrArg L.shell e)
      have dh (c : Fin 2) : decide (VoronoiAdjacent d (L.shell i) (L.deep c) ∧ VoronoiAdjacent d (L.shell j) (L.deep c))=
          (has (L.mask c) i && has (L.mask c) j) := by rw [Bool.decide_and,adjS,adjS]
      simpa only [s,commonSS,ss,bitPair,dh,L.rim_pair hn] using h
  exact ⟨s,⟨ss,fun c i => by rw [sm]; exact L.mask_has c i,L.dd_iff,deg⟩,
    hcs,L.order,one 0,one 1,pair,check⟩

end
end DiskCovering.N28.Lower.B16.K10.Core.TenCore
