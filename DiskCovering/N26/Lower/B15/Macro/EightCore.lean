module

public import DiskCovering.N26.Lower.B15.Macro.Original
public import Mathlib.Data.List.Rotate
meta import DiskCovering.N26.Lower.B15.Macro.Original

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Minimality.FullRim
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators

def balancedWord : List Nat := [1,2,2,2,2,2,2,2]
def duo (a b : Fin 8) : List Nat := [min a.val b.val,max a.val b.val]
def trio (a b c : Fin 8) : List Nat := [a.val,b.val,c.val].mergeSort

private def coreKeys := (groups.take 5).flatMap fun blk => names blk.data

private theorem core_subset {p : Pattern} (h : p∈coreKeys) : p∈patterns := by
  obtain ⟨blk,inTake,hp⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨blk,List.mem_of_mem_take inTake,hp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem core_checked :
    (∀ a b : Fin 8, a≠b → b≠finRotate 8 a → a≠finRotate 8 b →
      (⟨balancedWord,1,duo a b⟩ : Pattern)∈coreKeys) ∧
    (∀ a b c : Fin 8, a≠b → a≠c → b≠c →
      (⟨balancedWord,2,trio a b c⟩ : Pattern)∈coreKeys) := by
  let isCore (word : Pattern) := decide (word ∈ coreKeys)
  have h :
      ((List.finRange 8).all fun a => (List.finRange 8).all fun b =>
        !(decide (a≠b) && decide (b≠finRotate 8 a) && decide (a≠finRotate 8 b)) ||
        isCore ⟨balancedWord,1,duo a b⟩) &&
      ((List.finRange 8).all fun a => (List.finRange 8).all fun b =>
        (List.finRange 8).all fun c =>
          !(decide (a≠b) && decide (a≠c) && decide (b≠c)) ||
          isCore ⟨balancedWord,2,trio a b c⟩) = true := by native_decide
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, isCore] at h
  exact ⟨fun a b ab bc ac => (h.1 a b).resolve_left (by rw [decide_eq_true ab, decide_eq_true bc, decide_eq_true ac]; decide),
    fun a b c ab ac bc => (h.2 a b c).resolve_left (by simp [ab,ac,bc])⟩

noncomputable section
open scoped Classical

def ringOrder {k : Nat} (hk : k=8) (b : Fin k) : Fin 8 ≃ Fin k :=
  (finCongr hk.symm).trans (Equiv.ofBijective (rotateAt b) (rotateAt_bijective b))

private theorem ring_next {k : Nat} (hk : k=8) (b : Fin k) (i : Fin 8) :
    ringOrder hk b (finRotate 8 i)=finRotate k (ringOrder hk b i) := by
  change rotateAt b (finCongr hk.symm (finRotate 8 i))=_
  rw [DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate,rotateAt_next]
  rfl

private theorem extend_with {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    {w : List Nat} (T : Realization D ⟨w,0,[]⟩) (kind : Nat) (indices : List Nat)
    (extra : ∀ f ∈ (⟨w,kind,indices⟩ : Pattern).faces,
      f ∉ (⟨w,0,[]⟩ : Pattern).faces → ∃ t : D.Face, ∀ v∈f,T.label v∈t.val) :
    Nonempty (Realization D ⟨w,kind,indices⟩) := by
  refine ⟨⟨T.arc,T.forward,T.label,T.outer,?_⟩⟩
  intro f hf
  by_cases h : f∈(⟨w,0,[]⟩ : Pattern).faces
  · exact T.faces f h
  · exact extra f hf h

/-- A chord uses any original face containing both endpoints. In the chordless
case the three debited faces contain the very same deep site, each on the
inside of its specified rim edge. -/

def EightChart {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (h8 : A.rim.size=8) (b : Fin A.rim.size) (w : List Nat) : Prop :=
  ∀ z : Fin D.m, ∃ T : Realization D ⟨w,0,[]⟩,
    (∀ i : Fin 8,T.label (centerOf (15+i.val))=A.rim.vertex (ringOrder h8 b i)) ∧ T.label (centerOf 23)=z

theorem balanced_from_chart {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=15) (h8 : A.rim.size=8) (b : Fin A.rim.size)
    (get : EightChart D A h8 b balancedWord) (cap : R≤workingUpper) : False := by
  let e := ringOrder h8 b
  rcases fifteen_eight_chord_or_shared D hm hb A.rim h8 with ⟨i,j,adj,n₁,n₂⟩ | ⟨z,_,many⟩
  · let a := e.symm i
    let c := e.symm j
    have ha : e a=i := e.apply_symm_apply _
    have hc : e c=j := e.apply_symm_apply _
    have ne : a≠c := fun h => adj.1 (congrArg A.rim.vertex (ha.symm.trans ((congrArg e h).trans hc)))
    have n₁' : c≠finRotate 8 a := by intro h; apply n₁; rw [←hc,h,ring_next,ha]
    have n₂' : a≠finRotate 8 c := by intro h; apply n₂; rw [←ha,h,ring_next,hc]
    obtain ⟨T,hl,_⟩ := get (A.rim.vertex i)
    obtain ⟨f,hf⟩ := (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.edge_has_face D.boundary) D.normalizedCover D.rho_half
      {A.rim.vertex i,A.rim.vertex j} ((pair_mem_voronoiEdges_iff _ _ _).mpr adj)
    have hA : T.label (centerOf (15+a.val))∈f.val := by rw [hl,ha]; exact hf (by simp)
    have hC : T.label (centerOf (15+c.val))∈f.val := by rw [hl,hc]; exact hf (by simp)
    obtain ⟨M⟩ := extend_with T 1 (duo a c) (by
      intro g hg no
      have he : g={centerOf (15+min a.val c.val),centerOf (15+max a.val c.val)} := by
        change g∈(⟨balancedWord,0,[]⟩ : Pattern).faces ++
          [{centerOf (15+min a.val c.val),centerOf (15+max a.val c.val)}] at hg
        simpa using (List.mem_append.mp hg).resolve_left no
      refine ⟨f,?_⟩
      intro v hv
      rw [he] at hv
      rcases le_total a.val c.val with ac|ca
      · simp only [min_eq_left ac,max_eq_right ac,Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl|rfl <;> assumption
      · simp only [min_eq_right ca,max_eq_left ca,Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl|rfl <;> assumption)
    exact excludes M (core_subset (core_checked.1 a c ne n₁' n₂')) cap
  · obtain ⟨i,j,k,hi',hj',hk',nij,nik,njk⟩ := Finset.two_lt_card_iff.mp many
    let a := e.symm i
    let c := e.symm j
    let d := e.symm k
    have aC : a≠c := e.symm.injective.ne nij
    have aD : a≠d := e.symm.injective.ne nik
    have cD : c≠d := e.symm.injective.ne njk
    have inside (t : Fin 8) (ht : t=a ∨ t=c ∨ t=d) : z∈(A.rim.insideFace (e t)).val := by
      rcases ht with rfl|rfl|rfl
      · simpa [a] using (Finset.mem_filter.mp hi').2
      · simpa [c] using (Finset.mem_filter.mp hj').2
      · simpa [d] using (Finset.mem_filter.mp hk').2
    obtain ⟨T,hl,hz⟩ := get z
    obtain ⟨M⟩ := extend_with T 2 (trio a c d) (by
      intro g hg no
      have hmem : g∈(trio a c d).map (fun t =>
        ({centerOf (15+t),centerOf (15+(t+1)%8),centerOf 23} : Finset Center)) := by
        change g∈(⟨balancedWord,0,[]⟩ : Pattern).faces ++ _ at hg
        exact (List.mem_append.mp hg).resolve_left no
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hmem
      have casesT : t=a.val ∨ t=c.val ∨ t=d.val := by simpa [trio] using ht
      have lt : t<8 := by rcases casesT with rfl|rfl|rfl <;> omega
      let v : Fin 8 := ⟨t,lt⟩
      have vz : z∈(A.rim.insideFace (e v)).val := inside v (by
        rcases casesT with et|et|et
        · exact Or.inl (Fin.ext et)
        · exact Or.inr (Or.inl (Fin.ext et))
        · exact Or.inr (Or.inr (Fin.ext et)))
      have edge := A.rim.inside_edge (e v)
      obtain ⟨_,_,left,right,_,_,_,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners D.normalizedCover _ edge
      have first : T.label (centerOf (15+t))=A.rim.vertex (e v) := hl v
      have next : T.label (centerOf (15+(t+1)%8))=A.rim.vertex (finRotate A.rim.size (e v)) := by
        have h := hl (finRotate 8 v)
        have nextIndex : (finRotate 8 v).val=(t+1)%8 := DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val v
        have nextSite : e (finRotate 8 v)=finRotate A.rim.size (e v) := ring_next h8 b v
        rw [nextIndex,nextSite] at h
        exact h
      refine ⟨A.rim.insideFace (e v),?_⟩
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl|rfl|rfl
      · rw [first]; assumption
      · rw [next]; assumption
      · rwa [hz])
    exact excludes M (core_subset (core_checked.2 a c d aC aD cD)) cap

theorem balanced_excludes {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=15) (h8 : A.rim.size=8)
    (full : originalBlock A.root=interiorSites D.center) (ho : IsEmpty (OwnerFace D.center))
    (b : Fin A.rim.size) (wordEq : wordAt A b=balancedWord) (cap : R≤workingUpper) : False := by
  apply balanced_from_chart D A hm hb h8 b _ cap
  rw [←wordEq]
  intro z
  obtain ⟨T,hT⟩ := labelled_ring D A (by omega) hb full ho b z
  refine ⟨T,fun i => ?_,?_⟩
  · rw [hT]
    exact lab_shell D A hb _ b z (by omega) i.val (by omega)
  · rw [hT,lab_deep D A hb _ b z h8]

end
end DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro
