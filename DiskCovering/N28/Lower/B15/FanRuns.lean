module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B15.DoubleTriple
public import DiskCovering.N28.Lower.B15.AnnularFans.Census

@[expose] public section

namespace DiskCovering.N28.Lower.B15.FanRuns
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock
open DiskCovering.N28.Lower.B15.BoundaryBand Classification.AnnularReading
open DiskCovering.N28.Lower.B15.DoubleTriple
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

def shift (h15 : C.count=15) (u : Fin 15) : Reading 15 C.count false where
  map := (Equiv.addLeft u).trans (finCongr h15.symm)
  step := by
    intro i
    change finCongr h15.symm (u + finRotate 15 i) = finRotate C.count (finCongr h15.symm (u+i))
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    simp only [finCongr_apply, Fin.val_cast, h15]
    rw [finRotate_apply, ← add_assoc]
    simpa only [finRotate_apply] using Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (u+i)

def j15 {k : Nat} (v : Fin k) : Fin 15 := Fin.ofNat 15 v.val
def Run (h15 : C.count=15) (a : Fin 15) (x : Fin 28) := ∀ j : Fin 3,
  tip A (C:=C) ((shift h15 a).map (j15 j))=x

private theorem next' (h15 : C.count=15) (a i : Fin 15) :
    C.next ((shift h15 a).map i)=(shift h15 a).map (i+1) := by
  rw [(boundary_next_eq_finRotate C)]
  simpa only [finRotate_apply] using ((shift h15 a).step i).symm

private theorem add' (h15 : C.count=15) (a k j : Fin 15) :
    (shift h15 a).map (k+j)=(shift h15 (a+k)).map j := congrArg (finCongr h15.symm) (add_assoc a k j).symm

private theorem reach (h15 : C.count=15) (hn : NormalizedCover d upperRadius)
    {a : Fin 15} {x : Fin 28} (hi : Run A h15 a x) :
    DiskCovering.N28.Lower.B15.OwnerClusters.owners C x=Finset.univ.image (fun j : Fin 4 => (shift h15 a).map (j15 j)) := by
  let e := fun j : Fin 4 => (shift h15 a).map (j15 j)
  have inj : Function.Injective e :=
    (shift h15 a).map.injective.comp (by decide +kernel : Function.Injective (@j15 4))
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    have slots : ∀ j : Fin 4,∃ t : Fin 3,j15 j=j15 t ∨ j15 j=j15 t+1 := by decide
    obtain ⟨t,side⟩ := slots j
    let u := (shift h15 a).map (j15 t)
    let f := ordinary A u
    have tipmem : x∈f.val := by
      change x∈(ordinary A u).val
      rw [vertices A,show tip A u=x from hi t]; simp
    have xtip := (show tip A u=x from hi t)
    have occ : (shift h15 a).map (j15 j)=u ∨ (shift h15 a).map (j15 j)=C.next u := by
      rcases side with eq|eq
      · exact Or.inl (congrArg (shift h15 a).map eq)
      · exact Or.inr ((congrArg (shift h15 a).map eq).trans (next' h15 a _).symm)
    have owner : C.owner ((shift h15 a).map (j15 j))∈f.val := by
      rcases occ with h|h <;> rw [h,vertices A] <;> simp
    have different : x≠C.owner ((shift h15 a).map (j15 j)) := by
      have htip : tip A u∈f.val ∧ tip A u≠C.owner u ∧ tip A u≠C.owner (C.next u) := by
        exact (exists_tip A u).choose_spec
      rcases occ with h|h
      · rw [h,←xtip]; exact htip.2.1
      · rw [h,←xtip]; exact htip.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,f.witness,
      f.witness_mem hn.no_three_collinear _ tipmem,f.witness_mem hn.no_three_collinear _ owner⟩
  · have h := DiskCovering.N28.Lower.B15.OwnerClusters.at_most_four hn h15 x
    have card : (Finset.univ.image e).card=4 := by
      rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    exact h.trans_eq card.symm

private theorem positions : ∀ a b : Fin 15, (∃ u v : Fin 4,a+j15 u=b+j15 v) →
    (∀ i j : Fin 3,a+j15 i≠b+j15 j) → b=a+3 ∨ a=b+3 := by decide

private theorem linked (h15 : C.count=15) (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius)
    {a b : Fin 15} {x y : Fin 28} (one : Run A h15 a x) (two : Run A h15 b y) (eq : b=a+3) : False := by
  subst b
  apply DiskCovering.N28.Lower.B15.DoubleTriple.excluded A (shift h15 a) ![x,y] hn h15 ho
  intro j
  have right (u : Fin 3) : tip A ((shift h15 a).map (3+j15 u))=y := by rw [add']; exact two u
  fin_cases j
  · exact one 0
  · exact one 1
  · exact one 2
  · exact right 0
  · exact right 1
  · exact right 2

theorem unique_receiver (h15 : C.count=15) (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius)
    {a b : Fin 15} {x y : Fin 28} (one : Run A h15 a x) (two : Run A h15 b y) : x=y := by
  by_contra ne
  let e := finCongr h15.symm
  have count {a : Fin 15} {x : Fin 28} (r : Run A h15 a x) : 4≤(DiskCovering.N28.Lower.B15.OwnerClusters.owners C x).card := by
    rw [reach A h15 hn r]
    have inj : Function.Injective (fun j : Fin 4 => (shift h15 a).map (j15 j)) :=
      (shift h15 a).map.injective.comp (by decide : Function.Injective (@j15 4))
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  obtain ⟨p,ax,by'⟩ := DiskCovering.N28.Lower.B15.OwnerClusters.shared_owner hn h15 x y (count one) (count two)
  rw [reach A h15 hn one] at ax
  rw [reach A h15 hn two] at by'
  obtain ⟨i,_,hp⟩ := Finset.mem_image.mp ax
  obtain ⟨j,_,hq⟩ := Finset.mem_image.mp by'
  have intersect : a+j15 i=b+j15 j := e.injective (hp.trans hq.symm)
  have sep (i j : Fin 3) : a+j15 i≠b+j15 j := by
    intro he
    exact ne ((one i).symm.trans ((congrArg (fun v => tip A (e v)) he).trans (two j)))
  rcases positions a b ⟨i,j,intersect⟩ sep with eq|eq
  · exact linked A h15 ho hn one two eq
  · exact linked A h15 ho hn two one eq

theorem from_advance (h15 : C.count=15) (ho : IsEmpty (OwnerFace d))
    (Q : originalBlock A.root=interiorSites d) {i : Fin A.rim.size} (h : 3≤A.advance i) :
    ∃ a,Run A h15 a (A.rim.vertex i) := by
  let a := finCongr h15 (A.ownerAt Q i 0)
  let O := shift h15 a
  let slot (j : Fin 4) : Fin (A.advance i+1) := ⟨j.val,by omega⟩
  have map (j : Fin 4) : O.map (j15 j)=A.ownerAt Q i (slot j) := by
    induction j using Fin.induction with
    | zero => simp [O,a,shift,j15,slot]
    | succ j ih =>
      have step : j15 j.succ=j15 j.castSucc+1 := by fin_cases j <;> rfl
      rw [step,←next',ih]
      exact (A.ownerAt_next Q ho i ⟨j.val,by omega⟩).symm
  refine ⟨a,?_⟩
  intro j
  let t : Fin (A.advance i) := ⟨j.val,by omega⟩
  have start : O.map (j15 j)=A.ownerAt Q i t.castSucc := map j.castSucc
  have ns := mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)
  change tip A (O.map (j15 j))=_
  rw [start]
  apply exact_tip A ns (f:=A.middleFace i t)
  rw [←A.ownerAt_next Q ho i t]
  have F : (A.middleFace i t).val={A.rim.vertex i,C.owner (A.ownerAt Q i t.castSucc),C.owner (A.ownerAt Q i t.succ)} := by
    simp only [A.ownerAt_eq]; exact (A.star i).face_vertices _
  rw [F]; ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto

theorem at_most_one (h15 : C.count=15) (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius)
    (Q : originalBlock A.root=interiorSites d) : (Finset.univ.filter (fun i => A.advance i = 3)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨a,ha⟩ := from_advance A h15 ho Q (Finset.mem_filter.mp hi).2.ge
  obtain ⟨b,hb⟩ := from_advance A h15 ho Q (Finset.mem_filter.mp hj).2.ge
  exact A.rim.vertex.injective (unique_receiver A h15 ho hn ha hb)

end
end DiskCovering.N28.Lower.B15.FanRuns
