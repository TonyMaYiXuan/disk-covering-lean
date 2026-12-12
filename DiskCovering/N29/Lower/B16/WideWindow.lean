module

public import DiskCovering.N29.Lower.B16.RoleBudget
public import DiskCovering.N29.Lower.B16.WideDrawing

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext diskEdges ownerShell positiveOwners switchPoint)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured side)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open Residual.Bridge.Receiver.BridgeLeaf (reaches steps)
open B15.Classification.OwnerAnnulus.Fifteen.Paths (point)
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n m : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {A : Full D Q v o} {hb : (positiveOwners d).card=16}

def spin (a : Fin m) (b : Bool) : Fin m ≃ Fin m where
  toFun x := if b then a-x else a+x
  invFun x := if b then a-x else x-a
  left_inv x := by cases b <;> simp
  right_inv x := by cases b <;> simp
theorem site_eq {T : Frame m} (P : Course T) (j : Fin m) : site P j=spin (T.side P.start) P.flip j := by
  have h : (j.val:Fin m)=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp only [site,point,spin,Equiv.coe_fn_mk,h]

/-- At both ends of every SOO row the source word uses an actual original
Voronoi neighbor of its physical shell apex. -/
theorem same_rim {T : Frame m} (R : Reading A hb T) (P : Course T)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (dis : Disjoint Q (positiveOwners d)) (j : Fin m) (t : ℕ) (small : t<runs P j) :
    let i := P.start+((startAt (runs P) j.val+t:ℕ):O)
    ownerAt D hb i∈neighbors D.labels.1 (v (site P j)) ∧
    ownerAt D hb (i+1)∈neighbors D.labels.1 (v (site P j)) := by
  let i := P.start+((startAt (runs P) j.val+t:ℕ):O)
  have row := A.rimFaces (slot hb i)
  have apex : T.side i=site P j := side_at P j t small
  have actual : ({v (site P j),ownerAt D hb i,ownerAt D hb (i+1)}:Finset (Fin n))∈D.labels.1 := by
    change ({A.third (slot hb i),D.owner (slot hb i),D.owner (cycleNext (slot hb i))}:Finset (Fin n))∈D.labels.1 at row
    have next : cycleNext (slot hb i)=slot hb (i+1) := slot_next hb i
    rw [R.address.rim i,apex,next] at row
    exact row
  have away (k : O) : v (site P j)≠ownerAt D hb k := by
    have inside := (Finset.mem_filter.mp (L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ (site P j)))).1
    have own : ownerAt D hb k∈positiveOwners d := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem (ownerAt D hb) (Finset.mem_univ k)
    exact fun eq => Finset.disjoint_left.mp dis inside (eq.symm ▸ own)
  change ownerAt D hb i∈neighbors D.labels.1 (v (site P j)) ∧
    ownerAt D hb (i+1)∈neighbors D.labels.1 (v (site P j))
  exact ⟨adjacent_of_face actual (away i) (by simp) (by simp),
    adjacent_of_face actual (away (i+1)) (by simp) (by simp)⟩

theorem cap_four {T : Frame m} (R : Reading A hb T) (P : Course T)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (dis : Disjoint Q (positiveOwners d)) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) :
    ∀ j,runs P j≤4 := by
  intro j
  by_contra! five
  let s := P.start+((startAt (runs P) j.val:ℕ):O)
  let x := v (site P j)
  have h₀ : ownerAt D hb s∈neighbors D.labels.1 x := by
    simpa only [s,x,Nat.add_zero] using (same_rim R P L dis j 0 (by omega)).1
  have h₅ : ownerAt D hb (s+5)∈neighbors D.labels.1 x := by
    have h := (same_rim R P L dis j 4 (by omega)).2
    have eq : P.start+((startAt (runs P) j.val+4:ℕ):O)+1=s+5 := by
      dsimp only [s];push_cast;abel
    simpa only [eq,x] using h
  have a : reaches D x (slot hb s) := Or.inl h₀
  have b : reaches D x (slot hb (s+6)) := Or.inr ⟨slot hb (s+5),by
    have next : cycleNext (slot hb (s+5))=slot hb (s+5+1) := slot_next hb (s+5)
    rw [next,show s+5+1=s+6 by abel],h₅⟩
  exact window M hu hb false rfl a b ((by decide : ∀ s : O,forbidden false s (s+6)) s)

theorem lengths_sum {T : Frame m} (P : Course T) : (∑ j,runs P j)=16 := by
  let e := spin (T.side P.start) P.flip
  have tot : (∑ j,multiplicity T j)=16 := by
    have cnt (j) : multiplicity T j=∑ i : O,if T.side i=j then 1 else 0 := by
      rw [multiplicity,←Finset.sum_filter];simp
    simp_rw [cnt];rw [Finset.sum_comm];simp
  simp_rw [actual_lengths,site_eq]
  exact (Equiv.sum_comp e (multiplicity T)).trans tot

structure Original (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)
    (v o : Fin m→Fin n) where
  g : Fin m→ℕ
  cap : ∀ j,g j≤4
  sum : (∑ j,g j)=16
  start : O
  perm : Fin m ≃ Fin m
  circle : ∃ a b,perm=spin a b
  drawing : Drawn g r
  inner : ∀ j,drawing.inner j=d (v (perm j))
  outer : ∀ i,drawing.outer i=d (ownerAt D hb (start+i))
  anchor : ∀ i,drawing.hand i=switchPoint D.turns (slot hb (start+i))
  shellPort : Fin m ≃ Fin m
  port : ∀ j,o (shellPort j)=ownerAt D hb (start+((startAt g j.val+g j:ℕ):O))
  endpoints : ∀ j,({shellPort j,shellPort j+1}:Finset (Fin m))={perm j,perm (j+1)}

  size : m=10 ∨ m=11 ∨ m=12
  roles : DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.Supply (positiveOwners d) o
  /-- The source word keeps the actual third vertex of every original rim edge. -/
  faces : ∀ j t,t<g j →
    let i:=start+((startAt g j.val+t:ℕ):O)
    ({v (perm j),ownerAt D hb i,ownerAt D hb (i+1)}:Finset (Fin n))∈D.labels.1

def edgePerm (a : Fin m) (b : Bool) : Fin m ≃ Fin m :=
  if b then (spin (a-1) true) else spin a false

def OnRing (A : Full D Q v o) (W : Original D hb v o) : Prop :=
  ∀ j t,t<W.g j → d (A.third (slot hb (W.start+((startAt W.g j.val+t:ℕ):O))))=W.drawing.inner j

theorem original (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (physical : Measured A)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (roles : DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.Supply (positiveOwners d) o)
    (dis : Disjoint Q (positiveOwners d)) (size : m=10 ∨ m=11 ∨ m=12) : ∃ W : Original D hb v o,OnRing A W := by
  obtain ⟨T,R⟩ := read A physical hb L dis
  obtain ⟨P⟩ := course size T R.balance
  obtain ⟨B,hv,ho,ha⟩ := drawn physical R P
  let e := edgePerm (T.side P.start) P.flip
  have ej (j : Fin m) : e j=B15.Classification.OwnerAnnulus.Fifteen.Paths.edge (T.side P.start) P.flip j.val := by
    have val : (j.val:Fin m)=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    change edgePerm (T.side P.start) P.flip j=B15.Classification.OwnerAnnulus.Fifteen.Paths.edge (T.side P.start) P.flip j.val
    rw [B15.Classification.OwnerAnnulus.Fifteen.Paths.edge,val]
    cases P.flip
    · simp [edgePerm,spin]
    · simp [edgePerm,spin]; abel
  have owners (j : Fin m) : o (e j)=ownerAt D hb (P.start+((startAt (runs P) j.val+runs P j:ℕ):O)) := by
    rw [ej,R.address.shell,P.switches,before_step,←prefix_sum P j.isLt.le]
    rfl
  have endpoints (j : Fin m) : ({e j,e j+1}:Finset (Fin m))=
      {spin (T.side P.start) P.flip j,spin (T.side P.start) P.flip (j+1)} := by
    simpa only [ej,←site_eq,site] using P.pairs j
  have face (j : Fin m) (t : ℕ) (small : t<runs P j) :
      let i:=P.start+((startAt (runs P) j.val+t:ℕ):O)
      ({v (spin (T.side P.start) P.flip j),ownerAt D hb i,ownerAt D hb (i+1)}:Finset (Fin n))∈D.labels.1:=by
    let i:=P.start+((startAt (runs P) j.val+t:ℕ):O)
    have source:=A.rimFaces (slot hb i)
    change ({A.third (slot hb i),D.owner (slot hb i),D.owner (cycleNext (slot hb i))}:Finset (Fin n))∈D.labels.1 at source
    have next : cycleNext (slot hb i)=slot hb (i+1) := slot_next hb i
    rw [R.address.rim i,side_at P j t small,site_eq,next] at source
    exact source
  let W : Original D hb v o := ⟨runs P,cap_four R P L dis M hu,lengths_sum P,P.start,spin (T.side P.start) P.flip,⟨_,_,rfl⟩,B,
    fun j => (hv j).trans (congrArg (fun k => d (v k)) (site_eq P j)),ho,ha,e,owners,endpoints,size,roles,face⟩
  refine ⟨W,?_⟩
  intro j t ht
  change d (A.third (slot hb (P.start+((startAt (runs P) j.val+t:ℕ):O))))=B.inner j
  rw [R.address.rim,side_at P j t ht,hv]

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths
