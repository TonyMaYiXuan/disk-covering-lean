module

public import DiskCovering.N29.Lower.B17.K10.MirrorFaces
meta import DiskCovering.N29.Lower.B17.K10.MirrorFaces
public import DiskCovering.N29.Lower.B17.K10.MirrorSites
meta import DiskCovering.N29.Lower.B17.K10.MirrorSites
public import DiskCovering.N29.Lower.Classification.Unit22MinimumExit
meta import DiskCovering.N29.Lower.Classification.Unit22MinimumExit

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror
open DiskCovering.N29.Lower.Classification (CappedMinimum DiagramLabels PairLabels PhysicalDiagram Recurs Rim cycleNext rimPairs)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Basic.OrthogonalPhase
open scoped Classical
noncomputable section

def rev {m : ℕ} (i : Fin m) : Fin m := ⟨m-1-i.val,by have h:=i.isLt;omega⟩
theorem rev_twice {m : ℕ} (i : Fin m) : rev (rev i)=i := Fin.ext (by dsimp [rev];have h:=i.isLt;omega)
theorem rev_inj {m : ℕ} : Function.Injective (@rev m):=fun _ _ eq=>by simpa only [rev_twice] using congrArg rev eq
theorem rev_down {m : ℕ} {i j : Fin m} (h : i<j) : rev j<rev i := by
  change m-1-j.val<m-1-i.val;have hj:=j.isLt;change i.val<j.val at h;omega
theorem rev_left {m : ℕ} (i : Fin m) : rev i.castSucc=(rev i).succ := Fin.ext (by dsimp [rev];have h:=i.isLt;omega)
theorem rev_right {m : ℕ} (i : Fin m) : rev i.succ=(rev i).castSucc := Fin.ext (by dsimp [rev];have h:=i.isLt;omega)
theorem rev_last (m : ℕ) : rev (Fin.last m)=0 := Fin.ext (by simp [rev])
theorem rev_zero (m : ℕ) : rev (0 : Fin (m+1))=Fin.last m := Fin.ext (by simp [rev])
theorem rev_next {m : ℕ} (i : Fin m) : cycleNext (rev (cycleNext i))=rev i := by
  apply Fin.ext
  change ((m-1-((i.val+1)%m))+1)%m=m-1-i.val
  have hi:=i.isLt
  by_cases h : i.val+1<m
  · rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega)];omega
  · have last : i.val+1=m:=by omega
    rw [last,Nat.mod_self,Nat.sub_zero,show m-1+1=m by omega,Nat.mod_self];omega

theorem boundary_neg (u : ℝ) : boundaryPoint (-u)=reflect (boundaryPoint u) := by
  simp [boundaryPoint,reflect,mul_neg]
theorem reverse_pairs {m n : ℕ} (o : Fin m→Fin n) :
    PairLabels (o ∘ rev)=(PairLabels o).image Prod.swap := by
  ext ij
  constructor
  · intro mem;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem
    let k:=rev (cycleNext i)
    have next : cycleNext k=rev i:=rev_next i
    exact Finset.mem_image.mpr ⟨(o k,o (cycleNext k)),Finset.mem_image_of_mem _ (Finset.mem_univ k),by simp [next,k]⟩
  · intro mem;obtain ⟨_,old,rfl⟩:=Finset.mem_image.mp mem
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp old
    refine Finset.mem_image.mpr ⟨rev (cycleNext k),Finset.mem_univ _,?_⟩
    simp [rev_twice,rev_next]

def cycle {n : ℕ} {d : Fin n→Point} (C : BoundaryCycle d) : BoundaryCycle (sites d) where
  count:=C.count
  count_pos:=C.count_pos
  turns:=fun i=> -C.turns (rev i)
  turns_strict:=fun _ _ h=>neg_lt_neg (C.turns_strict (rev_down h))
  period := by
    change -C.turns (rev (Fin.last C.count)) = -C.turns (rev (0 : Fin (C.count + 1))) + 1
    rw [rev_last, rev_zero, C.period]
    have hz : (0 : Fin (C.count + 1)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by simp)
    rw [hz]
    ring
  owner:=C.owner ∘ rev
  owner_injective:=C.owner_injective.comp rev_inj
  owner_range:=by
    intro i;rw [boundarySites,C.owner_range];constructor
    · rintro ⟨k,rfl⟩;exact ⟨rev k,by simp only [Function.comp_apply,rev_twice]⟩
    · rintro ⟨k,rfl⟩;exact ⟨rev k,rfl⟩
  owns_arc:=by
    intro i u bounds;rw [rev_left,rev_right] at bounds
    have source:=C.owns_arc (rev i) (-u) ⟨by linarith only [bounds.2],by linarith only [bounds.1]⟩
    have same:= (cell d (C.owner (rev i)) _).mpr source
    rw [boundary_neg,twice] at same;exact same

theorem rim_pairs {n : ℕ} {d : Fin n→Point} (C : BoundaryCycle d) :
    rimPairs (cycle C)=(rimPairs C).image Prod.swap := reverse_pairs C.owner

def labels {n : ℕ} (K : DiagramLabels n) : DiagramLabels n:=(K.1,K.2.image Prod.swap)

theorem recurs {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {K : DiagramLabels n}
    (h : Recurs d mark r K) : Recurs (sites d) (rim ∘ mark) r (labels K) := by
  intro η pos
  obtain ⟨ε,ep,small,e,C,A,margin,tri,boundary⟩:=h η pos
  exact ⟨ε,ep,small,sites e,cycle C,approximation A,margin,(faces e).trans tri,
    (rim_pairs C).trans (congrArg (fun a : Finset (Fin n × Fin n)=>a.image Prod.swap) boundary)⟩

theorem diagram {M n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) (min : CappedMinimum M n r d) (cap : r≤(Root.cap:ℝ)) :
    ∃ D' : PhysicalDiagram (sites d) (rim ∘ mark) r,D'.labels=labels D.labels := by
  have h:=recurs D.incidences.recurs
  obtain ⟨o,t,list,arcs⟩:=h.strict_arcs (covering min.covering) cap
  exact ⟨⟨labels D.labels,⟨h,h.face_count,fun _ f=>h.face_incidences f,fun _ e=>h.rim_incidences e⟩,o,t,list,arcs⟩,rfl⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror
end

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror
open DiskCovering.N29.Lower.Classification (Listed StrictArcFamily TurnBox arcGap positiveOwners)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Basic.OrthogonalPhase
open scoped Classical BigOperators
noncomputable section

def reverseTurns {b : ℕ} (t : TurnBox b) : TurnBox b:=fun j=>
  ⟨2-(t (rev j)).val,by linarith only [(t (rev j)).property.2],by linarith only [(t (rev j)).property.1]⟩
theorem gap {b : ℕ} (t : TurnBox b) (i : Fin b) : arcGap (reverseTurns t) i=arcGap t (rev i) := by
  simp only [arcGap,reverseTurns,rev_left,rev_right];ring
theorem boundary_two (u : ℝ) : boundaryPoint (2-u)=reflect (boundaryPoint u) := by
  rw [show 2-u=(-u+1)+1 by ring,boundaryPoint_period_one,boundaryPoint_period_one,boundary_neg]
theorem order {n b : ℕ} {o : Fin b→Fin n} {d : Fin n→Point} {R : Finset (Fin n×Fin n)}
    (list : Listed (positiveOwners d) R o) : Listed (positiveOwners (sites d)) (R.image Prod.swap) (o ∘ rev) := by
  refine ⟨list.1.comp rev_inj,?_,(reverse_pairs o).trans (congrArg (fun z : Finset (Fin n×Fin n)=>z.image Prod.swap) list.2.2)⟩
  rw [positive,←list.2.1];ext x;constructor
  · intro h;obtain ⟨i,_,eq⟩:=Finset.mem_image.mp h;exact Finset.mem_image.mpr ⟨rev i,Finset.mem_univ _,eq⟩
  · intro h;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨rev i,Finset.mem_univ _,by simp only [Function.comp_apply,rev_twice]⟩

theorem arcs {b n : ℕ} {t : TurnBox b} {o : Fin b→Fin n} {d : Fin n→Point} (H : StrictArcFamily o d t) :
    StrictArcFamily (o ∘ rev) (sites d) (reverseTurns t) := by
  have monotone : StrictMono (fun j=>(reverseTurns t j).val):= by
    intro i j ij;change 2-(t (rev i)).val<2-(t (rev j)).val
    exact sub_lt_sub_left (H.turns_strict (rev_down ij)) 2
  refine ⟨⟨?_,fun i=>(monotone (Fin.castSucc_lt_succ (i := i))).le,?_,?_⟩,monotone,
    fun i=>by rw [gap];exact H.gap_positive _,fun i=>by rw [gap];exact H.gap_capped _,?_⟩
  · simp only [reverseTurns,rev_last,rev_zero];linarith only [H.closed_arcs.1]
  · intro i;change arcGap (reverseTurns t) i≤1/6
    rw [gap];exact H.closed_arcs.2.2.1 _
  · intro i a j
    let h : Set.Icc (0:ℝ) 1:=⟨1-a.val,by linarith only [a.property.2],by linarith only [a.property.1]⟩
    let x:=(1-h.val)*(t (rev i).castSucc).val+h.val*(t (rev i).succ).val
    have tr : (1-a.val)*(reverseTurns t i.castSucc).val+a.val*(reverseTurns t i.succ).val=2-x:=by
      simp only [reverseTurns,rev_left,rev_right,x,h];ring
    change sqDist (boundaryPoint _) (sites d (o (rev i)))≤sqDist (boundaryPoint _) (sites d j)
    rw [tr,boundary_two];simpa only [sites,reflect_distance] using H.closed_arcs.2.2.2 (rev i) h j
  · let e : Fin b ≃ Fin b:=⟨rev,rev,rev_twice,rev_twice⟩
    simp only [gap];exact (e.sum_comp (arcGap t)).trans H.degree_one

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror
end

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim Unit22Placement positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem order_sync (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative) :
    rimOrder (source C E)=(fun j=>rimOrder (labels C E) (3+j)) ∘ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.rev := by
  funext i;change sourceLabels C E (embedding (site i.val))=rimOrder (labels C E) (3+DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.rev i)
  have index:= (by decide : ∀ i : Slot,embedding (site i.val)=site (3+DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.rev i:Slot).val) i
  rw [index];exact congrFun (source_rim C E) _

/-- If the true shell pose and true outer tour have opposite orientations,
the reflected perturbation diagrams realize the original source placement.
The same mirror acts on all sites, covering disks, marks and boundary arcs. -/
theorem placement (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (member : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words) (key : C.key=originalKey) (base : C.pose.1=Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked)
    (opposite : C.pose.2.1≠C.cumulative.flip)
    (least : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) :
    ∃ D' : PhysicalDiagram (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.sites d) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.rim ∘ mark) r,D'.labels=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.labels D.labels ∧
      Nonempty (Unit22Placement D') := by
  obtain ⟨D',eq⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.diagram D least cap
  obtain ⟨t,order,arcs,points⟩:=actual_arcs C E
  obtain ⟨v,vArcs,_⟩:=rotated_arcs arcs 3
  have o:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.order (shift_listed order 3)
  have a:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.arcs vArcs
  refine ⟨D',eq,⟨⟨source C E,reverseWord (word E),belongs member,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.reverseTurns v,?_,?_,?_⟩⟩⟩
  · rw [order_sync,eq];exact o
  · rw [order_sync];exact a
  · intro i;rw [eq]
    change labelledTriangle _ (raw _ i.val)∈D.labels.1
    by_cases small : i.val<27
    · exact outer C E member ⟨i.val,small⟩
    · let j : Fin 12:=⟨i.val-27,by have h:=i.isLt;omega⟩
      have loc : i.val=27+j.val:=by dsimp [j];omega
      rw [loc];exact central C E key base opposite j

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem excluded_address (C : MarkedSource D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) :
    let A:=C.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    singleSource∉entries C.key (actualIndex A E) := by
  let A:=C.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
  change singleSource ∉ entries C.key (actualIndex A E)
  intro hit
  have id:=(source22.1 _ _).mp hit
  have base:=((inverse C.pose (Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked) 0).2.2.1).mp id.2
  have dir:=(C.original_orbits E).2.2 hit
  have one : (origins D hb).card=1:=by rw [E.sole];simp
  have hm:=source_member E (C.single one)
  obtain ⟨D',_,⟨T⟩⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.placement A E hm id.1 base dir L cap
  exact T.excluded (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum L) coarse cap

def remainingRoots := Central.Classification.SeventeenCentral.Catalog.roots.filter (fun r=>decide (2≤r.family ∧ r≠singleSource))
theorem remaining_length : remainingRoots.length=82 := by native_decide
theorem remaining_iff {a : Central.Classification.SeventeenCentral.Catalog.Root} : a∈remainingRoots ↔ a∈Central.Classification.SeventeenCentral.Catalog.roots ∧ 2≤a.family ∧ a≠singleSource := by
  simp [remainingRoots]

structure Dispatched (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends MarkedSource D Q hb cover where
  size_remaining : remainingRoots.length=82
  unit22_out : ∀ E : EarOffset (origins D hb) frame cumulative,let C:=toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    singleSource∉entries key (actualIndex C E)
  surviving : ∀ E : EarOffset (origins D hb) frame cumulative,let C:=toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    key∈sparseKeys → ∃! a,a∈entries key (actualIndex C E) ∧ a∈remainingRoots ∧
      ∃ p : Central.Classification.SeventeenCentral.Catalog.Pose,stable key p=true ∧ Central.Classification.SeventeenCentral.Catalog.sites labels pose (Fin.castAdd 2 (act p ⟨a.ear%10,by omega⟩))=ears.w E.origin

theorem original_dispatch (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (src : Nonempty (MarkedSource D Q hb cover)) :
    Nonempty (Dispatched D Q hb cover) := by
  obtain ⟨C⟩:=src;have ruled:=fun E=>excluded_address C E L coarse cap
  refine ⟨⟨C,remaining_length,ruled,?_⟩⟩
  intro E
  dsimp only
  intro key
  obtain ⟨a,hit,unique⟩:=(C.original_orbits E).1 key
  have ne : a≠singleSource:=fun eq=>ruled E (eq ▸ hit)
  have entry:=List.mem_filter.mp hit
  have flags:=of_decide_eq_true (Bool.and_eq_true_iff.mp entry.2).1
  exact ⟨a,⟨hit,remaining_iff.mpr ⟨entry.1,flags.1,ne⟩,(C.original_orbits E).2.1 a hit⟩,fun _ h=>unique _ h.1⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
