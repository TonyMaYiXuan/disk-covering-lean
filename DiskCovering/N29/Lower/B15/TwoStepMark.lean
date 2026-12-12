module

public import DiskCovering.N29.Lower.B15.TwoStepAngles

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full side)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def MarkedAt (k : ℕ) {hb : (positiveOwners d).card=15} (_A : Full D Q v o) (T : Frame m) : Prop :=
  ∃ J : Finset O,J.card=k ∧ Disjoint J (J.image (fun i=>i+1)) ∧
    (∀ i∈J,T.side i=T.side (i+1)) ∧
    ∀ (η : ℝ),let X:=outer D hb
      ∑ i∈J,η*(correction (X i) (X (i+1)) (center r d (v (T.side i)))+
        correction (X (i+1+1)) (X (i+1)) (center r d (v (T.side (i+1)))))=0

def Marked {hb : (positiveOwners d).card=15} (A : Full D Q v o) (T : Frame m) : Prop :=
  MarkedAt (15-m) (hb:=hb) A T

/-- The two SOO addresses of a length-two run are consecutive on the original
cycle and share that run's actual apex. -/
private theorem sector_side [NeZero m] {T : Frame m} (P : Course T) (j : Fin m)
    (k : ℕ) (inside : k<runs P j) :
    T.side (P.start+((startAt (runs P) j.val+k:ℕ):O))=site P j := by
  let C:=cursor P.localSteps P.start
  let i : O:=((startAt (runs P) j.val+k:ℕ):O)
  have beginAt : startAt (runs P) j.val=before C j.val:=prefix_sum P j.isLt.le
  have c:=sector C (monotone P.localSteps P.start) (j:=j.val) (t:=k) inside
  have strict : before C j.val+k<before C (j.val+1) := by
    rw [before_step];change k<histogram C j.val at inside;omega
  have cap : before C (j.val+1)≤15:=(Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have iv : i.val=before C j.val+k := by
    change (startAt (runs P) j.val+k)%15=_
    rw [beginAt,Nat.mod_eq_of_lt (strict.trans_le cap)]
  change T.side (P.start+i)=_
  rw [P.sides];change point _ _ (C i.val)=_;rw [iv,c]
  rfl

/-- Select any number of genuine disjoint length-two runs bounded by the actual histogram. -/
theorem original_at {k : ℕ} (M : CappedMinimum 29 n r d) (rp : 0<r) {hb : (positiveOwners d).card=15}
    {A : Full D Q v o} {T : Frame m} (R : Reading A hb T)
    (apart : Disjoint Q (positiveOwners d)) (choice : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) A T)
    (take : k≤count T 2) : MarkedAt k (hb:=hb) A T := by
  obtain ⟨positive,placed⟩:=choice
  let : NeZero m:=⟨positive.ne'⟩
  obtain ⟨P,_⟩:=placed
  let g:=runs P
  let good:=Finset.univ.filter (fun j : Fin m=>g j=2)
  let e:=spin (T.side P.start) P.flip
  have ordered (j : Fin m) : g j=multiplicity T (e j) := (actual_lengths P j).trans (congrArg (multiplicity T) (spin_eq P j))
  have countGood : good.card=count T 2 := by
    have perm:=e.sum_comp (fun j=>if multiplicity T j=2 then (1:ℕ) else 0)
    change (∑ j : Fin m,if multiplicity T (e j)=2 then 1 else 0)=_ at perm
    simpa only [good,count,←ordered,Finset.sum_boole,Nat.cast_id] using perm
  obtain ⟨J,sub,number⟩:=Finset.exists_subset_card_eq (take.trans_eq countGood.symm)
  let begin_:=fun j : Fin m=>P.start+((startAt g j.val:ℕ):O)
  have both (j : Fin m) (h : j∈J) : T.side (begin_ j)=site P j ∧ T.side (begin_ j+1)=site P j := by
    have two:=(Finset.mem_filter.mp (sub h)).2
    change runs P j=2 at two
    refine ⟨?_,?_⟩
    · simpa only [Nat.add_zero,begin_,g] using sector_side P j 0 (by omega)
    · simpa only [Nat.cast_add,Nat.cast_one,add_assoc,begin_,g] using sector_side P j 1 (by omega)
  have inj : Function.Injective (site P) := by
    intro i j eq;exact e.injective (by simpa only [spin_eq] using eq)
  have no (j : Fin m) : begin_ j≠begin_ j+1 := (by decide : ∀ i : O,i≠i+1) _
  have starts : Set.InjOn begin_ (↑J : Set (Fin m)) := fun a ha b hb eq=>
    inj (((both a ha).1.symm.trans (congrArg T.side eq)).trans (both b hb).1)
  let first:=J.image begin_
  have dis : Disjoint first (first.image (fun i=>i+1)) := by
    apply Finset.disjoint_left.mpr
    intro i a b
    obtain ⟨j,hj,firstEq⟩:=Finset.mem_image.mp a
    obtain ⟨k,mem,nextEq⟩:=Finset.mem_image.mp b
    obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp mem
    have eq:=firstEq.trans nextEq.symm
    have same:=inj (((both j hj).1.symm.trans (congrArg T.side eq)).trans (both l hl).2)
    cases same;exact no j eq
  have same (i : O) (hi : i∈first) : T.side i=T.side (i+1) := by
    obtain ⟨j,h,rfl⟩:=Finset.mem_image.mp hi;exact (both j h).1.trans (both j h).2.symm
  refine ⟨first,(Finset.card_image_of_injOn starts).trans number,dis,same,?_⟩
  intro η
  apply Finset.sum_eq_zero
  intro i hi
  have eq:=same i hi
  have h:=cancel M rp R apart eq
  dsimp only at h ⊢
  rw [←eq,h,mul_zero]

theorem original (M : CappedMinimum 29 n r d) (rp : 0<r) {hb : (positiveOwners d).card=15}
    {A : Full D Q v o} {T : Frame m} (R : Reading A hb T)
    (apart : Disjoint Q (positiveOwners d)) (choice : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) A T) :
    Marked (hb:=hb) A T := by
  apply original_at M rp R apart choice
  have a:=R.shellSum;have b:=R.edgeSum;omega


end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep
