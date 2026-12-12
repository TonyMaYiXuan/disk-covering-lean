module

public import DiskCovering.N29.Lower.B16.ProviderProfiles
public import DiskCovering.N29.Lower.B16.WideFloyd
public import DiskCovering.N29.Lower.B16.WideZeroRuns

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open scoped BigOperators Fin.NatCast
variable {m : ℕ} [NeZero m]
noncomputable section
open scoped Classical
variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {hb : (positiveOwners d).card=16} {v o : Fin m→Fin n}

theorem providers (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (i : O) :
    (Finset.univ.filter (fun j => o j=ownerAt D hb (W.start+i))).card=count W.g i := by
  have inj : Function.Injective (ownerAt D hb) := D.listed.1.comp (slot hb).injective
  have eq (j : Fin m) : o (W.shellPort j)=ownerAt D hb (W.start+endAt W.g j) := by
    unfold endAt start
    rw [←Nat.cast_add]
    exact W.port j
  let cost := fun j : Fin m => if o j=ownerAt D hb (W.start+i) then 1 else (0:ℕ)
  have perm := W.shellPort.sum_comp cost
  have same (j : Fin m) : cost (W.shellPort j)=if endAt W.g j=i then 1 else 0 := by
    dsimp only [cost];rw [eq]
    simp only [inj.eq_iff,add_right_inj]
  simp only [count,Finset.card_filter]
  change (∑ j,cost j)=_
  rw [←perm];simp only [same]

theorem provider_counts (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) :
    (∀ i,count W.g i≤4) ∧ DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.profile (count W.g)∈DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.rows m := by
  let U:=↥(positiveOwners d)
  let lab:=fun i : O => ownerAt D hb (W.start+i)
  have sur : ∀ z : U,∃ i,lab i=z.val := by
    intro z
    have hz : z.val ∈ Finset.univ.image D.owner := by
      rw [D.listed.2.1]
      exact z.property
    obtain ⟨u,_,eq⟩:=Finset.mem_image.mp hz
    refine ⟨(slot hb).symm u-W.start,?_⟩
    simpa only [lab,ownerAt,
      show W.start+((slot hb).symm u-W.start)=(slot hb).symm u by abel,Equiv.apply_symm_apply] using eq
  let phi : O→U:=fun i => ⟨lab i, by
    rw [←D.listed.2.1]
    exact Finset.mem_image_of_mem D.owner (Finset.mem_univ (slot hb (W.start+i)))⟩
  let e : O≃U:=Equiv.ofBijective phi ⟨fun i j eq => by
    have ee:=D.listed.1 (congrArg Subtype.val eq)
    exact add_left_cancel ((slot hb).injective ee),fun z => by
      obtain ⟨i,eq⟩:=sur z
      exact ⟨i,Subtype.ext eq⟩⟩
  let M:=DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.multiplicity (positiveOwners d) o
  have eq (i : O) : M (e i)=count W.g i := providers W i
  have transport (p : ℕ→Prop) [DecidablePred p] :
      (Finset.univ.filter (fun z : U => p (M z))).card=(Finset.univ.filter (fun i : O => p (count W.g i))).card := by
    simp only [Finset.card_filter]
    rw [←e.sum_comp (fun z => if p (M z) then (1:ℕ) else 0)]
    simp only [eq]
  have bill:=W.roles
  change DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.enough (Finset.univ.filter (fun z : U => M z=1)).card
    (Finset.univ.filter (fun z : U => 2≤M z)).card at bill
  rw [transport (fun z => z=1),transport (fun z => 2≤z)] at bill
  exact DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.counts (count W.g) W.size (all_ports W.g) bill

def Observed (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) : Prop :=
  feasible W.g=true ∧ (∀ i : O,(Finset.univ.filter (fun j => o j=ownerAt D hb (W.start+i))).card=count W.g i) ∧
    ((∀ i,count W.g i≤4) ∧ DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.profile (count W.g)∈DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.rows m) ∧
    ∀ i,zeroCount W.g i=count W.g i-1

theorem actual (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : Observed W :=
  ⟨necessary W hr hu,providers W,provider_counts W,zero_fiber W.g W.sum⟩
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs
