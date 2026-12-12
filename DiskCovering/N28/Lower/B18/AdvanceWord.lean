module

public import DiskCovering.N28.Lower.B18.SingleDeep.Ears
public import DiskCovering.N28.Lower.B18.OneEar.Links
public import DiskCovering.N28.Lower.Classification.SupportTable
meta import DiskCovering.N28.Lower.B18.SingleDeep.Ears
meta import DiskCovering.N28.Lower.B18.OneEar.Links
meta import DiskCovering.N28.Lower.Classification.SupportTable

@[expose] public section

namespace DiskCovering.N28.Lower.B18.AdvanceWord
open Root (upperRadius)
open Geometry.Basic (length)
open Classification.ActualCentral Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Classification.SupportPrice
open DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.IndexedWords
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

private theorem table18 : ∀ r∈originalRows,r.1=18 →
    r.2.1=r.2.2.1+2*r.2.2.2 ∧ r.2.2.2≤2 := by native_decide

theorem twice (h18 : C.count=18) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    (∀ a,A.multiplicity a≤2) ∧ multiple A≤2 := by
  obtain ⟨ht,hv⟩ := table18 _ (survivors A (by decide) (by omega) hu hn) h18
  refine ⟨?_,hv⟩
  change A.rim.size=single A+2*multiple A at ht
  let weight (a : Fin C.count) := (if A.multiplicity a=1 then 1 else 0)+
    (if 2≤A.multiplicity a then 2 else 0)
  have hle (a : Fin C.count) : weight a≤A.multiplicity a := by unfold weight; split_ifs <;> omega
  have hs : (∑ a,weight a)=A.rim.size := by
    unfold weight
    rw [Finset.sum_add_distrib,count_sum,count_sum]
    change single A*1+multiple A*2=_
    omega
  intro a
  by_contra! hg
  have hw : weight a<A.multiplicity a := by simp [weight,show A.multiplicity a≠1 by omega,show 2≤A.multiplicity a by omega]; omega
  have h := Finset.sum_lt_sum (s:=Finset.univ) (fun i _ => hle i) ⟨a,Finset.mem_univ _,hw⟩
  rw [hs,shell_count] at h
  exact (lt_irrefl _ h)

private theorem zero_support (hQ : originalBlock A.root=interiorSites d)
    {i : Fin A.rim.size} (h : A.advance i=0) :
    A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)=A.supportOwner i := by
  have he : (0 : Fin (A.advance i+1))=Fin.last (A.advance i) := Fin.ext (by simpa using h.symm)
  rw [←A.ownerAt_first hQ i,←A.ownerAt_last hQ i,he]

def val (h9 : A.rim.size=9) (i : Fin 9) := A.advance (Fin.cast h9.symm i)
def word (h9 : A.rim.size=9) := List.ofFn (val A h9)

private def prev (i : Fin 9) := i-1
private theorem prev_facts : ∀ i : Fin 9,i≠prev i ∧ i≠prev (prev i) ∧ prev i≠prev (prev i)
    ∧ prev (i+1)=i := by decide
private theorem prev_cast (h9 : A.rim.size=9) (i : Fin 9) :
    Fin.cast h9.symm (prev i) = Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (Fin.cast h9.symm i) := by
  apply (finRotate A.rim.size).injective
  rw [Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous,←SingleDeep.Links.site_next A h9]
  apply congrArg (Fin.cast h9.symm)
  revert i; decide

/-- Zero-advance sites identify two different original shell edges in one
owner fiber. No third edge can use that owner. -/
theorem zeros (h18 : C.count=18) (h9 : A.rim.size=9) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) :
    (Finset.univ.filter (fun i => val A h9 i=0)).card≤2 ∧
    ∀ i : Fin 9,0<val A h9 i ∨ 0<val A h9 (i+1) := by
  obtain ⟨bound,two⟩ := twice A h18 hu hn
  have Q := (A.saturated (by omega)).1
  let s (i : Fin 9) := A.supportOwner (Fin.cast h9.symm i)
  let lift := Fin.cast h9.symm
  have inj : Function.Injective lift := (finCongr h9.symm).injective
  let Z := Finset.univ.filter fun j => val A h9 j=0
  have same {i : Fin 9} (hz : i∈Z) : s (prev i)=s i := by
    change A.supportOwner (Fin.cast h9.symm (prev i))=_
    rw [prev_cast A h9]
    exact zero_support A Q (Finset.mem_filter.mp hz).2
  have inF {i j : Fin 9} (h : s j=s i) : lift j∈A.fiber (s i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have pair {i : Fin 9} (hi : i∈Z) : A.fiber (s i)={lift i,lift (prev i)} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨inF rfl,Finset.singleton_subset_iff.mpr (inF (same hi))⟩
    · rw [Finset.card_pair (inj.ne (prev_facts i).1)]
      exact bound _
  have dis {i : Fin 9} (hi : i∈Z) : prev i∉Z := by
    intro hprev
    have hmem := inF ((same hprev).trans (same hi))
    rw [pair hi] at hmem
    rcases Finset.mem_insert.mp hmem with he|he
    · exact (prev_facts i).2.1 (inj he).symm
    · exact (prev_facts i).2.2.1 (inj (Finset.mem_singleton.mp he)).symm
  have inject : Set.InjOn s Z := by
    intro i hi j hj h
    have hmem := inF h.symm
    rw [pair hi] at hmem
    rcases Finset.mem_insert.mp hmem with he|he
    · exact (inj he).symm
    · exact (dis hi ((inj (Finset.mem_singleton.mp he)) ▸ hj)).elim
  have sub : Z.image s ⊆ Finset.univ.filter (fun a => 2≤A.multiplicity a) := by
    rintro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      unfold Classification.ActualCentral.Frame.multiplicity
      rw [pair hi,Finset.card_pair (inj.ne (prev_facts i).1)]⟩
  have hz := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inject] at hz
  refine ⟨hz.trans two,?_⟩
  intro i
  by_contra! h
  have hi : i∈Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have hj : i+1∈Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  exact dis hj (by rwa [(prev_facts i).2.2.2])

private theorem occurrences {k : Nat} (g : Fin k → Nat) :
    (List.ofFn g).count 0=(Finset.univ.filter fun j => g j=0).card := by
  rw [Finset.card_filter]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih]
    by_cases h : g 0=0
    · simp [h]; exact Nat.add_comm _ _
    · simp [h]

private theorem cyclic_of {g : Fin 9 → Nat} (h : ∀ i,0<g i ∨ 0<g (i+1)) :
    K9.Shell.NineShell.Links.cyclic (List.ofFn g)=true := by
  change (decide (0<g 0 ∨ 0<g 1) && (decide (0<g 1 ∨ 0<g 2) && (decide (0<g 2 ∨ 0<g 3) && (decide (0<g 3 ∨ 0<g 4) && (decide (0<g 4 ∨ 0<g 5) && (decide (0<g 5 ∨ 0<g 6) && (decide (0<g 6 ∨ 0<g 7) && (decide (0<g 7 ∨ 0<g 8) && (decide (0<g 8 ∨ 0<g 0) && true)))))))))=true
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,and_true]
  exact ⟨h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8⟩

theorem coarse (h18 : C.count=18) (h9 : A.rim.size=9) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) :
    (word A h9).length=9 ∧ (word A h9).count 0≤2 ∧ K9.Shell.NineShell.Links.cyclic (word A h9)=true ∧
      (word A h9).sum + Fintype.card (OwnerFace d)=18 := by
  obtain ⟨hcount,hisol⟩ := zeros A h18 h9 hu hn
  have Q := (A.saturated (by omega)).1
  have hsum := A.advance_sum Q
  have eq := (finCongr h9.symm).sum_comp A.advance
  have hl : (word A h9).sum=∑ i,A.advance i := by
    rw [←eq]
    exact Fin.sum_ofFn _
  exact ⟨by simp [word],by simpa only [word,occurrences] using hcount,
    cyclic_of hisol,by omega⟩

end
end DiskCovering.N28.Lower.B18.AdvanceWord
