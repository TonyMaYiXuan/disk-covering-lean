module

public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! A seven-position separation lemma for a genuine one-cap collar.
The counting argument first forces the multiset {1,4,3,3,3,0,0}.
Only the positions of its one four and two zeros are checked below:
there are 6*5*4 = 120 distinct labelled choices. No triangulations,
weights, or continuous parameters are enumerated.
-/
namespace DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation

open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

abbrev Fan := Fin 7 → ℕ

def «prefix» (f : Fan) (i : Fin 7) : ℕ := ∑ j : Fin 7, if j < i then f j else 0

theorem prefix_zero (f : Fan) : «prefix» f 0=0 := by simp [«prefix»]

theorem prefix_step (f : Fan) (i : Fin 6) :
    «prefix» f i.succ=«prefix» f i.castSucc+f i.castSucc := by
  fin_cases i <;> simp [«prefix»,Fin.sum_univ_succ] <;> omega

def owners (f : Fan) (i : Fin 7) : Finset (Fin 14) :=
  (Finset.range (f i+1)).image (fun k=>⟨(«prefix» f i+k)%14,Nat.mod_lt _ (by decide)⟩)

def adjacentOwners (f : Fan) (i : Fin 7) : Finset (Fin 14) :=
  owners f i ∪ owners f (finRotate 7 i)

def capEndpoints : Finset (Fin 14):={0,1}

def word (q z w : Fin 7) : Fan :=
  fun i=>if i=0 then 1 else if i=q then 4 else if i=z ∨ i=w then 0 else 3

/-- The count argument is independent of cyclic order. The sum reaches
the pointwise maximum after fixing the base, the two zeros and the four.
-/
theorem forced_word (f : Fan) (hbase : f 0=1) (hsum : (∑ i,f i)=14)
    (hbound : ∀ i,f i≤4)
    (hzero : ((Finset.univ : Finset (Fin 7)).filter (fun i=>f i=0)).card=2)
    (hfour : ((Finset.univ : Finset (Fin 7)).filter (fun i=>f i=4)).card≤1) :
    ∃ q z w : Fin 7,q≠0 ∧ z≠0 ∧ w≠0 ∧ q≠z ∧ q≠w ∧ z≠w ∧ f=word q z w := by
  classical
  have hfourExists : ∃ q,f q=4 := by
    by_contra hn
    push Not at hn
    have hp (i : Fin 7) :
        f i+(if i=0 then 2 else 0)+(if f i=0 then 3 else 0)≤3 := by
      have hb:=hbound i
      have hne:=hn i
      by_cases hi : i=0
      · subst i
        norm_num [hbase]
      · by_cases hz : f i=0 <;> simp [hi,hz]; omega
    have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hp i)
    simp [Finset.sum_add_distrib,Finset.sum_ite,hsum,hzero] at hs
  obtain ⟨q,hq⟩:=hfourExists
  have hq0 : q≠0 := by intro h;subst q;omega
  have hfourUnique {i : Fin 7} (hi : f i=4) : i=q := by
    exact Finset.card_le_one.mp hfour i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩)
  obtain ⟨z,w,hzw,hzeros⟩:=Finset.card_eq_two.mp hzero
  have hz : f z=0 := by
    apply (Finset.mem_filter.mp (show z∈(Finset.univ.filter (fun i=>f i=0)) by
      rw [hzeros];simp)).2
  have hw : f w=0 := by
    apply (Finset.mem_filter.mp (show w∈(Finset.univ.filter (fun i=>f i=0)) by
      rw [hzeros];simp)).2
  have hz0 : z≠0 := by intro h;subst z;omega
  have hw0 : w≠0 := by intro h;subst w;omega
  have hqz : q≠z := by intro h;subst z;omega
  have hqw : q≠w := by intro h;subst w;omega
  have hrest (j : Fin 7) (hj0 : j≠0) (hjq : j≠q) (hjz : j≠z) (hjw : j≠w) : f j=3 := by
    have hjfour : f j≠4 := fun h=>hjq (hfourUnique h)
    have hjbound : f j≤3 := by have h:=hbound j;omega
    have hjzero : f j≠0 := by
      intro h
      have hm : j∈({z,w} : Finset (Fin 7)) := by
        rw [←hzeros]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      exact hm.elim hjz hjw
    by_contra hne
    have hjtwo : f j≤2 := by omega
    have hp (i : Fin 7) :
        f i+(if i=0 then 2 else 0)+(if f i=0 then 3 else 0)+(if i=j then 1 else 0)
          ≤3+(if i=q then 1 else 0) := by
      have hb:=hbound i
      by_cases hi0 : i=0
      · subst i
        simp only [hbase,ite_true,ite_eq_right (Ne.symm hj0),ite_eq_right (Ne.symm hq0)]
        norm_num
      · by_cases hiq : i=q
        · subst i
          simp only [hq,ite_eq_right hq0,ite_eq_right (Ne.symm hjq),ite_true]
          norm_num
        · have hi4 : f i≠4 := fun h=>hiq (hfourUnique h)
          by_cases hij : i=j
          · subst i
            simp only [ite_eq_right hj0,ite_eq_right hjzero,ite_true,ite_eq_right hjq]
            omega
          · by_cases hiz : f i=0 <;> simp [hi0,hiq,hij,hiz]; omega
    have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hp i)
    simp [Finset.sum_add_distrib,Finset.sum_ite,hsum,hzero] at hs
  refine ⟨q,z,w,hq0,hz0,hw0,hqz,hqw,hzw,?_⟩
  funext i
  by_cases hi0 : i=0
  · subst i
    simp [word,hbase]
  · by_cases hiq : i=q
    · subst i
      simp [word,hq0,hq]
    · by_cases hiz : i=z ∨ i=w
      · rcases hiz with rfl | rfl <;> simp [word,hz0,hw0,Ne.symm hqz,Ne.symm hqw,hz,hw]
      · have hi3:=hrest i hi0 hiq (fun h=>hiz (Or.inl h)) (fun h=>hiz (Or.inr h))
        simp [word,hi0,hiq,hiz,hi3]

def Separated (f : Fan) (q : Fin 7) : Prop :=
  Disjoint (owners f q) capEndpoints ∨
    ∃ i : Fin 7,f i=3 ∧ f (finRotate 7 i)=3 ∧
      (Disjoint (adjacentOwners f i) capEndpoints ∨
        Disjoint (adjacentOwners f i) (owners f q))

instance (f : Fan) (q : Fin 7) : Decidable (Separated f q) := by
  unfold Separated
  infer_instance

/-- Pure fixed index check. Invalid repeated labels are rejected before
the cyclic conditions are tested; the accepted words are not assumed
to be realizable configurations. -/
def separationCheck : Bool := decide (∀ q z w : Fin 7,
  q≠0 → z≠0 → w≠0 → q≠z → q≠w → z≠w →
  (∀ i : Fin 7,word q z w i=0 → word q z w (finRotate 7 i)≠0) →
  (∀ i : Fin 7,word q z w i+word q z w (finRotate 7 i)≤6) →
  Separated (word q z w) q)

theorem separationCheck_eq_true : separationCheck=true := by native_decide

theorem word_separated (q z w : Fin 7)
    (hq0 : q≠0) (hz0 : z≠0) (hw0 : w≠0)
    (hqz : q≠z) (hqw : q≠w) (hzw : z≠w)
    (hzero : ∀ i : Fin 7,word q z w i=0 → word q z w (finRotate 7 i)≠0)
    (hnext : ∀ i : Fin 7,word q z w i+word q z w (finRotate 7 i)≤6) :
    Separated (word q z w) q := by
  have h:=of_decide_eq_true separationCheck_eq_true
  exact h q z w hq0 hz0 hw0 hqz hqw hzw hzero hnext

theorem separated (f : Fan) (hbase : f 0=1) (hsum : (∑ i,f i)=14)
    (hbound : ∀ i,f i≤4)
    (hzero : ((Finset.univ : Finset (Fin 7)).filter (fun i=>f i=0)).card=2)
    (hfour : ((Finset.univ : Finset (Fin 7)).filter (fun i=>f i=4)).card≤1)
    (hnozero : ∀ i : Fin 7,f i=0 → f (finRotate 7 i)≠0)
    (hnext : ∀ i : Fin 7,f i+f (finRotate 7 i)≤6) :
    ∃ q : Fin 7,f q=4 ∧ Separated f q := by
  obtain ⟨q,z,w,hq0,hz0,hw0,hqz,hqw,hzw,hf⟩:=forced_word f hbase hsum hbound hzero hfour
  subst f
  exact ⟨q,by simp [word,hq0],word_separated q z w hq0 hz0 hw0 hqz hqw hzw hnozero hnext⟩

end DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation
