module

public import Mathlib.Data.Fin.Rev
public import DiskCovering.N24.Lower.B15.Rings.AdmissibleCore
public import DiskCovering.N24.Lower.B15.FanFootprints

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Admissible
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.Circle Circle.CoreCatalogue Circle.CoreLabels DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N24.Lower.B15.Rings.ActualClock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)
variable (hb : D.B=15) (a : Action)

def pref (w : Word) (j : Fin 8) := (((List.finRange 8).take j.val).map w).sum

include hb in
theorem row_width (hr : R≤comparisonRadius) (j : Fin 8) :
    (row D C H a j).sum=span D C (order D C H a j) := by
  let s:=order D C H a j
  let n:=len D C H a j
  let f (k : Fin n):=DiskCovering.N24.Lower.B15.OuterPrices.span D C H ⟨s,k⟩
  have pos:= (DiskCovering.N24.Lower.B15.OuterTotals.sequence D C H hr hb s).1
  change (∑ k : Fin n,f k)=_ at pos
  change (List.ofFn (fun k : Fin n=>DiskCovering.N24.Lower.B15.OuterPrices.span D C H (physical D C H a j k))).sum=_
  rw [Fin.sum_ofFn]
  by_cases e : flip a=true
  · have eq (k : Fin n) : physical D C H a j k=⟨s,Fin.revPerm k⟩ := by
      apply congrArg (fun v : Fin n => (⟨s, v⟩ : DiskCovering.N24.Lower.B15.OuterPrices.positions D C))
      apply Fin.ext
      change (if flip a then n - 1 - k.val else k.val) = n - (k.val + 1)
      rw [ite_eq_left e]
      omega
    simp_rw [eq]
    exact (Equiv.sum_comp Fin.revPerm f).trans pos
  · have eq (k : Fin n) : physical D C H a j k = ⟨s, k⟩ := by
      apply congrArg (fun v : Fin n => (⟨s, v⟩ : DiskCovering.N24.Lower.B15.OuterPrices.positions D C))
      apply Fin.ext
      change (if flip a then n - 1 - k.val else k.val) = k.val
      rw [ite_eq_right e]
    simp_rw [eq];exact pos

private theorem pref_eq (w : Word) (j : Fin 8) :
    pref w j=((List.range j.val).map (fun i=>w ⟨i % 8, Nat.mod_lt _ (by decide)⟩)).sum := by fin_cases j <;> rfl

private theorem residues {m n : ℕ} (E : ownerAtSlot D C H hb a m=ownerAtSlot D C H hb a n) :
    m%15=n%15 := by
  have eq:=congrArg (Fin.cast hb) (D.owner_injective E)
  change (base D C H hb a+signed (flip a) m)=(base D C H hb a+signed (flip a) n) at eq
  have S:=add_left_cancel eq
  have S' : Fin.ofNat 15 m = Fin.ofNat 15 n := by
    cases f : flip a
    · simpa only [signed,f,Bool.false_eq_true,ite_false] using S
    · simpa only [signed,f,ite_true,neg_inj] using S
  exact congrArg Fin.val S'

include hb in
theorem adjacency (hr : R≤comparisonRadius) (w : Word) (wid : ∀ j,w j=span D C (order D C H a j))
    (i j : Fin 8) (real : DiskCovering.N24.Lower.B15.FanFootprints.Adjacent D C (order D C H a i) (order D C H a j)) :
    (pref w i+w i)%15=pref w j%15 ∨ (pref w j+w j)%15=pref w i%15 := by
  let z:=ownerAtSlot D C H hb a
  have sum (i : Fin 8) : (row D C H a i).sum=w i := (row_width D C H hb a hr i).trans (wid i).symm
  have start (i : Fin 8) : DiskCovering.N24.Lower.B15.Rings.ActualClock.offset (row D C H a) i.val=pref w i := by
    rw [pref_eq]; simp only [DiskCovering.N24.Lower.B15.Rings.ActualClock.offset, sum]
  have endpoints' (k : Fin 8) :
      let x:=order D C H a k
      if flip a then
        z (pref w k)=D.boundary.owner (guard D C x) ∧
        z (pref w k+w k)=D.boundary.owner (guard D C (previous C.rim x))
      else z (pref w k)=D.boundary.owner (guard D C (previous C.rim x)) ∧
        z (pref w k+w k)=D.boundary.owner (guard D C x) := by
    let x:=order D C H a k
    let n:=len D C H a k
    let o:=owner D C H a k
    have A:=placed_node D C H hb a hr k 0 (Nat.zero_le _)
    have B:=placed_node D C H hb a hr k n le_rfl
    rw [start,show before (row D C H a k) 0=0 by simp [before],Nat.add_zero] at A
    have endSum : before (row D C H a k) n = w k := by
      have size : (row D C H a k).length = n := List.length_ofFn
      rw [before, ← size, List.take_length]
      exact sum k
    rw [start,endSum] at B
    obtain ⟨first,last⟩:=DiskCovering.N24.Lower.B15.Rings.ActualClock.ends D C H hb hr x
    by_cases rev : flip a=true
    · rw [ite_eq_left rev]
      have u : o 0 (Nat.zero_le _)=guard D C x := last _ (by simp [rev,len,DiskCovering.N24.Lower.B15.OuterSizes.steps,x])
      have v : o n le_rfl=guard D C (previous C.rim x) := first _ (by simp [rev,n])
      exact ⟨A.symm.trans (congrArg D.boundary.owner u),B.symm.trans (congrArg D.boundary.owner v)⟩
    · rw [ite_eq_right rev]
      have u : o 0 (Nat.zero_le _)=guard D C (previous C.rim x) := first _ (by simp [rev])
      have v : o n le_rfl=guard D C x := last _ (by simp [rev,n,len,DiskCovering.N24.Lower.B15.OuterSizes.steps,x])
      exact ⟨A.symm.trans (congrArg D.boundary.owner u),B.symm.trans (congrArg D.boundary.owner v)⟩
  have I:=endpoints' i
  have J:=endpoints' j
  change guard D C _=guard D C _ ∨ guard D C _=guard D C _ at real
  by_cases rev : flip a=true
  · rw [ite_eq_left rev] at I J
    rcases real with e|e
    · exact Or.inr (residues D C H hb a (J.2.trans ((congrArg D.boundary.owner e.symm).trans I.1.symm)))
    · exact Or.inl (residues D C H hb a (I.2.trans ((congrArg D.boundary.owner e).trans J.1.symm)))
  · rw [ite_eq_right rev] at I J
    rcases real with e|e
    · exact Or.inl (residues D C H hb a (I.2.trans ((congrArg D.boundary.owner e).trans J.1.symm)))
    · exact Or.inr (residues D C H hb a (J.2.trans ((congrArg D.boundary.owner e.symm).trans I.1.symm)))

include hb in
/-- Every admissibility flag of the priced catalogue comes from the
physical core and guard order of the very same dihedral frame. -/
theorem actual (hm : D.m=24) (hr : R≤comparisonRadius) (L : Labels D C) (g : Core)
    (classified : (family D C L).image vertices=pattern g a) :
    let t:=DiskCovering.N24.Lower.B15.Rings.Wedges.counts D C H a
    let y:=DiskCovering.N24.Lower.B15.Rings.Wedges.cuts D C H a
    ∃ e : Fin 3,(∀ j,t j≤4) ∧ (∑ j,t j)=15-e.val ∧ (∀ j,y j≤2) ∧ (∑ j,y j)=e.val ∧ allowed g t y=true := by
  let Q:=DiskCovering.N24.Lower.B15.Rings.Wedges.order D C H a
  let t:=DiskCovering.N24.Lower.B15.Rings.Wedges.counts D C H a
  let y:=DiskCovering.N24.Lower.B15.Rings.Wedges.cuts D C H a
  let w:Word:=fun j=>t j+y j
  have facts:=DiskCovering.N24.Lower.B15.OuterSizes.actual D C H hr hb hm
  have foot:=DiskCovering.N24.Lower.B15.FanFootprints.actual D C H hr hb
  let e : Fin 3:=⟨(DiskCovering.N24.Lower.B15.OuterSizes.ears D C H).card,by have:=facts.count;omega⟩
  have totalY : (∑ j,y j)=e.val := (Equiv.sum_comp Q (DiskCovering.N24.Lower.B15.OuterSizes.earCount D C H)).trans facts.total
  have totalT : (∑ j,t j)=15-e.val := by
    have re : (∑ j,t j)=∑ s,DiskCovering.N24.Lower.B15.OuterSizes.steps D C s := Equiv.sum_comp Q (DiskCovering.N24.Lower.B15.OuterSizes.steps D C)
    have all:=facts.sum
    change (∑ s,DiskCovering.N24.Lower.B15.OuterSizes.steps D C s)+e.val=15 at all
    omega
  have cheap (j : Fin 8) : y j≤t j := by
    have le:=Finset.card_filter_le (Finset.univ : Finset (Fin (t j))) (fun k=>DiskCovering.N24.Lower.B15.OuterPrices.span D C H ⟨Q j,k⟩=2)
    change (Finset.univ.filter (fun k : Fin (t j) => DiskCovering.N24.Lower.B15.OuterPrices.span D C H ⟨Q j, k⟩ = 2)).card ≤ t j
    simpa only [Finset.card_univ, Fintype.card_fin] using le
  have wid (j : Fin 8) : w j=span D C (order D C H a j) := facts.byFan _
  have sz (j : Fin 8) : w j≤4 := (wid j).trans_le (DiskCovering.N24.Lower.B15.OriginalFans.span_le D hr hb C H (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H) _)
  have allowed' : allowed g t y=true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true (six_positive D C H a hr hb),
      List.all_eq_true.mpr (fun j _=>decide_eq_true ⟨cheap j,sz j⟩)⟩,?_⟩,?_⟩
    · apply List.all_eq_true.mpr;intro j _
      by_cases zero : t j=0
      · rw [ite_eq_left zero];exact decide_eq_true (zero_core D C H L a g classified j (equal_guards D C zero))
      · rw [ite_eq_right zero]
    · apply List.all_eq_true.mpr;intro j _
      by_cases four : w j=4
      · rw [ite_eq_left four]
        apply List.all_eq_true.mpr;intro k _
        by_cases same : j=k
        · rw [ite_eq_left same]
        rw [ite_eq_right same];apply decide_eq_true
        have unique : w k≠4 := fun e=>same (Q.injective
          (foot.single_four _ _ ((wid j).symm.trans four) ((wid k).symm.trans e)))
        have strict : w k < 4 := lt_of_le_of_ne (sz k) unique
        refine ⟨strict, fun three => ?_⟩
        exact adjacency D C H hb a hr w wid j k
          (foot.neighboring_three _ _ ((wid j).symm.trans four) ((wid k).symm.trans three))
      · rw [ite_eq_right four]
  refine ⟨e, ?_, totalT, ?_, totalY, allowed'⟩
  · intro j
    change t j ≤ 4
    have h : t j + y j ≤ 4 := sz j
    omega
  · intro j
    change y j ≤ 2
    have lim := Finset.single_le_sum (s := Finset.univ) (f := y) (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [totalY] at lim
    exact lim.trans (Nat.le_of_lt_succ e.isLt)

end
end DiskCovering.N24.Lower.B15.Rings.Admissible
