module

public import DiskCovering.N26.Lower.Minimality.WordDomain
public import DiskCovering.N26.Lower.B15.Priced.Original
meta import DiskCovering.N26.Lower.Minimality.WordDomain
meta import DiskCovering.N26.Lower.B15.Priced.Original

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.NineAttached
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Residual B15.Macro.Residual.B15Macro DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

private def bounded : Nat → Nat → List (List Nat)
  | 0,n => if n=0 then [[]] else []
  | a+1,n => (List.range (min n 4+1)).flatMap fun d => (bounded a (n-d)).map (d::·)

private theorem listed (w : List Nat) (small : ∀ d∈w,d≤4) : w∈bounded w.length w.sum := by
  induction w with
  | nil => simp [bounded]
  | cons h t ih =>
    have ht := small h (.head _)
    simp only [List.length_cons,List.sum_cons,bounded]
    apply List.mem_flatMap.mpr
    refine ⟨h,List.mem_range.mpr (by omega),?_⟩
    rw [show h+t.sum-h=t.sum by omega]
    exact List.mem_map.mpr ⟨t,ih (fun d hd => small d (.tail _ hd)),rfl⟩

private def supportedNine (k v : Nat) : Bool :=
  decide ((k=7 ∧ v=2) ∨ (k=8 ∧ v≤1) ∨ (k=9 ∧ v=0))

private theorem necessary : ∀ k v : Fin 10, supported 15 9 k v=true → supportedNine k v=true := by
  native_decide

private def possible (w : List Nat) : Bool :=
  ((List.finRange w.length).all fun i => decide (w[i]+w[finRotate w.length i]≤5)) &&
    supportedNine (DiskCovering.N26.Lower.Minimality.WordDomain.profile w).1 (DiskCovering.N26.Lower.Minimality.WordDomain.profile w).2

private def macros := (refuted.filter fun p => decide (p.word.length=9 ∧ p.kind=0 ∧ p.indices=[])).map B15.Macro.Residual.B15Macro.Pattern.word
private def priced := (B15.Priced.Prices.Residual.B15Priced.packets.filter fun p => decide (p.spec.k=9 ∧ p.spec.mode≤1)).map
  (fun p => p.spec.chart.word)
private def rotations (w : List Nat) := (List.range 9).map (fun j => w.rotate j)
private def supplied := (macros++priced).flatMap rotations

/-- Each success consumes exactly the matching head of the original list.
Sorting gives a linear scan through the two lists. -/
private def consume : List (List Nat) → List (List Nat) → Bool
  | [],xs => xs.isEmpty
  | _::_,[] => true
  | y::ys,x::xs => if x=y then consume ys xs else consume ys (x::xs)

private theorem consume_sound (sup need : List (List Nat)) (ok : consume sup need=true) :
    ∀ x∈need,x∈sup := by
  induction sup generalizing need with
  | nil =>
    cases need <;> simp_all [consume]
  | cons h t ih =>
    cases need with
    | nil => simp
    | cons y ys =>
      by_cases eq : y=h
      · subst y
        have ht : consume t ys=true := by simpa [consume] using ok
        intro x hx
        rcases List.mem_cons.mp hx with e|m
        · exact List.mem_cons.mpr (Or.inl e)
        · exact List.mem_cons.mpr (Or.inr (ih ys ht x m))
      · have ht : consume t (y::ys)=true := by simpa [consume,eq] using ok
        exact fun x hx => .tail _ (ih _ ht x hx)

private def need := (bounded 9 15).filter possible

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checked : consume supplied.mergeSort need.mergeSort=true := by native_decide

private theorem paid {w : List Nat} (h : w∈need) : w∈supplied := by
  have H := consume_sound _ _ checked w ((List.mergeSort_perm need _).mem_iff.mpr h)
  exact (List.mergeSort_perm supplied _).mem_iff.mp H

private theorem undo (w : List Nat) (len : w.length=9) (j : Nat) (hj : j<9) :
    (w.rotate j).rotate (9-j)=w := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp only [List.getElem_rotate,List.length_rotate,len]
    congr 1
    omega

noncomputable section
open scoped Classical
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

/-- Starting at any shell site, an actual nine-shell competitor must hit
one of the attachment-specific prices in its own cyclic ordering. -/
theorem residual_price (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper)
    (nine : A.rim.size=9) (b : Fin A.rim.size) :
    ∃ (j : Nat) (p : B15.Priced.Residual.B15Priced.Packet), j≤9 ∧ p∈B15.Priced.Prices.Residual.B15Priced.packets ∧ p.spec.k=9 ∧ p.spec.mode=1 ∧
      p.spec.chart.word=DiskCovering.N26.Lower.Minimality.NineRings.word D A hb (DiskCovering.N26.Lower.Minimality.FullRim.sector A b j) := by
  let w := DiskCovering.N26.Lower.Minimality.NineRings.word D A hb b
  have len : w.length=9 := (DiskCovering.N26.Lower.Minimality.NineRings.length D A hb b).trans nine
  have total : w.sum=15 := DiskCovering.N26.Lower.Minimality.NineRings.sum D A hb cap hm b
  have source := DiskCovering.N26.Lower.Minimality.WordDomain.membership D A hb cap hm b
  have ok : DiskCovering.N26.Lower.Minimality.WordDomain.admitted w=true := (List.mem_filter.mp source).2
  have parts := Bool.and_eq_true_iff.mp ok
  have pair_bound (i : Fin w.length) : w[i]≤4 ∧ w[i]+w[finRotate w.length i]≤5 :=
    of_decide_eq_true (List.all_eq_true.mp parts.2 i (List.mem_finRange _))
  have allFour : ∀ d∈w,d≤4 := by
    intro d hd
    obtain ⟨i,lt,e⟩ := List.mem_iff_getElem.mp hd
    exact e ▸ (pair_bound ⟨i,lt⟩).1
  let pos := fun i : Fin w.length => pinOf (advanceBefore w i.val)
  have maxK : (DiskCovering.N26.Lower.Minimality.WordDomain.profile w).1≤w.length := by
    simpa [DiskCovering.N26.Lower.Minimality.WordDomain.profile,B16.Ring.Residual.B16Ring.profile,B16.Ring.Residual.B16Ring.seen] using Finset.card_image_le (s:=Finset.univ) (f:=pos)
  have maxV : (DiskCovering.N26.Lower.Minimality.WordDomain.profile w).2≤(DiskCovering.N26.Lower.Minimality.WordDomain.profile w).1 := by
    change (B16.Ring.Residual.B16Ring.twice pos).card≤(B16.Ring.Residual.B16Ring.seen pos).card
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have sup : supported 15 9 (DiskCovering.N26.Lower.Minimality.WordDomain.profile w).1 (DiskCovering.N26.Lower.Minimality.WordDomain.profile w).2=true := len ▸ parts.1
  have profile := necessary ⟨(DiskCovering.N26.Lower.Minimality.WordDomain.profile w).1,by omega⟩
    ⟨(DiskCovering.N26.Lower.Minimality.WordDomain.profile w).2,by omega⟩ sup
  have admiss : w∈need := by
    apply List.mem_filter.mpr
    refine ⟨by simpa only [len,total] using listed w allFour,Bool.and_eq_true_iff.mpr ⟨?_,profile⟩⟩
    exact List.all_eq_true.mpr fun i _ => decide_eq_true (pair_bound i).2
  obtain ⟨v,m,hv⟩ := List.mem_flatMap.mp (paid admiss)
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hv
  let c := DiskCovering.N26.Lower.Minimality.FullRim.sector A b (9-j)
  have atCut : v=DiskCovering.N26.Lower.Minimality.NineRings.word D A hb c := by
    have n : v.length=9 := by simpa only [←eq,List.length_rotate] using len
    have e := undo v n j (List.mem_range.mp hj)
    rw [eq] at e
    rw [←e]
    exact rotate_supports (D:=D) (A:=A) (steps:=DiskCovering.N26.Lower.Minimality.EightSteps.step D A hb) (b:=b) (j:=9-j)
  rcases List.mem_append.mp m with macroHit|price
  · obtain ⟨p,mem,id⟩ := List.mem_map.mp macroHit
    obtain ⟨mem,conditions⟩ := List.mem_filter.mp mem
    obtain ⟨_,zero,empty⟩ := of_decide_eq_true conditions
    have hit : (⟨DiskCovering.N26.Lower.Minimality.NineRings.word D A hb c,0,[]⟩ : Pattern)∈refuted := by
      rw [←atCut,←id,←zero,←empty]; exact mem
    exact (DiskCovering.N26.Lower.Minimality.NineRings.excludes D A hb (by omega) c hit cap).elim
  · obtain ⟨p,mem,id⟩ := List.mem_map.mp price
    obtain ⟨mem,conditions⟩ := List.mem_filter.mp mem
    obtain ⟨size,mode⟩ := of_decide_eq_true conditions
    have matchWord := id.trans atCut
    by_cases used : p.spec.mode=1
    · exact ⟨9-j,p,by omega,mem,size,used,matchWord⟩
    · have within : B15.Priced.Residual.B15Priced.Within D A p.spec :=
        ⟨Or.inl size,size.trans nine.symm,fun h => (used h).elim,fun h => by omega⟩
      exact (B15.Priced.Residual.B15Priced.excludes_actual D A hm hb cap c p mem matchWord within).elim

/-- A nine-site shell has a full central block for every ear configuration. -/
theorem full (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) (nine : A.rim.size=9) :
    originalBlock A.root=interiorSites D.center := by
  by_contra outside
  let b : Fin A.rim.size := ⟨0,by omega⟩
  obtain ⟨j,p,_,mem,size,mode,eq⟩ := residual_price D A hm hb cap nine b
  have within : B15.Priced.Residual.B15Priced.Within D A p.spec :=
    ⟨Or.inl size,size.trans nine.symm,fun _ => outside,fun h => by omega⟩
  exact B15.Priced.Residual.B15Priced.excludes_actual D A hm hb cap _ p mem eq within

end
end DiskCovering.N26.Lower.Minimality.NineAttached
