module

public import DiskCovering.N28.Lower.B15.LeafWord
meta import DiskCovering.N28.Lower.B15.LeafWord

@[expose] public section

namespace DiskCovering.N28.Lower.B15.LeafWord
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock
open Classification.AnnularReading Classification.AnnularOrbit
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable {h15 : C.count=15} (W : Word A h15)

def entries {k rev} (S : Reading k A.rim.size rev) := List.ofFn (fun j => W.width (S.map j))

private theorem two_used : ∀ z∈Classification.SupportPrice.originalRows,z.1=15 → 2≤z.2.2.1+z.2.2.2 := by native_decide

private theorem moves (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) : ∃ i,0<W.width i := by
  by_contra! none
  let j : Fin A.rim.size := ⟨0,by have := A.eight; omega⟩
  have next (i : Fin A.rim.size) : A.supportOwner (finRotate _ i)=A.supportOwner i := by
    rw [W.step,show W.width (finRotate _ i)=0 by have := none (finRotate _ i); omega]
    simp only [Function.iterate_zero,Function.id_def,Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply]
  have constant (i : Fin A.rim.size) : A.supportOwner i=A.supportOwner j := by
    have iter (m : Nat) : A.supportOwner ((finRotate _)^[m] j)=A.supportOwner j := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply',next,ih]
    have index : (finRotate _)^[i.val] j=i := by
      apply Fin.ext
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]; simp [j,Nat.mod_eq_of_lt i.isLt]
    exact index ▸ iter i.val
  let U := Finset.univ.filter (fun a => 0<A.multiplicity a)
  have single : U⊆{A.supportOwner j} := by
    intro a ha
    obtain ⟨i,hi⟩ := Finset.card_pos.mp ((Finset.mem_filter.mp ha).2 : 0<(A.fiber a).card)
    exact Finset.mem_singleton.mpr (((Finset.mem_filter.mp hi).2 : A.supportOwner i=a).symm.trans (constant i))
  have lower := two_used _ (Classification.SupportPrice.survivors A (by decide) (by omega) hu hn) h15
  change 2≤Classification.SupportPrice.single A+Classification.SupportPrice.multiple A at lower
  have ct (a : Fin C.count) : (if A.multiplicity a=1 then 1 else 0)+(if 2≤A.multiplicity a then 1 else 0)=
      (if 0<A.multiplicity a then 1 else 0) := by split_ifs <;> omega
  have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun a _ => ct a)
  simp only [Finset.sum_add_distrib,Classification.SupportPrice.count_sum,mul_one] at sum
  change Classification.SupportPrice.single A+Classification.SupportPrice.multiple A=U.card at sum
  have lim := Finset.card_le_card single
  rw [Finset.card_singleton] at lim
  omega

theorem zero_budget (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    (Finset.univ.filter (fun i => W.width i=0)).card+Classification.SupportPrice.single A+Classification.SupportPrice.multiple A≤A.rim.size := by
  have pos := A.used_support_bound W.width (fun i h => by rw [W.step i,h]; rfl)
    (moves A W hu hn)
  have ct (i : Fin A.rim.size) : (if W.width i=0 then 1 else 0)+(if 0<W.width i then 1 else 0)=1 := by
    split_ifs <;> omega
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => ct i)
  simp only [Finset.sum_add_distrib,Classification.SupportPrice.count_sum,mul_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at s
  change (Finset.univ.filter (fun i => W.width i=0)).card + (Finset.univ.filter (fun i => 0<W.width i)).card=A.rim.size at s
  omega

private theorem count_word {k : Nat} (g : Fin k → Nat) (a : Nat) :
    (List.ofFn g).count a = (Finset.univ.filter (fun j => g j = a)).card := by
  rw [Finset.card_filter]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih]
    by_cases h : g 0 = a <;> simp [h, Nat.add_comm]

theorem count {k rev} (S : Reading k A.rim.size rev) (v : Nat) :
    (entries A W S).count v=(Finset.univ.filter (fun i => W.width i=v)).card := by
  rw [entries,count_word,Finset.card_filter,Finset.card_filter]
  exact S.map.sum_comp (fun i => if W.width i=v then 1 else 0)

/-- The shell closes in the original owner cycle. Positive advances and the
unique possible three-step fan force its winding to be exactly one. -/
theorem sum {k : Nat} (S : Reading k A.rim.size false) (hk : 0<k) (ks : k≤12)
    (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    (entries A W S).sum=15 := by
  let w := entries A W S
  have len : w.length=k := List.length_ofFn
  let z : Fin k := ⟨0,hk⟩
  let last : Fin k := ⟨k-1,by omega⟩
  have wrap : finRotate k last=z := by
    apply Fin.ext; rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    simp [last,z,show k-1+1=k by omega]
  obtain ⟨O,left,right⟩ := Classification.AnnularReading.bounds_of_step A S W.width h15 hk W.step
  have endEq : A.supportOwner (S.edge last)=O.map (Fin.ofNat 15 w.sum) := by
    apply C.owner_injective
    rw [A.supportOwner_eq]
    have H := right last
    change A.rim.support (S.edge last)=C.owner (O.map (Fin.ofNat 15 ((w.take (last.val+1)).sum))) at H
    rwa [show last.val+1=w.length by dsimp [last]; omega,List.take_length] at H
  have startEq : Classification.AnnularReading.left A S z=O.map 0 := by simpa [z] using left z
  have close : O.map (Fin.ofNat 15 w.sum)=O.map 0 := endEq.symm.trans
    (((Classification.AnnularReading.left_next A S last).symm.trans (congrArg (Classification.AnnularReading.left A S) wrap)).trans startEq)
  have modulus : w.sum%15=0 := congrArg Fin.val (O.map.injective close)
  have actual : w.sum=∑ i,W.width i := (Fin.sum_ofFn _).trans (S.map.sum_comp W.width)
  have three := Word.triplets A W free hn
  have lim := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => show W.width i≤2+(if W.width i=3 then 1 else 0) by
    have := W.upper i; split_ifs <;> omega)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Classification.SupportPrice.count_sum,mul_one] at lim
  change (∑ i,W.width i) ≤ A.rim.size * 2 + (Finset.univ.filter (fun i => W.width i=3)).card at lim
  have sizes : k=A.rim.size := by simpa using Fintype.card_congr S.map
  obtain ⟨i,hi⟩ := moves A W hu hn
  have low := Finset.single_le_sum (f:=W.width) (s:=Finset.univ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change w.sum=15
  omega

end
end DiskCovering.N28.Lower.B15.LeafWord
