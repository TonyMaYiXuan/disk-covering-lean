module

public import DiskCovering.N28.Lower.Classification.AnnularReading
public import DiskCovering.N28.Lower.Energy.BandWords
public import Mathlib.Data.List.Rotate

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.AnnularOrbit
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.Energy.Area.BandWords

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def base {k : Nat} (h : A.rim.size=k) : Reading k A.rim.size false := by
  refine ⟨finCongr h.symm,fun i => Fin.ext ?_⟩
  change (finRotate k i).val=(finRotate A.rim.size (Fin.cast h.symm i)).val
  simp only [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,h]

private def shifted {k : Nat} [NeZero k] (S : Reading k A.rim.size false) (b : Bool)
    (t : Fin k) : Reading k A.rim.size b := by
  cases b
  · refine ⟨(finCycle t).trans S.map,fun i => ?_⟩
    change S.map (finRotate k i+t)=finRotate _ (S.map (i+t))
    rw [←show S.map (finRotate k (i+t))=finRotate _ (S.map (i+t)) from S.step _]
    apply congrArg S.map
    simp only [finRotate_apply]; abel
  · refine ⟨((finCycle t).trans Fin.revPerm).trans S.map,fun i => ?_⟩
    change finRotate _ (S.map (finRotate k i+t).rev)=S.map (i+t).rev
    rw [←show S.map (finRotate k (finRotate k i+t).rev)=finRotate _ (S.map (finRotate k i+t).rev) from S.step _]
    apply congrArg S.map
    simp only [finRotate_apply,Fin.rev_add]; abel

theorem reindex_slots (g : Fin A.rim.size → Nat) {k : Nat} [NeZero k] (h : A.rim.size=k) (m : Move) (ht : m.turn<k) :
    ∃ T : Reading k A.rim.size m.flip,(List.ofFn (fun j => g (T.map j)))=m.word ((List.ofFn (fun j => g ((base A h).map j)))) := by
  let S := base A h
  let t : Fin k := ⟨m.turn,ht⟩
  let w := List.ofFn (fun i => g (S.map i))
  have hn : w.length=k := by simp [w]
  refine ⟨shifted A S m.flip t,?_⟩
  change (List.ofFn (fun j => g ((shifted A S m.flip t).map j)))=m.word w
  have rot : m.word w=(if m.flip then w.reverse else w).rotate m.turn := by
    unfold DiskCovering.N28.Lower.Energy.Area.BandWords.Move.word
    symm
    apply List.rotate_eq_drop_append_take
    cases m.flip <;> simpa only [Bool.false_eq_true, ite_false, ite_true, List.length_reverse, hn] using ht.le
  rw [rot]
  apply List.ext_getElem
  · cases m.flip <;> simp [hn]
  have hget {j : Nat} (hj : j<w.length) :
      w[j]=g (S.map ⟨j,hn ▸ hj⟩) := by simp [w]
  cases hh : m.flip
  · intro i h₁ h₂
    rw [List.getElem_rotate]
    simp only [Bool.false_eq_true,ite_false,hget,List.getElem_ofFn,shifted,
      Equiv.trans_apply,finCycle_apply] at *
    apply congrArg (fun j => g (S.map j))
    apply Fin.ext
    simp only [Fin.val_add,hn,t]
  · intro i h₁ h₂
    rw [List.getElem_rotate]
    simp only [ite_true,List.length_reverse,List.getElem_reverse,hget,List.getElem_ofFn,
      shifted,Equiv.trans_apply,finCycle_apply,Fin.revPerm_apply] at *
    apply congrArg (fun j => g (S.map j))
    apply Fin.ext
    simp only [Fin.val_rev,Fin.val_add,hn,t]
    omega

theorem reindex {k : Nat} [NeZero k] (h : A.rim.size=k) (m : Move) (ht : m.turn<k) :
    ∃ T : Reading k A.rim.size m.flip,DiskCovering.N28.Lower.Classification.AnnularReading.word A T=m.word (DiskCovering.N28.Lower.Classification.AnnularReading.word A (base A h)) :=
  reindex_slots A A.advance h m ht

end
end DiskCovering.N28.Lower.Classification.AnnularOrbit
