module

public import DiskCovering.N28.Lower.Classification.PatchChart
public import DiskCovering.N28.Lower.B16.LowDegree.WideChords

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OneDeepPatch
open Root (upperRadius)
open DiskCovering.N28.Lower.Classification.ActualCentral Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier DiskCovering.N28.Lower.Classification.AnnularReading
open scoped Classical
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
section
variable {k : Nat} {rev : Bool} (S : Reading k A.rim.size rev)

private theorem shifted (i j : Fin k) (h : i.val≤j.val) :
    (finRotate k)^[j.val-i.val] i=j := by
  apply Fin.ext
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Nat.add_sub_of_le h,Nat.mod_eq_of_lt j.isLt]

private theorem originalIx (b : Fin A.rim.size) (t : ℕ) :
    B16.LowDegree.WideChords.index A b t=(finRotate A.rim.size)^[t] b :=
  Fin.ext (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val t b).symm

private theorem forward (S : Reading k A.rim.size false) {i j : Fin k} (h : i.val≤j.val) :
    B16.LowDegree.WideChords.index A (S.map i) (j.val-i.val)=S.map j := by
  have move (t : Nat) : (finRotate A.rim.size)^[t] (S.map i)=S.map ((finRotate k)^[t] i) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      exact (S.step _).symm
  rw [originalIx,move,shifted i j h]

private theorem backward (S : Reading k A.rim.size true) {i j : Fin k} (h : i.val≤j.val) :
    B16.LowDegree.WideChords.index A (S.map j) (j.val-i.val)=S.map i := by
  have move (t : Nat) : (finRotate A.rim.size)^[t] (S.map ((finRotate k)^[t] i))=S.map i := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply (finRotate A.rim.size),Function.iterate_succ_apply' (finRotate k)]
      rw [show finRotate A.rim.size (S.map (finRotate k ((finRotate k)^[t] i)))=S.map ((finRotate k)^[t] i) from S.step _]
      exact ih
  have eq:=move (j.val-i.val)
  rwa [←originalIx,shifted i j h] at eq

theorem side_gap (hnk : A.rim.size=k) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (f : VoronoiFace d) {i j : Fin k} (hi : label A S i∈f.val) (hj : label A S j∈f.val) (lt : i.val<j.val) :
    7≤j.val-i.val ∨ 7≤k+i.val-j.val := by
  by_contra! no
  have ij : i≠j:=fun eq=>by subst j; omega
  have ad : VoronoiAdjacent d (label A S i) (label A S j) :=
    ⟨(A.rim.vertex.injective.comp S.map.injective).ne ij,f.witness,
      f.witness_mem hn.no_three_collinear _ hi,f.witness_mem hn.no_three_collinear _ hj⟩
  cases rev
  · have h:=B16.LowDegree.WideChords.actual A hu hn (S.map i) (j.val-i.val) (by omega)
      (by rw [hnk]; have:=j.isLt; omega) (by omega) (by rw [hnk]; omega)
    rw [forward S lt.le] at h
    exact h ad
  · have h:=B16.LowDegree.WideChords.actual A hu hn (S.map j) (j.val-i.val) (by omega)
      (by rw [hnk]; have:=j.isLt; omega) (by omega) (by rw [hnk]; omega)
    rw [backward S lt.le] at h
    obtain ⟨ne,w,la,lb⟩ := ad
    exact h ⟨ne.symm,w,lb,la⟩

theorem span_gap (hnk : A.rim.size=k) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (f : VoronoiFace d) {i j l : Fin k} (hi : label A S i∈f.val) (hj : label A S j∈f.val)
    (hl : label A S l∈f.val) (lt : i.val<j.val) (lt' : j.val<l.val) :
    7≤j.val-i.val ∨ 7≤l.val-j.val ∨ 7≤k+i.val-l.val := by
  by_contra! no
  cases rev
  · apply B16.LowDegree.WideChords.no_triangle A hu hn (S.map i) (j.val-i.val) (l.val-i.val) (by omega) (by omega)
      (by rw [hnk]; have:=l.isLt; omega) (by omega) (by omega) (by rw [hnk]; omega) f hi
    · rwa [forward S lt.le]
    · rwa [forward S (lt.trans lt').le]
  · apply B16.LowDegree.WideChords.no_triangle A hu hn (S.map l) (l.val-j.val) (l.val-i.val) (by omega) (by omega)
      (by rw [hnk]; have:=l.isLt; omega) (by omega) (by omega) (by rw [hnk]; omega) f hl
    · rwa [backward S lt'.le]
    · rwa [backward S (lt.trans lt').le]

end
end
end DiskCovering.N28.Lower.Classification.OneDeepPatch
