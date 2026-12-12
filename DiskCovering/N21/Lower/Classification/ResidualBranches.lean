module

public import DiskCovering.N21.Lower.Classification.AnnulusSupportedLabels
public import DiskCovering.N21.Lower.Classification.ResidualSourceFaces
public import DiskCovering.N21.Lower.Classification.PureInnerPrototypes
public import DiskCovering.N21.Lower.Classification.InnerBranchReduction
public import DiskCovering.N21.Lower.Classification.InnerEarPositive

@[expose] public section

/-!
All four non-wheel residual branches, with literal data and actual faces.
The annulus record consumed below is the output of the geometric provider;
the final dispatch constructs it from each arbitrary strict competitor.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N21.Lower.Classification.GuardWordReindex
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)
    (hR : R≤(upperRadius : ℝ))

namespace ActualInnerEar

variable {C} (E : C.ActualInnerEar) {k : ℕ} [NeZero k]
    (hk : C.cycle.length=k)

def middleIndex : Fin k := finCongr hk E.start+1

theorem cast_middle : (finCongr hk).symm (E.middleIndex hk)=
    finRotate C.cycle.length E.start := by
  rw [middleIndex,DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.MixedAnnulusNormalForm.cast_cycle_next hk]
  simp

/-- A single common reflection may exchange the two ends of the true
ear; its middle center and its one common face witness stay fixed. -/
theorem normalized_face_mem (r : Bool) :
    ∀ i∈({-1,0,1} : Finset (Fin k)),
      C.cycle.vertex ((finCongr hk).symm
        (ringIndex (E.middleIndex hk) r i))∈E.face.val := by
  let o := E.middleIndex hk
  have hleft : (finCongr hk).symm (o-1)=E.start := by
    have he : o-1=finCongr hk E.start := by dsimp [o,middleIndex];abel
    rw [he]
    simp
  have hmiddle : (finCongr hk).symm o=finRotate C.cycle.length E.start :=
    E.cast_middle hk
  have hright : (finCongr hk).symm (o+1)=
      finRotate C.cycle.length (finRotate C.cycle.length E.start) := by
    rw [DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.MixedAnnulusNormalForm.cast_cycle_next hk,hmiddle]
  intro i hi
  change C.cycle.vertex ((finCongr hk).symm (ringIndex o r i))∈E.face.val
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · cases r
    · simpa only [ringIndex,Bool.false_eq_true,ite_false,←sub_eq_add_neg,
        hleft] using E.first_mem
    · simpa only [ringIndex,ite_true,sub_neg_eq_add,
        hright] using E.third_mem
  · cases r <;>
      simpa only [ringIndex,Bool.false_eq_true,ite_false,
        ite_true,add_zero,sub_zero,hmiddle] using E.second_mem
  · cases r
    · simpa only [ringIndex,Bool.false_eq_true,ite_false,hright] using E.third_mem
    · simpa only [ringIndex,ite_true,hleft] using E.first_mem

end ActualInnerEar

private theorem ring_twice {k : ℕ} [NeZero k] (o : Fin k) (r : Bool) (i : Fin k) :
    ringIndex o false (ringIndex 0 r i)=ringIndex o r i := by
  cases r <;> simp [ringIndex]
  abel

/-- B12: the analytic complete-wheel exclusion produces a real ear;
the actual positive steps enter one of the original 38 reflection classes. -/
theorem b12_residual_impossible (hB : D.B=12)
    (N : C.MixedAnnulusNormalForm hR (Or.inl hB)) : False := by
  classical
  obtain ⟨hk,hK,_,_⟩ := C.b12_exact_resources hR hB
  obtain ⟨E⟩ := C.b12_actual_inner_ear hR hB
  let s := N.wordAt hk
  have hs : (∑ i,s i)=12 := N.word_sum hk hB
  have hrange (i : Fin 8) : 1≤s i ∧ s i≤2 := by
    have hb : s i + 10 ≤ 12 := N.word_bound hk hB i
    exact ⟨Nat.succ_le_of_lt (N.word_positive_of_full hk hK i), by omega⟩
  let o : Fin 8 := E.middleIndex hk
  let t : Fin 8→ℕ := word s o false
  have hp := DiskCovering.N21.Lower.Classification.GuardWordReindex.b12 s (fun i=>by have:=hrange i;omega) hs o false
  have ht : (∑ i,t i)=12 := hp.1
  have htrange (i : Fin 8) : 1≤t i ∧ t i≤2 := hrange (ringIndex o false i)
  obtain ⟨j,r,hj⟩ := DiskCovering.N21.Lower.Classification.B12Words.complete t htrange ht
  have hp' := DiskCovering.N21.Lower.Classification.GuardWordReindex.b12 t (fun i=>by have:=htrange i;omega) ht 0 r
  have he : word t 0 r=DiskCovering.N21.Lower.Classification.B12Words.step j := by
    funext i
    simpa only [word,ringIndex,DiskCovering.N21.Lower.Classification.B12Words.relabel,zero_sub,zero_add] using (hj i).symm
  let L₀ := N.supportedLabels hk hB
  let L := ((L₀.reindex o false hp).reindex 0 r hp').castWord he
  apply ResidualSourceFaces.B12.impossible j L E.face ?_ hR
  intro i hi
  have hi' : i∈({-1,0,1} : Finset (Fin 8)) := by
    simpa only [show (-1 : Fin 8)=7 by decide] using hi
  have hf := E.normalized_face_mem hk r i hi'
  simpa only [L,L₀,DiskCovering.N21.Lower.Classification.SupportedLabels.castWord_inner,DiskCovering.N21.Lower.Classification.SupportedLabels.reindex_inner,
    MixedAnnulusNormalForm.supportedLabels_inner,ring_twice,o] using hf

/-- B13 eight-cycle: one of the three original separator faces is an
actual face, and one of all 6888 original words has the actual steps. -/
theorem b13_eight_residual_impossible (hB : D.B=13) (hk : C.cycle.length=8)
    (N : C.MixedAnnulusNormalForm hR (Or.inr (Or.inl hB))) : False := by
  classical
  obtain ⟨g,o,r,F,hFIII,hF⟩ := C.b13_actual_octagon_separator hR hB hk
  let s := N.wordAt hk
  have hs : (∑ i,s i)=13 := N.word_sum hk hB
  have hrange (i : Fin 8) : s i<4 := by
    have h : s i+10≤13 := N.word_bound hk hB i
    omega
  have hK : 6≤C.K := by
    have hh := C.b13_resource_pairs hR hB
    dsimp [DiskCovering.N21.Lower.Classification.ResourcePairs.Allowed13] at hh
    omega
  have hp := DiskCovering.N21.Lower.Classification.GuardWordReindex.b13_eight s hrange hs o r
  let t := word s o r
  have hvalid : GuardWords.Separator.Valid t := by
    refine ⟨hp.1,?_⟩
    change 6≤DiskCovering.N21.Lower.Classification.GuardWordGeometry.positiveCount t
    rw [hp.2.1,N.word_count hk]
    exact hK
  obtain ⟨w,hw⟩ := GuardWords.Separator.complete t
    (fun i=>hrange (ringIndex o r i)) hvalid
  have he : t=Residual.B13SeparatorData.steps w := funext (fun i=>(hw i).symm)
  let L := ((N.supportedLabels hk hB).reindex o r hp).castWord he
  apply ResidualSourceFaces.Separator.impossible g w L F ?_ hR
  intro h
  rw [hF]
  apply Finset.mem_image.mpr
  refine ⟨ResidualSourceFaces.Separator.selected g h,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩
  · simp only [L,DiskCovering.N21.Lower.Classification.SupportedLabels.castWord_inner,DiskCovering.N21.Lower.Classification.SupportedLabels.reindex_inner,
      MixedAnnulusNormalForm.supportedLabels_inner,DiskCovering.N21.Lower.Classification.OctagonSeparator.relabel,
      DiskCovering.N21.Lower.Classification.GuardWordReindex.ringIndex]

/-- The middle of a genuine inner ear has positive original outer step.
Equality of the two guard prefixes would identify its two actual owners,
contradicting the actual private-cell minimum degree. -/
theorem b13_ear_middle_positive (hB : D.B=13) (hk : C.cycle.length=7)
    (N : C.MixedAnnulusNormalForm hR (Or.inr (Or.inl hB)))
    (E : C.ActualInnerEar) : 0<N.wordAt hk (E.middleIndex hk) := by
  have hs := N.word_sum hk hB
  have hrange (i : Fin 7) : N.wordAt hk i<4 := by
    have h:=N.word_bound hk hB i
    omega
  have hp := DiskCovering.N21.Lower.Classification.GuardWordGeometry.b13_seven (N.wordAt hk) hrange hs
  by_contra hn
  have hz : N.wordAt hk (E.middleIndex hk)=0 := by omega
  have hm := (hp.2 (E.middleIndex hk)).mpr hz
  have hbefore : E.middleIndex hk-1=finCongr hk E.start := by
    dsimp [ActualInnerEar.middleIndex]
    abel
  have he := congrArg
    (ownerIndex (Fin.cast hB N.frame) N.reversed) hm
  rw [←N.cast_support_owner hk hB,←N.cast_support_owner hk hB,hbefore,
    Equiv.symm_apply_apply,E.cast_middle hk] at he
  exact E.support_owners_ne (Fin.cast_injective hB he)

/-- B13 true-ear case: every original source center, support face and the
one ear witness is supplied by the same arbitrary strict competitor. -/
theorem b13_ear_residual_impossible (hB : D.B=13) (hk : C.cycle.length=7)
    (N : C.MixedAnnulusNormalForm hR (Or.inr (Or.inl hB)))
    (E : C.ActualInnerEar) : False := by
  classical
  let s := N.wordAt hk
  let o := E.middleIndex hk
  have hs : (∑ i,s i)=13 := N.word_sum hk hB
  have hrange (i : Fin 7) : s i<4 := by
    have h : s i+10≤13 := N.word_bound hk hB i
    omega
  have hK : 6≤C.K := by
    have hh := C.b13_resource_pairs hR hB
    dsimp [DiskCovering.N21.Lower.Classification.ResourcePairs.Allowed13] at hh
    omega
  have hp := DiskCovering.N21.Lower.Classification.GuardWordReindex.b13_seven s hrange hs o false
  let t := word s o false
  have hvalid : GuardWords.Ear.Valid t := by
    refine ⟨hp.1,?_,?_⟩
    · change 6≤DiskCovering.N21.Lower.Classification.GuardWordGeometry.positiveCount t
      rw [hp.2.1,N.word_count hk]
      exact hK
    · simpa [t,word,ringIndex,o,s] using C.b13_ear_middle_positive hR hB hk N E
  obtain ⟨w,hw⟩ := GuardWords.Ear.complete t
    (fun i=>hrange (ringIndex o false i)) hvalid
  have he : t=Residual.B13EarData.steps w := funext (fun i=>(hw i).symm)
  let L := ((N.supportedLabels hk hB).reindex o false hp).castWord he
  apply ResidualSourceFaces.Ear.impossible w L E.face ?_ hR
  intro i hi
  have hi' : i∈({-1,0,1} : Finset (Fin 7)) := by
    simpa only [show (-1 : Fin 7)=6 by decide] using hi
  have hf := E.normalized_face_mem hk false i hi'
  simpa only [L,DiskCovering.N21.Lower.Classification.SupportedLabels.castWord_inner,DiskCovering.N21.Lower.Classification.SupportedLabels.reindex_inner,
    MixedAnnulusNormalForm.supportedLabels_inner,o] using hf

/-- B14 seven-cycle: the complete five-face actual filling, one common
dihedral relabeling, all 4950 necessary words and the original capped
continuous energy checker are joined without a graph hypothesis. -/
theorem b14_seven_residual_impossible (hB : D.B=14) (hk : C.cycle.length=7)
    (N : C.MixedAnnulusNormalForm hR (Or.inr (Or.inr hB))) : False := by
  classical
  obtain ⟨g,o,r,hfaces⟩ := C.b14_actual_seven_source_faces hR hB hk
  choose F hFIII hF using hfaces
  let s := N.wordAt hk
  have hs : (∑ i,s i)=14 := N.word_sum hk hB
  have hrange (i : Fin 7) : s i<5 := by
    have h : s i+10≤14 := N.word_bound hk hB i
    omega
  have hK : 6≤C.K := by
    have hh := C.b14_resource_pairs hR hB
    dsimp [DiskCovering.N21.Lower.Classification.ResourcePairs.Allowed14] at hh
    omega
  have hp := DiskCovering.N21.Lower.Classification.GuardWordReindex.b14_seven s hrange hs o r
  let t := word s o r
  have hvalid : GuardWords.B14Seven.Valid t := by
    refine ⟨hp.1,?_⟩
    change 6≤DiskCovering.N21.Lower.Classification.GuardWordGeometry.positiveCount t
    rw [hp.2.1,N.word_count hk]
    exact hK
  obtain ⟨w,hw⟩ := GuardWords.B14Seven.complete t
    (fun i=>hrange (ringIndex o r i)) hvalid
  have he : t=Residual.B14K7Data.steps w := funext (fun i=>(hw i).symm)
  let L := ((N.supportedLabels hk hB).reindex o r hp).castWord he
  apply ResidualSourceFaces.B14Seven.impossible g w L F ?_ hR
  intro f h
  rw [hF f]
  refine Finset.mem_image.mpr ⟨h,Finset.mem_univ _,?_⟩
  simp only [L,DiskCovering.N21.Lower.Classification.SupportedLabels.castWord_inner,DiskCovering.N21.Lower.Classification.SupportedLabels.reindex_inner,
    MixedAnnulusNormalForm.supportedLabels_inner,DiskCovering.N21.Lower.Classification.SevenShapes.relabel,
    DiskCovering.N21.Lower.Classification.GuardWordReindex.ringIndex]

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N21.Lower.Classification
