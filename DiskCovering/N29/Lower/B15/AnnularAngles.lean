module

public import DiskCovering.N29.Lower.Classification.OriginalScaledFaceArea
public import DiskCovering.N29.Lower.Classification.OriginalStarAngles
public import DiskCovering.N29.Lower.B15.Annulus

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenOuter
open DiskCovering.N29.Lower.Classification.FifteenOuter (innerAngle ownerAngle)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim diskEdges positiveOwners rimEdges)
open DiskCovering.N29.Lower.Classification.OriginalAngles B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r}

/-- Change the summation order on the true incidence pairs. Every
original nonowner contributes exactly one full star, including a
point attached by a bridge. -/
theorem inner_total {m : ℕ} (M : CappedMinimum m n r d) :
    (∑ f∈D.labels.1,innerAngle d f)=
      ((Finset.univ \ positiveOwners d).card:ℝ)*(2*Real.pi) := by
  let I := Finset.univ \ positiveOwners d
  let F := D.labels.1
  have sums (f : Finset (Fin n)) : innerAngle d f=∑ i∈I,if i∈f then corner d f i else 0 := by
    have sets : f \ positiveOwners d=I.filter (fun i => i∈f) := by
      ext i
      simp [I,and_comm]
    rw [innerAngle,sets,Finset.sum_filter]
  calc
    _ = ∑ f∈F,∑ i∈I,if i∈f then corner d f i else 0 := Finset.sum_congr rfl (fun f _ => sums f)
    _ = ∑ i∈I,∑ f∈F,if i∈f then corner d f i else 0 := Finset.sum_comm
    _ = ∑ _i∈I,(2*Real.pi) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_filter]
      exact star D M i (Finset.mem_sdiff.mp hi).2
    _ = _ := by simp [I]

/-- Exact signed angle identity of the annulus: on single-owner faces
use their owner corner, on double-owner faces use their nonowner corner.
Every term belongs to its actual original triangle. -/
theorem balance (M : CappedMinimum 29 n r d) (hn : n=29) (hb : (positiveOwners d).card=15)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (noChord : ∀ e∈diskEdges D.labels.1,e⊆positiveOwners d → e∈rimEdges D.labels.2) :
    (∑ f∈row D 2,innerAngle d f)-(∑ f∈row D 1,ownerAngle d f)=2*Real.pi := by
  let F := D.labels.1
  let O := positiveOwners d
  let C := fun f : Finset (Fin n) => (f∩O).card
  have maxC (f) (hf : f∈F) : C f≤2 := by
    obtain ⟨x,xf,xo⟩ := Finset.not_subset.mp (noOOO f hf)
    have pos := Finset.card_pos.mpr (show (f\O).Nonempty from ⟨x,Finset.mem_sdiff.mpr ⟨xf,xo⟩⟩)
    have parts := Finset.card_sdiff_add_card_inter f O
    have size := (D.incidences.faces _ hf).1
    dsimp only [C]; omega
  have split (f) (hf : f∈F) : innerAngle d f+ownerAngle d f=Real.pi := by
    have dis := Finset.disjoint_sdiff_inter f O
    calc
      _ = ∑ i∈(f\O)∪(f∩O),corner d f i := (Finset.sum_union dis).symm
      _ = _ := by rw [Finset.sdiff_union_inter]; exact face D M hf
  have each (f) (hf : f∈F) : (if C f=2 then innerAngle d f else 0)-
      (if C f=1 then ownerAngle d f else 0)=innerAngle d f-(if C f=2 then 0 else Real.pi) := by
    have part := split f hf
    by_cases c2 : C f=2
    · simp [c2]
    by_cases c1 : C f=1
    · simp [c1]; linarith
    · have top := maxC f hf
      have empty := Finset.card_eq_zero.mp (show (f∩O).card=0 by change C f=0; omega)
      have ow : ownerAngle d f=0 := by change ∑ i∈f∩O,corner d f i=0; rw [empty,Finset.sum_empty]
      rw [ow,add_zero] at part
      simp [c1,c2,part]
  have Fcard := D.incidences.face_count
  change F.card+(positiveOwners d).card+2=2*n at Fcard
  have d2 := double_rows D hb noOOO noChord
  have count := F.card_filter_add_card_filter_not (fun f => C f=2)
  change (row D 2).card+(F.filter (fun f => ¬C f=2)).card=F.card at count
  have twentysix : (F.filter (fun f => ¬C f=2)).card=26 := by omega
  have tax : (∑ f∈F,if C f=2 then (0:ℝ) else Real.pi)=26*Real.pi := by
    have swap (f) : (if C f=2 then (0:ℝ) else Real.pi)=(if ¬C f=2 then Real.pi else 0) := by
      by_cases h : C f=2 <;> simp [h]
    simp_rw [swap]
    rw [←Finset.sum_filter,Finset.sum_const,twentysix,nsmul_eq_mul]
    norm_num
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
  rw [hb,Finset.card_univ,Fintype.card_fin] at hc
  have h14 : (Finset.univ \ positiveOwners d).card=14 := by omega
  have ang := inner_total (D:=D) M
  rw [h14] at ang
  change (∑ f∈F.filter (fun f => C f=2),innerAngle d f)-
    (∑ f∈F.filter (fun f => C f=1),ownerAngle d f)=_
  rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_sub_distrib,
    Finset.sum_congr rfl each,Finset.sum_sub_distrib,tax]
  change (∑ f∈D.labels.1,innerAngle d f)-26*Real.pi=_
  rw [ang]
  norm_num; ring

end
end DiskCovering.N29.Lower.B15.Classification.FifteenOuter
