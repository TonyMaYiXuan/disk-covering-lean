module

public import DiskCovering.N23.Lower.Classification.LocalEarTriangleCapacity

@[expose] public section

/-! The actual two-patch capacity and mate-index identities shared by
R1 and the optional old B15 branch. This light module contains only the
original faces, ports and phase demand; no B15 exclusion is imported. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

abbrev ShortPairECharge := NormalFace D S ⊕ Fin 2

def shortPairArc (hz : ShellNeighbors D S) (g : PatchFace D S) :
    ShortPairECharge D S→ℝ
  | .inl n => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inl n))
  | .inr j => portArc D S hz (g.val,j)

def shortPairFace (g : PatchFace D S) : ShortPairECharge D S→Face D S
  | .inl n => n.val
  | .inr _ => g.val

/-- The index is determined by the original mate. In the patch branch,
the two-patch cardinality below proves that its face is exactly g.
-/
def shortPairMateIndex (f : PatchFace D S) (j : Fin 2) : ShortPairECharge D S :=
  if hn : normal D S (mate D S (f.val,j)).1 then
    .inl ⟨(mate D S (f.val,j)).1,hn⟩
  else .inr (mate D S (f.val,j)).2

private theorem two_patch_univ (hp : Fintype.card (PatchFace D S)=2)
    (f g : PatchFace D S) (hfg : f≠g) :
    (Finset.univ : Finset (PatchFace D S))={f,g} := by
  exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by simp [hfg,hp])).symm

private theorem nonnormal_mate_eq_other
    (hp : Fintype.card (PatchFace D S)=2)
    (f g : PatchFace D S) (hfg : f≠g) (j : Fin 2)
    (hn : ¬normal D S (mate D S (f.val,j)).1) :
    (mate D S (f.val,j)).1=g.val := by
  let q : PatchFace D S := ⟨(mate D S (f.val,j)).1,hn⟩
  have hq : q∈({f,g} : Finset (PatchFace D S)) := by
    rw [←two_patch_univ D S hp f g hfg]
    exact Finset.mem_univ q
  rcases Finset.mem_insert.mp hq with he | he
  · exact (mate_face_ne D S (f.val,j) (congrArg Subtype.val he)).elim
  · exact congrArg Subtype.val (Finset.mem_singleton.mp he)

theorem shortPairMateIndex_face
    (hp : Fintype.card (PatchFace D S)=2)
    (f g : PatchFace D S) (hfg : f≠g) (j : Fin 2) :
    shortPairFace D S g (shortPairMateIndex D S f j)=(mate D S (f.val,j)).1 := by
  unfold shortPairMateIndex
  split_ifs with hn
  · rfl
  · exact (nonnormal_mate_eq_other D S hp f g hfg j hn).symm

/-- Distinct original mate faces force distinct E charges. In
particular the two ports cannot silently reuse one normal or short
rim contribution. This does not use any cyclic face numbering.
-/
theorem shortPairMateIndex_injective
    (hp : Fintype.card (PatchFace D S)=2)
    (f g : PatchFace D S) (hfg : f≠g) :
    Function.Injective (shortPairMateIndex D S f) := by
  intro j k he
  apply mate_face_injective D S f.val
  have hh := congrArg (shortPairFace D S g) he
  simpa only [shortPairMateIndex_face D S hp f g hfg] using hh

theorem shortPairMateIndex_arc (hz : ShellNeighbors D S)
    (hp : Fintype.card (PatchFace D S)=2)
    (f g : PatchFace D S) (hfg : f≠g) (j : Fin 2) :
    shortPairArc D S hz g (shortPairMateIndex D S f j)=
      portArc D S hz (mate D S (f.val,j)) := by
  unfold shortPairMateIndex
  split_ifs with hn
  · exact (normal_portArc D S hz (mate D S (f.val,j)).1 hn
      (mate D S (f.val,j)).2).symm
  · have hface := nonnormal_mate_eq_other D S hp f g hfg j hn
    have hport : (g.val,(mate D S (f.val,j)).2)=mate D S (f.val,j) := by
      apply Prod.ext
      · exact hface.symm
      · rfl
    change portArc D S hz (g.val,(mate D S (f.val,j)).2)=_
    rw [hport]

theorem pairedArc_shortPair (hz : ShellNeighbors D S)
    (hp : Fintype.card (PatchFace D S)=2)
    (f g : PatchFace D S) (hfg : f≠g) (j : Fin 2) :
    pairedArc D S hz (f.val,j)=
      max (shortPairArc D S hz g (shortPairMateIndex D S f j))
        (portArc D S hz (f.val,j)) := by
  rw [pairedArc,shortPairMateIndex_arc D S hz hp f g hfg j,max_comm]

theorem shortPairArc_mem (hz : ShellNeighbors D S) (g : PatchFace D S)
    (e : ShortPairECharge D S) : shortPairArc D S hz g e∈physicalDomain U := by
  cases e with
  | inl n => exact D.physical_arc _
  | inr j => exact portArc_mem D S hz (g.val,j)

/-- Replacing the short patch by its two actual rim bounds leaves
the other original patch whole, at its own original edge phase.
-/
theorem short_pair_envelope_demand (hz : ShellNeighbors D S)
    (hp : Fintype.card (PatchFace D S)=2)
    (f g : PatchFace D S) (hfg : f≠g) (hg : ShortPatch D S hz g) :
    1≤(∑ e : ShortPairECharge D S,
        pricedEnvelope .E U 0 (shortPairArc D S hz g e))+
      (∑ j : Fin 2,pricedEnvelope .J U 0
        (max (shortPairArc D S hz g (shortPairMateIndex D S f j))
          (portArc D S hz (f.val,j)))/2) := by
  have hNpoint (n : NormalFace D S) : edgeView D S n.val≤
      pricedEnvelope .E U 0 (shortPairArc D S hz g (.inl n)) := by
    have he := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
      (D.physical_arc (chargeOwner D S hz (.inl n)))
      (by norm_num : (0 : ℝ)∈Set.Icc 0 (3/10)) (edgePhase_mem D S n.val)
    simp only [zero_mul,sub_zero] at he
    exact (normal_capacity D S n).trans he
  have hN := Finset.sum_le_sum (s:=(Finset.univ : Finset (NormalFace D S)))
    (fun n _=>hNpoint n)
  have hgview := short_patch_two_E D S hz g hg 0 1 (by decide)
  have hgzero := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
    (portArc_mem D S hz (g.val,0))
    (by norm_num : (0 : ℝ)∈Set.Icc 0 (3/10)) (earRimPhase_mem D S g 0)
  have hgone := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
    (portArc_mem D S hz (g.val,1))
    (by norm_num : (0 : ℝ)∈Set.Icc 0 (3/10)) (earRimPhase_mem D S g 1)
  simp only [zero_mul,sub_zero] at hgzero hgone
  have hg' : edgeView D S g.val≤
      pricedEnvelope .E U 0 (portArc D S hz (g.val,0))+
      pricedEnvelope .E U 0 (portArc D S hz (g.val,1)) := by
    linarith only [hgview,hgzero,hgone]
  have hJ (j : Fin 2) : J U (pairedArc D S hz (f.val,j)) (edgePhase D S f.val)≤
      pricedEnvelope .J U 0
        (max (shortPairArc D S hz g (shortPairMateIndex D S f j))
          (portArc D S hz (f.val,j))) := by
    have he := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .J
      (pairedArc_mem D S hz (f.val,j))
      (by norm_num : (0 : ℝ)∈Set.Icc 0 (3/10)) (edgePhase_mem D S f.val)
    simp only [zero_mul,sub_zero] at he
    calc
      J U (pairedArc D S hz (f.val,j)) (edgePhase D S f.val)≤
          pricedEnvelope .J U 0 (pairedArc D S hz (f.val,j)) := he
      _=pricedEnvelope .J U 0
          (max (shortPairArc D S hz g (shortPairMateIndex D S f j))
            (portArc D S hz (f.val,j))) := by
        rw [pairedArc_shortPair D S hz hp f g hfg j]
  have hfview := paired_patch_capacity D S hz f.val
  change edgeView D S f.val≤
    (J U (pairedArc D S hz (f.val,0)) (edgePhase D S f.val)+
      J U (pairedArc D S hz (f.val,1)) (edgePhase D S f.val))/2 at hfview
  have hf' : edgeView D S f.val≤
      ∑ j : Fin 2,pricedEnvelope .J U 0
        (max (shortPairArc D S hz g (shortPairMateIndex D S f j))
          (portArc D S hz (f.val,j)))/2 := by
    simp only [Fin.sum_univ_two]
    linarith only [hfview,hJ 0,hJ 1]
  have hd := edgeView_demand D S hz
  rw [sum_faces D S,two_patch_univ D S hp f g hfg,Finset.sum_pair hfg] at hd
  rw [Fintype.sum_sum_type]
  simp only [shortPairArc,Fin.sum_univ_two] at hN hf' ⊢
  linarith only [hd,hN,hg',hf']

theorem short_pair_arc_sum (hz : ShellNeighbors D S)
    (hp : Fintype.card (PatchFace D S)=2)
    (f g : PatchFace D S) (hfg : f≠g) :
    (∑ e : ShortPairECharge D S,shortPairArc D S hz g e)+
      (∑ j : Fin 2,portArc D S hz (f.val,j))=
        ∑ c : Charge D S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,shortPairArc,
    chargeOwner,chargeEdge,portArc]
  rw [two_patch_univ D S hp f g hfg,Finset.sum_pair hfg]
  ring

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
