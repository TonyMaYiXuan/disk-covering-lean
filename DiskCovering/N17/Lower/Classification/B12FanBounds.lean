module

public import DiskCovering.N17.Lower.Classification.MixedWordReindex
public import DiskCovering.N17.Lower.Classification.ActualFanResources
public import DiskCovering.N17.Lower.Geometry.FiniteFanBounds

@[expose] public section

/-! The only geometric fan restrictions needed by the enlarged B12
domain: actual distinct guards imply positive fans, and one common
footprint excludes six different neighbours of any inner site.

The ear count, guard content of ears, and ordinary unit fans are not
assumed here; `ExpandedDomain` deals with all of them uniformly.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
open scoped BigOperators Classical

noncomputable section

namespace SupportedCycle.NormalizedMixedWord.Reindexed
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} {S : SupportedCycle G} {R : G.OuterRingData}
  {N : S.NormalizedMixedWord R} (D : N.Reindexed)

def guardSite (j : Fin S.cycle.length) : Fin 17 :=
  D.outerSite (D.word.fanPrefix (j.val+1))

theorem innerSite_is_inner (j : Fin S.cycle.length) : G.InnerSite (D.innerSite j) :=
  S.vertex_inner (D.innerLabel j)

theorem outerSite_is_outer (k : ℕ) : ¬G.InnerSite (D.outerSite k) :=
  R.outer _

theorem bii_is_support (j : Fin S.cycle.length) :
    ∃ i : Fin S.cycle.length,
      (D.face (D.word.lastIndex j)).val = S.supportFace i ∧
      D.guardSite j = G.boundary.owner (S.support i) ∧
      s(D.innerSite j,D.innerSite (finRotate S.cycle.length j)) =
        s(S.cycle.vertex i,S.cycle.vertex (finRotate S.cycle.length i)) := by
  let f := (D.face (D.word.lastIndex j)).val
  have hg : D.guardSite j ∈ f.val := by
    rw [show f.val=(D.face (D.word.lastIndex j)).val.val from rfl,D.bii_face]
    exact Finset.mem_insert_self _ _
  have hi : D.innerSite j ∈ f.val := by rw [D.bii_face]; simp
  have hj : D.innerSite (finRotate S.cycle.length j) ∈ f.val := by rw [D.bii_face]; simp
  have hf : f ∉ innerVoronoiFaces G.centers := by
    intro hh
    exact D.outerSite_is_outer _ ((G.inner_face_iff f).mp hh _ hg)
  obtain ⟨i,he,hpair⟩ := S.outer_face_inner_edge_is_support f hf
    (D.innerSite j) (D.innerSite (finRotate S.cycle.length j))
    (D.innerSite_is_inner j) (D.innerSite_is_inner _)
    (D.innerSite_injective.ne (rotate_ne (by have := S.length_ge_three; omega) j).symm) hi hj
  have ho : G.boundary.owner (S.support i) ∈ f.val := by rw [he]; exact S.owner_mem i
  rw [D.bii_face] at ho
  simp only [Finset.mem_insert,Finset.mem_singleton] at ho
  have howner : D.guardSite j = G.boundary.owner (S.support i) := by
    rcases ho with ho | ho | ho
    · exact ho.symm
    · exact False.elim (S.support_owner_outer i (ho.symm ▸ D.innerSite_is_inner j))
    · exact False.elim (S.support_owner_outer i (ho.symm ▸ D.innerSite_is_inner _))
  exact ⟨i,he,howner,hpair⟩

theorem guardSite_injective_B12 (hB : G.boundary.count=12) :
    Function.Injective D.guardSite := by
  intro i j hij
  obtain ⟨a,_,ha,hpa⟩ := D.bii_is_support i
  obtain ⟨b,_,hb,hpb⟩ := D.bii_is_support j
  have hab : a=b := S.support_injective_B12 hB
    (G.boundary.owner_injective (ha.symm.trans (hij.trans hb)))
  subst b
  have hp := hpa.trans hpb.symm
  have hp' : s(i,finRotate S.cycle.length i) = s(j,finRotate S.cycle.length j) := by
    rcases Sym2.eq_iff.mp hp with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨D.innerSite_injective h0,D.innerSite_injective h1⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨D.innerSite_injective h0,D.innerSite_injective h1⟩)
  exact pair_index_injective S.length_ge_three hp'

theorem fan_positive_B12 (hB : G.boundary.count=12) (j : Fin S.cycle.length) :
    0 < D.word.fan j := by
  apply (DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord.fan_pos_of_guards_injective D.word)
  intro a b hab
  apply D.guardSite_injective_B12 hB
  exact congrArg (fun i => R.site (D.outerLabel i)) hab

end SupportedCycle.NormalizedMixedWord.Reindexed

namespace PreparedCover.ActiveOuterRing
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

variable {ρ : ℝ} {G : PreparedCover ρ} {S : SupportedCycle G}
  (R : G.ActiveOuterRing) (hB : G.boundary.count=12)
  {N : S.NormalizedMixedWord (ActiveOuterRing.toRingData G R hB)} (D : N.Reindexed)

/-- A five-step fan would have six different actual boundary neighbours.
All six belong to the same short footprint, so this is incompatible
with the genuine twelve-owner partition. -/
theorem fan_le_four (j : Fin S.cycle.length) : D.word.fan j ≤ 4 := by
  by_contra hn
  have hk : 5 ≤ D.word.fan j := by omega
  let f : Fin 6 → Fin G.boundary.count := fun t =>
    R.outer (D.outerLabel (D.word.outerIndex (D.word.fanPrefix j.val+t.val)))
  have hi (t : Fin 6) : t.val<R.count := lt_of_lt_of_le t.isLt R.count_ge_six
  have hturn (t : Fin 6) :
      D.word.outerIndex (D.word.fanPrefix j.val+t.val) =
        DiskCovering.N17.Lower.Classification.MixedWordIndex.turn R.count (D.word.fanPrefix j.val) ⟨t.val,hi t⟩ := by
    apply Fin.ext
    rw [DiskCovering.N17.Lower.Classification.MixedWordIndex.turn_apply,finRotate_iterate_val]
    change (D.word.fanPrefix j.val+t.val)%R.count=(t.val+D.word.fanPrefix j.val)%R.count
    congr 1
    omega
  have hinj : Function.Injective f := by
    intro a b hab
    have hh := D.outerLabel.injective (R.outer_injective hab)
    rw [hturn a,hturn b] at hh
    have ht := (DiskCovering.N17.Lower.Classification.MixedWordIndex.turn R.count (D.word.fanPrefix j.val)).injective hh
    exact Fin.ext (congrArg (fun x : Fin R.count => x.val) ht)
  let ns : Finset (Fin G.boundary.count) := Finset.univ.image f
  have hcard : ns.card=6 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hclose (a : Fin G.boundary.count) (ha : a∈ns) :
      length (vsub (G.centers (D.innerSite j)) (G.centers (G.boundary.owner a)))≤2*ρ := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
    have hf : ∃ face : G.Face,D.innerSite j∈face.val ∧ G.boundary.owner (f t)∈face.val := by
      by_cases ht : t.val<5
      · let face := (D.face (D.word.runIndex j t.val (by omega))).val
        refine ⟨face,?_,?_⟩
        · rw [D.bbi_face j t.val (by omega)]; simp
        · change D.outerSite (D.word.fanPrefix j.val+t.val)∈face.val
          rw [D.bbi_face j t.val (by omega)]; simp
      · have ht5 : t.val=5 := by have := t.isLt; omega
        let face := (D.face (D.word.runIndex j 4 (by omega))).val
        refine ⟨face,?_,?_⟩
        · rw [D.bbi_face j 4 (by omega)]; simp
        · change D.outerSite (D.word.fanPrefix j.val+t.val)∈face.val
          rw [ht5,D.bbi_face j 4 (by omega)]
          have he : D.word.fanPrefix j.val+5=D.word.fanPrefix j.val+4+1 := by omega
          rw [he]
          simp
    obtain ⟨face,hin,hout⟩ := hf
    have hx := G.face_witness_rods face _ hin
    have hy := G.face_witness_rods face _ hout
    have ht := length_vsub_triangle (G.centers (D.innerSite j)) face.witness
      (G.centers (G.boundary.owner (f t)))
    rw [length_vsub_swap (G.centers (D.innerSite j)) face.witness] at ht
    linarith
  have hb := G.common_neighbor_card_le_five hB ns (G.centers (D.innerSite j)) hclose
  omega

end PreparedCover.ActiveOuterRing

end
end DiskCovering.N17.Lower.Classification
