module

public import DiskCovering.N17.Lower.Classification.BareActualTable
public import DiskCovering.N17.Lower.Classification.B13EarBridge
public import DiskCovering.N17.Lower.Classification.ReducedBareDomain

@[expose] public section

/-! Uniform physical reduction of the full weak bare domain.

A collection of actual boundary owners sharing one inner neighbour has
at least seven owners outside it: otherwise the common footprint and
six ordinary responsibility arcs cover less than a full turn. A fan of
k triangles has k+1 consecutive neighbours. The proof selects only a
short initial segment, so it also excludes a long fan which wraps or
uses all B outer edges; no distinctness of all fan neighbours is assumed.
- No positive-fan hypothesis is used in B11.
- B13 positivity follows from actual guard injectivity, before dispatch.
- All centers and faces are those of one and the same arbitrary cover. -/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
open scoped BigOperators Classical

noncomputable section

namespace PreparedCover
open DiskCovering.Geometry.Basic (length vsub)

variable {ρ : ℝ} (G : PreparedCover ρ)

/-- A common neighbour cannot leave at most six responsibility arcs.
Numerically, 3533/10000 + 6*(193/2000) = 9323/10000 < 1. -/
theorem common_neighbor_seven_outside
    (ns : Finset (Fin G.boundary.count)) (v : Point)
    (hclose : ∀ i ∈ ns, length (vsub v (G.centers (G.boundary.owner i))) ≤ 2*ρ) :
    ns.card + 7 ≤ G.boundary.count := by
  classical
  by_contra hn
  let other := (Finset.univ : Finset (Fin G.boundary.count)) \ ns
  have hcard : other.card ≤ 6 := by
    dsimp [other]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ ns)]
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  have hother : (∑ i ∈ other,G.arc i) ≤ 6*arcTurnCap := by
    calc
      _ ≤ ∑ _i ∈ other,arcTurnCap :=
        Finset.sum_le_sum (fun i _ => (G.arc_lt_cap i).le)
      _ = (other.card : ℝ)*arcTurnCap := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (by norm_num [arcTurnCap])
  have hsum : (∑ i ∈ other,G.arc i)+(∑ i ∈ ns,G.arc i)=1 := by
    dsimp [other]
    rw [Finset.sum_sdiff (Finset.subset_univ ns)]
    exact G.arc_sum
  have hcap := G.common_neighbor_arc_budget ns v hclose
  norm_num [arcTurnCap] at hother
  linarith

end PreparedCover

namespace SupportedCycle.NormalizedMixedWord.Reindexed
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

variable {ρ : ℝ} {G : PreparedCover ρ} {S : SupportedCycle G}
    (hB : G.boundary.count=11 ∨ G.boundary.count=13)
    (hBB : G.OuterEdgesAreBoundary)
    {N : S.NormalizedMixedWord (G.bareOuterRing hB hBB)} (D : N.Reindexed)

/-- Any short initial segment of a fan supplies that many distinct actual
outer neighbours. Injectivity uses the actual outer cyclic permutation,
not a syntactic assumption about the full fan. -/
theorem fan_prefix_neighbors (j : Fin S.cycle.length) (k : ℕ)
    (hk : 2 ≤ k) (hkB : k ≤ G.boundary.count) (hkfan : k-1 ≤ D.word.fan j) :
    ∃ ns : Finset (Fin G.boundary.count), ns.card=k ∧
      ∀ a ∈ ns,
        length (vsub (G.centers (D.innerSite j)) (G.centers (G.boundary.owner a))) ≤ 2*ρ := by
  let f : Fin k → Fin G.boundary.count := fun t =>
    D.outerLabel (D.word.outerIndex (D.word.fanPrefix j.val+t.val))
  have hi (t : Fin k) : t.val<G.boundary.count := lt_of_lt_of_le t.isLt hkB
  have hturn (t : Fin k) :
      D.word.outerIndex (D.word.fanPrefix j.val+t.val) =
        DiskCovering.N17.Lower.Classification.MixedWordIndex.turn G.boundary.count (D.word.fanPrefix j.val) ⟨t.val,hi t⟩ := by
    apply Fin.ext
    rw [DiskCovering.N17.Lower.Classification.MixedWordIndex.turn_apply,finRotate_iterate_val]
    change (D.word.fanPrefix j.val+t.val)%G.boundary.count =
      (t.val+D.word.fanPrefix j.val)%G.boundary.count
    congr 1
    omega
  have hinj : Function.Injective f := by
    intro a b hab
    have hh := D.outerLabel.injective hab
    rw [hturn a,hturn b] at hh
    have ht := (DiskCovering.N17.Lower.Classification.MixedWordIndex.turn G.boundary.count (D.word.fanPrefix j.val)).injective hh
    exact Fin.ext (congrArg (fun x : Fin G.boundary.count => x.val) ht)
  let ns := Finset.univ.image f
  refine ⟨ns,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro a ha
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
    have hf : ∃ face : G.Face,
        D.innerSite j∈face.val ∧ G.boundary.owner (f t)∈face.val := by
      by_cases ht : t.val<k-1
      · have hrun : t.val<D.word.fan j := lt_of_lt_of_le ht hkfan
        let face := (D.face (D.word.runIndex j t.val hrun.le)).val
        refine ⟨face,?_,?_⟩
        · rw [D.bbi_face j t.val hrun]; simp
        · change D.outerSite (D.word.fanPrefix j.val+t.val)∈face.val
          rw [D.bbi_face j t.val hrun]; simp
      · have htlast : t.val=k-1 := by have := t.isLt; omega
        have hrun : k-2<D.word.fan j := by omega
        let face := (D.face (D.word.runIndex j (k-2) hrun.le)).val
        refine ⟨face,?_,?_⟩
        · rw [D.bbi_face j (k-2) hrun]; simp
        · change D.outerSite (D.word.fanPrefix j.val+t.val)∈face.val
          rw [htlast,D.bbi_face j (k-2) hrun]
          have he : D.word.fanPrefix j.val+(k-1)=D.word.fanPrefix j.val+(k-2)+1 := by omega
          rw [he]; simp
    obtain ⟨face,hin,hout⟩ := hf
    have hx := G.face_witness_rods face _ hin
    have hy := G.face_witness_rods face _ hout
    have ht := length_vsub_triangle (G.centers (D.innerSite j)) face.witness
      (G.centers (G.boundary.owner (f t)))
    rw [length_vsub_swap (G.centers (D.innerSite j)) face.witness] at ht
    linarith

/-- Uniform fan bound; the constants are forced by the physical boundary
budget. The B11 consequence is ≤3, and the B13 consequence is ≤5. -/
theorem fan_le_boundary_sub_eight (j : Fin S.cycle.length) :
    D.word.fan j ≤ G.boundary.count-8 := by
  by_contra hn
  have hbig : 11 ≤ G.boundary.count := by rcases hB with h | h <;> omega
  obtain ⟨ns,hncard,hclose⟩ := D.fan_prefix_neighbors hB hBB j (G.boundary.count-6)
    (by omega) (by omega) (by omega)
  have h := G.common_neighbor_seven_outside ns (G.centers (D.innerSite j)) hclose
  rw [hncard] at h
  omega

theorem bareParameter_reduced (core : ℕ)
    (hcore : if G.boundary.count=11 then core<4 else core=0) :
    D.bareParameter core∈DiskCovering.N17.Lower.Classification.BareRoles.reducedDomain := by
  apply DiskCovering.N17.Lower.Classification.BareRoles.reducedDomain_complete (D.bareParameter_complete rfl hB core hcore) hB
  · intro hb k hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    have hj' : j<S.cycle.length := List.mem_range.mp hj
    have hh := D.fan_le_boundary_sub_eight hB hBB ⟨j,hj'⟩
    change D.word.fanAt j ≤ _ at hh
    change G.boundary.count=11 at hb
    simpa only [hb] using hh
  · intro hb k hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    have hj' : j<S.cycle.length := List.mem_range.mp hj
    change G.boundary.count=13 at hb
    have hlo := D.fan_positive_of_support (S.support_injective_B13 hb) ⟨j,hj'⟩
    have hhi := D.fan_le_boundary_sub_eight hB hBB ⟨j,hj'⟩
    change 0 < D.word.fanAt j at hlo
    change D.word.fanAt j ≤ _ at hhi
    exact ⟨hlo,by simpa only [hb] using hhi⟩

end SupportedCycle.NormalizedMixedWord.Reindexed

namespace PreparedCover

variable {ρ : ℝ} (G : PreparedCover ρ)

/-- The necessary reduced domain and actual face table are constructed
from the SAME word, core pivot, physical sites and radius. This is the
entry used by the main 62-certificate dispatch. -/
theorem actual_bare_reduced_table (S : SupportedCycle G)
    (hB : G.boundary.count=11 ∨ G.boundary.count=13)
    (hBB : G.OuterEdgesAreBoundary) :
    ∃ p : DiskCovering.N17.Lower.Classification.BareRoles.Parameter,p.b=G.boundary.count ∧ p∈DiskCovering.N17.Lower.Classification.BareRoles.reducedDomain ∧
      Nonempty (G.ActualTable (DiskCovering.N17.Lower.Classification.BareRoles.faces p)) := by
  let N := S.normalizedMixedWord (G.bareOuterRing hB hBB)
  obtain ⟨core,pivot,hcore,hfaces⟩ :=
    SupportedCycle.NormalizedMixedWord.bare_kernel_alignment hB hBB N
  let D := N.atInnerPivot pivot
  refine ⟨D.bareParameter core,rfl,D.bareParameter_reduced hB hBB core hcore,?_⟩
  exact ⟨SupportedCycle.NormalizedMixedWord.bareActualTable hB hBB N D core hfaces⟩

end PreparedCover
end
end DiskCovering.N17.Lower.Classification
