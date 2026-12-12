module

public import DiskCovering.N17.Lower.Classification.B13ActiveRing
public import DiskCovering.N17.Lower.Classification.B12FanBounds
public import DiskCovering.N17.Lower.Classification.B13TwoGuardCapacity
public import DiskCovering.N17.Lower.Geometry.FiniteFourFan

@[expose] public section

/-! The last combinatorial bridge in B13 ear exclusion.

The two ear endpoints are adjacent in the actual active owner ring and
are both actual guards.  Positivity of all four actual fans forces the
two guards to be consecutive inner edges, with one original BBI face
between them.  That exact face supplies the middle witness used by the
proved continuous two-edge price.  No geometric winding sign is inferred
from a choice of word labels.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.Geometry.FiniteComplex.FiniteCyclicList DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord DiskCovering.N17.Lower.Geometry.FiniteAnnularWord
open scoped Classical

noncomputable section

namespace SupportedCycle.NormalizedMixedWord.Reindexed
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} {S : SupportedCycle G} {R : G.OuterRingData}
  {N : S.NormalizedMixedWord R} (D : N.Reindexed)

def biiSupportIndex (j : Fin S.cycle.length) : Fin S.cycle.length :=
  Classical.choose (D.bii_is_support j)

theorem biiSupportIndex_spec (j : Fin S.cycle.length) :
    (D.face (D.word.lastIndex j)).val=S.supportFace (D.biiSupportIndex j) ∧
    D.guardSite j=G.boundary.owner (S.support (D.biiSupportIndex j)) ∧
    s(D.innerSite j,D.innerSite (finRotate S.cycle.length j))=
      s(S.cycle.vertex (D.biiSupportIndex j),
        S.cycle.vertex (finRotate S.cycle.length (D.biiSupportIndex j))) :=
  Classical.choose_spec (D.bii_is_support j)

theorem biiSupportIndex_injective : Function.Injective D.biiSupportIndex := by
  intro a b hab
  have ha := (D.biiSupportIndex_spec a).2.2
  have hb := (D.biiSupportIndex_spec b).2.2
  rw [hab] at ha
  have hp := ha.trans hb.symm
  have he : s(a,finRotate S.cycle.length a)=s(b,finRotate S.cycle.length b) := by
    rcases Sym2.eq_iff.mp hp with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨D.innerSite_injective h0,D.innerSite_injective h1⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨D.innerSite_injective h0,D.innerSite_injective h1⟩)
  exact pair_index_injective S.length_ge_three he

theorem biiSupportIndex_surjective : Function.Surjective D.biiSupportIndex :=
  Finite.surjective_of_injective D.biiSupportIndex_injective

theorem guardSite_injective_of_support (hinj : Function.Injective S.support) :
    Function.Injective D.guardSite := by
  intro a b hab
  have ha := (D.biiSupportIndex_spec a).2.1
  have hb := (D.biiSupportIndex_spec b).2.1
  apply D.biiSupportIndex_injective
  apply hinj
  apply G.boundary.owner_injective
  exact ha.symm.trans (hab.trans hb)

theorem fan_positive_of_support (hinj : Function.Injective S.support) (j : Fin S.cycle.length) :
    0<D.word.fan j := by
  apply (DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord.fan_pos_of_guards_injective D.word)
  intro a b hab
  apply D.guardSite_injective_of_support hinj
  exact congrArg (fun i => R.site (D.outerLabel i)) hab

/-- The intermediate original BBI face between two consecutive active
guards of a four-site core. -/
theorem consecutive_guard_face (hI : S.cycle.length=4)
    (hinj : Function.Injective S.support) (a b : Fin S.cycle.length)
    (hadj : finRotate R.count ((DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord.guardIndex D.word) a)=(DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord.guardIndex D.word) b) :
    b=finRotate S.cycle.length a ∧ ∃ f : G.Face,
      f.val={D.guardSite a,D.guardSite b,D.innerSite b} := by
  have hpos := D.fan_positive_of_support hinj
  obtain ⟨hnext,hfan⟩ := (DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord.guards_adjacent_four D.word) hI hpos a b hadj
  have hx : D.guardSite a=D.outerSite (D.word.fanPrefix b.val) := by
    change R.site (D.outerLabel ((DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord.guardIndex D.word) a))=_
    rw [(DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord.guardIndex_to_next_prefix D.word),←hnext]
    rfl
  have hy : D.guardSite b=D.outerSite (D.word.fanPrefix b.val+1) := by
    change D.outerSite (D.word.fanPrefix (b.val+1))=_
    rw [D.word.fanPrefix_step]
    change D.outerSite (D.word.fanPrefix b.val+D.word.fan b)=_
    rw [hfan]
  have hh : 0<D.word.fan b := hpos b
  refine ⟨hnext,(D.face (D.word.runIndex b 0 hh.le)).val,?_⟩
  rw [D.bbi_face b 0 hh,Nat.add_zero,←hx,←hy]

end SupportedCycle.NormalizedMixedWord.Reindexed

namespace SupportedCycle
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

theorem support_active_B13 (hB : G.boundary.count=13) (j : Fin S.cycle.length) :
    G.ActiveOwner (S.support j) :=
  G.thirteen_inner_incident_face_outer_active hB (S.supportFace j)
    ⟨S.cycle.vertex j,S.first_mem j,S.vertex_inner j⟩ (S.support j) (S.owner_mem j)

/-- The exact requested two-support geometry: one of the two orientations
of the original inner cycle identifies the ear endpoints, and the shared
middle inner site belongs to the same original BBI face. -/
theorem thirteen_ear_adjacent_supports (hB : G.boundary.count=13)
    (i : Fin G.boundary.count) (hear : G.IsEar i) :
    ∃ j : Fin S.cycle.length,∃ f : G.Face,
      ((S.support j=i ∧ S.support (finRotate S.cycle.length j)=G.next (G.next i)) ∨
        (S.support j=G.next (G.next i) ∧ S.support (finRotate S.cycle.length j)=i)) ∧
      G.boundary.owner (S.support j)∈f.val ∧
      G.boundary.owner (S.support (finRotate S.cycle.length j))∈f.val ∧
      S.cycle.vertex (finRotate S.cycle.length j)∈f.val := by
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := S.ear_endpoints_guards hB i hear
  have hactive : G.ActiveOwner i := hj ▸ S.support_active_B13 hB j
  let A := G.activeOuterRingThirteen hB i hactive
  let R := A.toRingDataThirteen hB
  let N := S.normalizedMixedWord R
  let D := N.atInnerPivot ⟨0,S.cycle.length_pos⟩
  obtain ⟨a,ha⟩ := D.biiSupportIndex_surjective j
  obtain ⟨b,hb⟩ := D.biiSupportIndex_surjective k
  have hsa := D.biiSupportIndex_spec a
  have hsb := D.biiSupportIndex_spec b
  rw [ha] at hsa
  rw [hb] at hsb
  have hga : D.guardSite a=G.boundary.owner i := by rw [hsa.2.1,hj]
  have hgb : D.guardSite b=G.boundary.owner (G.next (G.next i)) := by rw [hsb.2.1,hk]
  have hoa : A.outer (D.outerLabel ((DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord.guardIndex D.word) a))=i :=
    G.boundary.owner_injective hga
  have hob : A.outer (D.outerLabel ((DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord.guardIndex D.word) b))=G.next (G.next i) :=
    G.boundary.owner_injective hgb
  have hadj : finRotate R.count ((DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord.guardIndex D.word) a)=(DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord.guardIndex D.word) b := by
    apply D.outerLabel.injective
    apply A.outer_injective
    rw [D.outerLabel_forward]
    have hsucc := A.successor (show Fin A.count from D.outerLabel ((DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord.guardIndex D.word) a))
    calc
      _ = G.activeNext (A.outer (D.outerLabel ((DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord.guardIndex D.word) a))) := hsucc
      _ = _ := by rw [hoa,hob]; simp only [DiskCovering.N17.Lower.Classification.PreparedCover.activeNext,hear,ite_true]
  obtain ⟨hnext,f,hf⟩ := D.consecutive_guard_face (S.thirteen_length hB)
    (S.support_injective_B13 hB) a b hadj
  have hfj : G.boundary.owner (S.support j)∈f.val := by
    rw [hf,←hsa.2.1]
    exact Finset.mem_insert_self _ _
  have hfk : G.boundary.owner (S.support k)∈f.val := by
    rw [hf,←hsb.2.1]
    simp only [Finset.mem_insert,Finset.mem_singleton,true_or,or_true]
  have hfv : D.innerSite b∈f.val := by rw [hf]; simp
  have hjk : j≠k := by
    intro he
    have hp : i=G.next (G.next i) :=
      hj.symm.trans ((congrArg S.support he).trans hk)
    exact hear.1 (congrArg G.boundary.owner hp)
  have hpaira : s(D.innerSite a,D.innerSite b)=
      s(S.cycle.vertex j,S.cycle.vertex (finRotate S.cycle.length j)) := by
    simpa only [←hnext] using hsa.2.2
  have hpairb := hsb.2.2
  rcases Sym2.eq_iff.mp hpaira with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · rcases Sym2.eq_iff.mp hpairb with ⟨h₂,h₃⟩ | ⟨h₂,h₃⟩
    · have hkj : k=finRotate S.cycle.length j :=
        S.cycle.vertex_injective (h₂.symm.trans h₁)
      refine ⟨j,f,Or.inl ⟨hj,by simpa only [←hkj] using hk⟩,hfj,?_,?_⟩
      · simpa only [←hkj] using hfk
      · exact h₁ ▸ hfv
    · have he : j=k := (finRotate S.cycle.length).injective
        (S.cycle.vertex_injective (h₁.symm.trans h₂))
      exact False.elim (hjk he)
  · rcases Sym2.eq_iff.mp hpairb with ⟨h₂,h₃⟩ | ⟨h₂,h₃⟩
    · exact False.elim (hjk (S.cycle.vertex_injective (h₁.symm.trans h₂)))
    · have hjk' : j=finRotate S.cycle.length k :=
        S.cycle.vertex_injective (h₁.symm.trans h₂)
      refine ⟨k,f,Or.inr ⟨hk,by simpa only [←hjk'] using hj⟩,hfk,?_,?_⟩
      · simpa only [←hjk'] using hfj
      · exact h₂ ▸ hfv

theorem thirteen_no_ear (S : SupportedCycle G) (hB : G.boundary.count=13)
    (i : Fin G.boundary.count) : ¬G.IsEar i := by
  intro hear
  obtain ⟨j,f,hends,hb,hc,hv⟩ := S.thirteen_ear_adjacent_supports hB i hear
  exact S.two_guard_ear_impossible hB i hear j hends f hb hc hv

end SupportedCycle

namespace PreparedCover

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem thirteen_outer_edges_boundary (hB : G.boundary.count=13)
    (i j : Fin G.boundary.count)
    (hedge : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner j)) :
    G.BoundaryPair (G.boundary.owner i) (G.boundary.owner j) := by
  obtain ⟨S⟩ := G.supported_cycle_exists
  rcases G.thirteen_outer_edge_twoNear hB i j hedge with h | h | h
  · apply (G.boundaryPair_iff_neighbors hedge.1).mpr
    rcases h with h | h
    · have he : j=G.next i := Fin.ext h
      exact ⟨i,Or.inl ⟨rfl,congrArg G.boundary.owner he⟩⟩
    · have he : i=G.next j := Fin.ext h
      exact ⟨j,Or.inr ⟨rfl,congrArg G.boundary.owner he⟩⟩
  · have he : j=G.next (G.next i) := by
      apply Fin.ext
      simp only [PreparedCover.next,Fin.val_mk,hB] at h ⊢
      omega
    exact False.elim (S.thirteen_no_ear hB i (by simpa only [PreparedCover.IsEar, he] using hedge))
  · have he : i=G.next (G.next j) := by
      apply Fin.ext
      simp only [PreparedCover.next,Fin.val_mk,hB] at h ⊢
      omega
    exact False.elim (S.thirteen_no_ear hB j (by simpa only [PreparedCover.IsEar, he, voronoiDualGraph] using
      (voronoiDualGraph_symmetric G.centers hedge)))

end PreparedCover
end
end DiskCovering.N17.Lower.Classification
