module

public import DiskCovering.N26.Lower.Minimality.MarkedArcs

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.NineRings
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N26.Lower.Minimality.AttachmentGraph DiskCovering.N26.Lower.Minimality.FullRim DiskCovering.N26.Lower.Minimality.EightOrder B15.Macro.Residual.B15Macro
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=15)

def word (b : Fin A.rim.size) := supportWord A (DiskCovering.N26.Lower.Minimality.EightSteps.step D A hb) b

theorem length (b : Fin A.rim.size) : (word D A hb b).length=A.rim.size := by
  simp [word,supportWord]

theorem sum (hR : R≤workingUpper) (hm : D.m=26) (b : Fin A.rim.size) : (word D A hb b).sum=15 := by
  change (List.ofFn (fun i : Fin A.rim.size => DiskCovering.N26.Lower.Minimality.EightSteps.step D A hb (sector A b i.val))).sum=15
  rw [List.sum_ofFn]
  exact ((Equiv.ofBijective (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.rotateAt b) (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.rotateAt_bijective b)).sum_comp _).trans
    (DiskCovering.N26.Lower.Minimality.MarkedArcs.wind_all D A hb hR hm)

/-- An original labelled realization of the entire nine-shell macro ring,
allowing same-owner steps, an outside leaf and a two-step original ear. -/
theorem realization (hsize : A.rim.size≤10) (b : Fin A.rim.size) (z : Fin D.m) :
    ∃ T : Realization D ⟨word D A hb b,0,[]⟩,
      T.label=labels D A hb (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim b)) b z := by
  apply labelled_ring_at D A hsize hb _ (length D A hb b) b _ z
  intro n hn
  exact B15.Macro.Residual.B15Macro.support_address D A (DiskCovering.N26.Lower.Minimality.EightSteps.step D A hb) (DiskCovering.N26.Lower.Minimality.EightSteps.owner_transport D A hb) b n hn.le

theorem excludes (hsize : A.rim.size≤10) (b : Fin A.rim.size)
    (hit : (⟨word D A hb b,0,[]⟩ : Pattern)∈refuted) (hR : R≤workingUpper) : False := by
  obtain ⟨T,_⟩ := realization D A hb hsize b A.root.val
  exact refuted_sound T hit hR

include hb in
/-- At nine shell sites, the only possible nonfull block has ten original
sites and a unique exterior nonowner. It has exactly one more deep site
in the full case than in the case with an exterior nonowner. -/
theorem block_cases (hm : D.m=26) (h9 : A.rim.size=9) :
    (originalBlock A.root=interiorSites D.center ∧ (deepSites D.center).card=2) ∨
    ∃ x : Fin D.m, extra A.root={x} ∧ (originalBlock A.root).card=10 ∧
      x∈shellSites D.center ∧ (deepSites D.center).card=1 ∧
      (neighbors D.center x ∩ originalBlock A.root).card≤1 := by
  have total := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  have I : (interiorSites D.center).card=11 := by
    change D.B+(interiorSites D.center).card=D.m at total
    omega
  have shsub : shellSites D.center⊆interiorSites D.center := Finset.filter_subset _ _
  have sub := originalBlock_subset A.root
  have le := Finset.card_le_card sub
  have diff := Finset.card_sdiff_add_card_eq_card sub
  have deepIn (x : Fin D.m) (hx : x∈extra A.root) : x∈shellSites D.center := by
    obtain ⟨xI,xQ⟩ := Finset.mem_sdiff.mp hx
    by_contra no
    exact xQ (A.deep (Finset.mem_sdiff.mpr ⟨xI,no⟩))
  have split : (shellSites D.center).card+(deepSites D.center).card=11 :=
    (shell_card_add_deep_card D.center).trans I
  have size := A.rim.size_eq_shell_card
  by_cases full : originalBlock A.root=interiorSites D.center
  · left
    have same : originalBlock A.root ∩ shellSites D.center=shellSites D.center := by
      rw [full,Finset.inter_eq_right.mpr shsub]
    have shells := size.trans (congrArg Finset.card same)
    exact ⟨full,by omega⟩
  · right
    have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,full⟩)
    have lower := A.root_off_rim
    have Q : (originalBlock A.root).card=10 := by omega
    have E : (extra A.root).card=1 := by change (interiorSites D.center \ originalBlock A.root).card=1; omega
    obtain ⟨x,ex⟩ := Finset.card_eq_one.mp E
    have xx : x∈extra A.root := by rw [ex]; simp
    have xs := deepIn x xx
    have xq := (Finset.mem_sdiff.mp xx).2
    have decomp : shellSites D.center=insert x (originalBlock A.root ∩ shellSites D.center) := by
      ext v
      constructor
      · intro vs
        by_cases vq : v∈originalBlock A.root
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨vq,vs⟩)
        · have ve : v∈extra A.root := Finset.mem_sdiff.mpr ⟨shsub vs,vq⟩
          rw [ex,Finset.mem_singleton] at ve
          exact Finset.mem_insert.mpr (Or.inl ve)
      · rintro hv
        rcases Finset.mem_insert.mp hv with rfl|v
        · exact xs
        · exact (Finset.mem_inter.mp v).2
    have ds : (shellSites D.center).card=10 := by
      rw [decomp,Finset.card_insert_of_notMem (fun mem => xq (Finset.mem_inter.mp mem).1),←size,h9]
    exact ⟨x,ex,Q,xs,by omega,one_block_neighbor A.root xx⟩

end
end DiskCovering.N26.Lower.Minimality.NineRings
