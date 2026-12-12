module

public import DiskCovering.N30.Lower.B18.Planar.Shape
public import DiskCovering.N30.Lower.B18.Planar.Run
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore

open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open B15.PositiveCells.ShellFan
open scoped Classical

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (two : (deepSites M.diagram.center).card=2) (order : Equiv.Perm (Fin 2))

/-- The numerical positions 10 and 11 denote the two actual deep sites in
one of their two orders, independently of the price or its source file. -/
def orderedDeep (v : ℕ) : Fin M.diagram.m :=
  (deepSites M.diagram.center).orderEmbOfFin two (order (Fin.ofNat 2 v))

def named (v : ℕ) : Fin M.diagram.m :=
  if v<10 then P.vertex (shellAt M P v) else orderedDeep M two order (v-10)

theorem named_shell {v : ℕ} (hv : v<10) :
    named M P two order v=P.vertex (shellAt M P v) := by simp [named,hv]

theorem named_deep {v : ℕ} (hv : 10≤v) :
    named M P two order v=orderedDeep M two order (v-10) := by simp [named,Nat.not_lt.mpr hv]

theorem named_injective (hk : P.size=10) :
    Set.InjOn (named M P two order) (↑(Finset.range 12) : Set ℕ) := by
  intro x hx y hy eqn
  have bx : x<12 := Finset.mem_range.mp hx
  have by' : y<12 := Finset.mem_range.mp hy
  have low (v : ℕ) : orderedDeep M two order v ∈ deepSites M.diagram.center :=
    Finset.orderEmbOfFin_mem _ _ _
  have high (v : ℕ) : P.vertex (shellAt M P v) ∈ shellSites M.diagram.center :=
    (Finset.mem_inter.mp (P.vertex_mem _)).2
  by_cases sx : x<10 <;> by_cases sy : y<10
  · rw [named_shell M P two order sx,named_shell M P two order sy] at eqn
    have eq := congrArg Fin.val (P.vertex.injective eqn)
    simpa only [shellAt,hk,Nat.mod_eq_of_lt sx,Nat.mod_eq_of_lt sy] using eq
  · rw [named_shell M P two order sx,named_deep M P two order (by omega)] at eqn
    exact ((Finset.mem_sdiff.mp (low (y-10))).2 (eqn ▸ high x)).elim
  · rw [named_deep M P two order (by omega),named_shell M P two order sy] at eqn
    exact ((Finset.mem_sdiff.mp (low (x-10))).2 (eqn.symm ▸ high y)).elim
  · rw [named_deep M P two order (by omega),named_deep M P two order (by omega)] at eqn
    have same := order.injective (((deepSites M.diagram.center).orderEmbOfFin two).injective eqn)
    have nm := congrArg Fin.val same
    change (x-10)%2=(y-10)%2 at nm
    omega

def originalTriples :=
  ((Finset.range 12).powersetCard 3).filter fun t =>
    t.image (named M P two order) ∈ DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)

/-- Every central face is named, so the finite comparison recovers the entire
original subcomplex, even if the supplied order interchanges the two deep sites. -/
theorem original_image (hk : P.size=10) (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (full : originalBlock M.root=interiorSites M.diagram.center) :
    (originalTriples M P two order).image (Finset.image (named M P two order)) =
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) := by
  let v := named M P two order
  have inj := named_injective M P two order hk
  have sites : (Finset.range 12).image v=originalBlock M.root := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      by_cases small : j<10
      · dsimp only [v]; rw [named_shell M P two order small]; exact (Finset.mem_inter.mp (P.vertex_mem _)).1
      · rw [full]
        apply Finset.sdiff_subset (t:=shellSites M.diagram.center)
        change named M P two order j ∈ deepSites M.diagram.center
        rw [named_deep M P two order (by omega)]
        exact Finset.orderEmbOfFin_mem _ _ _
    · rw [Finset.card_image_of_injOn inj,Finset.card_range,full]
      have all := owner_partition M.diagram
      omega
  ext f
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp h
    exact (Finset.mem_filter.mp ht).2
  · intro h
    obtain ⟨raw,inside⟩:=Finset.mem_filter.mp h
    let t:=(Finset.range 12).filter fun j => v j∈f
    have subset : t⊆Finset.range 12 := Finset.filter_subset _ _
    have eq : t.image v=f := by
      ext z
      constructor
      · intro hz
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp hj).2
      · intro hz
        obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp (sites.symm ▸ inside hz)
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,eq.symm ▸ hz⟩,eq⟩
    refine Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨subset,?_⟩,
      eq.symm ▸ h⟩,eq⟩
    rw [←Finset.card_image_of_injOn (inj.mono subset),eq]
    exact (show M.diagram.Face from ⟨f,raw⟩).card

theorem original_count (hk : P.size=10) (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (full : originalBlock M.root=interiorSites M.diagram.center) :
    (originalTriples M P two order).card=12 := by
  let H:=originalTriples M P two order
  have labels {s : Finset ℕ} (hs : s∈H) : s ⊆ Finset.range 12 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).1
  have inj : Set.InjOn (Finset.image (named M P two order)) (H : Set (Finset ℕ)) := by
    intro a ha b hb' eq
    exact (Finset.image_eq_image_iff_of_injOn (named_injective M P two order hk)
      (labels ha) (labels hb')).mp eq
  change H.card=12
  rw [←Finset.card_image_of_injOn inj,show H.image (Finset.image (named M P two order))=_ from
    original_image M P two order hk hm hb full]
  have sites:=owner_partition M.diagram
  rw [←full] at sites
  have counts := (Classification.PhysicalRim.original_counts M.diagram M.root M.deep
    (fun _ h=>by rw [full];exact (Finset.mem_sdiff.mp h).1) (by omega) P).1
  omega

/-- The twelve genuine original faces now have fixed finite positions, in either ordering
of the two deep sites. Each labelled triple and each original face occurs exactly once. -/
def numbering (hk : P.size=10) (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (full : originalBlock M.root=interiorSites M.diagram.center) :
    Fin 12 ≃ ↥(originalTriples M P two order) :=
  (Finset.equivFinOfCardEq (original_count M P two order hk hm hb full)).symm

theorem physical_row (s : ↥(originalTriples M P two order)) :
    s.val.card=3 ∧ s.val ⊆ Finset.range 12 ∧
      ∃ f : M.diagram.Face, f.val = s.val.image (named M P two order) := by
  obtain ⟨allowed, inside⟩ := Finset.mem_filter.mp s.property
  obtain ⟨small, three⟩ := Finset.mem_powersetCard.mp allowed
  exact ⟨three,small,⟨⟨_,(Finset.mem_filter.mp inside).1⟩,rfl⟩⟩

theorem unique_row (hk : P.size=10) (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (full : originalBlock M.root=interiorSites M.diagram.center)
    (s : ↥(originalTriples M P two order)) :
    ∃! i : Fin 12, numbering M P two order hk hm hb full i = s :=
  by
  let e := numbering M P two order hk hm hb full
  refine ⟨e.symm s, e.apply_symm_apply s, ?_⟩
  intro i hi
  exact e.injective (hi.trans (e.apply_symm_apply s).symm)

def consecutive (a b : ℕ) := a<10 ∧ b<10 ∧ ((a+1)%10=b ∨ (b+1)%10=a)

instance (a b : ℕ) : Decidable (consecutive a b) := by unfold consecutive; infer_instance

theorem rim_bond (hk : P.size=10) {a b : ℕ} (ne : a≠b) (e : consecutive a b) :
    VoronoiAdjacent M.diagram.center (named M P two order a) (named M P two order b) := by
  rcases e with ⟨ha,hb,next⟩
  have step (i j : ℕ) (ine : i≠j) (hi : i<10) (hj : j<10) (h : (i+1)%10=j) :
      VoronoiAdjacent M.diagram.center (named M P two order i) (named M P two order j) := by
    let s:=shellAt M P i
    have forward : finRotate P.size s=shellAt M P j := by
      apply Fin.ext
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      simp [s,shellAt,hk,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,h]
    have one : P.vertex s∈(P.insideFace s).val ∧ P.vertex (finRotate P.size s)∈(P.insideFace s).val := by
      obtain ⟨_,_,a,b,_⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners M.diagram.normalizedCover _ (P.inside_edge s)
      exact ⟨a,b⟩
    have distinct : named M P two order i≠named M P two order j := fun eq=>ine (named_injective M P two order hk
      (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) eq)
    apply Classification.ShortCaps.original_pair M.diagram (f:=P.insideFace s) distinct
    · simpa only [named_shell M P two order hi] using one.1
    · simpa only [forward,named_shell M P two order hj] using one.2
  rcases next with yes|yes
  · exact step a b ne ha hb yes
  · exact (step b a ne.symm hb ha yes).symm

/-- Pairwise original adjacencies decide all twelve central faces. This tests the actual
cyclic shell marking and stays valid for both labelings of the two deep sites. -/
theorem clique_faces (hk : P.size=10) (full : originalBlock M.root=interiorSites M.diagram.center) :
    originalTriples M P two order = ((Finset.range 12).powersetCard 3).filter
      (fun t => ∀ a ∈ t, ∀ b ∈ t, a ≠ b →
        VoronoiAdjacent M.diagram.center (named M P two order a) (named M P two order b)) := by
  let v := named M P two order
  have inBlock (a : Nat) : v a ∈ originalBlock M.root := by
    by_cases shell : a<10
    · dsimp only [v]; rw [named_shell M P two order shell]; exact (Finset.mem_inter.mp (P.vertex_mem _)).1
    · rw [full]
      change named M P two order a ∈ interiorSites M.diagram.center
      rw [named_deep M P two order (by omega)]
      exact (Finset.mem_sdiff.mp (show orderedDeep M two order (a-10) ∈ deepSites M.diagram.center from
        Finset.orderEmbOfFin_mem _ _ _)).1
  ext t
  simp only [originalTriples, Finset.mem_filter]
  constructor
  · rintro ⟨allowed, inner⟩
    refine ⟨allowed, ?_⟩
    intro a ha b hb ne
    obtain ⟨small,_⟩ := Finset.mem_powersetCard.mp allowed
    let f : M.diagram.Face := ⟨t.image v,(Finset.mem_filter.mp inner).1⟩
    have different : v a ≠ v b := fun h => ne (named_injective M P two order hk (small ha) (small hb) h)
    exact Classification.ShortCaps.original_pair M.diagram (f:=f) different
      (Finset.mem_image_of_mem v ha) (Finset.mem_image_of_mem v hb)
  · rintro ⟨allowed, adj⟩
    refine ⟨allowed,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · obtain ⟨a,b,c,ab,ac,bc,shape⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp allowed).2
      have aa : a∈t := by rw [shape]; simp
      have bb : b∈t := by rw [shape]; simp
      have cc : c∈t := by rw [shape]; simp
      have face := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces M.diagram.normalizedCover
        M.diagram.prepared.private_points (adj a aa b bb ab) (adj b bb c cc bc) (adj c cc a aa ac.symm)
      simpa only [shape,Finset.image_insert,Finset.image_singleton] using face
    · intro z hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
      exact inBlock a

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore
