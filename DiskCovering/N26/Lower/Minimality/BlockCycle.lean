module

public import DiskCovering.N26.Lower.Minimality.RimChart
public import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.BlockCycle
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Relation Combinatorics.RootBlock
open scoped Classical
noncomputable section

private theorem walk {V : Type*} {k : ℕ} (r : V → V → Prop) (v : Fin k → V)
    (edge : ∀ i,r (v i) (v (finRotate k i))) (s : Fin k) (t : ℕ) :
    ReflTransGen r (v s) (v ((finRotate k)^[t] s)) := by
  induction t with
  | zero => exact .refl
  | succ t ih => rw [Function.iterate_succ_apply']; exact ih.tail (edge _)

theorem connected {V : Type*} {k : ℕ} (r : V → V → Prop) (v : Fin k → V)
    (edge : ∀ i,r (v i) (v (finRotate k i))) (s t : Fin k) : ReflTransGen r (v s) (v t) := by
  obtain ⟨a,ha⟩ := (rotateAt_bijective s).surjective t
  rw [←ha]
  exact walk r v edge s a.val

/-- A simple cyclic list of actual edges can bypass any one deleted original
site, including a site outside that list. -/
theorem deleted_connected {V : Type*} {k : ℕ} (r : V → V → Prop)
    (sym : ∀ x y,r x y → r y x) (v : Fin k → V) (inject : Function.Injective v)
    (edge : ∀ i,r (v i) (v (finRotate k i))) (s : V) (a b : Fin k) (ha : v a≠s) (hb : v b≠s) :
    Avoid r s (v a) (v b) := by
  by_cases hs : ∃ i,v i=s
  · obtain ⟨c,rfl⟩ := hs
    have hk : 0<k := Nat.zero_lt_of_lt c.isLt
    let next := finRotate k c
    have diff (t : ℕ) (pos : 0<t) (lt : t<k) : v ((finRotate k)^[t] c)≠v c := by
      intro he
      have eq : rotateAt c (⟨t,lt⟩ : Fin k)=rotateAt c (⟨0,hk⟩ : Fin k) := inject he
      have hv := congrArg Fin.val ((rotateAt_bijective c).injective eq)
      change t=0 at hv
      omega
    have path (t : ℕ) : t+1<k →
        Avoid r (v c) (v next) (v ((finRotate k)^[t+1] c)) := by
      induction t with
      | zero =>
        intro ht
        exact avoid_refl r (diff 1 (by decide) ht)
      | succ t ih =>
        intro ht
        have h := ih (by omega)
        have hn := diff (t+1+1) (by omega) ht
        rw [Function.iterate_succ_apply' (finRotate k) (t+1)] at hn ⊢
        exact h.tail r hn (edge _)
    have access (i : Fin k) (hi : v i≠v c) : Avoid r (v c) (v next) (v i) := by
      obtain ⟨t,eq⟩ := (rotateAt_bijective c).surjective i
      have hn : t.val≠0 := by
        intro hzero
        have := eq
        rw [rotateAt,hzero,Function.iterate_zero_apply] at this
        exact hi (congrArg v this.symm)
      obtain ⟨j,hj⟩ : ∃ j,t.val=j+1 := ⟨t.val-1,by omega⟩
      have reach := path j (by have := t.isLt; omega)
      rw [←hj] at reach
      exact eq ▸ reach
    exact ((access a ha).symm r sym).trans r (access b hb)
  · have miss (i : Fin k) : v i≠s := fun e => hs ⟨i,e⟩
    exact ⟨ha,hb,connected (edgeWithout r s) v (fun i => ⟨miss _,miss _,edge i⟩) a b⟩

/-- Two distinct original sites common to a simple cycle and the root block
force every vertex of that cycle into the same root block. -/
theorem absorbed {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (r : V → V → Prop) (sym : ∀ x y,r x y → r y x) (root : V) (v : Fin k → V)
    (inject : Function.Injective v) (edge : ∀ i,r (v i) (v (finRotate k i)))
    (touch : ∀ s : V,∃ j,v j∈block r root ∧ v j≠s) (i : Fin k) : v i∈block r root := by
  apply (mem_block r).mpr
  constructor
  · obtain ⟨j,h,_⟩ := touch root
    exact ((mem_block r).mp h).1.trans (connected r v edge j i)
  · intro s hr hi
    obtain ⟨j,h,hj⟩ := touch s
    exact (((mem_block r).mp h).2 s hr hj.symm).trans r (deleted_connected r sym v inject edge s j i hj hi.symm)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Classification.ActualCentral
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

theorem actual_subset_mid {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hR : R≤workingUpper)
    (hm : D.m=26) (hb : D.B=14 ∨ D.B=15 ∨ D.B=16 ∨ D.B=17) (A : Frame D.center D.rho D.boundary)
    (X : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (DiskCovering.N26.Lower.Classification.atCap D hR))) (i : Fin X.cycle.length) :
    X.cycle.vertex i ∈ originalBlock A.root := by
  let V := InteriorVertex D.center
  let v := fun j : Fin X.cycle.length => (⟨X.cycle.vertex j,mem_interiorSites.mpr (X.vertex_is_interior j)⟩ : V)
  let Q := originalBlock A.root
  let G := Finset.univ.image X.cycle.vertex
  have hi : (interiorSites D.center).card≤12 := by
    have hh := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
    change D.B+(interiorSites D.center).card=D.m at hh
    omega
  have hc : G.card=X.cycle.length := by
    simp only [G,Finset.card_image_of_injective _ X.cycle.vertex_injective,Finset.card_univ,Fintype.card_fin]
  have group := DiskCovering.N26.Lower.Classification.shell_cases X hm
  have ct : 8≤X.cycle.length := by
    rcases hb with h|h|h|h
    · have := (group.1 h).1; omega
    · exact (group.2.1 h).1
    · exact (group.2.2.1 h).1
    · rw [(group.2.2.2 h).1]
  have gu : Q∪G⊆interiorSites D.center := by
    apply Finset.union_subset (originalBlock_subset A.root)
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact (v j).property
  have u := Finset.card_le_card gu
  have s := Finset.card_union_add_card_inter Q G
  have nq : 9≤Q.card := A.nine
  have common : 5≤(Q∩G).card := by omega
  have edge (j : Fin X.cycle.length) : adj D.center (v j) (v (finRotate X.cycle.length j)) := by
    let F := X.support j
    have x : X.cycle.vertex j∈F.outside.val := by rw [F.outside_eq]; simp
    have y : X.cycle.vertex (finRotate X.cycle.length j)∈F.outside.val := by rw [F.outside_eq]; simp
    have ne := (DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by omega : 2≤X.cycle.length) j).symm
    exact ⟨X.cycle.vertex_injective.ne ne,F.outside.witness,
      F.outside.witness_mem D.normalizedCover.no_three_collinear _ x,
      F.outside.witness_mem D.normalizedCover.no_three_collinear _ y⟩
  have touch (s : V) : ∃ j,v j∈block (adj D.center) A.root ∧ v j≠s := by
    have witness : ∃ x∈Q∩G,x≠s.val := by
      by_contra! none
      have sub : Q∩G⊆{s.val} := fun x hx => Finset.mem_singleton.mpr (none _ hx)
      have hh := Finset.card_le_card sub
      simp only [Finset.card_singleton] at hh
      omega
    obtain ⟨x,hx,ne⟩ := witness
    obtain ⟨inQ,inG⟩ := Finset.mem_inter.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp inG
    exact ⟨j,(mem_originalBlock A.root (v j)).mp inQ,fun h => ne (congrArg Subtype.val h)⟩
  exact (mem_originalBlock A.root (v i)).mpr
    (absorbed (adj D.center) (adj_symm D.center) A.root v
      (fun _ _ h => X.cycle.vertex_injective (congrArg Subtype.val h)) edge touch i)

theorem actual_subset {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hR : R≤workingUpper)
    (hm : D.m=26) (hb : D.B=14) (A : Frame D.center D.rho D.boundary)
    (X : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (DiskCovering.N26.Lower.Classification.atCap D hR))) (i : Fin X.cycle.length) :
    X.cycle.vertex i ∈ originalBlock A.root := actual_subset_mid D hR hm (Or.inl hb) A X i

/-- Exact cardinality alternatives for a nonfull root block. Each vertex
outside the root block is an original shell vertex. -/
theorem attachment_counts {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hR : R≤workingUpper)
    (hm : D.m=26) (hb : D.B=14) (A : Frame D.center D.rho D.boundary)
    (notfull : originalBlock A.root≠interiorSites D.center) :
    let E := interiorSites D.center \ originalBlock A.root
    E⊆shellSites D.center ∧
    ((A.rim.size=9 ∧ E.card=1) ∨ (A.rim.size=9 ∧ E.card=2) ∨ (A.rim.size=10 ∧ E.card=1)) := by
  let E := interiorSites D.center \ originalBlock A.root
  have hi : (interiorSites D.center).card=12 := by
    have t := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
    change D.B+(interiorSites D.center).card=D.m at t
    omega
  have proper := Finset.ssubset_iff_subset_ne.mpr ⟨originalBlock_subset A.root,notfull⟩
  have strict := Finset.card_lt_card proper
  have cE : E.card=(interiorSites D.center).card-(originalBlock A.root).card :=
    Finset.card_sdiff_of_subset (originalBlock_subset A.root)
  have sub : E⊆shellSites D.center := by
    intro x hx
    obtain ⟨inI,outQ⟩ := Finset.mem_sdiff.mp hx
    by_contra outS
    exact outQ (A.deep (Finset.mem_sdiff.mpr ⟨inI,outS⟩))
  obtain ⟨X⟩ := DiskCovering.N26.Lower.Classification.original_cycle D hR
  have bounds := (DiskCovering.N26.Lower.Classification.shell_cases X hm).1 hb
  have small : Finset.univ.image X.cycle.vertex ⊆ originalBlock A.root ∩ shellSites D.center := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_inter.mpr ⟨actual_subset D hR hm hb A X j,DiskCovering.N26.Lower.Classification.cycle_shell _ X j⟩
  have le := Finset.card_le_card small
  rw [Finset.card_image_of_injective _ X.cycle.vertex_injective,Finset.card_univ,Fintype.card_fin,
    ←A.rim.size_eq_shell_card] at le
  have lt := A.root_off_rim
  have pos : 0<E.card := by rw [cE]; omega
  have total : E.card+(originalBlock A.root).card=12 := by omega
  have rim : A.rim.size=9 ∨ A.rim.size=10 := by omega
  refine ⟨sub,?_⟩
  rcases rim with nine|ten
  · rcases (show E.card=1 ∨ E.card=2 by omega) with one|two
    · exact Or.inl ⟨nine,one⟩
    · exact Or.inr (Or.inl ⟨nine,two⟩)
  · have one : E.card=1 := by omega
    exact Or.inr (Or.inr ⟨ten,one⟩)

end
end DiskCovering.N26.Lower.Minimality.BlockCycle
