module

public import DiskCovering.N21.Lower.Classification.MixedAnnulusBase
meta import DiskCovering.N21.Lower.Classification.MixedAnnulusBase

@[expose] public section

/-! The active outer ring is extracted in the original increasing owner
order.  Every real BBI root joins consecutive vertices of this ring; its
short original block contains no third active owner. -/

namespace DiskCovering.N21.Lower.Classification

open Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace OuterCapGeometry

theorem block_mem_orderEmbedding {n m : ℕ} (e : Fin n ↪o Fin m)
    (i j k : Fin n) : e k∈block (e i) (e j) ↔ k∈block i j := by
  simp only [mem_block]
  change (if e i≤e j then e i≤e k ∧ e k≤e j else e i≤e k ∨ e k≤e j) ↔
    (if i≤j then i≤k ∧ k≤j else i≤k ∨ k≤j)
  simp only [e.le_iff_le]

theorem consecutive_of_no_middle {n : ℕ} (i j : Fin n) (hij : i≠j)
    (hmid : ∀ k∈block i j,k=i ∨ k=j) : j=finRotate n i := by
  have hval : i.val≠j.val := fun h=>hij (Fin.ext h)
  by_cases hijlt : i.val<j.val
  · have hstep : j.val=i.val+1 := by
      by_contra hn
      have hg : i.val+1<j.val := by omega
      let k : Fin n := ⟨i.val+1,hg.trans j.isLt⟩
      have hk : k∈block i j := by
        rw [mem_block]
        simp only [show i.val≤j.val from hijlt.le,ite_true]
        dsimp [k]
        omega
      rcases hmid k hk with he | he
      · have hh := congrArg Fin.val he
        dsimp [k] at hh
        omega
      · have hh := congrArg Fin.val he
        dsimp [k] at hh
        omega
    apply Fin.ext
    rw [finRotate_val,←hstep,Nat.mod_eq_of_lt j.isLt]
  · have hjilt : j.val < i.val := by omega
    have hlast : i.val+1=n := by
      by_contra hn
      have hg : i.val+1<n := by have := i.isLt; omega
      let k : Fin n := ⟨i.val+1,hg⟩
      have hk : k∈block i j := by
        rw [mem_block]
        simp only [show ¬i.val≤j.val by omega,ite_false]
        left
        dsimp [k]
        omega
      rcases hmid k hk with he | he
      · have hh := congrArg Fin.val he
        dsimp [k] at hh
        omega
      · have hh := congrArg Fin.val he
        dsimp [k] at hh
        omega
    have hzero : j.val=0 := by
      by_contra hn
      let k : Fin n := ⟨0,by have := i.isLt; omega⟩
      have hk : k∈block i j := by
        rw [mem_block]
        simp only [show ¬i.val≤j.val by omega,ite_false]
        right
        exact Nat.zero_le _
      rcases hmid k hk with he | he
      · have hh := congrArg Fin.val he
        dsimp [k] at hh
        omega
      · have hh := congrArg Fin.val he
        dsimp [k] at hh
        omega
    apply Fin.ext
    rw [finRotate_val,hlast,Nat.mod_self,hzero]

end OuterCapGeometry

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

def activeOrder : Fin D.activeCount ↪o Fin D.B :=
  D.activeOwners.orderEmbOfFin rfl

theorem activeOrder_mem (i : Fin D.activeCount) : D.activeOrder i∈D.activeOwners :=
  D.activeOwners.orderEmbOfFin_mem rfl i

theorem activeOrder_complete {o : Fin D.B} (ho : o∈D.activeOwners) :
    ∃ i : Fin D.activeCount,D.activeOrder i=o := by
  have hm : o∈Finset.univ.image D.activeOrder := by
    have he : Finset.univ.image D.activeOrder = D.activeOwners :=
      Finset.image_orderEmbOfFin_univ D.activeOwners (show D.activeOwners.card = D.activeCount from rfl)
    rw [he]
    exact ho
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
  exact ⟨i,hi⟩

def activeRank (o : Fin D.B) (ho : o∈D.activeOwners) : Fin D.activeCount :=
  Classical.choose (D.activeOrder_complete ho)

theorem activeOrder_rank (o : Fin D.B) (ho : o∈D.activeOwners) :
    D.activeOrder (D.activeRank o ho)=o := Classical.choose_spec (D.activeOrder_complete ho)

theorem activeRank_order (i : Fin D.activeCount) :
    D.activeRank (D.activeOrder i) (D.activeOrder_mem i)=i :=
  D.activeOrder.injective (D.activeOrder_rank _ _)

theorem active_block_consecutive {i j : Fin D.activeCount} (hij : i≠j)
    (hblock : D.outerBlock (D.activeOrder i) (D.activeOrder j)∩D.activeOwners=
      {D.activeOrder i,D.activeOrder j}) : j=finRotate D.activeCount i := by
  apply DiskCovering.N21.Lower.Classification.OuterCapGeometry.consecutive_of_no_middle i j hij
  intro k hk
  have hm : D.activeOrder k∈D.outerBlock (D.activeOrder i) (D.activeOrder j) :=
    (DiskCovering.N21.Lower.Classification.OuterCapGeometry.block_mem_orderEmbedding D.activeOrder i j k).mpr hk
  have hmem : D.activeOrder k∈({D.activeOrder i,D.activeOrder j} : Finset (Fin D.B)) := by
    rw [←hblock]
    exact Finset.mem_inter.mpr ⟨hm,D.activeOrder_mem k⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  exact hmem.elim (fun h => Or.inl (D.activeOrder.injective h))
    (fun h => Or.inr (D.activeOrder.injective h))

theorem root_cap_active_step (hB : D.B=13 ∨ D.B=14)
    {i j : Fin D.activeCount} (hij : i≠j)
    (E : D.RootCap (D.activeOrder i) (D.activeOrder j)) :
    j=finRotate D.activeCount i :=
  D.active_block_consecutive hij (E.active_block_endpoints hB
    (D.activeOrder_mem i) (D.activeOrder_mem j))

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

include C in
/-- Every actual BBI face is an edge of the same extracted active outer
ring.  Its inner label is unrestricted here; off-cycle inner labels have
already been excluded separately by `DeepSeparation`. -/
theorem bbi_active_ring_edge (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13 ∨ D.B=14) (f : D.Face) {u : Fin D.m}
    (_hu : u∈D.interiorSites) (_huf : u∈f.val)
    {i j : Fin D.activeCount} (hij : i≠j)
    (hi : D.boundary.owner (D.activeOrder i)∈f.val)
    (hj : D.boundary.owner (D.activeOrder j)∈f.val) :
    j=finRotate D.activeCount i ∨ i=finRotate D.activeCount j := by
  rcases C.actual_root_cap hR hB f (D.activeOrder.injective.ne hij) hi hj
    with hforward | hback
  · obtain ⟨E⟩ := hforward
    exact Or.inl (D.root_cap_active_step hB hij E)
  · obtain ⟨E⟩ := hback
    exact Or.inr (D.root_cap_active_step hB hij.symm E)

theorem bbi_inner_on_cycle (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) (f : D.Face)
    {u : Fin D.m} {o : Fin D.B}
    (hu : u∈D.interiorSites) (huf : u∈f.val) (hof : D.boundary.owner o∈f.val) :
    u∈C.vertices := by
  by_contra hoff
  have howner : D.boundary.owner o∈D.boundaryOwners := (D.owner_iff _).mpr ⟨o,rfl⟩
  have hne : u≠D.boundary.owner o :=
    fun he=>(Finset.mem_sdiff.mp hu).2 (he.symm ▸ howner)
  exact C.off_cycle_no_boundary_neighbor hR hB hu hoff howner
    ⟨hne,D.witness f,D.witness_nearest f huf,D.witness_nearest f hof⟩

end ActualAngularCycle

theorem b12_outer_pair_local (hR : R≤(upperRadius : ℝ)) (hB : D.B=12)
    (f : D.Face) {i j : Fin D.B} (hij : i≠j)
    (hi : D.boundary.owner i∈f.val) (hj : D.boundary.owner j∈f.val) :
    D.boundary.next i=j ∨ D.boundary.next j=i := by
  have hgate : ∀ (n : ℕ),n=12 → ∀ i j : Fin n,i≠j →
      (DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i j).card≤2 → j=finRotate n i := by
    intro n hn
    subst n
    native_decide
  rcases D.actual_outer_pair_short hR (by omega) f hij hi hj with hs | hs
  · have hh := hgate D.B hB i j hij (by change (D.outerBlock i j).card≤2;omega)
    exact Or.inl (by simpa only [D.next_eq_rotate] using hh.symm)
  · have hh := hgate D.B hB j i hij.symm (by change (D.outerBlock j i).card≤2;omega)
    exact Or.inr (by simpa only [D.next_eq_rotate] using hh.symm)

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

include C in
/-- The same physical active-ring statement includes the twelve-owner
branch.  In that branch the actual four-rod estimate leaves only an
original boundary edge, so there is no removed owner to account for. -/
theorem bbi_active_ring_edge_all (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) (f : D.Face) {u : Fin D.m}
    (hu : u∈D.interiorSites) (huf : u∈f.val)
    {i j : Fin D.activeCount} (hij : i≠j)
    (hi : D.boundary.owner (D.activeOrder i)∈f.val)
    (hj : D.boundary.owner (D.activeOrder j)∈f.val) :
    j=finRotate D.activeCount i ∨ i=finRotate D.activeCount j := by
  rcases hB with hB | hB
  · have hblock : ∀ a : Fin D.B,
        D.outerBlock a (D.boundary.next a)={a,D.boundary.next a} := by
      have hgate : ∀ n : ℕ,n=12 → ∀ a : Fin n,
          DiskCovering.N21.Lower.Classification.OuterCapGeometry.block a (finRotate n a)={a,finRotate n a} := by
        intro n hn
        subst n
        native_decide
      intro a
      simpa only [outerBlock,D.next_eq_rotate] using hgate D.B hB a
    have hconsecutive {a b : Fin D.activeCount} (hab : a≠b)
        (he : D.boundary.next (D.activeOrder a)=D.activeOrder b) :
        b=finRotate D.activeCount a := by
      apply D.active_block_consecutive hab
      rw [←he,hblock]
      apply Finset.inter_eq_left.mpr
      intro o ho
      simp only [Finset.mem_insert,Finset.mem_singleton] at ho
      rcases ho with rfl | rfl
      · exact D.activeOrder_mem a
      · simpa only [he] using D.activeOrder_mem b
    rcases D.b12_outer_pair_local hR hB f (D.activeOrder.injective.ne hij) hi hj
      with he | he
    · exact Or.inl (hconsecutive hij he)
    · exact Or.inr (hconsecutive hij.symm he)
  · exact C.bbi_active_ring_edge hR hB f hu huf hij hi hj

end ActualAngularCycle

end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
