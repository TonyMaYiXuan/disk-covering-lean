module

public import DiskCovering.N28.Lower.Minimality.CentralFlat15
public import DiskCovering.N28.Lower.Minimality.Flat15
public import DiskCovering.N28.Lower.Classification.OwnerReading
public import DiskCovering.N28.Lower.Classification.ActualCompetitor
meta import DiskCovering.N28.Lower.Minimality.CentralFlat15
meta import DiskCovering.N28.Lower.Minimality.Flat15
meta import DiskCovering.N28.Lower.Classification.OwnerReading
meta import DiskCovering.N28.Lower.Classification.ActualCompetitor

@[expose] public section

/-! Recover the single 27-site lattice diagram using the original oriented
annulus and an exact edge count. -/
namespace DiskCovering.N28.Lower.Minimality.FlatChart15
open Geometry.Basic (length unitDisk_iff)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)

open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B16.CentralRuns
open scoped Classical
noncomputable section

private abbrev Role := Fin 15 ⊕ (Fin 9 ⊕ Fin 3)

private def grid : Role → Fin 27 :=
  Sum.elim (fun i => DiskCovering.N28.Lower.Minimality.Flat15.rim (i+1)) (Sum.elim ![22,25,26,24,21,17,16,15,18] ![23,20,19])

private theorem grid_bij : Function.Bijective grid := by
  change (∀ ⦃a b : Role⦄, grid a=grid b → a=b) ∧ ∀ y,∃ a,grid a=y
  native_decide

private def start : Fin 9 → Fin 15 := ![0,1,3,5,6,8,10,11,13]
private theorem start_step : ∀ i : Fin 9, start (i+1)=start i+Fin.ofNat 15 (B16.CentralRuns.Run.minimal i) := by
  decide +kernel

private def slot (s : Fin 9) (a : Fin 15) : Prop :=
  ∃ k : Fin 3, k.val ≤ B16.CentralRuns.Run.minimal s ∧ start s + Fin.ofNat 15 k.val = a

private instance (s a) : Decidable (slot s a) := by unfold slot; infer_instance

private def joined : Role → Role → Prop
  | .inl a, .inl b => b=a+1
  | .inr (.inl s), .inl a => slot s a
  | .inr (.inl s), .inr (.inl t) => t=s+1
  | .inr (.inr k), .inr (.inl s) => s∈ends k
  | .inr (.inr k), .inr (.inr j) => k<j
  | _, _ => False

private instance (a b : Role) : Decidable (joined a b) := by
  rcases a with a|(a|a) <;> rcases b with b|(b|b) <;> unfold joined <;> infer_instance

private def known : Finset (Finset (Fin 27)) :=
  (Finset.univ : Finset Role).biUnion fun a =>
    (Finset.univ.filter (joined a)).image fun b => {grid a,grid b}

private theorem known_card : known.card=63 := by native_decide

private theorem known_unit : ∀ x y : Fin 27, {x,y} ∈ known → Flat15.Source.unitEdge x y := by
  native_decide

variable {d : Fin 27 → Point} {r : ℝ} {C : BoundaryCycle d} {A : Frame d r C}

private def physical (R : Run A) (T : Fin 15 ≃ Fin C.count) : Role → Fin 27 :=
  Sum.elim (fun i => C.owner (T i)) (Sum.elim (A.rim.vertex ∘ R.read) R.deep)

private theorem physical_bij (R : Run A) (T : Fin 15 ≃ Fin C.count) :
    Function.Bijective (physical R T) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  have hS (a : Fin 9) := Finset.mem_inter.mp (A.rim.vertex_mem (R.read a))
  have hD (a : Fin 3) := Finset.mem_sdiff.mp (R.deep_mem a)
  have owner_shell (i : Fin 15) (s : Fin 9) : C.owner (T i) ≠ A.rim.vertex (R.read s) :=
    fun h => mem_interiorSites.mp (originalBlock_subset A.root (hS s).1) (h ▸ C.owner_boundary _)
  have owner_deep (i : Fin 15) (s : Fin 3) : C.owner (T i) ≠ R.deep s :=
    fun h => mem_interiorSites.mp (hD s).1 (h ▸ C.owner_boundary _)
  have shell_deep (s : Fin 9) (k : Fin 3) : A.rim.vertex (R.read s) ≠ R.deep k :=
    fun h => (hD k).2 (h ▸ (hS s).2)
  rintro (a|(a|a)) (b|(b|b)) h
  all_goals change _ = _ at h
  all_goals first
    | exact (owner_shell _ _ h).elim
    | exact (owner_shell _ _ h.symm).elim
    | exact (owner_deep _ _ h).elim
    | exact (owner_deep _ _ h.symm).elim
    | exact (shell_deep _ _ h).elim
    | exact (shell_deep _ _ h.symm).elim
    | exact congrArg Sum.inl (T.injective (C.owner_injective h))
    | exact congrArg (fun i : Fin 9 => Sum.inr (Sum.inl i)) (R.read.injective (A.rim.vertex.injective h))
    | exact congrArg (fun i : Fin 3 => Sum.inr (Sum.inr i)) (R.deep.injective h)

private theorem edge_of_face (h : NormalizedCover d r) (f : VoronoiFace d)
    {a b : Fin 27} (ha : a ∈ f.val) (hb : b ∈ f.val) (hne : a ≠ b) : VoronoiAdjacent d a b :=
  ⟨hne,f.witness,f.witness_mem h.no_three_collinear a ha,f.witness_mem h.no_three_collinear b hb⟩

private theorem candidate_edge_count (A : Frame d r C) (h15 : C.count=15) :
    (voronoiEdges d).card = 63 := by
  have hn := A.diagram.normalized
  have he := voronoi_dual_euler d (fun i => (unitDisk_iff _).mpr (by
    nlinarith only [hn.radial_wall i,sq_nonneg r])) hn.no_four_cocircular
  have hf := Geometry.Radial.BoundaryFaceOrientation.face_count C hn A.diagram.radius_lt_half
  omega

/-- The 63 edges of the labeled lattice are realized on the actual diagram.
Euler leaves no edge available for a different lattice adjacency. -/
theorem chart (A : Frame d r C) (h15 : C.count=15)
    (hp : PrivateWitnesses d r) (hd : ∀ z ∉ unitBoundaryCells d, 6 ≤ (neighbors d z).card) :
    Nonempty (DiskCovering.N28.Lower.Minimality.Flat15.LatticeChart C) := by
  obtain ⟨hfull,h9,h3,_⟩ := DiskCovering.N28.Lower.Minimality.CentralFlat15.routes A h15 hd
  let H := B16.K9.DeepCount.shape_of_degree A hp hd
  obtain ⟨R⟩ := exists_run A H h9 h3
  obtain ⟨ho,width⟩ := DiskCovering.N28.Lower.Minimality.CentralFlat15.annulus A h15 hp hd hfull h9 h3 R
  have rs (i : Fin 9) : R.read (i+1)=finRotate A.rim.size (R.read i) := by
    rw [R.next,finRotate_apply]
  have starts (i : Fin 9) : start (i+1)=start i+Fin.ofNat 15 (A.advance (R.read i)) := by
    rw [width]
    exact start_step i
  obtain ⟨T,_,_,tn,match_owner⟩ := A.read_advances h15 hfull ho R.read rs start starts
  let P := Equiv.ofBijective (physical R T) (physical_bij R T)
  let G := Equiv.ofBijective grid grid_bij
  let L := G.symm.trans P
  have label (a : Role) : L (grid a)=physical R T a := by
    change P (G.symm (G a))=_
    rw [G.symm_apply_apply]
    rfl
  have match_edge (a b : Role) (hab : joined a b) : VoronoiAdjacent d (physical R T a) (physical R T b) := by
    have hn := A.diagram.normalized
    rcases a with a|(a|a) <;> rcases b with b|(b|b)
    all_goals change joined _ _ at hab
    all_goals try contradiction
    · change b=a+1 at hab
      subst b
      change VoronoiAdjacent d (C.owner (T a)) (C.owner (T (a+1)))
      rw [tn]
      exact (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent C) (by omega) (T a)
    · obtain ⟨j,hj,rfl⟩ := hab
      let k : Fin (A.advance (R.read a)+1) := ⟨j.val,by rw [width]; omega⟩
      have hv : C.owner (T (start a+Fin.ofNat 15 j.val)) =
          (A.star (R.read a)).vertex (A.slot (R.read a) k) := by
        rw [← match_owner a k]
        exact A.ownerAt_eq hfull _ _
      let t : Fin ((A.star (R.read a)).length-1) := ⟨k.val,by
        have hlt : k.val < (A.star (R.read a)).length-3+1 := k.isLt
        have hlen := A.star_three (R.read a)
        omega⟩
      let f := (A.star (R.read a)).face t
      have hf := (A.star (R.read a)).face_vertices t
      apply edge_of_face hn f
      · change A.rim.vertex (R.read a) ∈ f.val
        rw [hf]
        simp
      · change C.owner (T (start a+Fin.ofNat 15 j.val)) ∈ f.val
        rw [hf,hv]
        simp [Classification.ActualCentral.Frame.slot,t]
      · exact (physical_bij R T).injective.ne (by simp)
    · change b=a+1 at hab
      subst b
      change VoronoiAdjacent d (A.rim.vertex (R.read a)) (A.rim.vertex (R.read (a+1)))
      let f := A.rim.insideFace (R.read a)
      have hf := R.inside a
      have hs : finRotate 9 a = a+1 := by rw [finRotate_apply]
      rw [hs] at hf
      exact edge_of_face hn f (by rw [hf]; simp) (by rw [hf]; simp)
        (by rw [rs]; exact A.rim.consecutive_ne hn _)
    · exact (R.adjacent_iff H h9 h3 b a).mpr hab
    · exact (H.deep_edges h9 h3).1 _ (R.deep_mem a) _ (R.deep_mem b) (R.deep.injective.ne (ne_of_lt hab))
  let relabel : Finset (Fin 27) ↪ Finset (Fin 27) :=
    ⟨Finset.map L.toEmbedding, Finset.map_injective _⟩
  have subset : known.map relabel ⊆ voronoiEdges d := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    simp only [relabel,Function.Embedding.coeFn_mk,Finset.map_insert,Finset.map_singleton,
      Equiv.toEmbedding_apply,label]
    exact (pair_mem_voronoiEdges_iff d _ _).mpr (match_edge a b (Finset.mem_filter.mp hb).2)
  have all_edges : known.map relabel = voronoiEdges d := by
    apply Finset.eq_of_subset_of_card_le subset
    rw [Finset.card_map,known_card,candidate_edge_count A h15]
  let shift := finCycle (-1 : Fin 15)
  let O := shift.trans T
  refine ⟨⟨L,O,?_,?_,?_⟩⟩
  · intro i
    let a := i+(-1 : Fin 15)
    have he : a+1=i := by dsimp [a]; abel_nf
    calc
      L (DiskCovering.N28.Lower.Minimality.Flat15.rim i) = L (grid (.inl a)) := by change L (DiskCovering.N28.Lower.Minimality.Flat15.rim i)=L (DiskCovering.N28.Lower.Minimality.Flat15.rim (a+1)); rw [he]
      _ = C.owner (O i) := label _
  · intro i
    change T (finRotate 15 i + -1) = C.next (T (i+-1))
    rw [←tn,finRotate_apply]
    congr 1
    abel
  · intro f x y hx hy hxy
    have he := (pair_mem_voronoiEdges_iff d _ _).mpr
      (edge_of_face A.diagram.normalized f hx hy (L.injective.ne hxy))
    have hm : relabel {x,y} ∈ known.map relabel := by
      rw [all_edges]
      simpa [relabel] using he
    exact known_unit x y ((Finset.mem_map' relabel).mp hm)

/-- The actual degree-six branch enters the single frozen lattice price. -/
theorem exclude {d : Fin 27 → Point} {r : ℝ} (A : DiskCovering.N28.Lower.Classification.ActualCompetitor d r)
    (hp : PrivateWitnesses d r) (h15 : A.diagram.cycle.count = 15)
    (hd : ∀ z ∉ unitBoundaryCells d, 6 ≤ (neighbors d z).card) : False := by
  obtain ⟨F⟩ := A.central (by decide) hp
  obtain ⟨L⟩ := chart F h15 hp hd
  exact DiskCovering.N28.Lower.Minimality.Flat15.exclude_chart A.diagram.normalized L

end
end DiskCovering.N28.Lower.Minimality.FlatChart15
