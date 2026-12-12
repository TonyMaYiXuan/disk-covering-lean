module

public import DiskCovering.N30.Lower.B18.Planar.ArcOrder

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Planar.Deep.B18Actual.DeepArcs
open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
local notation "Z" => deepSites M.diagram.center
variable {n : ℕ} [NeZero n] (hk : P.size=n)

def near (x : Fin M.diagram.m) := Finset.univ.filter (fun j : Fin n => VoronoiAdjacent M.diagram.center x (K10.B18Actual.TenCuts.site M P hk j))

omit [NeZero n] in
private theorem shell_not_deep (i : Fin n) : K10.B18Actual.TenCuts.site M P hk i∉Z :=
  fun h=>(Finset.mem_sdiff.mp h).2 (K10.B18Actual.TenCuts.site_mem M P hk i)

omit [NeZero n] in
theorem cover (x y : Fin M.diagram.m) :
    near M P hk x ∪ near M P hk y=DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.labels M P hk x y := by
  ext v
  simp [near,DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.labels,K10.B18Actual.TenDss.active,mem_neighbors,shell_not_deep]

omit [NeZero n] in
private theorem site_inj : Function.Injective (K10.B18Actual.TenCuts.site M P hk) :=
  fun _ _ h=>Fin.ext (congrArg (Fin.val : Fin P.size → ℕ) (P.vertex.injective h))

omit [NeZero n] in
theorem near_image (whole : originalBlock M.root=Q D) {x y : Fin M.diagram.m} (pair : Z={x,y}) :
    (near M P hk x).image (K10.B18Actual.TenCuts.site M P hk)=neighbors M.diagram.center x\Z := by
  ext v
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_sdiff.mpr ⟨mem_neighbors.mpr (Finset.mem_filter.mp hj).2,shell_not_deep M P hk j⟩
  · intro h
    obtain ⟨nearX,nd⟩ := Finset.mem_sdiff.mp h
    have active : v∈K10.B18Actual.TenDss.active M x y := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ nearX,nd⟩
    rw [←DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.active_image M P hk whole pair] at active
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp active
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ mem_neighbors.mp nearX⟩,eq⟩

omit [NeZero n] in
theorem source_count (whole : originalBlock M.root=Q D) {x y : Fin M.diagram.m} (pair : Z={x,y})
    (edge : VoronoiAdjacent M.diagram.center x y) : (near M P hk x).card+1=(neighbors M.diagram.center x).card := by
  have a := Finset.card_sdiff_add_card_inter (neighbors M.diagram.center x) Z
  rw [←near_image M P hk whole pair,Finset.card_image_of_injective _ (site_inj M P hk)] at a
  have meet : neighbors M.diagram.center x ∩ Z={y} := by
    ext v
    constructor
    · intro h
      obtain ⟨vx,d⟩ := Finset.mem_inter.mp h
      rw [pair,Finset.mem_insert,Finset.mem_singleton] at d
      rcases d with rfl|rfl
      · exact ((mem_neighbors.mp vx).1 rfl).elim
      · exact Finset.mem_singleton_self _
    · intro h
      have eq := Finset.mem_singleton.mp h
      exact eq.symm ▸ Finset.mem_inter.mpr ⟨mem_neighbors.mpr edge,by rw [pair];simp⟩
  simpa [meet] using a

omit [NeZero n] in
theorem ports (whole : originalBlock M.root=Q D) {x y : Fin M.diagram.m} (pair : Z={x,y})
    (edge : VoronoiAdjacent M.diagram.center x y) : (near M P hk x ∩ near M P hk y).card=2 := by
  have dx : x∈Z := by rw [pair];simp
  have both := K10.B18Actual.TenPorts.common_count M x y (Finset.mem_sdiff.mp dx).1 edge
  have eq : (near M P hk x ∩ near M P hk y).image (K10.B18Actual.TenCuts.site M P hk)=
      neighbors M.diagram.center x ∩ neighbors M.diagram.center y := by
    ext v
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (Finset.mem_filter.mp hx).2,
        mem_neighbors.mpr (Finset.mem_filter.mp hy).2⟩
    · intro h
      obtain ⟨hx,hy⟩ := Finset.mem_inter.mp h
      have out : v∉Z := by
        rw [pair,Finset.mem_insert,Finset.mem_singleton]
        exact not_or.mpr ⟨(mem_neighbors.mp hx).1.symm,(mem_neighbors.mp hy).1.symm⟩
      have on : v∈neighbors M.diagram.center x\Z := Finset.mem_sdiff.mpr ⟨hx,out⟩
      rw [←near_image M P hk whole pair] at on
      obtain ⟨i,ix,atV⟩ := Finset.mem_image.mp on
      exact Finset.mem_image.mpr ⟨i,Finset.mem_inter.mpr ⟨ix,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,atV.symm ▸ mem_neighbors.mp hy⟩⟩,atV⟩
  rw [←eq,Finset.card_image_of_injective _ (site_inj M P hk)] at both
  exact both

/-- In one of the two choices of starting common vertex, the original positive shell
direction encounters precisely the exclusive x support on the first arc and y support
on the second. This holds for 10-shell B18 and 11-shell B17 with the same finite test. -/
theorem original_fans (size : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (span : Classification.ShortCaps.MixedSpan D) (whole : originalBlock M.root=Q D)
    {x y : Fin M.diagram.m} (pair : Z={x,y}) (edge : VoronoiAdjacent M.diagram.center x y) :
    ∃ p q : Fin n,p≠q ∧ near M P hk x ∩ near M P hk y={p,q} ∧
      (∀ v∈DiskCovering.N30.Lower.B18.Planar.B18Actual.ArcOrder.arc (DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.labels M P hk x y) p q,v∈near M P hk x) ∧
      (∀ v∈DiskCovering.N30.Lower.B18.Planar.B18Actual.ArcOrder.arc (DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.labels M P hk x y) q p,v∈near M P hk y) := by
  let X := near M P hk x
  let Y := near M P hk y
  let A := DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.labels M P hk x y
  have mixed : (X∩Y).card=2 := ports M P hk whole pair edge
  obtain ⟨p,q,pq,ends⟩ := Finset.card_eq_two.mp mixed
  have co : X∪Y=A := cover M P hk x y
  have paint (s : Finset (Fin n)) (h : s∈DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.pairs A) : s⊆X ∨ s⊆Y := by
    obtain ⟨a,⟨deep,rods⟩,_⟩:= DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.edge_colour M P hk size hm hb span whole pair edge h
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at deep
    rcases deep with rfl|rfl
    · exact Or.inl (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,rods i hi⟩)
    · exact Or.inr (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,rods i hi⟩)
  have floor (s t : Fin M.diagram.m) (both : Z={s,t}) (st : VoronoiAdjacent M.diagram.center s t) : 3≤(near M P hk s).card := by
    have ds : s∈Z := by rw [both];simp
    have bound := interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points s
      (mem_interiorSites.mp (Finset.mem_sdiff.mp ds).1)
    have exactCount := source_count M P hk whole both st
    omega
  have cx : 3≤X.card := floor x y pair edge
  have cy : 3≤Y.card := floor y x (pair.trans (Finset.pair_comm x y)) edge.symm
  have diffX := Finset.card_sdiff_add_card_inter X Y
  have diffY := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm Y X] at diffY
  have privateX : (X\Y).Nonempty := Finset.card_pos.mp (by omega)
  have privateY : (Y\X).Nonempty := Finset.card_pos.mp (by omega)
  rcases DiskCovering.N30.Lower.B18.Planar.B18Actual.ArcOrder.partition A X Y size pq co ends paint privateX privateY with a|b
  · exact ⟨p,q,pq,ends,a⟩
  · exact ⟨q,p,pq.symm,ends.trans (Finset.pair_comm p q),b.2,b.1⟩

end
end DiskCovering.N30.Lower.B18.Planar.Deep.B18Actual.DeepArcs
