module

public import DiskCovering.N30.Lower.B18.Caps.Combinatorics

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapPhysical
open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable {n : ℕ} [NeZero n] (hk : P.size=n)
local notation "D" => M.diagram
local notation "Z" => deepSites M.diagram.center
local notation "v" => K10.B18Actual.TenCuts.site M P hk

omit [NeZero n] in
private theorem site_inj : Function.Injective v := fun _ _ h=>Fin.ext (congrArg (Fin.val : Fin P.size → ℕ) (P.vertex.injective h))

private theorem rim (size : n=10 ∨ n=11) (p : Fin n) : VoronoiAdjacent M.diagram.center (v p) (v (p+1)) := by
  let i := p.cast hk.symm
  have next : P.vertex (finRotate P.size i)=v (p+1) := by
    simpa only [K10.B18Actual.TenCuts.vertex,K10.B18Actual.TenCuts.site,zero_add] using K10.B18Actual.TenCuts.vertex_step M P hk (0 : Fin n) size p
  have both := Classification.B16Profile.SixteenProfile.Shell.rim_inside M P i
  rw [←next]
  exact Classification.ShortCaps.original_pair D (P.consecutive_ne M.diagram.normalizedCover i) both.1 both.2

omit [NeZero n] in
private theorem reorient {i j a b : Fin n} (bond : VoronoiAdjacent M.diagram.center (v i) (v j))
    (eq : ({i,j}:Finset _)={a,b}) : VoronoiAdjacent M.diagram.center (v a) (v b) := by
  have first : i=a ∨ i=b := by
    have m : i∈({a,b}:Finset _) := eq ▸ Finset.mem_insert_self _ _
    simpa only [Finset.mem_insert,Finset.mem_singleton] using m
  have last : j=a ∨ j=b := by
    have m : j∈({a,b}:Finset _) := eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using m
  rcases first with rfl|rfl <;> rcases last with rfl|rfl
  · exact (bond.1 rfl).elim
  · exact bond
  · exact bond.symm
  · exact (bond.1 rfl).elim

variable (size : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (span : Classification.ShortCaps.MixedSpan M.diagram) (whole : originalBlock M.root=Q M.diagram)
    {x y : Fin M.diagram.m} (pair : (deepSites M.diagram.center)={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
local notation "A" => Planar.B18Actual.ActiveCycle.labels M P hk x y

include size hm hb span whole pair edge in
theorem bare_bond {i j : Fin n} (h : ({i,j}:Finset _)∈Planar.B18Actual.ActiveCycle.pairs A) :
    VoronoiAdjacent M.diagram.center (v i) (v j) := by
  obtain ⟨f,fs,_⟩ := Planar.B18Actual.ActiveCycle.unique_source M P hk size hm hb span whole pair edge h
  obtain ⟨a,_,b,_,ab,names⟩ := Planar.B18Actual.ActiveCycle.pair_members h
  have two : ({i,j}:Finset _).card=2 := by rw [names,Finset.card_pair ab]
  have ne : i≠j := by rintro rfl; simp at two
  have mem (u : Fin n) (atU : u∈({i,j}:Finset _)) : v u∈f.val.val :=
    (Finset.mem_sdiff.mp (show v u∈K10.B18Actual.TenDss.base M f from fs.symm ▸ Finset.mem_image_of_mem v atU)).1
  exact Classification.ShortCaps.original_pair D ((site_inj M P hk).ne ne) (mem i (by simp)) (mem j (by simp))

include size hm hb span whole pair edge in
theorem eligible : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.eligible A := by
  have ct := Planar.B18Actual.ActiveCycle.active_labels_count M P hk whole pair
  refine ⟨ct.symm ▸ Planar.B18Actual.ActiveCycle.active_many M pair,?_⟩
  intro i j h
  exact Planar.B18Actual.BondMask.physical M P hk size hm hb span whole pair
    (bare_bond M P hk size hm hb span whole pair edge h)

def diagonal (x y : Fin M.diagram.m) := (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts (Planar.B18Actual.ActiveCycle.labels M P hk x y)).filter
  (fun p=>VoronoiAdjacent M.diagram.center (v p) (v (p+2)))

include size hm hb span whole pair edge in
theorem upper {i j : Fin n} (bond : VoronoiAdjacent M.diagram.center (v i) (v j)) :
    DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.keep A (diagonal M P hk x y) i j := by
  refine ⟨Planar.B18Actual.BondMask.physical M P hk size hm hb span whole pair bond,?_⟩
  intro p hp
  by_cases keep : p∈diagonal M P hk x y
  · rw [ite_eq_left keep]
    intro eq
    have first := (Finset.mem_filter.mp keep).2
    have other := reorient M P hk bond eq
    have base := bare_bond M P hk size hm hb span whole pair edge (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.three_pair size A hp)
    have e01 := rim M P hk size p
    have e12 : VoronoiAdjacent M.diagram.center (v (p+1)) (v (p+2)) := by
      have e11 : (2:Fin n)=1+1 := Fin.ext (by rcases size with rfl|rfl <;> simp)
      have h2 : p+2=p+1+1 := by rw [e11,add_assoc]
      rw [h2]
      exact rim M P hk size (p+1)
    have e23 : VoronoiAdjacent M.diagram.center (v (p+2)) (v (p+3)) := by
      have e21 : (3:Fin n)=2+1 := Fin.ext (by rcases size with rfl|rfl <;> simp)
      have h3 : p+3=p+2+1 := by rw [e21,add_assoc]
      rw [h3]
      exact rim M P hk size (p+2)
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent M.diagram.normalizedCover M.diagram.prepared.private_points
      e01 first base e12 other e23
  · rw [ite_eq_right keep]
    exact fun eq=>keep (Finset.mem_filter.mpr ⟨hp,reorient M P hk bond eq⟩)

omit [NeZero n] in
theorem shell_image (full : originalBlock M.root=Q D) : Finset.univ.image v=shellSites M.diagram.center := by
  ext z
  constructor
  · rintro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact K10.B18Actual.TenCuts.site_mem M P hk i
  · intro sh
    have inQ : z∈Q D := (Finset.mem_filter.mp sh).1
    have on := Finset.mem_inter.mpr ⟨full.symm ▸ inQ,sh⟩
    rw [←P.vertex_image] at on
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp on
    exact Finset.mem_image.mpr ⟨i.cast hk,Finset.mem_univ _,by simpa [K10.B18Actual.TenCuts.site] using e⟩

include size hm hb span whole pair edge in
/-- The projected cap table consists of exactly all genuine all-shell Voronoi faces.
In a two-triangle cap the original diagonal is read once. Even if both orientations
of a table are later considered, the raw polygon itself stays in its original order. -/
theorem cap_rows (land : (layer D (Q D) 3).card=n+2) :
    (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.capRows A (diagonal M P hk x y)).image (Finset.image v)=
      (shellTriangles D).image Subtype.val := by
  let B := diagonal M P hk x y
  have shape := eligible M P hk size hm hb span whole pair edge
  have gate := DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.bound size A B shape (Finset.filter_subset _ _)
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro row h
    obtain ⟨f,all,rfl⟩ := Finset.mem_image.mp h
    let s := Finset.univ.filter (fun i : Fin n=>v i∈f.val)
    have hits : s.image v=f.val := by
      ext z
      constructor
      · intro hit
        obtain ⟨i,ins,rfl⟩:=Finset.mem_image.mp hit
        exact (Finset.mem_filter.mp ins).2
      · intro hit
        have sh := (Finset.mem_filter.mp all).2 hit
        rw [←shell_image M P hk whole] at sh
        obtain ⟨i,_,eq⟩ := Finset.mem_image.mp sh
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ hit⟩,eq⟩
    refine Finset.mem_image.mpr ⟨s,?_,hits⟩
    change s∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.capRows A B
    rw [←gate.1]
    apply DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.mem_cliques
    · rw [←Finset.card_image_of_injective _ (site_inj M P hk),hits,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.card f]
    · intro i hi j hj ij
      exact upper M P hk size hm hb span whole pair edge
        (Classification.ShortCaps.original_pair D ((site_inj M P hk).ne ij) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  · have sides := K10.B18Actual.TenDss.census_of_edge M pair edge
    have count := Planar.B18Actual.ActiveCycle.active_labels_count M P hk whole pair
    rw [Finset.card_image_of_injective _ (Finset.image_injective (site_inj M P hk)),
      Finset.card_image_of_injective _ Subtype.val_injective]
    change (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.capRows A B).card≤(shellTriangles D).card
    rw [gate.2]
    omega

end
end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapPhysical
