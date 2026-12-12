module

public import DiskCovering.N28.Lower.B16.K10.Core.Inventory
public import DiskCovering.N28.Lower.B16.K10.Core
public import DiskCovering.N28.Lower.Classification.AnnularReading

@[expose] public section

namespace DiskCovering.N28.Lower.B16.K10.Core.TenCore
open DiskCovering.N28.Lower.B16.K10.TenCore (shell_chord_bound)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Basic.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

structure Layer where
  read : Shell ≃ Fin A.rim.size
  next : ∀ i,read (finRotate 10 i)=finRotate A.rim.size (read i)
  deep : Fin 2 ↪ Fin 28
  deep_mem : ∀ c,deep c∈deepSites d
  order : let m := fun c => encodeMask (fun i => decide (VoronoiAdjacent d (deep c) (A.rim.vertex (read i))))
          m 0≤m 1

def straight {k} (h : k=10) : DiskCovering.N28.Lower.Classification.AnnularReading.Reading 10 k false := by
  subst k; exact ⟨Equiv.refl _,fun _ => rfl⟩

def Layer.of_counts (h10 : A.rim.size=10) (h2 : (deepSites d).card=2) : Layer A := by
  let S := straight h10
  let D := (deepSites d).orderEmbOfFin h2
  let m := fun c => encodeMask (fun i => decide (VoronoiAdjacent d (D c) (A.rim.vertex (S.map i))))
  have hd (c) : D c∈deepSites d := Finset.orderEmbOfFin_mem _ _ c
  by_cases h : m 0≤m 1
  · exact ⟨S.map,S.step,D.toEmbedding,hd,h⟩
  · let rot := finRotate 2
    refine ⟨S.map,S.step,rot.toEmbedding.trans D.toEmbedding,fun c => hd (rot c),?_⟩
    change m (rot 0)≤m (rot 1)
    rw [show rot 0=1 by decide +kernel,show rot 1=0 by decide +kernel]
    exact le_of_not_ge h

namespace Layer
variable {A} (L : Layer A)

abbrev shell (i : Shell) := A.rim.vertex (L.read i)
theorem shell_inj : Function.Injective L.shell := A.rim.vertex.injective.comp L.read.injective
theorem shell_mem (i : Shell) : L.shell i∈originalBlock A.root ∧ L.shell i∈shellSites d :=
  Finset.mem_inter.mp (A.rim.vertex_mem _)
theorem deep_ne_shell (c : Fin 2) (i : Shell) : L.deep c≠L.shell i :=
  fun e => (Finset.mem_sdiff.mp (L.deep_mem c)).2 (e.symm ▸ (L.shell_mem i).2)

theorem deep_image (h2 : (deepSites d).card=2) : Finset.univ.image L.deep=deepSites d := by
  apply Finset.eq_of_subset_of_card_le
  · rintro _ hv
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hv
    exact L.deep_mem c
  · rw [h2,Finset.card_image_of_injective _ L.deep.injective]; simp

private theorem split_block (A : Frame d σ C) (f : Fin 28 → ℕ) :
    (∑ z∈originalBlock A.root,f z)=(∑ i,f (A.rim.vertex i))+∑ z∈deepSites d,f z := by
  let B := (Finset.univ : Finset (Fin A.rim.size)).image A.rim.vertex
  have eq : B∪deepSites d=originalBlock A.root := by
    ext z
    change z∈Finset.univ.image A.rim.vertex∪deepSites d ↔ _
    rw [A.rim.vertex_image]
    simp only [Finset.mem_union,Finset.mem_inter,deepSites,Finset.mem_sdiff]
    exact ⟨fun h => h.elim And.left (fun hs => A.deep (Finset.mem_sdiff.mpr hs)),
      fun hz => by by_cases hs : z∈shellSites d
                   · exact Or.inl ⟨hz,hs⟩
                   · exact Or.inr ⟨originalBlock_subset A.root hz,hs⟩⟩
  have hdis : Disjoint B (deepSites d) := by
    apply Finset.disjoint_left.mpr
    intro z hz hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_inter.mp (A.rim.vertex_mem i)).2
  calc
    _ = ∑ z∈B∪deepSites d,f z := congrArg (fun s : Finset (Fin 28) => ∑ z∈s,f z) eq.symm
    _ = _ := by
      rw [Finset.sum_union hdis,Finset.sum_image (fun a _ b _ he => A.rim.vertex.injective he)]

theorem filter_count (h2 : (deepSites d).card=2) (P : Fin 28 → Prop) [DecidablePred P] :
    ((originalBlock A.root).filter P).card=
      (Finset.univ.filter (fun i : Shell => P (L.shell i))).card+
      bit (decide (P (L.deep 0)))+bit (decide (P (L.deep 1))) := by
  let f (v : Fin 28) := if P v then 1 else 0
  have h := split_block A f
  rw [←L.deep_image h2,Finset.sum_image (fun i _ j _ h => L.deep.injective h),
    ← L.read.sum_comp (fun i => f (A.rim.vertex i)),Fin.sum_univ_two] at h
  change (∑ v∈originalBlock A.root,f v)=(∑ i,f (L.shell i))+(f (L.deep 0)+f (L.deep 1)) at h
  simpa only [f,bit,Nat.add_assoc,Finset.card_filter,decide_eq_true_eq] using h

private theorem sym {u v : Fin 28} (h : VoronoiAdjacent d u v) : VoronoiAdjacent d v u := by
  obtain ⟨hn,p,hu,hv⟩ := h; exact ⟨hn.symm,p,hv,hu⟩

def mask (c : Fin 2) := encodeMask (fun i => decide (VoronoiAdjacent d (L.deep c) (L.shell i)))
def dd := decide (VoronoiAdjacent d (L.deep 0) (L.deep 1))
@[simp] theorem mask_has (c : Fin 2) (i : Shell) : has (L.mask c) i=true ↔ VoronoiAdjacent d (L.deep c) (L.shell i) := by simp [mask]
@[simp] theorem dd_iff : L.dd=true ↔ VoronoiAdjacent d (L.deep 0) (L.deep 1) := by simp [dd]

theorem rim_pair {i j : Shell} (hn : i≠j) :
    {L.shell i,L.shell j}∈boundaryPairs d (originalBlock A.root) ↔ around i j=true := by
  change _ ↔ decide (j=finRotate 10 i ∨ i=finRotate 10 j)=true
  rw [decide_eq_true_eq]
  constructor
  · intro h
    rcases K9.NineShell.rim_step A.rim (L.read.injective.ne hn) h with he|he
    · exact Or.inl (L.read.injective (he.trans (L.next i).symm))
    · exact Or.inr (L.read.injective (he.trans (L.next j).symm))
  · have edge (v : Shell) : {L.shell v,L.shell (finRotate 10 v)}∈boundaryPairs d (originalBlock A.root) := by
      refine Finset.mem_image.mpr ⟨_,Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem A.rim (L.read v),?_⟩
      rw [show L.shell (finRotate 10 v)=A.rim.vertex (finRotate _ (L.read v)) from congrArg A.rim.vertex (L.next v)]
    rintro (rfl|rfl)
    · exact edge _
    · rw [Finset.pair_comm]; exact edge _

def shellChords := Finset.univ.filter (fun p : Chord =>
  p.1<p.2 ∧ around p.1 p.2=false ∧ VoronoiAdjacent d (L.shell p.1) (L.shell p.2))

theorem chord_count (h10 : A.rim.size=10) (h2 : (deepSites d).card=2)
    (hd : ∀ z∉unitBoundaryCells d,6≤(neighbors d z).card) : L.shellChords.card≤2 := by
  let P (q : Chord) : Finset (Fin 28) := {L.shell q.1,L.shell q.2}
  have inj : Set.InjOn P (↑L.shellChords) := by
    intro x hx y hy he
    have h1 : L.shell x.1∈P y := he ▸ Finset.mem_insert_self _ _
    have h2' : L.shell x.2∈P y := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [P,Finset.mem_insert,Finset.mem_singleton,L.shell_inj.eq_iff] at h1 h2'
    have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2.1
    have hlt' : y.1 < y.2 := (Finset.mem_filter.mp hy).2.1
    rcases h1 with h1|h1 <;> rcases h2' with h2'|h2'
    · exact (hlt.ne (h1.trans h2'.symm)).elim
    · exact Prod.ext h1 h2'
    · rw [←h1,←h2'] at hlt'
      exact (not_lt_of_ge hlt.le hlt').elim
    · exact (hlt.ne (h1.trans h2'.symm)).elim
  have sub : L.shellChords.image P⊆DiskCovering.N28.Lower.B16.DeepCount.nonrim A \ DiskCovering.N28.Lower.B16.DeepCount.touching A := by
    rintro _ hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hlt,hno,had⟩ := (Finset.mem_filter.mp hq).2
    have he : P q∈edges d (originalBlock A.root) := Finset.mem_filter.mpr
      ⟨(pair_mem_voronoiEdges_iff ..).mpr had,
        Finset.insert_subset_iff.mpr ⟨(L.shell_mem q.1).1,Finset.singleton_subset_iff.mpr (L.shell_mem q.2).1⟩⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨he,fun hb => by
      have h := (L.rim_pair hlt.ne).mp hb; simp [hno] at h⟩,?_⟩
    intro ht
    obtain ⟨v,hv⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨hp,hD⟩ := Finset.mem_inter.mp hv
    have hS := (Finset.mem_sdiff.mp hD).2
    rcases Finset.mem_insert.mp hp with e|e
    · exact hS (e.symm ▸ (L.shell_mem q.1).2)
    · exact hS ((Finset.mem_singleton.mp e).symm ▸ (L.shell_mem q.2).2)
  have hsub := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at hsub
  have h := shell_chord_bound A h10 h2 (fun z hz => hd _ (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1))
  omega

theorem list_chords (h10 : A.rim.size=10) (h2 : (deepSites d).card=2)
    (hd : ∀ z∉unitBoundaryCells d,6≤(neighbors d z).card) :
    ∃ cs∈chords,cs.toFinset=L.shellChords := by
  apply stencil _ (L.chord_count h10 h2 hd)
  intro p hp
  obtain ⟨hlt,hr,_⟩ := (Finset.mem_filter.mp hp).2
  exact List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,
    List.mem_filter.mpr ⟨List.mem_finRange _,by simp [hlt,hr]⟩,Prod.eta p⟩⟩

theorem shell_iff {cs} (hc : cs.toFinset=L.shellChords) (i j : Shell) :
    shellAdj cs i j=true ↔ VoronoiAdjacent d (L.shell i) (L.shell j) := by
  have positive {u v : Shell} (h : around u v=true) : VoronoiAdjacent d (L.shell u) (L.shell v) := by
    have hne : u≠v := by
      rintro rfl
      have ht : ∀ i : Shell,around i i=false := by decide +kernel
      simp [ht] at h
    exact (pair_mem_voronoiEdges_iff ..).mp ((Finset.mem_filter.mp
      ((boundaryPairs_subset A.diagram.normalized (originalBlock A.root)) ((L.rim_pair hne).mpr h))).1)
  have ordered (u v : Shell) (h : u≤v) :
      shellAdj cs u v=true ↔ VoronoiAdjacent d (L.shell u) (L.shell v) := by
    by_cases ha : around u v=true
    · simp [shellAdj,ha,positive ha]
    have har : around u v=false := by cases he : around u v <;> simp_all
    have hm : (u,v)∈cs ↔ (u,v)∈L.shellChords := by rw [←hc]; simp
    have present : shellAdj cs u v = true ↔ (u,v) ∈ L.shellChords := by
      simp only [shellAdj,har,Bool.false_or,chord,min_eq_left h,max_eq_right h,List.contains_iff_mem,hm]
    rw [present]
    constructor
    · exact fun hh => (Finset.mem_filter.mp hh).2.2.2
    · intro had
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne h (fun e => had.1 (congrArg L.shell e)),har,had⟩
  rcases le_total i j with h|h
  · exact ordered i j h
  · have rev : shellAdj cs i j=shellAdj cs j i := by
      simp [shellAdj,around,chord,min_comm i j,max_comm i j,or_comm]
    rw [rev,ordered j i h]
    exact ⟨sym,sym⟩

end Layer
end
end DiskCovering.N28.Lower.B16.K10.Core.TenCore
