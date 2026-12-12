module

public import DiskCovering.N30.Lower.B15.HighCore.Incidence
public import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Rules

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighCore
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree PositiveCells.FourCensus

def chord (i : Fin 11) : Finset (Fin 11):={i-1,i+1}

private theorem mem_perimeter {a b : Fin 11} (hab : a≠b) :
    ({a,b} : Finset (Fin 11))∈perimeter ↔ a+1=b ∨ b+1=a := by
  simp only [perimeter,Finset.mem_image,Finset.mem_univ,true_and,rimPair]
  constructor
  · rintro ⟨r,hr⟩
    have ha:=(Finset.ext_iff.mp hr a).mpr (by simp)
    have hb:=(Finset.ext_iff.mp hr b).mpr (by simp)
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact (hab (ha.trans hb.symm)).elim
    · exact Or.inl (by rw [ha,hb])
    · exact Or.inr (by rw [hb,ha])
    · exact (hab (ha.trans hb.symm)).elim
  · rintro (rfl|rfl)
    · exact ⟨a,rfl⟩
    · exact ⟨b,Finset.pair_comm _ _⟩

private theorem eq_chord {i j k : Fin 11} (hij : i≠j) :
    ({i,j} : Finset (Fin 11))=chord k ↔ (i=k-1 ∧ j=k+1) ∨ (i=k+1 ∧ j=k-1) := by
  constructor
  · intro h
    have hi:=(Finset.ext_iff.mp h i).mp (by simp)
    have hj:=(Finset.ext_iff.mp h j).mp (by simp)
    simp only [chord,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with h'|h'
    · exact (hij h'.symm).elim
    · exact Or.inl ⟨rfl,h'⟩
    · exact Or.inr ⟨rfl,h'⟩
    · exact (hij h'.symm).elim
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

private theorem perimeter_facts :
    (∀ i j k : Fin 11,i≠j→i≠k→j≠k→ {i,j}∈perimeter → {i,k}∈perimeter → {j,k}∉perimeter) ∧
    (∀ i j k : Fin 11,i≠j→i≠k→j≠k→ {i,k}∈perimeter → {j,k}∈perimeter → {i,j}=chord k) := by
  constructor
  · intro i j k ij ik jk h1 h2 h3
    rw [mem_perimeter ij] at h1;rw [mem_perimeter ik] at h2;rw [mem_perimeter jk] at h3
    revert i j k ij ik jk h1 h2 h3;decide +kernel
  · intro i j k ij ik jk h1 h2
    rw [mem_perimeter ik] at h1;rw [mem_perimeter jk] at h2;rw [eq_chord ij]
    revert i j k ij ik jk h1 h2;decide +kernel

open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} (X : Frame D)

def shellGraph : Finset (Finset (Fin 11)) :=
  Finset.univ.powersetCard 2 |>.filter (fun t=>t.map X.shell∈innerEdges D)

theorem shell_edge (i j : Fin 11) :
    {i,j}∈shellGraph X ↔ VoronoiAdjacent D.center (X.shell i) (X.shell j) := by
  constructor
  · intro h
    have edge:=(Finset.mem_filter.mp h).2
    simp only [Finset.map_insert,Finset.map_singleton] at edge
    exact (pair_mem_voronoiEdges_iff _ _ _).mp (Finset.mem_filter.mp edge).1
  · intro h
    have ne : i≠j:=fun eq=>h.1 (congrArg X.shell eq)
    have a:=(Finset.mem_filter.mp (X.shallow i)).1
    have b:=(Finset.mem_filter.mp (X.shallow j)).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair ne⟩,
      by simpa only [Finset.map_insert,Finset.map_singleton] using
        (show {X.shell i,X.shell j}∈innerEdges D from Finset.mem_filter.mpr
          ⟨(pair_mem_voronoiEdges_iff _ _ _).mpr h,Finset.insert_subset_iff.mpr ⟨a,Finset.singleton_subset_iff.mpr b⟩⟩)⟩

theorem perimeter_subset : perimeter⊆shellGraph X:=by
  intro t ht
  have pair:=Finset.mem_image_of_mem (Finset.map X.shell) ht
  rw [←X.rim] at pair
  have edge:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs_subset D.normalizedCover _ pair
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ht
  have card : (rimPair i).card=2:=by
    have neq : ∀ j : Fin 11,j≠j+1:=by decide +kernel
    exact Finset.card_pair (neq i)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,card⟩,edge⟩

theorem shell_card {v : Fin 4 ↪ Fin D.m} (all : Finset.univ.image v=deepSites D.center) :
    (shellGraph X).card=(shellEdges D v).card := by
  have image : (shellGraph X).image (Finset.map X.shell)=shellEdges D v:=by
    ext e
    constructor
    · intro g
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp g
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2,?_⟩
      dsimp only [PositiveCells.FourCensus.multiplicity]
      apply Finset.sum_eq_zero
      intro i _
      have no : v i∉a.map X.shell:=by
        intro h
        obtain ⟨j,_,e⟩:=Finset.mem_map.mp h
        have di : v i∈deepSites D.center:=all ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        exact (Finset.mem_sdiff.mp di).2 (e ▸ X.shallow j)
      simp [edgeMask,no]
    · intro h
      obtain ⟨inside,zero⟩:=Finset.mem_filter.mp h
      have shallow (u : Fin D.m) (hu : u∈e) : u∈shellSites D.center := by
        by_contra ns
        have d : u∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp inside).2 hu,ns⟩
        rw [←all] at d
        obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp d
        have le:=Finset.single_le_sum (f:=fun k : Fin 4=>if edgeMask D v e k then (1:ℕ) else 0)
          (s:=Finset.univ) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
        change _≤PositiveCells.FourCensus.multiplicity _ at le
        rw [zero] at le
        simp [edgeMask,hu] at le
      let a:=Finset.univ.filter (fun i=>X.shell i∈e)
      have rep : a.map X.shell=e:=by
        ext u
        constructor
        · intro m;obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp m;exact (Finset.mem_filter.mp hi).2
        · intro hu
          obtain ⟨i,rfl⟩:=X.shell_end u (shallow u hu)
          exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,rfl⟩
      have size:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edge_card_two inside
      rw [←rep,Finset.card_map] at size
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,size⟩,rep.symm ▸ inside⟩,rep⟩
  rw [←image,Finset.card_image_of_injective _ (Finset.map_injective X.shell)]

theorem bare_or_ear {v : Fin 4 ↪ Fin D.m} (whole : Finset.univ.image v=deepSites D.center)
    (size : (shellGraph X).card=11+count D v 0) (small : count D v 0≤1) :
    (count D v 0=0 ∧ shellGraph X=perimeter) ∨
    (count D v 0=1 ∧ ∃ tip, shellGraph X=insert (chord tip) perimeter) := by
  have base:=perimeter_subset X
  by_cases zero : count D v 0=0
  · exact Or.inl ⟨zero,(Finset.eq_of_subset_of_card_le base (by rw [size,zero,perimeter_card])).symm⟩
  have one : count D v 0=1:=by omega
  have h:=Finset.card_sdiff_add_card_eq_card base
  rw [perimeter_card,size,one] at h
  obtain ⟨e,extra⟩:=Finset.card_eq_one.mp (show (shellGraph X\perimeter).card=1 by omega)
  have all : shellGraph X=insert e perimeter:=by
    rw [←Finset.sdiff_union_of_subset base,extra,Finset.singleton_union]
  have anyf : ((core D).filter (fun f=>multiplicity (onFace D v f)=0)).Nonempty:=Finset.card_pos.mp (show 0<count D v 0 by omega)
  obtain ⟨f,hf⟩:=anyf
  obtain ⟨fc,nd⟩:=Finset.mem_filter.mp hf
  have sh (a : Fin D.m) (ha : a∈f.val) : ∃ i,X.shell i=a:=by
    by_contra hn
    have des:=X.interior a ((core_iff D f).mp fc ha)
    obtain ⟨i,hi⟩:=des.resolve_left hn
    have deep:=hi ▸ X.low i
    rw [←whole] at deep
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp deep
    have z:=Finset.single_le_sum (f:=fun k : Fin 4=>if onFace D v f k then (1:ℕ) else 0)
      (s:=Finset.univ) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
    change _≤PositiveCells.FourCensus.multiplicity _ at z
    rw [nd] at z
    simp [onFace,ha] at z
  obtain ⟨i,hi⟩:=sh _ (f.labels_mem 0)
  obtain ⟨j,hj⟩:=sh _ (f.labels_mem 1)
  obtain ⟨k,hk⟩:=sh _ (f.labels_mem 2)
  have edge (a b : Fin 3) (u v : Fin 11) (x : X.shell u=f.labels a) (y : X.shell v=f.labels b) (ne : a≠b) :
      u≠v ∧ ({u,v}=e ∨ {u,v}∈perimeter):=by
    have diff:=f.labels.injective.ne ne
    have adj:=(shell_edge X u v).mpr (by rw [x,y];exact Classification.NineShellEars.face_adjacent D f diff (f.labels_mem _) (f.labels_mem _))
    rw [all,Finset.mem_insert] at adj
    exact ⟨fun eq=>diff (x.symm.trans ((congrArg X.shell eq).trans y)),adj⟩
  obtain ⟨ij,I⟩:=edge 0 1 i j hi hj (by decide)
  obtain ⟨ik,J⟩:=edge 0 2 i k hi hk (by decide)
  obtain ⟨jk,K⟩:=edge 1 2 j k hj hk (by decide)
  have distinct (a b c : Fin 11) (ab : a≠b) (ac : a≠c) (bc : b≠c) : ({a,b}:Finset _)≠{a,c}:=by
    intro eq
    have h : b∈({a,c}:Finset _):=eq ▸ (show b∈({a,b}:Finset _) by simp)
    simp [ab.symm,bc] at h
  have dn₁:=distinct i j k ij ik jk
  have dn₂ : ({i,j}:Finset _)≠{j,k}:=by simpa only [Finset.pair_comm j i] using distinct j i k ij.symm jk ik
  have dn₃ : ({i,k}:Finset _)≠{j,k}:=by simpa only [Finset.pair_comm k i,Finset.pair_comm k j] using distinct k i j ik.symm jk.symm ij
  refine Or.inr ⟨one,?_⟩
  rcases I with eqn|pr
  · have q:=perimeter_facts.2 i j k ij ik jk (J.resolve_left (by grind)) (K.resolve_left (by grind))
    exact ⟨k,all.trans (congrArg (fun e=>insert e perimeter) (eqn.symm.trans q))⟩
  rcases J with eqn|qr
  · have w : {k,j}∈perimeter:=by rw [Finset.pair_comm];exact K.resolve_left (by grind)
    have q:=perimeter_facts.2 i k j ik ij jk.symm pr w
    exact ⟨j,all.trans (congrArg (fun e=>insert e perimeter) (eqn.symm.trans q))⟩
  have eqn:=K.resolve_right (perimeter_facts.1 i j k ij ik jk pr qr)
  have q:=perimeter_facts.2 j k i jk ij.symm ik.symm (Finset.pair_comm i j ▸ pr) (Finset.pair_comm i k ▸ qr)
  exact ⟨i,all.trans (congrArg (fun e=>insert e perimeter) (eqn.symm.trans q))⟩

theorem prepared {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15) (hn : M.count=30)
    (P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data M.diagram.center (originalBlock M.root)) (sz : P.size=11) (b : ℕ) (r : Bool)
    {v : Fin 4 ↪ Fin M.diagram.m} (A : MotherProfile M.diagram v) :
    let full:=Classification.ShortCaps.fifteen_block M hB ((M.same_count.trans hn).le)
    let X:=frame M P sz b r full A
    (count M.diagram v 0=0 ∧ shellGraph X=perimeter) ∨
    (count M.diagram v 0=1 ∧ ∃ tip,shellGraph X=insert (chord tip) perimeter) := by
  let full:=Classification.ShortCaps.fifteen_block M hB ((M.same_count.trans hn).le)
  let X:=frame M P sz b r full A
  have total := (shell_card X A.whole).trans (original_shell_count M hB hn P sz A)
  apply bare_or_ear X A.whole total
  rcases A.options with ⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> omega

end
end DiskCovering.N30.Lower.B15.HighCore
