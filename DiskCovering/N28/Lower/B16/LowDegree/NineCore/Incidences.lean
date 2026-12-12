module

public import DiskCovering.N28.Lower.B16.LowDegree.NineCore.Original

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.NineCore
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.CentralPorts DiskCovering.N28.Lower.B16.LowDegree.LocalPort
open B18.SingleDeep.Links (neighbor)
open scoped Classical BigOperators

private theorem length_filter {n : Nat} (p : Fin n→Bool) : ((List.finRange n).filter p).length=allCount p := by
  rw [←List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  simp only [allCount,List.toFinset_filter,List.toFinset_finRange]

private theorem local_count (e : Fin 512) (i : Shell) (m : Shell→Bits) (c : Deep) :
    ((neighbors e i).map m).countP (fun b=>bit b c)=allCount (fun j=>ss e i j && bit (m j) c) := by
  rw [List.countP_map]
  simp only [neighbors,List.countP_eq_length_filter,List.filter_filter,Function.comp_apply]
  simp only [Bool.and_comm (ss e i _) (bit (m _) c)]
  exact length_filter _

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {rev : Bool} (S : Reading 9 A.rim.size rev) (D : Labels A)

private theorem inside (v : Fin 28) : DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.inside A v=
    (Finset.univ.filter (fun i=>VoronoiAdjacent d v (label A S i))).card+
    (Finset.univ.filter (fun c=>VoronoiAdjacent d v (D.deep c))).card := by
  have eq : Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d v ∩ originalBlock A.root=(originalBlock A.root).filter (VoronoiAdjacent d v) := by
    ext a; simp only [Finset.mem_inter,Finset.mem_filter,Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors,and_comm]
  rw [DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.inside,eq,D.partition S]

private theorem land (i : Shell) : label A S i∈originalBlock A.root :=
  (Finset.mem_inter.mp (A.rim.vertex_mem (S.map i))).1

theorem degrees (h9 : A.rim.size=9) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (Q : originalBlock A.root=interiorSites d) :
    (∀ c : Deep,deepDegree D.deepEdges (D.slots S) c=(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (D.deep c)).card) ∧
    ∀ i : Shell,shallow (Labels.ears S) (DiskCovering.N28.Lower.Classification.AnnularReading.word A S) (D.slots S) i=
      (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (label A S i)).card := by
  constructor
  · intro c
    rw [←DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.deep_count A _ (D.deep_mem c),inside S D]
    simp only [deepDegree,allCount,Labels.M,Labels.Dd]
    congr 2
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact Labels.symm _ _
  · intro i
    have h:=DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.fan_count A Q (S.map i)
    change DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.inside A (label A S i)+(_+1)=_ at h
    rw [inside S D] at h
    have atValue : (DiskCovering.N28.Lower.Classification.AnnularReading.word A S).getD i.val 0=A.advance (S.map i) := by
      unfold DiskCovering.N28.Lower.Classification.AnnularReading.word
      have hi : i.val < (List.ofFn fun j : Shell => A.advance (S.map j)).length := by simp
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,List.getElem_ofFn]
    simp only [shallow,neighbors,length_filter,allCount,Labels.shell_iff S h9 hu hn,Labels.M,atValue]
    change (Finset.univ.filter (fun j => VoronoiAdjacent d (label A S i) (label A S j))).card +
      (Finset.univ.filter (fun c : Deep => VoronoiAdjacent d (label A S i) (D.deep c))).card +
      (A.advance (S.map i)+1) = (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (label A S i)).card at h
    rw [add_assoc (Finset.card (Finset.univ.filter (fun j : Shell => VoronoiAdjacent d (label A S i) (label A S j))) +
      Finset.card (Finset.univ.filter (fun c : Deep => VoronoiAdjacent d (label A S i) (D.deep c)))) 1,add_comm 1]
    exact h

theorem commonSS (h9 : A.rim.size=9) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (i j : Shell) (adj : ss (Labels.ears S) i j=true) :
    (meet (Labels.ears S) i j).test (D.slots S)=true := by
  have hss:=Labels.shell_iff S h9 hu hn
  have edge:=(hss i j).mp adj
  have h:=DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.common_card A hp _ _ (land S i) (land S j) edge
  have ne : i≠j := fun eq=>edge.1 (congrArg (label A S) eq)
  rw [D.partition S] at h
  have eq : (if {label A S i,label A S j}∈boundaryPairs d (originalBlock A.root) then 1 else 2) =
      (if around i j then 1 else 2) := by
    by_cases m : around i j = true
    · rw [ite_eq_left m,ite_eq_left ((Labels.rim_iff S ne).2 m)]
    · rw [ite_eq_right m,ite_eq_right (mt (Labels.rim_iff S ne).1 m)]
  rw [eq] at h
  simpa only [meet,Rule.test,Op.test,List.map_cons,List.map_nil,decide_eq_true_eq,allCount,Bool.and_eq_true,
    hss,Labels.M] using h

theorem commonSD (h9 : A.rim.size=9) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (i : Shell) (c : Deep) :
    (spoke (Labels.ears S) D.deepEdges i c).test (D.slots S)=true := by
  change (!bit (D.slots S i) c || decide _)=true
  by_cases e : bit (D.slots S i) c=true
  · have edge:=DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.symm ((Labels.M S D i c).mp e)
    have h:=DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.common_card A hp _ _ (A.deep (D.deep_mem c)) (land S i) edge
    rw [D.partition S,ite_eq_right (D.no_rim c _)] at h
    rw [e]; simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq,local_count]
    have rev (j : Shell) : VoronoiAdjacent d (D.deep c) (label A S j) ↔ VoronoiAdjacent d (label A S j) (D.deep c) :=
      Labels.symm _ _
    simpa only [allCount,Bool.and_eq_true,Labels.M,Labels.Dd,Labels.shell_iff S h9 hu hn,rev,and_comm] using h
  · simp [Bool.eq_false_iff.mpr e]

theorem commonDD (hp : PrivateWitnesses d σ) (a b : Deep) (e : ds D.deepEdges a b=true) :
    allCount (fun i:Shell=>bit (D.slots S i) a && bit (D.slots S i) b)+
      allCount (fun c:Deep=>ds D.deepEdges a c && ds D.deepEdges b c)=2 := by
  have h:=DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.common_card A hp _ _ (A.deep (D.deep_mem a)) (A.deep (D.deep_mem b)) ((D.Dd a b).mp e)
  rw [D.partition S,ite_eq_right (D.no_rim a _)] at h
  have rev (c : Deep) (i : Shell) : VoronoiAdjacent d (D.deep c) (label A S i) ↔ VoronoiAdjacent d (label A S i) (D.deep c) :=
    Labels.symm _ _
  simpa only [allCount,Bool.and_eq_true,Labels.M,Labels.Dd,rev] using h

theorem source (h9 : A.rim.size=9) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (Q : originalBlock A.root=interiorSites d)
    {x : Fin 28} (hx : x∉unitBoundaryCells d) (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d x).card=4 ∨
      (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d x).card=5) (s : Spec) (w : s.word=DiskCovering.N28.Lower.Classification.AnnularReading.word A S)
    (free : ∀ i : Shell,i∉s.free → (⟨i,0⟩:Port 9)∈s.bans)
    (forbid : ∀ p∈s.bans,¬Occurs S p) : Graph.mk (Labels.ears S) D.deepEdges (List.ofFn (D.slots S))∈leaves s := by
  apply complete
  · intro i he
    by_contra miss
    exact forbid _ (free i miss) (by simpa only [Occurs,ite_true] using (Labels.E S i).mp he)
  · intro r hr
    rcases List.mem_append.mp hr with h|h
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨i,_,h⟩:=List.mem_flatMap.mp h
        obtain ⟨j,hj,rfl⟩:=List.mem_map.mp h
        exact commonSS S D h9 hu hn hp i j (List.mem_filter.mp (List.mem_filter.mp hj).1).2
      · obtain ⟨i,_,h⟩:=List.mem_flatMap.mp h
        obtain ⟨c,_,rfl⟩:=List.mem_map.mp h
        exact commonSD S D h9 hu hn hp i c
    · obtain ⟨p,hp',rfl⟩:=List.mem_map.mp h
      obtain ⟨hb,notEar⟩:=List.mem_filter.mp hp'
      have ne : p.kind≠0 := by simpa using notEar
      apply decide_eq_true
      intro c
      rw [Bool.not_eq_true',Bool.eq_false_iff]
      intro all
      apply (forbid p hb)
      rw [Occurs,ite_eq_right ne]
      refine ⟨D.deep c,D.deep_mem c,fun j hj=>?_⟩
      have get (a : Shell) (ha : a∈(ban p).slots) : VoronoiAdjacent d (label A S a) (D.deep c) :=
        (Labels.M S D a c).mp ((List.all_eq_true.mp all) _ (List.mem_map_of_mem ha))
      exact ⟨get _ (List.mem_append_left _ hj),get _ (List.mem_append_right _ (List.mem_map_of_mem hj))⟩
  · obtain ⟨deg,ring⟩:=degrees S D h9 hu hn Q
    apply decide_eq_true
    refine ⟨fun c=>?_,?_,commonDD S D hp⟩
    · rw [deg]
      exact Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four A.diagram.normalized hp _
        (mem_interiorSites.mp (Finset.mem_sdiff.mp (D.deep_mem c)).1)
    · have low : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d x).card<6 := by omega
      have mem : x∈originalBlock A.root := Q.symm ▸ mem_interiorSites.mpr hx
      by_cases sh : x∈shellSites d
      · have hv : x∈Finset.univ.image A.rim.vertex := A.rim.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨mem,sh⟩
        obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hv
        refine Or.inr ⟨S.map.symm j,?_⟩
        rw [w,ring]; simpa only [label,Equiv.apply_symm_apply] using low
      · have deep : x∈deepSites d := Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root mem,sh⟩
        obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp (D.image.symm ▸ deep)
        exact Or.inl ⟨c,by simpa only [deg] using low⟩

end
end DiskCovering.N28.Lower.B16.LowDegree.NineCore
