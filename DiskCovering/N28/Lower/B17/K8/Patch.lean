module

public import DiskCovering.N28.Lower.B17.K8.Chords

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightPatch
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses cell_distance_le)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler
open Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N28.Lower.B17.K8.EightChords (site inj next point)
open B16.LowDegree.DeepPayment (patch)
open Fin.NatCast
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)
def row (h8 : A.rim.size=8) (i : Fin 8):=A.rim.insideFace (Fin.cast h8.symm i)
def Ear (h8 : A.rim.size=8) (i : Fin 8):=∃ f : VoronoiFace d,f.val={site A h8 i,site A h8 (i+1),site A h8 (i+2)}
def Sweep (h8 : A.rim.size=8) (i : Fin 8):=∃ z∈deepSites d,∀ j : Fin 3,
    (row A h8 (i+j.val)).val={site A h8 (i+j.val),site A h8 (i+j.val+1),z}

theorem on_shell (h8 : A.rim.size=8) (i : Fin 8) :
    site A h8 i∈originalBlock A.root ∧ site A h8 i∈shellSites d:=Finset.mem_inter.mp (A.rim.vertex_mem _)

theorem off (h8 : A.rim.size=8) (v : Fin 28) (h : v∈deepSites d) (i : Fin 8) : site A h8 i≠v :=
  fun e=>(Finset.mem_sdiff.mp h).2 (e ▸ (on_shell A h8 i).2)

theorem ends (h8 : A.rim.size=8) (i : Fin 8) :
    site A h8 i∈(row A h8 i).val ∧ site A h8 (i+1)∈(row A h8 i).val :=by
  obtain ⟨_,_,a,b,_⟩:=directed_edge_owners A.diagram.normalized (row A h8 i) (A.rim.inside_edge (Fin.cast h8.symm i))
  exact ⟨a,by simpa only [site,row,next A h8 i] using b⟩

theorem consecutive (h8 : A.rim.size=8) (i : Fin 8) : VoronoiAdjacent d (site A h8 i) (site A h8 (i+1)) :=
  B16.LowDegree.InsideDegree.in_face A _ (ends A h8 i).1 (ends A h8 i).2 ((inj A h8).ne (by revert i; decide))

private theorem within {u v : Fin 8} (h8 : A.rim.size=8) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (adj : VoronoiAdjacent d (site A h8 u) (site A h8 v)) :
    v=u+1 ∨ u=v+1 ∨ v=u+2 ∨ u=v+2 :=by
  obtain ⟨ne,y,h₁,h₂⟩:=adj
  have bound:=Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (show sqDist (d (site A h8 u)) y≤upperRadius^2 by rw [sqDist_swap]; exact cell_distance_le hn.covering h₁)
    (show sqDist (d (site A h8 v)) y≤upperRadius^2 by rw [sqDist_swap]; exact cell_distance_le hn.covering h₂)
  have offsets : ∀ a b : Fin 8,a≠b → ¬(b=a+1 ∨ a=b+1 ∨ b=a+2 ∨ a=b+2) →
      ∃ k : Fin 6,3≤k.val ∧ b=a+(k.val:Fin 8) :=by decide
  by_contra other
  obtain ⟨k,kl,e⟩:=offsets u v (fun h=>ne (congrArg _ h)) other
  have forbid:=DiskCovering.N28.Lower.B17.K8.EightChords.no_long A h8 hu hn u k.val kl (by omega)
  exact (not_lt_of_ge bound) (by simpa only [point,Fin.ofNat_eq_cast,Nat.cast_zero,add_zero,←e] using forbid)

theorem shell_only (h8 : A.rim.size=8) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (noEar : ∀ i,¬Ear A h8 i)
    {i j : Fin 8} (h : VoronoiAdjacent d (site A h8 i) (site A h8 j)) : j=i+1 ∨ i=j+1 :=by
  have skip (a : Fin 8) (ad : VoronoiAdjacent d (site A h8 a) (site A h8 (a+2))) : False :=by
    have right:=consecutive A h8 (a+1)
    rw [show a+1+1=a+2 by rw [add_assoc]; rfl] at right
    exact noEar a (Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face A.diagram.normalized hp
      (consecutive A h8 a) right (B16.LowDegree.InsideDegree.symm ad))
  rcases within A h8 hu hn h with h|h|h'|h'
  · exact Or.inl h
  · exact Or.inr h
  · exact (skip i (h' ▸ h)).elim
  · exact (skip j (h' ▸ B16.LowDegree.InsideDegree.symm h)).elim

theorem standard (h8 : A.rim.size=8) (i : Fin 8) (f : VoronoiFace d) (hp : f∈patch A)
    (a : site A h8 i∈f.val) (b : site A h8 (i+1)∈f.val) : f=row A h8 i :=by
  let e:Finset (Fin 28):={site A h8 i,site A h8 (i+1)}
  let Q:=originalBlock A.root
  have he : e∈edges d Q:=Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff ..).mpr (consecutive A h8 i),
    Finset.insert_subset_iff.mpr ⟨(on_shell A h8 i).1,
      Finset.singleton_subset_iff.mpr (on_shell A h8 (i+1)).1⟩⟩
  have hb : e∈boundaryPairs d Q :=by
    refine Finset.mem_image.mpr ⟨(site A h8 i,site A h8 (i+1)),?_,rfl⟩
    rw [A.rim.rim_complete]
    exact Finset.mem_image.mpr ⟨Fin.cast h8.symm i,Finset.mem_univ _,by simp [site,next A h8 i]⟩
  have hc:=original_edge_incidence A.diagram.normalized A.root A.rootDeep A.deep (by have :=A.ten; omega) e he
  rw [ite_eq_left hb] at hc
  apply Subtype.ext
  apply Finset.card_le_one.mp hc.le
  · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨f.property,(Finset.mem_filter.mp hp).2⟩,
      Finset.insert_subset_iff.mpr ⟨a, Finset.singleton_subset_iff.mpr b⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(row A h8 i).property,A.rim.inside_subset _⟩,
      Finset.insert_subset_iff.mpr ⟨(ends A h8 i).1,
        Finset.singleton_subset_iff.mpr (ends A h8 i).2⟩⟩

theorem row_deep (h8 : A.rim.size=8) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (noEar : ∀ i,¬Ear A h8 i) (i : Fin 8) :
    ∃ z∈deepSites d,(row A h8 i).val={site A h8 i,site A h8 (i+1),z} :=by
  let f:=row A h8 i
  let s:=site A h8
  obtain ⟨a,b⟩:=ends A h8 i
  have diff : s i≠s (i+1):=(consecutive A h8 i).1
  have sub : ({s i,s (i+1)}:Finset _)⊆f.val:=
    Finset.insert_subset_iff.mpr ⟨a, Finset.singleton_subset_iff.mpr b⟩
  have n:=Finset.card_sdiff_add_card_eq_card sub
  have sz : ({s i,s (i+1)}:Finset _).card=2:=Finset.card_pair diff
  have three:=f.card
  obtain ⟨v,hv⟩:=Finset.card_pos.mp (show 0<(f.val \ {s i,s (i+1)}).card by omega)
  obtain ⟨vf,sep⟩:=Finset.mem_sdiff.mp hv
  have va:s i≠v:=by rintro rfl; exact sep (by simp)
  have vb:s (i+1)≠v:=by rintro rfl; exact sep (by simp)
  have vq:=A.rim.inside_subset (Fin.cast h8.symm i) vf
  refine ⟨v,Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root vq,?_⟩,
    Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three A.diagram.normalized f diff va vb a b vf⟩
  intro isShell
  have hm:=Finset.mem_inter.mpr ⟨vq,isShell⟩
  rw [←A.rim.vertex_image] at hm
  obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hm
  let k:=Fin.cast h8 j
  have e : site A h8 k=v:=by simpa [site,k] using hj
  have left:=shell_only A h8 hu hn hp noEar
    (show VoronoiAdjacent d (s i) (s k) by rw [show s k=v from e]; exact B16.LowDegree.InsideDegree.in_face A f a vf va)
  have right:=shell_only A h8 hu hn hp noEar
    (show VoronoiAdjacent d (s (i+1)) (s k) by rw [show s k=v from e]; exact B16.LowDegree.InsideDegree.in_face A f b vf vb)
  have noTriangle : ∀ a t : Fin 8,¬((t=a+1 ∨ a=t+1) ∧ (t=a+1+1 ∨ a+1=t+1)) :=by decide
  exact noTriangle i k ⟨left,right⟩

end
end DiskCovering.N28.Lower.B17.K8.EightPatch
