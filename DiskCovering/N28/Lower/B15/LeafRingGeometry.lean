module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B15.LeafInventory

@[expose] public section

namespace DiskCovering.N28.Lower.B15.LeafRingGeometry
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius)
open Geometry.Basic (cross length sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Classification.AnnularReading B16.LowDegree.UnmarkedRing
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle)
open Geometry.Basic.OrthogonalPhase
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} {A : Frame d σ C}
structure Layout {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C) (word : List ℕ) where
  fifteen : C.count=15
  width : word.length≤11
  reverse : Bool
  outer : Reading 15 C.count reverse
  shell : Reading word.length A.rim.size reverse
  support : ∀ j,A.rim.support (shell.edge j)=C.owner (outer.map (DiskCovering.N28.Lower.Energy.Area.Annulus.Leaf.support word j))

namespace Layout
variable {word : List ℕ} (L : Layout A word)

def point (s : Site) : Point :=
  if h : s.val<15 then reflected L.reverse (C.switch (L.outer.edge ⟨s.val,h⟩))
  else if h' : s.val<30 then reflected L.reverse (d (C.owner (L.outer.map ⟨s.val-15,by omega⟩)))
  else if h'' : s.val<30+word.length then reflected L.reverse (d (A.rim.vertex (L.shell.map ⟨s.val-30,by omega⟩)))
  else if h : s.val<30+2*word.length then
    reflected L.reverse (A.rim.outsideFace (L.shell.edge ⟨s.val-(30+word.length),by omega⟩)).witness
  else (0,0)

theorem anchor (i : Fin 15) : L.point (siteAt i.val)=reflected L.reverse (C.switch (L.outer.edge i)) := by
  have h : i.val<86 := by omega
  simp [point,siteAt,Fin.ofNat,Nat.mod_eq_of_lt h,i.isLt]
theorem owner (i : Fin 15) : L.point (siteAt (15+i.val))=reflected L.reverse (d (C.owner (L.outer.map i))) := by
  have h : 15+i.val<86 := by omega
  have h' : 15+i.val<30 := by omega
  simp [point,siteAt,Fin.ofNat,Nat.mod_eq_of_lt h,h',show ¬15+i.val<15 by omega]
theorem shellSite (i : Fin word.length) : L.point (siteAt (30+i.val))=reflected L.reverse (d (A.rim.vertex (L.shell.map i))) := by
  have hk:=L.width
  have h : 30+i.val<86 := by omega
  simp [point,siteAt,Fin.ofNat,Nat.mod_eq_of_lt h,show ¬30+i.val<15 by omega,show ¬30+i.val<30 by omega,i.isLt]

theorem face_legs (j : Fin word.length) (hc : NormalizedCover d upperRadius) :
    let p := reflected L.reverse (A.rim.outsideFace (L.shell.edge j)).witness
    sqDist p (L.point (siteAt (30+j.val))) =
        sqDist p (L.point (siteAt (15+(DiskCovering.N28.Lower.Energy.Area.Annulus.Leaf.support word j).val))) ∧
      sqDist p (L.point (siteAt (30+j.val)))=sqDist p (L.point (siteAt (30+(j.val+1)%word.length))) ∧
      sqDist p (L.point (siteAt (30+j.val)))≤upperRadius^2 := by
  dsimp only
  let k := L.shell.edge j
  let f := A.rim.outsideFace k
  have hf := A.rim.outside_vertices k
  rw [L.support j] at hf
  have hs (v) (hv : v∈f.val) := f.witness_mem hc.no_three_collinear v hv
  have h0 := hs _ (by rw [hf]; exact Finset.mem_insert_self _ _)
  have h1 := hs (A.rim.vertex (finRotate A.rim.size k)) (by rw [hf]; simp)
  have h2 := hs (C.owner (L.outer.map (DiskCovering.N28.Lower.Energy.Area.Annulus.Leaf.support word j))) (by rw [hf]; simp)
  have e0 := le_antisymm (h0.2 _) (h2.2 _)
  have e1 := le_antisymm (h0.2 _) (h1.2 _)
  have e2 := le_antisymm (h1.2 _) (h2.2 _)
  have r0 := cell_distance_le hc.covering h0
  have r1 := cell_distance_le hc.covering h1
  rw [←Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val j,L.shellSite,L.owner,L.shellSite]
  simp only [reflected_distance]
  change
    sqDist f.witness (d (A.rim.vertex (L.shell.map j))) =
      sqDist f.witness (d (C.owner (L.outer.map (DiskCovering.N28.Lower.Energy.Area.Annulus.Leaf.support word j)))) ∧
    sqDist f.witness (d (A.rim.vertex (L.shell.map j))) =
      sqDist f.witness (d (A.rim.vertex (L.shell.map (finRotate word.length j)))) ∧
    sqDist f.witness (d (A.rim.vertex (L.shell.map j))) ≤ upperRadius^2
  have st := L.shell.step j
  by_cases hr : L.reverse = true
  · simp only [k,Classification.AnnularReading.Reading.edge,hr,ite_true] at e1 e2 r1 st
    rw [st] at e1 e2 r1
    exact ⟨e2,e1.symm,r1⟩
  · simp only [k,Classification.AnnularReading.Reading.edge,hr,Bool.false_eq_true,ite_false] at e0 e1 r0 st
    rw [st]
    exact ⟨e0,e1,r0⟩

theorem witness (j : Fin word.length) : L.point (siteAt (30+word.length+j.val))=
    reflected L.reverse (A.rim.outsideFace (L.shell.edge j)).witness := by
  have bound := L.width
  have hi : 30+word.length+j.val<86 := by omega
  have lo : ¬ 30+word.length+j.val<30+word.length := by omega
  simp [point,siteAt,Fin.ofNat,Nat.mod_eq_of_lt hi,lo,
    show ¬30+word.length+j.val<15 by omega,show ¬30+word.length+j.val<30 by omega,
    show 30+word.length+j.val<30+2*word.length by omega]

def ownerBound (_L : Layout A word) : Prop :=
  (∑ i,cross (d (C.owner i)) (d (C.owner (C.next i))))/2≤
    (39*(B16.LowDegree.ElevenShell.StarExclusion.triangleCap:ℝ)-81/50)*upperRadius^2

theorem owner_area (bound : L.ownerBound) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 15 15) L.point≤(39*(B16.LowDegree.ElevenShell.StarExclusion.triangleCap:ℝ)-81/50)*upperRadius^2 := by
  rw [B16.LowDegree.UnmarkedRing.Layout.cycle_points _ _ L.owner,area_read L.outer (fun j => d (C.owner j))]
  unfold ownerBound at bound
  simpa only [boundary_next_eq_finRotate C] using bound

theorem shell_area (nq : (originalBlock A.root).card=12) (hu : σ≤upperRadius) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 30 word.length) L.point≤(22-(word.length:ℝ))*(B16.LowDegree.ElevenShell.StarExclusion.triangleCap:ℝ)*upperRadius^2 := by
  rw [B16.LowDegree.UnmarkedRing.Layout.cycle_points _ _ L.shellSite,area_read L.shell (fun j => d (A.rim.vertex j))]
  have he : word.length=A.rim.size := by simpa using Fintype.card_congr L.shell.map
  rw [he]
  exact B16.LowDegree.UnmarkedRing.twelve_block A nq.le hu

theorem ordered (hn : NormalizedCover d upperRadius) : Ordered (cycle 0 15) L.point := by
  obtain ⟨g,dom,tot,read⟩ := B16.LowDegree.UnmarkedRing.Layout.anchor_winding L.outer L.point L.anchor hn
  exact ⟨g,dom,tot,fun i => (read i).1⟩

theorem physical {s : Source} (T : Layout A s.word) (hc : NormalizedCover d upperRadius)
    (hu : σ≤upperRadius) (bd : T.ownerBound) (nq : (originalBlock A.root).card=12) :
    ∀ q∈DiskCovering.N28.Lower.Energy.Area.Annulus.Leaf.list s,q.Physical T.point := by
  have ow (i : Fin 15) : ∀ q∈DiskCovering.N28.Lower.Energy.Area.Annulus.Leaf.atOwner s i,q.Physical T.point := by
    intro q h
    simp only [DiskCovering.N28.Lower.Energy.Area.Annulus.Leaf.atOwner,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · change sqDist (T.point (siteAt i.val)) (T.point (siteAt (15+i.val))) =
          sqDist (T.point (siteAt i.val)) (T.point (siteAt (15+(i.val+1)%15))) ∧
        sqDist (T.point (siteAt i.val)) (T.point (siteAt (15+i.val)))≤(U:ℝ)^2
      rw [←Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i,T.anchor,T.owner,T.owner]
      simp only [reflected_distance]
      exact B16.LowDegree.UnmarkedRing.Layout.switch_pair T.outer hc i
    · change sqNorm (T.point (siteAt i.val))=1
      rw [T.anchor]
      by_cases hr : T.reverse = true <;> simp [reflected,hr,reflect_norm,C.switch_unit]
  have sh (j : Fin s.word.length) : (DiskCovering.N28.Lower.Energy.Area.Annulus.Leaf.atShell s j).Physical T.point := ⟨_,T.face_legs j hc⟩
  have rem : ∀ q∈DiskCovering.N28.Lower.Energy.Area.Annulus.Leaf.tails s,q.Physical T.point := by
    intro q h
    simp only [DiskCovering.N28.Lower.Energy.Area.Annulus.Leaf.tails,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤(((39*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-81/50):ℚ):ℝ)*(U:ℝ)^2
      push_cast
      exact T.owner_area bd
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤((((22:ℚ)-s.word.length)*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℚ):ℝ)*(U:ℝ)^2
      push_cast
      exact T.shell_area nq hu
    · exact T.ordered hc
  intro q hq
  rcases List.mem_append.mp hq with hq|hq
  · rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨ls,hls,hq⟩ := List.mem_flatten.mp hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hls
      exact ow i q hq
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
      exact sh j
  · exact rem q hq

end Layout

def from_original {k rev} {h15 : C.count=15} (W : DiskCovering.N28.Lower.B15.LeafWord.Word A h15)
    {w : List Nat} (S : Reading k A.rim.size rev) (wk : w=DiskCovering.N28.Lower.B15.LeafWord.entries A W S) (hk : 0<k) (ku : k≤11) :
    Layout A w := by
  have sz : w.length=k := by simp [wk,DiskCovering.N28.Lower.B15.LeafWord.entries]
  let H := Classification.AnnularReading.bounds_of_step A S W.width h15 hk W.step
  let O := H.choose
  have sup := H.choose_spec.2
  refine ⟨h15,by omega,rev,O,B16.LowDegree.UnmarkedRing.Reading.castSource sz S,?_⟩
  intro j
  rw [B16.LowDegree.UnmarkedRing.cast_edge]
  have hh := sup (Fin.cast sz j)
  simpa only [O,DiskCovering.N28.Lower.Energy.Area.Annulus.Leaf.support,Fin.val_cast,show List.ofFn (fun j => W.width (S.map j))=w from wk.symm] using hh

theorem excludes {r : DiskCovering.N28.Lower.Energy.Area.Annulus.Row} (hr : DiskCovering.N28.Lower.Energy.Area.Annulus.Valid .leaf15 r)
    (T : Layout A r.source.word) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    (bd : T.ownerBound) (nq : (originalBlock A.root).card=12) : False := by
  obtain ⟨_,qs,hqs,hcontra⟩ := hr
  change (if DiskCovering.N28.Lower.Energy.Area.Annulus.Leaf.valid r.source = true then some (DiskCovering.N28.Lower.Energy.Area.Annulus.Leaf.list r.source) else none) = some qs at hqs
  split at hqs
  · obtain rfl := Option.some.inj hqs
    exact hcontra T.point (T.physical hn hu bd nq)
  · contradiction

end
end DiskCovering.N28.Lower.B15.LeafRingGeometry
