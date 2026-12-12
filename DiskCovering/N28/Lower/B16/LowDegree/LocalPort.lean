module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B16.LowDegree.RimBudget
public import DiskCovering.N28.Lower.B16.LowDegree.PortBalance
public import DiskCovering.N28.Lower.B16.LowDegree.EarTip

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.LocalPort
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length sqNorm)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading B15.BoundaryBand DiskCovering.N28.Lower.B16.LowDegree.BoundaryBand DiskCovering.N28.Lower.B16.LowDegree.MarkedRing DiskCovering.N28.Lower.B16.LowDegree.WeakNine DiskCovering.N28.Lower.B16.LowDegree.CentralPorts

structure Port (k : Nat) where
  start : Fin k
  kind : Fin 3
  deriving DecidableEq

namespace Port
variable {k : Nat} [NeZero k] (p : Port k)
def length := if p.kind=0 then 1 else p.kind.val+2
def steps := (List.range p.length).map fun j => p.start+Fin.ofNat k j
def shell (j : Fin k) := siteAt (32+j.val)
def top := if p.kind=0 then shell (p.start+2) else siteAt (32+k)
def cut :=
  if p.kind=0 then DiskCovering.N28.Lower.B16.LowDegree.PortBalance.polygon (((List.finRange k).erase (p.start+1)).map shell)
  else DiskCovering.N28.Lower.B16.LowDegree.PortBalance.polygon (((List.range (k-p.length+1)).map (fun j => shell (p.start+Fin.ofNat k (p.length+j))))++[p.top])
def edges := p.steps.map (fun j => (shell j,shell (j+1)))
def localShapes :=
  (p.steps.map (fun j => Shape.face (shell j) (shell (j+1)) p.top))++
  [.area p.cut ((22-(k:ℚ)-p.length)*triangleCap)]
def radial : Charge→Bool
  | .upperNorm a _ cap => decide (k=11 ∧ p.kind≠0 ∧ a=p.top ∧ cap=(5-1/U)^2)
  | _ => false
def fourTip (w : List Nat) : Charge→Bool
  | .upperArea arcs _ cap => decide (p.kind=0 ∧ w.getD (p.start+1).val 0=1 ∧ arcs=cycle 16 16 ∧ cap=38*triangleCap-1196/1000)
  | _ => false
def accepts (w : List Nat) (q : Charge) := (p.fourTip w q || p.radial q) ||
  (
  DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.allowed w q || (shape q).any (fun h => p.localShapes.contains h))
def valid : Bool := decide p.steps.Nodup && DiskCovering.N28.Lower.B16.LowDegree.PortBalance.agrees
  (p.cut++DiskCovering.N28.Lower.B16.LowDegree.PortBalance.triangles p.top p.edges) (cycle 32 k)
end Port

noncomputable section
open scoped Classical BigOperators
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {k : Nat} [NeZero k] {rev : Bool} (S : Reading k A.rim.size rev) (p : Port k)

/-- A shell ear is specified by its actual two-step edge, and a fan by
the original deep center adjacent to both ends of each selected rim edge. -/
def Occurs : Prop := if p.kind=0 then
    VoronoiAdjacent d (label A S p.start) (label A S (p.start+2))
  else ∃ z∈deepSites d,∀ j∈p.steps,VoronoiAdjacent d (label A S j) z ∧ VoronoiAdjacent d (label A S (j+1)) z

theorem next (j : Fin k) : VoronoiAdjacent d (label A S j) (label A S (j+1)) := by
  have forward (a : Fin A.rim.size) : VoronoiAdjacent d (A.rim.vertex a) (A.rim.vertex (finRotate _ a)) := by
    let f:=A.rim.insideFace a
    obtain ⟨t,K⟩ := Minimality.TwoSideCapacity.corner_of_edge A.diagram.normalized f (A.rim.inside_edge a)
    exact DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.in_face A f (by rw [K.vertices]; simp) (by rw [K.vertices]; simp) K.ia
  cases rev
  · have hs : S.map (j+1)=finRotate _ (S.map j) := by simpa [finRotate_apply] using S.step j
    simpa only [label,hs] using forward (S.map j)
  · have hs : finRotate _ (S.map (j+1))=S.map j := by simpa [finRotate_apply] using S.step j
    simpa only [label,hs] using DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.symm (forward (S.map (j+1)))

theorem occurs_data (h : Occurs S p) : ∃ z∈originalBlock A.root,
    (p.kind=0 → z=label A S (p.start+2)) ∧ (p.kind≠0 → z∈deepSites d) ∧
    ∀ j∈p.steps,VoronoiAdjacent d (label A S j) z ∧ VoronoiAdjacent d (label A S (j+1)) z := by
  by_cases ear : p.kind=0
  · refine ⟨_,(Finset.mem_inter.mp (A.rim.vertex_mem (S.map (p.start+2)))).1,fun _=>rfl,fun ne=>False.elim (ne ear),?_⟩
    intro j hj
    have pos : j=p.start := by simpa [Port.steps,Port.length,ear] using hj
    subst j
    have face : VoronoiAdjacent d (label A S p.start) (label A S (p.start+2)) := by
      unfold Occurs at h
      rw [ite_eq_left ear] at h
      exact h
    refine ⟨face,?_⟩
    change VoronoiAdjacent d (label A S (p.start+1)) (label A S (p.start+2))
    rw [←DiskCovering.N28.Lower.B16.LowDegree.EarTip.step_twice p.start]
    exact next S (p.start+1)
  · obtain ⟨z,hz,hg⟩:=show ∃ z∈deepSites d,∀ j∈p.steps,VoronoiAdjacent d (label A S j) z ∧
        VoronoiAdjacent d (label A S (j+1)) z by simpa [Occurs,ear] using h
    exact ⟨z,A.deep hz,fun eq=>False.elim (ear eq),fun _=>hz,hg⟩

/-- Distinct sectors of one deep vertex in the source represent distinct
original triangles. The ear has only one selected sector. -/
theorem distinct (hsize : 3≤k) (hp : PrivateWitnesses d σ) (v : p.valid=true) {z : Fin 28}
    (hz : z∈originalBlock A.root) (deep : p.kind≠0 → z∈deepSites d)
    (g : ∀ j∈p.steps,VoronoiAdjacent d (label A S j) z ∧ VoronoiAdjacent d (label A S (j+1)) z) :
    (p.steps.map (inner A S)).Nodup := by
  by_cases ear : p.kind=0
  · simp [Port.steps,Port.length,ear]
  have ns (j : Fin k) : label A S j≠z := by
    intro h
    exact (Finset.mem_sdiff.mp (deep ear)).2 (h ▸ (Finset.mem_inter.mp (A.rim.vertex_mem (S.map j))).2)
  have inj : Function.Injective (label A S) := A.rim.vertex.injective.comp S.map.injective
  unfold Port.valid at v
  refine List.Nodup.map_on ?_ (of_decide_eq_true (Bool.and_eq_true_iff.mp v).1)
  intro i hi j hj e
  have faces (t : Fin k) (ht : t∈p.steps) : (inner A S t).val={label A S t,label A S (t+1),z} := by
    simpa only [finRotate_apply] using (actual A S hp t hz (g t ht).1 (by simpa only [finRotate_apply] using (g t ht).2)).1
  have eq : ({label A S i,label A S (i+1),z}:Finset _)={label A S j,label A S (j+1),z} := by
    rw [←faces i hi,←faces j hj,e]
  have pick (x : Fin k) (h : label A S x∈({label A S i,label A S (i+1),z}:Finset _)) :
      x=j ∨ x=j+1 := by
    rw [eq] at h
    simpa only [Finset.mem_insert,Finset.mem_singleton,ns,or_false,inj.eq_iff] using h
  rcases pick i (by simp) with h|h
  · exact h
  rcases pick (i+1) (by simp) with e|e
  · have no : ((2:Fin k).val)=2 := by
      change 2%k=2
      exact Nat.mod_eq_of_lt (by omega)
    have t : j+(2:Fin k)=j := by calc
      j+2 = (j+1)+1 := (DiskCovering.N28.Lower.B16.LowDegree.EarTip.step_twice j).symm
      _ = j := by rw [←h,e]
    have zero : (2:Fin k)=0 := add_left_cancel (show j+2=j+0 by simpa using t)
    rw [zero] at no; simp at no
  · exact add_right_cancel e

theorem physical (h16 : C.count=16) (hk : 3≤k ∧ k≤11) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    (hp : PrivateWitnesses d σ) {x : Fin 28} (hx : x∉unitBoundaryCells d)
    (hdeg : (neighbors d x).card=4 ∨ (neighbors d x).card=5)
    (v : p.valid=true) (sw : coversSlots (DiskCovering.N28.Lower.Classification.AnnularReading.word A S)=true) (h : Occurs S p) :
    ∃ Y : Site→Point,∀ q,p.accepts (DiskCovering.N28.Lower.Classification.AnnularReading.word A S) q=true → q.Physical Y := by
  obtain ⟨z,hz,atEar,atFan,g⟩:=occurs_data S p h
  obtain ⟨O,H⟩:=DiskCovering.N28.Lower.Classification.AnnularReading.actual_faces A S h16 (by omega) Q ho
  let w:=DiskCovering.N28.Lower.Classification.AnnularReading.word A S
  let T:=layoutWith S O H h16 hk.2 (fun _=>reflected rev (d z))
  have len : w.length=k := DiskCovering.N28.Lower.Classification.AnnularReading.word_length A S
  have read (i : Fin k) : T.point (Port.shell i)=reflected rev (d (label A S i)) := by
    let j : Fin w.length:=Fin.cast len.symm i
    have eq:=T.shellSite j
    change T.point (Port.shell i)=_
    simpa only [T,j,layoutWith,cast_map,Fin.cast_cast,Fin.cast_refl,Fin.val_cast,id_eq,Port.shell,label] using eq
  have top : T.point p.top=reflected rev (d z) := by
    by_cases ear : p.kind=0
    · rw [Port.top, ite_eq_left ear, read, ←atEar ear]
    · have bound : 32+k<86 := by omega
      simp [Port.top,ear,T,UnmarkedRing.Layout.point,siteAt,Fin.ofNat,Nat.mod_eq_of_lt bound,layoutWith,
        show ¬32+k<16 by omega,show ¬32+k<32 by omega]
  have vf (i : Fin k) (hi : i∈p.steps) : (inner A S i).val={label A S i,label A S (i+1),z} ∧
      shoelace (T.point (Port.shell i)) (T.point (Port.shell (i+1))) (T.point p.top)=Geometry.UnitDiskVoronoi.VoronoiStarArea.area (inner A S i) := by
    simpa only [read,top,finRotate_apply] using actual A S hp i hz (g i hi).1 (by simpa only [finRotate_apply] using (g i hi).2)
  have shellArea : DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 32 k) T.point=DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.shellArea A := by
    rw [UnmarkedRing.Layout.cycle_points T.point (fun i => reflected rev (d (label A S i))) read]
    change ((∑ i, cross (reflected rev (d (A.rim.vertex (S.map i))))
      (reflected rev (d (A.rim.vertex (S.map (finRotate k i))))))/2) = _
    rw [area_read S (fun i=>d (A.rim.vertex i))]
    rfl
  have cutBound : DiskCovering.N28.Lower.Energy.Area.Network.area p.cut T.point≤((22:ℝ)-k-p.length)*(triangleCap:ℝ)*upperRadius^2 := by
    have chain:=DiskCovering.N28.Lower.B16.LowDegree.PortBalance.sound _ _ (Bool.and_eq_true_iff.mp v).2 T.point
    rw [DiskCovering.N28.Lower.B16.LowDegree.PortBalance.area_append,DiskCovering.N28.Lower.B16.LowDegree.PortBalance.sum_triangles,shellArea] at chain
    have fs : (p.edges.map (fun e => shoelace (T.point e.1) (T.point e.2) (T.point p.top)))=
        ((p.steps.map (inner A S)).map Geometry.UnitDiskVoronoi.VoronoiStarArea.area) := by
      simp only [Port.edges,List.map_map]
      apply List.map_congr_left
      intro i hi
      exact (vf i hi).2
    rw [fs] at chain
    have limit:=rest A h16 Q hn (p.steps.map (inner A S)) (distinct S p hk.1 hp v hz atFan g) (by
      rintro _ hf
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,A.rim.inside_subset _⟩)
    have sz : k=A.rim.size := by simpa using Fintype.card_congr S.map
    have steps_length : p.steps.length = p.length := by simp [Port.steps]
    rw [List.length_map, steps_length, ←sz] at limit
    linarith only [chain,limit]
  refine ⟨T.point,fun q hq => ?_⟩
  unfold Port.accepts at hq
  rcases Bool.or_eq_true_iff.mp hq with exceptional|others
  · rcases Bool.or_eq_true_iff.mp exceptional with four|radial
    · cases q <;> simp only [Port.fourTip,Bool.false_eq_true] at four
      case upperArea arcs price cap =>
        obtain ⟨ear,one,rfl,rfl⟩:=of_decide_eq_true four
        let m:=p.start+1
        have step : A.advance (S.map m)=1 := by
          change (List.ofFn (fun i : Fin k => A.advance (S.map i))).getD m.val 0 = 1 at one
          have hi : m.val < (List.ofFn (fun i : Fin k => A.advance (S.map i))).length := by
            simpa only [List.length_ofFn] using m.isLt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
            List.getElem_ofFn] at one
          exact one
        have ac := show VoronoiAdjacent d (label A S p.start) (label A S (p.start+2)) by
          unfold Occurs at h
          rw [ite_eq_left ear] at h
          exact h
        have deg:=DiskCovering.N28.Lower.B16.LowDegree.EarTip.degree S hp Q p.start (next S _) (by
          simpa only [DiskCovering.N28.Lower.B16.LowDegree.EarTip.step_twice] using next S (p.start+1)) ac step
        have nz:=mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem (S.map m))).1)
        have bound:=DiskCovering.N28.Lower.B16.LowDegree.EarTip.outer A h16 hu hp nz deg
        change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_
        rw [UnmarkedRing.Layout.cycle_points T.point _ T.owner]
        change ((∑ i, cross (reflected rev (d (C.owner (O.map i))))
          (reflected rev (d (C.owner (O.map (finRotate 16 i))))))/2) ≤ _
        rw [area_read O (fun a => d (C.owner a))]
        change _ ≤ ((38 * triangleCap - 1196/1000 : ℚ) : ℝ) * upperRadius^2
        push_cast
        simpa only [DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea,(boundary_next_eq_finRotate C)] using bound
    · cases q <;> simp only [Port.radial,Bool.false_eq_true] at radial
      case upperNorm a price cap =>
        obtain ⟨len11,fan,rfl,rfl⟩:=of_decide_eq_true radial
        have sz : k=A.rim.size := by simpa using Fintype.card_congr S.map
        obtain ⟨_,y,hy,bound⟩:=DiskCovering.N28.Lower.B16.LowDegree.RimBudget.eleven_le A h16 hu (sz.symm.trans len11)
        have zy : z=y := by simpa only [hy,Finset.mem_singleton] using atFan fan
        change sqNorm (T.point p.top)≤_
        rw [top,zy]
        have same : sqNorm (reflected rev (d y))=sqNorm (d y) := by cases rev <;> simp [reflected,reflect_norm]
        rw [same]
        have right : (((5-1/U)^2:ℚ):ℝ)*(U:ℝ)^2=(5*upperRadius-1)^2 := by norm_num [U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadius,upperRadiusQ]
        rw [right]; exact bound
  rcases Bool.or_eq_true_iff.mp others with basic|additional
  · exact physical_points_with S O H _ h16 hk.2 ho hn hu hx hdeg sw q basic
  obtain ⟨s,eq,yes⟩:=(Option.any_eq_true _ _).mp additional
  apply (physical_iff eq T.point).mpr
  rcases List.mem_append.mp (List.contains_iff_mem.mp yes) with tri|cut
  · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp tri
    change ∃ u : Point, _ 
    simp only [read,top]
    exact witness hn _ (vf i hi).1 rev
  · obtain rfl:=List.mem_singleton.mp cut
    change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_
    push_cast
    exact cutBound

end
end DiskCovering.N28.Lower.B16.LowDegree.LocalPort
