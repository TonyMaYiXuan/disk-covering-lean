module

public import DiskCovering.N28.Lower.B16.K10.Core.Source
public import DiskCovering.N28.Lower.B16.K10.Core.Physical
public import DiskCovering.N28.Lower.Classification.ActualCompetitor

@[expose] public section

namespace DiskCovering.N28.Lower.B16.K10.Core.TenCore
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Basic.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open K9.NineShellGraph DiskCovering.N28.Lower.B16.CandidateEdges DiskCovering.N28.Lower.Classification.AnnularReading
open scoped Classical
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

private def site (L : Layer A) (O : Reading 16 C.count false) (j : Fin 28) : Fin 28 :=
  if h : j.val<16 then C.owner (O.map ⟨j.val,h⟩)
  else if h' : j.val<26 then L.shell ⟨j.val-16,by omega⟩
  else L.deep ⟨j.val-26,by omega⟩

theorem chart (L : Layer A) (h16 : C.count=16) (Q : originalBlock A.root=interiorSites d)
    (h10 : A.rim.size=10) (hd : ∀ z∉unitBoundaryCells d,6≤(neighbors d z).card)
    (s : CoreGraph) (hs : Original L s) : Nonempty (IndexedChart C s.Edge) := by
  let ho := DiskCovering.N28.Lower.B16.FlatLayers.no_ear_of_ten A h16 Q h10 hd
  have adv (i) : A.advance i=5-inside A (A.rim.vertex i) := by
    have hs := DiskCovering.N28.Lower.B16.FlatLayers.advances_of_ten A h16 Q h10 hd i
    unfold inside
    omega
  let S : Reading 10 A.rim.size false := ⟨L.read,L.next⟩
  obtain ⟨O,head,_⟩ := exists_bounds A S h16 (by decide) Q ho
  have hO (i : Shell) (j : Fin (A.advance (L.read i)+1)) :
      A.ownerAt Q (L.read i) j=O.map (Fin.ofNat 16 (((word A S).take i.val).sum+j.val)) := by
    rw [←adds,←head]
    simp only [Bool.false_eq_true,ite_false,move,left]
    simpa only [next_eq_rotate C] using A.ownerAt_iterate Q ho (L.read i) j
  let P := site L O
  have step (i : Fin 16) : O.map (i+1)=C.next (O.map i) := by
    rw [next_eq_rotate C]
    simpa only [finRotate_apply,Bool.false_eq_true,ite_false] using O.step i
  have own (i : Fin 16) : P (outer i)=C.owner (O.map i) := by simp [P,site,outer,i.isLt]
  have sh (i : Shell) : P (shellSite i)=L.shell i := by
    simp [P,site,shellSite,show ¬16+i.val<16 by omega,show 16+i.val<26 by omega]
  have dp (c : Fin 2) : P (deepSite c)=L.deep c := by
    simp [P,site,deepSite,show ¬26+c.val<16 by omega,show ¬26+c.val<26 by omega]
  have av (i : Shell) : A.advance (L.read i)=s.advance i := (adv _).trans (congrArg (5-·) (hs.degree i).symm)
  have hw : word A S=List.ofFn s.advance := congrArg List.ofFn (funext av)
  refine ⟨⟨O.map,step,P,own,fun a b he => ?_⟩⟩
  rcases he with ⟨i,h⟩|⟨i,j,had,h⟩|⟨i,c,had,h⟩|⟨had,h⟩|⟨i,j,hj,h⟩
  · apply of_pair h
    rw [own,own,finRotate_apply,step]
    exact (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent C) (by omega) _
  · apply of_pair h
    rw [sh,sh]
    exact (hs.ss i j).mp had
  · apply of_pair h
    rw [dp,sh]
    exact (hs.sd c i).mp had
  · apply of_pair h
    rw [dp,dp]
    exact hs.dd.mp had
  · apply of_pair h
    rw [sh,own]
    let u : Fin (A.advance (L.read i)+1) := ⟨j.val,by rw [av]; omega⟩
    have ha := hO i u
    rw [hw] at ha
    change A.ownerAt Q (L.read i) u=O.map (Fin.ofNat 16 (s.prefix i+j.val)) at ha
    rw [←ha]
    exact at_slot Q (L.read i) u

theorem excludes_ten {d : Fin 28 → Point} {σ : ℝ} (A : DiskCovering.N28.Lower.Classification.ActualCompetitor d σ)
    (F : Frame d σ A.diagram.cycle) (hp : PrivateWitnesses d σ) (h16 : A.diagram.cycle.count=16)
    (Q : originalBlock F.root=interiorSites d) (h10 : F.rim.size=10) (h2 : (deepSites d).card=2)
    (h6 : ∀ z∈interiorSites d,(neighbors d z).card=6) : False := by
  have hd : ∀ z∉unitBoundaryCells d,6≤(neighbors d z).card := fun z hz =>
    (h6 z (mem_interiorSites.mpr hz)).ge
  let L := Layer.of_counts F h10 h2
  obtain ⟨s,hs,ha⟩ := source L h16 Q h10 h2 hd hp
  obtain ⟨G⟩ := chart L h16 Q h10 hd s hs
  obtain ⟨w,hw,⟨T⟩⟩ := match_chart s ha G h16
  exact (DiskCovering.N28.Lower.B16.K10.Core.FlatPlacement.Placement.excludes_ten T) A.normalized hp A.diagram.normalized hw

end
end DiskCovering.N28.Lower.B16.K10.Core.TenCore
