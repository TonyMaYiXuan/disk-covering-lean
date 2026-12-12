module

public import DiskCovering.N28.Lower.B16.LowDegree.FourStep.SingleEar
public import DiskCovering.N28.Lower.B16.LowDegree.RingResidual
public import DiskCovering.N28.Lower.Classification.ClippedAnnulus
meta import DiskCovering.N28.Lower.B16.LowDegree.FourStep.SingleEar
meta import DiskCovering.N28.Lower.B16.LowDegree.RingResidual

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Classification.AnnularOrbit
open DiskCovering.N28.Lower.Energy.Area.Annulus DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus DiskCovering.N28.Lower.B16.LowDegree.SupportHistogram
open scoped Classical BigOperators

noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : DiskCovering.N28.Lower.Classification.OuterEar.Reading A Q E)

theorem take_succ {k : Nat} {rev : Bool} (S : Reading k A.rim.size rev)
    (len : (raw T S).length = k) (i : Fin (raw T S).length) :
    ((raw T S).take (i.val + 1)).sum = run T S (Fin.cast len i) + T.advances (S.map (Fin.cast len i)) := by
  rw [List.take_succ_eq_append_getElem i.isLt, List.sum_append, List.sum_singleton]
  change ((raw T S).take i.val).sum + (raw T S)[i.val] = _
  have entry : (raw T S)[i.val] = T.advances (S.map (Fin.cast len i)) :=
    List.getElem_ofFn i.isLt
  rw [entry]
  rfl

def layout {k : Nat} {rev : Bool} (S : Reading k A.rim.size rev) (O : Reading 16 C.count rev)
    (H : DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus.Faces T S O) (h16 : C.count=16) (hk : k≤11) (tail : DiskCovering.N28.Lower.Energy.Area.Network.Site→Point) : Layout A (raw T S) := by
  have len : (raw T S).length=k:=by simp [raw]
  refine ⟨h16,by simpa only [len] using hk,rev,O,(UnmarkedRing.Reading.castSource len S),fun j=>?_,tail⟩
  rw [cast_edge]
  have hs := H.support (Fin.cast len j)
  rw [DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.support, take_succ T S len j]
  exact hs

theorem histogram (h16 : C.count=16) (hE : Fintype.card (OwnerFace d)=1)
    {k : Nat} (h : A.rim.size=k) (hk : 0<k) :
    let S:=DiskCovering.N28.Lower.Classification.AnnularOrbit.base A h
    let w:=raw T S
    w.sum=16 ∧ w.length=k ∧ singles w=DiskCovering.N28.Lower.Classification.SupportPrice.single A ∧ multiples w=DiskCovering.N28.Lower.Classification.SupportPrice.multiple A := by
  let S:=DiskCovering.N28.Lower.Classification.AnnularOrbit.base A h
  let w:=raw T S
  have len : w.length=k:=by simp [w,raw]
  have sum : w.sum=16:=by
    rw [show w=List.ofFn (fun i : Fin k=>T.advances (S.map i)) from rfl,List.sum_ofFn,S.map.sum_comp,T.total hE,h16]
  obtain ⟨O,H⟩:=DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus.actual_faces T S h16 hk
  let G:=(finCongr len).trans S.map
  have atEnd (i : Fin w.length) : A.supportOwner (G i)=O.map (endpoint w i) := by
    apply C.owner_injective
    rw [A.supportOwner_eq]
    change A.rim.support (S.edge (Fin.cast len i)) = C.owner (O.map (Fin.ofNat 16 (((raw T S).take (i.val+1)).sum)))
    rw [take_succ T S len i]
    exact H.support (Fin.cast len i)
  have freq (a : Fin 16) : frequency w a=A.multiplicity (O.map a) := by
    rw [DiskCovering.N28.Lower.Classification.ActualCentral.Frame.multiplicity,DiskCovering.N28.Lower.Classification.ActualCentral.Frame.fiber,←card_comp G]
    unfold frequency
    apply congrArg Finset.card
    ext i
    simp [atEnd,O.map.injective.eq_iff]
  refine ⟨sum,len,?_,?_⟩
  · change singles w = _
    simpa only [singles,DiskCovering.N28.Lower.Classification.SupportPrice.single,freq] using card_comp O.map (fun b=>A.multiplicity b=1)
  · change multiples w = _
    simpa only [multiples,DiskCovering.N28.Lower.Classification.SupportPrice.multiple,freq] using card_comp O.map (fun b=>2≤A.multiplicity b)

/-- A surviving marked competitor determines its orientation, raw outer step word,
and the exact slot of the single skipped owner. -/
theorem original (h16 : C.count=16) (hE : Fintype.card (OwnerFace d)=1)
    (hs : (C.count,A.rim.size,DiskCovering.N28.Lower.Classification.SupportPrice.single A,DiskCovering.N28.Lower.Classification.SupportPrice.multiple A)∈DiskCovering.N28.Lower.Classification.SupportPrice.originalRows)
    (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius) {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (neighbors d z).card=4 ∨ (neighbors d z).card=5) :
    ∃ (rev : Bool) (S : Reading A.rim.size A.rim.size rev) (O : Reading 16 C.count rev),
      raw T S∈DiskCovering.N28.Lower.B16.LowDegree.RingResidual.banks A.rim.size ∧ DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus.Faces T S O := by
  have sizes : DiskCovering.N28.Lower.Classification.SupportPrice.originalRows.all (fun t=>decide (t.1=16→t.2.1=9 ∨ t.2.1=10 ∨ t.2.1=11))=true:=by native_decide
  have shape:=(of_decide_eq_true (List.all_eq_true.mp sizes _ hs)) h16
  let k:=A.rim.size
  change k=9 ∨ k=10 ∨ k=11 at shape
  have pos : 0<k := by omega
  let : NeZero k:=⟨Nat.ne_of_gt pos⟩
  let B:=DiskCovering.N28.Lower.Classification.AnnularOrbit.base A (k:=k) rfl
  let w:=raw T B
  obtain ⟨sum,len,si,mu⟩:=histogram T h16 hE (k:=k) rfl pos
  change w.sum=16 at sum
  change w.length=k at len
  change singles w=DiskCovering.N28.Lower.Classification.SupportPrice.single A at si
  change multiples w=DiskCovering.N28.Lower.Classification.SupportPrice.multiple A at mu
  have accept : DiskCovering.N28.Lower.B16.LowDegree.WordCells.supported w=true:=by
    apply decide_eq_true
    simpa only [len,si,mu,h16] using hs
  have digits (u : Nat) (hu : u∈w) : u≤3:=by
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hu
    exact DiskCovering.N28.Lower.B16.LowDegree.FourStep.at_most_three_with_ear A hn h16 T _
  obtain ⟨m,st,hit⟩:=DiskCovering.N28.Lower.B16.LowDegree.RingResidual.lookup w shape len sum digits accept
  obtain ⟨S,rs⟩:=reindex_slots A T.advances (k:=k) rfl m (len ▸ st)
  change raw T S=m.word w at rs
  rw [←rs] at hit
  obtain ⟨O,H⟩:=DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus.actual_faces T S h16 pos
  let L:=layout T S O H h16 (by omega) (fun _=>(0,0))
  rcases hit with (h|h|h)|rem
  · exact (DiskCovering.N28.Lower.B16.LowDegree.WeakNine.excludes h L hn hu hz hd).elim
  · exact (DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing.excludes_ten h L hn hu hz hd).elim
  · exact (DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing.excludes_eleven h L hn hu hz hd).elim
  · exact ⟨m.flip,S,O,rem,H⟩

end
end DiskCovering.N28.Lower.B16.LowDegree.SingleEar
