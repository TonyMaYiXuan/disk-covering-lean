module

public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : DiskCovering.N28.Lower.Classification.OuterEar.Reading A Q E)

private theorem cast_chosen {a b : Nat} {rev : Bool} (L : Reading b A.rim.size rev) (eq : a=b) :
    chosen T ((UnmarkedRing.Reading.castSource eq L))=chosen T L := by subst a; rfl

/-- The physical single-ear price rows eliminate every marked ring except the
uniquely located omitted owner on the ten-shell word. -/
theorem ten_exception (h16 : C.count=16) (hE : Fintype.card (OwnerFace d)=1)
    (hs : (C.count,A.rim.size,DiskCovering.N28.Lower.Classification.SupportPrice.single A,DiskCovering.N28.Lower.Classification.SupportPrice.multiple A)∈DiskCovering.N28.Lower.Classification.SupportPrice.originalRows)
    (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius) {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (neighbors d z).card=4 ∨ (neighbors d z).card=5) :
    ∃ (rev : Bool) (S : Reading 10 A.rim.size rev) (O : Reading 16 C.count rev),
      raw T S=[1,2,1,2,1,2,1,2,2,2] ∧ (chosen T S).tip=13 ∧ DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus.Faces T S O := by
  obtain ⟨rev,S,O,rem,H⟩:=original T h16 hE hs hn hu hz hd
  have sizes : DiskCovering.N28.Lower.Classification.SupportPrice.originalRows.all (fun t=>decide (t.1=16→t.2.1=9 ∨ t.2.1=10 ∨ t.2.1=11))=true:=by native_decide
  have sz : A.rim.size = 9 ∨ A.rim.size = 10 ∨ A.rim.size = 11 :=
    (of_decide_eq_true (List.all_eq_true.mp sizes _ hs)) h16
  have atMost : A.rim.size ≤ 11 := by rcases sz with h | h | h <;> omega
  have h : exception (chosen T S)=true:=by
    by_contra! missed
    have fail : exception (chosen T S)=false:=by simpa using missed
    obtain ⟨b,good,dt,listed,eq⟩:=at_entry (eligible T S sz rem fail)
    exact b.excludes T S O H good dt listed eq h16 atMost hn hu hz hd
  obtain ⟨word,tip⟩:=Bool.and_eq_true_iff.mp h
  have w : raw T S=[1,2,1,2,1,2,1,2,2,2]:=beq_iff_eq.mp word
  have n : A.rim.size=10:=by simpa [raw] using congrArg List.length w
  let G:=(UnmarkedRing.Reading.castSource n.symm S)
  have mk : chosen T G=chosen T S:=cast_chosen T S n.symm
  have rs : raw T G=raw T S:=congrArg Entry.word mk
  obtain ⟨O',H'⟩:=DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus.actual_faces T G h16 (by decide : 0<10)
  exact ⟨rev,G,O',rs.trans w,by rw [mk];exact beq_iff_eq.mp tip,H'⟩

end
end DiskCovering.N28.Lower.B16.LowDegree.SingleEar
