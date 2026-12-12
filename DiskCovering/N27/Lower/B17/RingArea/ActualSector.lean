module

public import DiskCovering.N27.Lower.B17.RingArea.FanArea
meta import DiskCovering.N27.Lower.B17.RingArea.FanArea

@[expose] public section

namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.Circle (mirror)

open Residual.PhaseClosure DiskCovering.N27.Lower.Classification.ActualSectorFilling DiskCovering.N27.Lower.Classification.OuterFanProduct DiskCovering.N27.Lower.Classification.OuterFanGrammar
open scoped BigOperators

private theorem point_index {m : Nat} (hm : m=17) (b : Fin m) (t : Nat) (ht : t≤6) :
    (DiskCovering.N27.Lower.Classification.ShellArcData.point b t).val = (b.val+t)%17 := by
  subst m
  have rule : ∀ a : Fin 17, ∀ d : Fin 7,
      (DiskCovering.N27.Lower.Classification.ShellArcData.point a d.val).val = (a.val+d.val)%17 := by native_decide
  exact rule b ⟨t,by omega⟩

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
local instance : NeZero P.D.size := ⟨by have := P.D.size_ge_three; omega⟩
local instance : NeZero C.ownerCycle.count := ⟨ne_of_gt C.ownerCycle.count_pos⟩

def widthAt (j : Fin P.D.size) := width C P.D P.L (P.A.sectorIndex j)

theorem width_eq (j : Fin P.D.size) : widthAt P j = P.word.getD j.val 0 := by
  rw [widthAt,Residual.PhaseClosure.ActualCanonicalSector.width_binding]
  simp [Residual.PhaseClosure.ActualCanonicalParent.Data.word,Residual.PhaseClosure.ActualCanonicalTarget.word,List.getD]

theorem label_agrees (hc : C.ownerCycle.count=17) (j : Fin P.D.size) (hw : 0<widthAt P j)
    (t : Fin (DiskCovering.N27.Lower.Classification.ActualSectorLabels.count C P.D P.L (P.A.sectorIndex j))) :
    originalSectorLabel P.word j.val t.val =
      Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A j t := by
  have hlen : P.word.length = P.D.size := Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f
  have bound := DiskCovering.N27.Lower.Classification.ActualSectorLabels.count_bounds C P.D P.L (P.A.sectorIndex j) P.hp hw
  let src := DiskCovering.N27.Lower.Classification.SupportWordCensus.sourceSupport C.ownerCycle.count P.D.size C.ownerCycle.count_pos P.A.f.index j
  have hs := Residual.PhaseClosure.ActualCanonicalTarget.source_support C P.D P.A.f (Fin.cast hlen.symm j)
  change ((P.word.take j.val).sum%C.ownerCycle.count) = src.val at hs
  have ar : ((P.word.take j.val).sum%17)=src.val := by simpa only [hc] using hs
  refine Fin.addCases ?_ ?_ t
  · intro q
    have zero : q.val=0 := by have := q.isLt; omega
    simp only [originalSectorLabel,Fin.val_castAdd,zero,ite_true,Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel,
      Fin.addCases_left,hc,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    exact congrArg (fun n : Nat => Residual.PhaseClosure.CanonicalOII.label (17 + (j.val + 1) % n)) hlen
  · intro q
    have hi : q.val≤6 := by
      have hn := q.isLt
      dsimp only [DiskCovering.N27.Lower.Classification.ActualSectorLabels.count] at bound
      omega
    have eqv := point_index hc src q.val hi
    have hplus : ((P.word.take j.val).sum+q.val)%17=(DiskCovering.N27.Lower.Classification.ShellArcData.point src q.val).val := by
      rw [eqv,←ar,Nat.mod_add_mod]
    simp only [originalSectorLabel,Fin.val_natAdd,ite_eq_right (show 1+q.val ≠ 0 by omega),
      show 1+q.val-1=q.val by omega,oi,Fin.val_mk,hplus,
      Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel,Fin.addCases_right,src]

theorem port_agrees (hc : C.ownerCycle.count=17) (j : Fin P.D.size) (hw : 0<widthAt P j)
    (t : Fin (DiskCovering.N27.Lower.Classification.ActualSectorLabels.count C P.D P.L (P.A.sectorIndex j))) :
    point P hc (sectorPort P.word j.val t.val) = mirror P.A.reverse (C.centers
      (P.physical (Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A j t))) := by
  rw [←label_agrees P hc j hw t]
  by_cases ht : t.val=0
  · simp [sectorPort,originalSectorLabel,point,ht]
  · simp [sectorPort,originalSectorLabel,point,ht,certificateSum]

abbrev SectorFaces (w : List Nat) (i n : Nat) (g : Faces n) (z : Port → Point) (r : ℝ) : Prop :=
  ∀ t∈g, ∃ p : Point, ∀ j∈[t.1,t.2.1,t.2.2],
    sqDist p (z (sectorPort w i j.val))≤r^2 ∧
    sqDist p (z (sectorPort w i j.val))=sqDist p (z (sectorPort w i t.1.val))

/-- The actual triangulation supplies one equal-radius center per face.
Both endpoint orientation and local vertex labels come from the same P. -/
theorem sector_original (hc : C.ownerCycle.count=17) (j : Fin P.D.size) (hw : 0<widthAt P j) :
    ∃ g∈catalog (DiskCovering.N27.Lower.Classification.ActualSectorLabels.count C P.D P.L (P.A.sectorIndex j)),
      SectorFaces P.word j.val _ g (point P hc) C.coveringRadius := by
  obtain ⟨g,hg,hfaces⟩ := P.canonical_sector j hw
  refine ⟨g,hg,?_⟩
  intro t ht
  let label := Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A j
  let face := vertices (P.physical ∘ label) t
  have mem : face∈DiskCovering.N27.Lower.Classification.ActualOuterProduct.part C P.D P.L (P.A.sectorIndex j) := by
    rw [←hfaces]
    exact Finset.mem_image.mpr ⟨t,ht,rfl⟩
  obtain ⟨f,_,hf⟩ := Finset.mem_image.mp mem
  refine ⟨mirror P.A.reverse (C.faceWitness f),?_⟩
  intro q hq
  have L (i) (hi : i∈[t.1,t.2.1,t.2.2]) : P.physical (label i)∈f.val := by
    rw [hf]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> simp [face,vertices]
  rw [port_agrees P hc j hw q,port_agrees P hc j hw t.1,mirror_dist,mirror_dist]
  exact ⟨C.faceWitness_rods f (L q hq),C.faceWitness_equal_distance f (L q hq) (L t.1 (by simp))⟩

theorem sector_bound (hc : C.ownerCycle.count=17) (j : Fin P.D.size) (hw : 0<widthAt P j) :
    let n := DiskCovering.N27.Lower.Classification.ActualSectorLabels.count C P.D P.L (P.A.sectorIndex j)
    let v := fun i : Fin n => point P hc (sectorPort P.word j.val i.val)
    (∑ i : Fin n, cross (v i) (v (finRotate n i))) ≤
      2*(widthAt P j : ℝ)*DiskCovering.N27.Lower.Classification.Area14.faceCap*C.coveringRadius^2 := by
  obtain ⟨g,hg,hr⟩ := sector_original P hc j hw
  have bounds := DiskCovering.N27.Lower.Classification.ActualSectorLabels.count_bounds C P.D P.L (P.A.sectorIndex j) P.hp hw
  have h := FanArea.polygon_bound bounds g hg (fun i => point P hc (sectorPort P.word j.val i.val))
    C.coveringRadius (fun t ht => by
      obtain ⟨p,hp⟩ := hr t ht
      exact ⟨p,(hp _ (by simp)).1,(hp _ (by simp)).1,(hp _ (by simp)).1⟩)
  simpa only [DiskCovering.N27.Lower.Classification.ActualSectorLabels.count,widthAt,show ∀ x : Nat, 1+(x+1)-2=x by omega] using h

end
end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
