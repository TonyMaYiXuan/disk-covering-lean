module

public import DiskCovering.N28.Lower.B16.LowDegree.DeepPayment
public import DiskCovering.N28.Lower.B16.LowDegree.InsideDegree

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.CentralPorts
open Root (upperRadius)
open Geometry.Basic (cross length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses cell_distance_le)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading B15.BoundaryBand DiskCovering.N28.Lower.B16.LowDegree.BoundaryBand
open DiskCovering.N28.Lower.B16.LowDegree.InsideDegree (in_face)
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

/-- The third vertex of the positive inside face is the unique central
common neighbor of the oriented rim edge. -/
theorem corner (hp : PrivateWitnesses d σ) (j : Fin A.rim.size) {z : Fin 28} (hz : z∈originalBlock A.root)
    (h₁ : VoronoiAdjacent d (A.rim.vertex j) z) (h₂ : VoronoiAdjacent d (A.rim.vertex (finRotate _ j)) z) :
    Minimality.TwoSideCapacity.Corner (A.rim.insideFace j) (A.rim.vertex j) (A.rim.vertex (finRotate _ j)) z := by
  let a:=A.rim.vertex j
  let b:=A.rim.vertex (finRotate _ j)
  let f:=A.rim.insideFace j
  obtain ⟨t,K⟩ := Minimality.TwoSideCapacity.corner_of_edge A.diagram.normalized f (A.rim.inside_edge j)
  have ma : a∈f.val := by rw [K.vertices]; simp [a]
  have mb : b∈f.val := by rw [K.vertices]; simp [b]
  have mt : t∈f.val := by rw [K.vertices]; simp
  have edge : VoronoiAdjacent d a b := in_face A f ma mb K.ia
  have hr : ({a,b}:Finset _)∈boundaryPairs d (originalBlock A.root) := by
    refine Finset.mem_image.mpr ⟨(a,b),?_,rfl⟩
    rw [A.rim.rim_complete]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have cnt:=DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.common_card A hp a b (A.rim.inside_subset j ma) (A.rim.inside_subset j mb) edge
  rw [ite_eq_left hr] at cnt
  have eq:=Finset.card_le_one.mp cnt.le t (Finset.mem_filter.mpr ⟨A.rim.inside_subset j mt,
      in_face A f ma mt K.ib,in_face A f mb mt K.ab⟩) z (Finset.mem_filter.mpr ⟨hz,h₁,h₂⟩)
  exact eq ▸ K

variable {k : Nat} {rev : Bool} (S : Reading k A.rim.size rev)

def label (j : Fin k) := A.rim.vertex (S.map j)
def inner (j : Fin k) := A.rim.insideFace (S.edge j)

/-- Reflection changes both the planar orientation and the choice of the
directed shell edge. The signed areas below therefore have the same sign
as their original Voronoi face. -/
theorem actual (hp : PrivateWitnesses d σ) (j : Fin k) {z : Fin 28} (hz : z∈originalBlock A.root)
    (h₁ : VoronoiAdjacent d (label A S j) z) (h₂ : VoronoiAdjacent d (label A S (finRotate _ j)) z) :
    (inner A S j).val={label A S j,label A S (finRotate _ j),z} ∧
    shoelace (reflected rev (d (label A S j))) (reflected rev (d (label A S (finRotate _ j))))
      (reflected rev (d z))=Geometry.UnitDiskVoronoi.VoronoiStarArea.area (inner A S j) := by
  cases rev
  · have st : S.map (finRotate _ j)=finRotate _ (S.map j) := S.step j
    have K:=corner A hp (S.map j) hz h₁ (by simpa only [label,st] using h₂)
    constructor
    · simpa only [inner,DiskCovering.N28.Lower.Classification.AnnularReading.Reading.edge,Bool.false_eq_true,ite_false,label,st] using K.vertices
    · change _=Minimality.TwoSideCapacity.area2 _/2
      simp only [inner,DiskCovering.N28.Lower.Classification.AnnularReading.Reading.edge,Bool.false_eq_true,ite_false,label,st,reflected,K.area,shoelace]
  · have st : finRotate _ (S.map (finRotate _ j))=S.map j := S.step j
    have K:=corner A hp (S.map (finRotate _ j)) hz h₂ (by simpa only [label,st] using h₁)
    constructor
    · simpa only [inner,DiskCovering.N28.Lower.Classification.AnnularReading.Reading.edge,ite_true,label,st,Finset.insert_comm] using K.vertices
    · change _=Minimality.TwoSideCapacity.area2 _/2
      simp only [inner,DiskCovering.N28.Lower.Classification.AnnularReading.Reading.edge,ite_true,label,reflected,K.area,st,shoelace,reflect_cross]
      dsimp [cross]; ring

theorem witness (hn : NormalizedCover d upperRadius) (f : VoronoiFace d) {a b c : Fin 28}
    (h : f.val={a,b,c}) (r : Bool) :
    ∃ p : Point, sqDist p (reflected r (d a))=sqDist p (reflected r (d b)) ∧
      sqDist p (reflected r (d a))=sqDist p (reflected r (d c)) ∧ sqDist p (reflected r (d a))≤upperRadius^2 := by
  have ha := f.witness_mem hn.no_three_collinear a (by rw [h]; simp)
  have hb := f.witness_mem hn.no_three_collinear b (by rw [h]; simp)
  have hc := f.witness_mem hn.no_three_collinear c (by rw [h]; simp)
  refine ⟨reflected r f.witness,?_⟩
  simpa only [reflected_distance] using And.intro (le_antisymm (ha.2 _) (hb.2 _))
    (And.intro (le_antisymm (ha.2 _) (hc.2 _)) (cell_distance_le hn.covering ha))

theorem rest (h16 : C.count=16) (Q : originalBlock A.root=interiorSites d)
    (hn : NormalizedCover d upperRadius) (l : List (VoronoiFace d)) (hd : l.Nodup)
    (hin : ∀ f∈l,f∈DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.patch A) :
    DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.shellArea A-(l.map Geometry.UnitDiskVoronoi.VoronoiStarArea.area).sum ≤
      (22-(A.rim.size:ℝ)-l.length)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 := by
  let P:=DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.patch A
  let F:=l.toFinset
  have sub : F⊆P := fun _ hf => hin _ (List.mem_toFinset.mp hf)
  have card:=Finset.card_sdiff_add_card_eq_card sub
  have cnt : P.card + A.rim.size = 22 := DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.patch_count A h16 Q
  have fcard : F.card=l.length := List.toFinset_card_of_nodup hd
  have rem : (((P \ F).card):ℝ)=22-A.rim.size-l.length := by
    have h : (((P \ F).card):ℤ)=22-(A.rim.size:ℤ)-l.length := by omega
    exact_mod_cast h
  have split:=Finset.sum_sdiff sub (f:=Geometry.UnitDiskVoronoi.VoronoiStarArea.area)
  change _+_=∑ f∈DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.patch A,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f at split
  rw [DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.patch_sum A] at split
  have sumF : (∑ f∈F,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)=(l.map Geometry.UnitDiskVoronoi.VoronoiStarArea.area).sum := List.sum_toFinset _ hd
  rw [sumF] at split
  have cap (f : VoronoiFace d) : Geometry.UnitDiskVoronoi.VoronoiStarArea.area f≤(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 := by
    have h:=DiskCovering.N28.Lower.Classification.FaceBudget.face_bound hn f
    change _/2≤_
    have sharp : 3 * Real.sqrt 3 / 4 ≤ (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap : ℝ) :=
      ElevenShell.StarExclusion.sharp_le_triangleCap
    nlinarith only [h, mul_le_mul_of_nonneg_right sharp (sq_nonneg upperRadius)]
  have bound:=Finset.sum_le_sum (s:=P \ F) (fun f _ => cap f)
  simp only [Finset.sum_const,nsmul_eq_mul,rem] at bound
  change DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.outerArea A-_≤_
  linarith only [bound,split]

end
end DiskCovering.N28.Lower.B16.LowDegree.CentralPorts
