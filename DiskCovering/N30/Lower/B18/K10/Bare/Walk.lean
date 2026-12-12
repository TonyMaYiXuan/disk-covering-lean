module

public import DiskCovering.N30.Lower.B18.K10.Bare.Plain
public import DiskCovering.N30.Lower.B18.Fans.Three.Gain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareWalk
open Root (upperRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps Classification.ShortSeparator Classification.BoundaryFacePrices
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry Ears.B18Actual.TenEarRealEdges Fans.Four.B18Actual.FourFanWalk
open B15.PositiveCells.ShellFan Classification.ShortCaps
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)
local notation "V" => M.diagram

theorem true_left (zero : ears V=0) (s : Fin P.size) (j : Fin (width M P whole s)) :
    left M P whole s j=path V (Planar.B18Actual.RunGeometry.first M P s) j.val:=by
  have whereAt:=Planar.B18Actual.RunGeometry.serial_at M P whole (by omega : ears V≤1) s j.val j.isLt.le
  have standard : Planar.B18Actual.RunGeometry.offset M P whole s j.val=j.val:=by
    unfold Planar.B18Actual.RunGeometry.offset
    trans ∑_i∈Finset.range j.val,(1:ℕ)
    · apply Finset.sum_congr rfl
      intro i hi
      have fit : i<width M P whole s:=(Finset.mem_range.mp hi).trans j.isLt
      simp only [Planar.B18Actual.RunGeometry.cost,dite_eq_left fit,(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.ordinary M P whole zero s ⟨i,fit⟩).1]
    · simp
  rw [standard] at whereAt
  exact whereAt

theorem triple_at (fee : ℝ) (zero : ears V=0) (s : Fin P.size) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3)
    (bound : 7.2*(∑k∈Finset.range 3,edgeTurn V (path V (Planar.B18Actual.RunGeometry.first M P s) k))-fee≤
      (∑j∈Finset.range (width M P whole s),
        (cross (loc M P whole s j) (loc M P whole s (j+1))/(2*upperRadius^2)-areaAt M P whole s j))-
        0.45*totalAngle M P whole s (width M P whole s)) :
    4.245-fee≤DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.receipt M P whole s:=by
  let z:=path V (Planar.B18Actual.RunGeometry.first M P s)
  let G:=∑k∈Finset.range 3,edgeTurn V (z k)
  have few : ears V≤1:=by omega
  have single (j : Fin (width M P whole s)):= (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.ordinary M P whole zero s j).1
  have broad:=three_of M P whole s few count single (fee+0.65*G) (by dsimp [G,z];linarith only [bound])
  have size:=Fans.Three.B18Actual.ThreeFanOriginal.three_width M P whole s count single
  have eq (i : Fin M.diagram.B) : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.gain V i=earned V i+0.65*edgeTurn V i+1.415:=by
    unfold DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.gain earned;ring
  have sum : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.receipt M P whole s=∑k∈Finset.range 3,DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.gain V (z k):=by
    unfold DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.receipt
    simp_rw [true_left M P whole zero s]
    rw [Fin.sum_univ_eq_sum_range (fun k => DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.gain V (z k))]
    rw [size]
  rw [sum]
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  norm_num only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat]
  change -(fee+0.65*G)≤∑k∈Finset.range 3,earned V (z k) at broad
  linarith only [broad]

theorem triple (zero : ears V=0) (s : Fin P.size) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3)
    (bound : 7.2*(∑k∈Finset.range 3,edgeTurn V (path V (Planar.B18Actual.RunGeometry.first M P s) k))-4.047≤
      (∑j∈Finset.range (width M P whole s),
        (cross (loc M P whole s j) (loc M P whole s (j+1))/(2*upperRadius^2)-areaAt M P whole s j))-
        0.45*totalAngle M P whole s (width M P whole s)) :
    0.198≤DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.receipt M P whole s:=by
  have h:=triple_at M P whole 4.047 zero s count bound
  linarith only [h]

def triples := Finset.univ.filter fun s : Fin P.size=>Planar.B18Actual.RunGeometry.steps M P whole s=3

theorem lower (hb : M.diagram.B=18) (zero : ears V=0)
    (bounded : ∀s,Planar.B18Actual.RunGeometry.steps M P whole s=3→0.198≤DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.receipt M P whole s) :
    (7.2+0.45)*(2*Real.pi)-18*1.415+0.198*((triples M P whole).card:ℝ)≤
      (∑f∈layer V (Q V) 3,area f upperRadius)+
      ∑f∈layer V (Q V) 2,(area f upperRadius-0.45*sector V (Finset.univ\Q V) f):=by
  have pos (s : Fin P.size) : 0≤DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.receipt M P whole s:=
    Finset.sum_nonneg (fun j _=>DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.nonnegative V _)
  have h:=Finset.sum_le_sum (s:=triples M P whole)
    (fun s hs=>bounded s (Finset.mem_filter.mp hs).2)
  have sub:=Finset.sum_le_sum_of_subset_of_nonneg (f:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.receipt M P whole)
    (Finset.subset_univ (triples M P whole)) (fun s _ _=>pos s)
  rw [Finset.sum_const,nsmul_eq_mul] at h
  linarith only [h,sub,DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.inner M P whole hb zero]

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareWalk
