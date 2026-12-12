module

public import DiskCovering.N30.Lower.B18.K10.Ears.Outer
public import DiskCovering.N30.Lower.B18.K10.Ears.TripleTable

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRealEdges
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length_nonneg)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile
open Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars B16.StarFaceGeometry B17.Mothers.OneEar DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal
open B15.PositiveCells.ShellFan Fans.Four.B18Actual.FourFanWalk
open scoped BigOperators Classical
noncomputable section

variable {n : Nat} (D : RadialStrictVoronoiCover n radius)

def bill (f : D.Face) := area f upperRadius+(9/20)*sector D (Q D) f
def amount (i : Fin D.B) :=
  if face D i∈layer D (Q D) 1 then bill D (face D i) else 0
def earned (i : Fin D.B) := edgeCross D i/(2*upperRadius^2)-amount D i-7.85*edgeTurn D i

theorem lower (i : Fin D.B) : 0≤amount D i:=by
  unfold amount
  split
  · have sec : 0≤sector D (Q D) (face D i):=Finset.sum_nonneg (fun z _=>TwoEars.Fan.lower_angle D z _)
    exact add_nonneg (by unfold area; positivity) (mul_nonneg (by norm_num) sec)
  · exact le_rfl

theorem priced (i : Fin D.B) : flux D i≤earned D i:=by
  have upper : amount D i≤chordCapacity (9/20) (Classification.B17Profile.Switch.SeventeenProfile.chord D i):=by
    unfold amount
    split
    next h=>
      obtain ⟨l,r,apart⟩:=boundary_labels D i
      have price:=one_face D (9/20) (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius)
        (D.rho_lt.trans radius_lt_upperRadius).le h
      rw [chord_of_pair D (Finset.mem_filter.mp h).2 apart l r (out D _) (out D _) upperRadius] at price
      simpa only [bill, Classification.B17Profile.Switch.SeventeenProfile.chord, O, N] using price
    next _=>
      let d:=Classification.B17Profile.Switch.SeventeenProfile.chord D i
      have pos:0≤d:=div_nonneg (length_nonneg _) (by norm_num [upperRadius,upperRadiusQ])
      exact (add_nonneg (mul_nonneg pos (by positivity : 0≤1+Real.sqrt (1-d^2)))
        (mul_nonneg (by norm_num : 0≤(9/20:ℝ)) (Real.arcsin_nonneg.mpr pos))).trans (le_max_left _ _)
  dsimp only [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal.flux,earned]
  linarith only [upper]

theorem subscribers {span : MixedSpan D} (A : Cut D span) :
    (∑f∈layer D (Q D) 1,bill D f)≤bill D A.x.val+∑i∈Finset.univ\B17.Mothers.OneEar.slots D A.i,amount D i:=by
  let S:=(Finset.univ : Finset (Subscribers D))\{A.x}
  let E:=Finset.univ\B17.Mothers.OneEar.slots D A.i
  have src (f : ↑S):=source D A f.val (fun eq=>(Finset.mem_sdiff.mp f.property).2 (Finset.mem_singleton.mpr eq))
  let j:=fun f : ↑S=>(src f).choose
  have hit (f : ↑S) : face D (j f)=f.val.val ∧ j f∉B17.Mothers.OneEar.slots D A.i:=(src f).choose_spec
  have inj : Function.Injective j:=fun x y eq=>Subtype.ext (Subtype.ext ((hit x).1.symm.trans ((congrArg (face D) eq).trans (hit y).1)))
  have same (f : ↑S) : amount D (j f)=bill D f.val.val:=by rw [amount,(hit f).1,ite_eq_left f.val.property]
  have subset : Finset.univ.image j⊆E:=by
    intro i hi
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(hit f).2⟩
  have bound:=Finset.sum_le_sum_of_subset_of_nonneg (f:=amount D) subset (fun i _ _=>lower D i)
  rw [Finset.sum_image inj.injOn] at bound
  simp only [same] at bound
  have left : (∑f∈S,bill D f.val)≤∑i∈E,amount D i:=by
    rw [Finset.sum_subtype S (fun _=>Iff.rfl) (fun f=>bill D f.val)];exact bound
  have total:=Finset.sum_sdiff (Finset.subset_univ ({A.x}:Finset (Subscribers D))) (f:=fun f=>bill D f.val)
  change (∑f∈S,bill D f.val)+_=_ at total
  rw [Finset.sum_singleton,←Finset.sum_subtype (layer D (Q D) 1) (fun _=>Iff.rfl) (bill D)] at total
  linarith only [left,total]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram) (s : Fin P.size)
local notation "W" => width M P whole s
local notation "V" => M.diagram

theorem owner_index (few : ears V≤1) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3)
    (plain : ∀j,jump M P whole s j=1) (k : Nat) (hk : k≤3) :
    idx M P whole s k=path V (Planar.B18Actual.RunGeometry.first M P s) k:=by
  have size:=Fans.Three.B18Actual.ThreeFanOriginal.three_width M P whole s count plain
  have fit : k≤W:=by omega
  rw [idx_at M P whole s fit,Planar.B18Actual.RunGeometry.serial_at M P whole few s k fit]
  congr 1
  unfold Planar.B18Actual.RunGeometry.offset
  trans ∑_j∈Finset.range k,(1:ℕ)
  · apply Finset.sum_congr rfl
    intro j hj
    have good:j<W:=(Finset.mem_range.mp hj).trans_le fit
    simp only [Planar.B18Actual.RunGeometry.cost,dite_eq_left good,plain]
  · simp

/-- These three credit terms use exactly the three distinct SOO faces in the true
fan. The radius support on the two complementary arcs is charged separately. -/
theorem three_of (few : ears V≤1) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3)
    (plain : ∀j,jump M P whole s j=1) (b : ℝ)
    (original : 7.85*(∑k∈Finset.range 3,edgeTurn V (path V (Planar.B18Actual.RunGeometry.first M P s) k))-b≤
      (∑j∈Finset.range W,(cross (loc M P whole s j) (loc M P whole s (j+1))/(2*upperRadius^2)-areaAt M P whole s j))-
        0.45*totalAngle M P whole s W) :
    -b≤∑k∈Finset.range 3,earned V (path V (Planar.B18Actual.RunGeometry.first M P s) k):=by
  let i:=Planar.B18Actual.RunGeometry.first M P s
  have size:=Fans.Three.B18Actual.ThreeFanOriginal.three_width M P whole s count plain
  have serial:=owner_index M P whole s few count plain
  have term (k : Nat) (hk : k<3) :
      earned V (path V i k)=cross (loc M P whole s k) (loc M P whole s (k+1))/(2*upperRadius^2)-
        areaAt M P whole s k-0.45*theta M P whole s k-7.85*edgeTurn V (path V i k):=by
    have wk:k<W:=by omega
    let j : Fin W:=⟨k,wk⟩
    let f:=atom M P whole s j
    have l : left M P whole s j=path V i k:=(idx_at M P whole s wk.le).symm.trans (serial k hk.le)
    have read : face V (path V i k)=f:=by
      rcases jump_shape M P whole few s j with ⟨_,_,ac⟩|⟨bad,_,_⟩
      · rw [←l];exact ac
      · have :=plain j;omega
    have inc:=atom_incidence M P whole s j
    have sf : P.vertex s∈f.val:=by rw [show f.val=_ from inc.1];simp
    have ins : P.vertex s∈Q V:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem s)).1
    have inter : f.val∩Q V={P.vertex s}:=by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨sf,ins⟩))
      rw [show (f.val∩Q V).card=1 from (Finset.mem_filter.mp inc.2.1).2,Finset.card_singleton]
    have sec : sector V (Q V) f=angleAt (P.vertex s) f:=by rw [sector_on,inter,Finset.sum_singleton]
    have lpos : loc M P whole s k=M.diagram.center (O V (path V i k)):=by rw [loc,serial k hk.le]
    have rpos : loc M P whole s (k+1)=M.diagram.center (O V (N V (path V i k))):=by rw [loc,serial (k+1) hk,path_step]
    rw [lpos,rpos,earned,amount,read,ite_eq_left (show f∈layer V (Q V) 1 from inc.2.1),bill,sec]
    simp only [areaAt,theta,dite_eq_left wk,edgeCross]
    dsimp only [f,j]
    ring
  have h:=original
  rw [size] at h
  change _≤∑k∈Finset.range 3,earned V (path V i k)
  rw [Finset.sum_congr rfl (fun k hk=>term k (Finset.mem_range.mp hk))]
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,totalAngle] at h ⊢
  linarith only [h]

theorem three (few : ears V≤1) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3)
    (plain : ∀j,jump M P whole s j=1) :
    -4.698≤∑k∈Finset.range 3,earned V (path V (Planar.B18Actual.RunGeometry.first M P s) k):=by
  exact three_of M P whole s few count plain 4.698 (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTripleTable.ordinary M P whole s few count plain)

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRealEdges
