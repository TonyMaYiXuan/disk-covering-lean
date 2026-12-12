module

public import DiskCovering.N28.Lower.B17.K10.OriginalBodies
public import DiskCovering.N28.Lower.B17.DegreePrice

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.TenPortBudget
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open DiskCovering.N28.Lower.B17.K10.TenChart DiskCovering.N28.Lower.B17.K10.TenOrientation Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Classification.AnnularReading
open Classification.OneDeepPatch (chart Chart)
open Classification.OrientedPatch (patch patch_sum outerArea)
open Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open B16.LowDegree.ElevenShell.StarExclusion (triangleCap sharp_le_triangleCap)
open Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped Classical BigOperators
abbrev saved := DiskCovering.N28.Lower.B17.DegreePrice.saving

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {r : Bool} (S : Reading 10 A.rim.size r) (D : deepSites d={A.root.val})

def selected (Y : Finset Tile) : Finset (VoronoiFace d):=(patch A).filter fun f=>(chart S D).pull f.val∈Y

theorem numbers {Y : Finset Tile} (h : Y⊆(chart S D).patch) (B : Balanced (chart S D).patch) :
    (selected S D Y).card=Y.card ∧ (∑ f∈selected S D Y,area f)=∑ t∈Y,integral S D t :=by
  let T:=chart S D
  have undo (f : Tile) : T.pull (T.push f)=f:=by
    ext n
    simp only [Classification.OneDeepPatch.Chart.pull,Classification.OneDeepPatch.Chart.push,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,
      T.node.injective.eq_iff,exists_eq_right]
  let lift (t : ↥Y) : ↥(selected S D Y):=⟨original S D (h t.property),Finset.mem_filter.mpr
    ⟨(correspond S D ⟨t.val,h t.property⟩).property,by change T.pull (T.push t.val)∈Y; rw [undo]; exact t.property⟩⟩
  have bij : Function.Bijective lift:=by
    refine ⟨fun a b eq=>Subtype.ext (T.push_inj (congrArg (fun q=>q.val.val) eq)),?_⟩
    intro q
    obtain ⟨p,inside⟩:=Finset.mem_filter.mp q.property
    exact ⟨⟨T.pull q.val.val,inside⟩,Subtype.ext (Subtype.ext (T.push_pull (Finset.mem_filter.mp p).2))⟩
  let e:=Equiv.ofBijective lift bij
  have num:=Fintype.card_congr e
  refine ⟨by simpa using num.symm,?_⟩
  rw [←Finset.sum_coe_sort (selected S D Y) area,←Finset.sum_coe_sort Y (integral S D),←e.sum_comp (fun q=>area q.val)]
  exact Finset.sum_congr rfl (fun t _=>(positive S D B (h t.property)).symm)

private theorem loss (hn : NormalizedCover d upperRadius)
    (deg : 4≤(neighbors d A.root.val).card ∧ (neighbors d A.root.val).card≤8)
    (R : Finset (VoronoiFace d)) (inside : ∀ f : VoronoiFace d,A.root.val∈f.val → f∈R) :
    (saved (neighbors d A.root.val).card:ℝ)*upperRadius^2≤
      ∑ f∈R,(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2-area f) := by
  let I := (Finset.univ : Finset (VoronoiFace d)).filter fun f => A.root.val∈f.val
  let fee (f : VoronoiFace d) := Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2-area f
  have sub : I⊆R := fun f hf => inside f (Finset.mem_filter.mp hf).2
  have nonneg (f : VoronoiFace d) : 0≤fee f := by
    have h := Classification.FaceBudget.face_bound hn f
    dsimp only [fee,Geometry.UnitDiskVoronoi.VoronoiStarArea.A,area]
    linarith only [h]
  have lower := Finset.sum_le_sum_of_subset_of_nonneg sub (fun f _ _ => nonneg f)
  rw [Finset.sum_subtype I (p:=fun f => A.root.val∈f.val) (fun f => by simp [I]) fee] at lower
  have h := DiskCovering.N28.Lower.B17.StarLoss.physical hn (mem_interiorSites.mp A.root.property) deg.1 (by omega)
  change _ ≤ ∑ f∈R,fee f
  simpa only [saved,DiskCovering.N28.Lower.B17.DegreePrice.saving,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.trans lower

theorem remainder (h17 : C.count=17) (h10 : A.rim.size=10)
    (hn : NormalizedCover d upperRadius) {Y : Finset Tile} (h : Y⊆(chart S D).patch)
    (B : Balanced (chart S D).patch) :
    outerArea A-(∑ t∈Y,integral S D t)≤(10-(Y.card:ℝ))*(triangleCap:ℝ)*upperRadius^2 :=by
  let F:=selected S D Y
  let R:=patch A \ F
  have sub : F⊆patch A:=Finset.filter_subset _ _
  obtain ⟨countF,sumF⟩:=numbers S D h B
  change F.card=Y.card at countF
  have size : (patch A).card=10:=by
    have account : (patch A).card + A.rim.size = 20 :=
      (DiskCovering.N28.Lower.B17.AnnularDeficit.patch_account A h17 (DiskCovering.N28.Lower.B17.K10.TenChart.full S D h17)).1
    omega
  have nc : (R.card:ℝ)+(Y.card:ℝ)=10:=by exact_mod_cast (show R.card+Y.card=10 by
    have cards : R.card + F.card = (patch A).card := Finset.card_sdiff_add_card_eq_card sub
    omega)
  have total:=Finset.sum_sdiff (f:=area) sub
  rw [patch_sum,sumF] at total
  have upper:=Finset.sum_le_sum (s:=R) (fun f _=>show area f≤(triangleCap:ℝ)*upperRadius^2 by
    have p:=Classification.FaceBudget.face_bound hn f
    have q:=mul_le_mul_of_nonneg_right sharp_le_triangleCap (sq_nonneg upperRadius)
    unfold area
    linarith only [p,q])
  rw [Finset.sum_const, nsmul_eq_mul] at upper
  change (∑ f∈R,area f)+(∑ t∈Y,integral S D t)=outerArea A at total
  have rc : (R.card:ℝ)=10-(Y.card:ℝ):=by linarith
  rw [←rc]
  linarith only [total,upper]

/-- Removing only real shell triangles leaves every triangle of the deep
star in the remaining set. Both the face count and the star saving survive. -/
theorem shell_remainder (h17 : C.count=17) (h10 : A.rim.size=10)
    (_hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (_hp : PrivateWitnesses d σ)
    (deg : 4≤(neighbors d A.root.val).card ∧ (neighbors d A.root.val).card≤8)
    {Y : Finset Tile} (h : Y⊆(chart S D).patch) (pure : ∀ t∈Y,(10:Node)∉t)
    (B : Balanced (chart S D).patch) :
    outerArea A-(∑ t∈Y,integral S D t)≤
      ((10-(Y.card:ℝ))*(triangleCap:ℝ)-(saved (neighbors d A.root.val).card:ℝ))*upperRadius^2 :=by
  let T:=chart S D
  let F:=selected S D Y
  let R:=patch A \ F
  have sub : F⊆patch A:=Finset.filter_subset _ _
  obtain ⟨countF,sumF⟩:=numbers S D h B
  change F.card=Y.card at countF
  have size : (patch A).card=10:=by
    have account : (patch A).card + A.rim.size = 20 :=
      (DiskCovering.N28.Lower.B17.AnnularDeficit.patch_account A h17 (DiskCovering.N28.Lower.B17.K10.TenChart.full S D h17)).1
    omega
  have rest : (R.card:ℝ)=10-(Y.card:ℝ):=by
    have hsum : R.card+Y.card=10:=by
      have cards : R.card + F.card = (patch A).card := Finset.card_sdiff_add_card_eq_card sub
      omega
    exact eq_sub_of_add_eq (by exact_mod_cast hsum)
  have z:A.root.val∈deepSites d:=by rw [D]; simp
  have inR (f : VoronoiFace d) (hf:A.root.val∈f.val) : f∈R:=by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Geometry.CentralPatch.CentralPatchLink.deep_face_subset hn A.root (A.deep z) A.rootDeep f hf⟩,?_⟩
    intro charged
    apply pure (T.pull f.val) (Finset.mem_filter.mp charged).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [T,chart] using hf⟩
  have star := loss (A:=A) hn deg R inR
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at star
  have sharp : Geometry.UnitDiskVoronoi.VoronoiStarArea.A ≤ (triangleCap : ℝ) := sharp_le_triangleCap
  have ratio := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sharp (sq_nonneg upperRadius))
    (show 0≤(R.card:ℝ) by positivity)
  have total:=Finset.sum_sdiff (f:=area) sub
  rw [patch_sum,sumF] at total
  change (∑ f∈R,area f)+(∑ t∈Y,integral S D t)=outerArea A at total
  rw [←rest]
  nlinarith only [total,star,ratio]

end
end DiskCovering.N28.Lower.B17.K10.TenPortBudget
