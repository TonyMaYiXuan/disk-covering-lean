module

public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Earnings
public import DiskCovering.N30.Lower.B18.K10.Ears.Center
meta import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Earnings
meta import DiskCovering.N30.Lower.B18.K10.Ears.Center

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellLedger
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortSeparator Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars B16.StarFaceGeometry
open B17.Mothers.OneEar Ears.B18Actual.TenEarOriginal Ears.B18Actual.TenEarRealEdges DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellEarnings
open scoped BigOperators
noncomputable section

private theorem first_nonneg : ∀k : Fin Ears.B18Actual.TenEarPotentials.length,0≤Ears.B18Actual.TenEarPotentials.rate 1 k:=by native_decide

theorem positive (x : ℝ) : 0≤Ears.B18Actual.TenEarRadius.potential 1 x:=by
  let y:=50*Ears.B18Actual.TenEarRadius.coordinate x
  let k:=⌊y⌋₊
  have L : (k:ℝ)≤y:=Nat.floor_le (mul_nonneg (by norm_num) (Real.arccos_nonneg _))
  have H : y<(k:ℝ)+1:=Nat.lt_floor_add_one _
  have a : (0:ℝ)≤(Ears.B18Actual.TenEarPotentials.rate 1 (Ears.B18Actual.TenEarRadius.index k):ℝ):=Rat.cast_nonneg.mpr (first_nonneg (Ears.B18Actual.TenEarRadius.index k))
  have b : (0:ℝ)≤(Ears.B18Actual.TenEarPotentials.rate 1 (Ears.B18Actual.TenEarRadius.index (k+1)):ℝ):=Rat.cast_nonneg.mpr (first_nonneg (Ears.B18Actual.TenEarRadius.index (k+1)))
  change 0≤(1-(y-k))*(Ears.B18Actual.TenEarPotentials.rate 1 (Ears.B18Actual.TenEarRadius.index k):ℝ)+
    (y-k)*(Ears.B18Actual.TenEarPotentials.rate 1 (Ears.B18Actual.TenEarRadius.index (k+1)):ℝ)
  exact add_nonneg (mul_nonneg (by linarith only [H]) a) (mul_nonneg (sub_nonneg.mpr L) b)

variable {n : Nat} (D : RadialStrictVoronoiCover n radius)
def net (i : Fin D.B) := earned D i-rebate D (face D i)

theorem regular_sum (accepted : Book false) (shelf : ∀j,DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBands.Book false j) (i : Fin D.B) (hb : D.B=18) :
    16*(-1.65146)+V D 3 i+V D 3 (N D (N D i))≤∑j∈Finset.univ\B17.Mothers.OneEar.slots D i,net D j:=by
  let z:=path D i
  have step (j : Nat) : z (j+1)=N D (z j):=path_step D i j
  have z2 : z 2=N D (N D i):=by rw [show z 2=N D (z 1) from step 1,show z 1=N D i from step 0]
  have z18 : z 18=i:=by
    apply Fin.ext
    simp only [z,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb]
    have small : i.val < 18 := hb ▸ i.isLt
    omega
  have forward (m : Nat) (j : Fin 3) :
      -1.65146+V D j.succ (z m)-V D j.castSucc (z (m+1))≤net D (z m):=by
    rw [step];unfold net;linarith only [(DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellEarnings.ordinary D accepted shelf (z m) j).1]
  have backward (m : Nat) (j : Fin 3) :
      -1.65146+V D j.succ (z (m+1))-V D j.castSucc (z m)≤net D (z m):=by
    rw [step];unfold net;linarith only [(DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellEarnings.ordinary D accepted shelf (z m) j).2]
  have global (m : Nat) : -1.65146≤net D (z m):=by
    have f:=forward m 0
    change -1.65146+V D 1 (z m)-V D 0 (z (m+1))≤_ at f
    have free : V D 0 (z (m+1))=0:=Ears.B18Actual.TenEarRadius.base _
    have plus : 0≤V D 1 (z m):=positive _
    linarith only [f,free,plus]
  have f2:=forward 2 2;have f3:=forward 3 1;have f4:=forward 4 0
  have b15:=backward 15 0;have b16:=backward 16 1;have b17:=backward 17 2
  change -1.65146+V D 3 (z 2)-V D 2 (z 3)≤_ at f2
  change -1.65146+V D 2 (z 3)-V D 1 (z 4)≤_ at f3
  change -1.65146+V D 1 (z 4)-V D 0 (z 5)≤_ at f4
  change -1.65146+V D 1 (z 16)-V D 0 (z 15)≤_ at b15
  change -1.65146+V D 2 (z 17)-V D 1 (z 16)≤_ at b16
  change -1.65146+V D 3 (z 18)-V D 2 (z 17)≤_ at b17
  have free (j : Nat) : V D 0 (z j)=0:=Ears.B18Actual.TenEarRadius.base _
  rw [free] at f4 b15
  rw [←Ears.B18Actual.TenEarOuter.near D i hb]
  change _≤∑k∈Finset.range 16,net D (z (2+k))
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,add_zero,zero_add,Nat.reduceAdd]
  conv_lhs at f2 => rw [z2]
  rw [z18] at b17
  linarith only [f2,f3,f4,b15,b16,b17,global 5,global 6,global 7,global 8,global 9,
    global 10,global 11,global 12,global 13,global 14]

theorem nonnegative (f : D.Face) : 0≤rebate D f:=by
  unfold rebate
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem faces {span : MixedSpan D} (A : Cut D span) :
    (∑f∈layer D (Q D) 1,rebate D f)≤rebate D A.x.val+∑i∈Finset.univ\B17.Mothers.OneEar.slots D A.i,rebate D (face D i):=by
  let S:=(Finset.univ : Finset (Subscribers D))\{A.x}
  let E:=Finset.univ\B17.Mothers.OneEar.slots D A.i
  have src (f : ↑S):=source D A f.val (fun eq=>(Finset.mem_sdiff.mp f.property).2 (Finset.mem_singleton.mpr eq))
  let j:=fun f : ↑S=>(src f).choose
  have hit (f : ↑S) : face D (j f)=f.val.val ∧ j f∉B17.Mothers.OneEar.slots D A.i:=(src f).choose_spec
  have inj : Function.Injective j:=fun x y eq=>Subtype.ext (Subtype.ext ((hit x).1.symm.trans ((congrArg (face D) eq).trans (hit y).1)))
  have same (f : ↑S) : rebate D (face D (j f))=rebate D f.val.val:=by rw [(hit f).1]
  have subset : Finset.univ.image j⊆E:=by
    intro i hi
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(hit f).2⟩
  have bound:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i=>rebate D (face D i)) subset (fun i _ _=>nonnegative D _)
  rw [Finset.sum_image inj.injOn] at bound
  simp only [same] at bound
  have left : (∑f∈S,rebate D f.val)≤∑i∈E,rebate D (face D i):=by
    rw [Finset.sum_subtype S (fun _=>Iff.rfl) (fun f=>rebate D f.val)];exact bound
  have total:=Finset.sum_sdiff (Finset.subset_univ ({A.x}:Finset (Subscribers D))) (f:=fun f=>rebate D f.val)
  change (∑f∈S,rebate D f.val)+_=_ at total
  rw [Finset.sum_singleton,←Finset.sum_subtype (layer D (Q D) 1) (fun _=>Iff.rfl) (rebate D)] at total
  linarith only [left,total]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include P whole in
theorem physical (hb : M.diagram.B=18) (one : ears D=1)
    (plain : Book false) (marked : Book true) (shelf : ∀c j,DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBands.Book c j) :
    8.30*(2*Real.pi)-16*1.65146-2.3345+(∑f∈layer D (Q D) 1,rebate D f)≤
      Ears.B18Actual.TenEarCenter.inside M (9/20):=by
  obtain ⟨A⟩:=exists_cut D (mixed_span M P whole (by omega)) M.root one
  let E:=Finset.univ\B17.Mothers.OneEar.slots D A.i
  let W:=fun j=>edgeCross D j/(2*upperRadius^2)
  let C:=K9.Shell.Ears.NinePath.Retained.wedge D A.i (N D (N D A.i))
  have apart:A.i≠N D A.i:=fun h=>(boundary_labels D A.i).2.2 (congrArg (O D) h)
  have account (g : Fin M.diagram.B→ℝ) : (∑j∈E,g j)+(g A.i+g (N D A.i))=∑j,g j:=by
    simpa only [E,B17.Mothers.OneEar.slots,Finset.sum_pair apart] using Finset.sum_sdiff (Finset.subset_univ (B17.Mothers.OneEar.slots D A.i)) (f:=g)
  have turns:=account (edgeTurn D);rw [full_turns] at turns
  have perimeter:(∑j,W j)=∑f : M.diagram.Face,area f upperRadius:=by
    change (∑j,edgeCross D j/(2*upperRadius^2))=_
    rw [Classification.B17Profile.Outer.SeventeenProfile.total,←Finset.sum_div]; rfl
  have sums:=account W
  have corner:area (face D A.i) upperRadius=W A.i+W (N D A.i)-C:=by
    dsimp only [W,C,K9.Shell.Ears.NinePath.Retained.wedge,edgeCross];rw [←add_div,←sub_div]
    exact (eq_div_iff (by norm_num [upperRadius,upperRadiusQ] : 2*upperRadius^2≠0)).mpr
      (by simpa only [mul_comm] using ear_identity D A.link)
  have paid:=regular_sum D plain (shelf false) A.i hb
  have cap:=DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellEarnings.cut D marked (shelf true) A.link
  have which:=subscribers D A
  have owed:=faces D A
  change _≤∑j∈E,(W j-amount D j-7.85*edgeTurn D j-rebate D (face D j)) at paid
  change 7.85*(edgeTurn D A.i+edgeTurn D (N D A.i))-2.3345-V D 3 A.i-V D 3 (N D (N D A.i))+
    rebate D A.x.val≤C-bill D A.x.val at cap
  have full:=Classification.B17Profile.Outer.SeventeenProfile.layers D (fun f=>area f upperRadius)
  rw [A.original,Finset.sum_singleton] at full
  have angles:=Classification.B17Profile.SeventeenProfile.flux M P whole
  dsimp only at angles
  rw [whole] at angles
  simp only [Ears.B18Actual.TenEarCenter.inside,Ears.B18Actual.TenEarRealEdges.bill,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at which cap paid ⊢
  linarith only [which,cap,paid,owed,angles,full,perimeter,corner,turns,sums]

end
end DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellLedger
