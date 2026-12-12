module

public import DiskCovering.N30.Lower.B18.K10.Ears.RealEdges

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open K9.Shell.Ears.NinePath K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.TwoEars B16.StarFaceGeometry B17.Mothers.OneEar DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRealEdges
open B15.PositiveCells.ShellFan
open scoped BigOperators Classical
noncomputable section

def key (n : Nat) : Fin 4:=⟨min n 3,by omega⟩
def loss (n : Nat) : ℚ:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPotentials.loss (key n)
def due (n m : Nat) : ℚ:=13*(-1.65146)-2.3345-4.698-loss n-loss m

private theorem partition (f : Nat→ℝ) (n m : Nat) (hm : n+m=13) :
    (∑k∈Finset.range 3,f (2+n+k))+(∑k∈Finset.range n,f (2+k))+
      (∑k∈Finset.range m,f (17-k))=∑k∈Finset.range 16,f (2+k):=by
  have h : n≤13:=by omega
  have sm : m=13-n:=by omega
  subst m
  interval_cases n <;>
    norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,add_zero,Nat.reduceSub,Nat.reduceAdd] <;> ring

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

theorem between_at (hb : M.diagram.B=18) (plain : Book false) (marked : Book true)
    {span : MixedSpan D} (A : Cut D span) (s : Fin P.size)
    (n m : Nat) (parts : n+m=13) (start : Planar.B18Actual.RunGeometry.first M P s=path D A.i (2+n))
    (tariff l r : ℝ) (original : tariff≤∑k∈Finset.range 3,earned D (path D (Planar.B18Actual.RunGeometry.first M P s) k))
    (leftLoss : V D 3 (N D (N D A.i))-V D (key n) (N D (N D A.i))≤l)
    (rightLoss : V D 3 A.i-V D (key m) A.i≤r) :
    13*(-1.65146)-2.3345+tariff-l-r≤K9.Shell.Ears.NinePath.Retained.wedge D A.i (N D (N D A.i))-dueAt D (9/20) A.x.val-
      7.85*(edgeTurn D A.i+edgeTurn D (N D A.i))+(∑j∈Finset.univ\B17.Mothers.OneEar.slots D A.i,earned D j):=by
  let z:=path D A.i
  let left:=fun j : Nat=>z (2+j)
  let right:=fun j : Nat=>z ((18-j%18)%18)
  let F:=fun j : Nat=>earned D (left j)
  let G:=fun j : Nat=>earned D (right (j+1))
  let potential:=fun j : Nat=>DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.potential (key j)
  let x:=fun i=>outerRadius D (left i)
  let y:=fun i=>outerRadius D (right i)
  have lstep (j : Nat) : left (j+1)=N D (left j):=by
    simpa [left,z,Nat.add_assoc] using path_step D A.i (2+j)
  have rstep (j : Nat) : N D (right (j+1))=right j:=by
    apply Fin.ext
    simp only [right,z,N,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate M.diagram.boundary,Classification.ShortSeparator.path,
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hb]
    omega
  have all (a : Fin M.diagram.B) : -1.65146≤earned D a:=by
    apply le_trans _ (priced D a)
    dsimp only [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal.flux]
    linarith only [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOrdinary.ordinary D a]
  have keys (j : Nat) (lim:j<3) :
      (⟨j,lim⟩:Fin 3).succ=key (j+1) ∧ (⟨j,lim⟩:Fin 3).castSucc=key j:=by
    constructor
    · apply Fin.ext; simp [key]; omega
    · apply Fin.ext; simp [key]; omega
  have go (i j : Nat) (h:j<3) : -1.65146+potential (j+1) (x i)-potential j (x (i+1))≤F i:=by
    have q:=((regular D plain (left i) ⟨j,h⟩).1).trans (priced D _)
    rw [(keys j h).1,(keys j h).2,←lstep] at q
    exact q
  have back (i j : Nat) (h:j<3) : -1.65146+potential (j+1) (y i)-potential j (y (i+1))≤G i:=by
    have q:=((regular D plain (right (i+1)) ⟨j,h⟩).2).trans (priced D _)
    rw [(keys j h).1,(keys j h).2,rstep] at q
    exact q
  have left0 : left 0=N D (N D A.i):=by
    change path D A.i 2=N D (N D A.i)
    rw [show path D A.i 2=N D (path D A.i 1) from path_step D A.i 1,
      show path D A.i 1=N D A.i from path_step D A.i 0]
  have right0 : right 0=A.i:=rfl
  let cut:=K9.Shell.Ears.NinePath.Retained.wedge D A.i (N D (N D A.i))-dueAt D (9/20) A.x.val-
    7.85*(edgeTurn D A.i+edgeTurn D (N D A.i))
  have fee : -2.3345≤cut+potential 3 (x 0)+potential 3 (y 0):=by
    have H:=cut_price D marked A.link
    change -2.3345≤cut+V D 3 (left 0)+V D 3 (right 0)
    rw [left0,right0]
    dsimp only [cut];linarith only [H]
  let fan:=∑k∈Finset.range 3,earned D (z (2+n+k))
  have triple : tariff≤fan:=by
    rw [start] at original
    simpa only [B15.PositiveCells.ShellFan.path_add,fan,z] using original
  have L:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarChain.arm potential x F (-1.65146) (fun a=>DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.base a) (fun a=>all _) go n
  have R:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarChain.arm potential y G (-1.65146) (fun a=>DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.base a) (fun a=>all _) back m
  have leftFee : potential 3 (x 0)-potential (min n 3) (x 0)≤l:=by
    have hk3 : key 3 = 3 := rfl
    have hkn : key (min n 3) = key n := by apply Fin.ext; simp [key]
    simpa only [potential,x,left0,hk3,hkn,V] using leftLoss
  have rightFee : potential 3 (y 0)-potential (min m 3) (y 0)≤r:=by
    have hk3 : key 3 = 3 := rfl
    have hkm : key (min m 3) = key m := by apply Fin.ext; simp [key]
    simpa only [potential,y,right0,hk3,hkm,V] using rightLoss
  have sum : (n:ℝ)+(m:ℝ)=13:=by exact_mod_cast parts
  have h : 13*(-1.65146)-2.3345+tariff-l-r≤cut+fan+
        (∑k∈Finset.range n,F k)+(∑k∈Finset.range m,G k):=by
    linarith only [L,R,fee,leftFee,rightFee,triple,sum]
  have align : (∑k∈Finset.range m,G k)=∑k∈Finset.range m,earned D (z (17-k)):=by
    apply Finset.sum_congr rfl
    intro k hk
    have fit:=Finset.mem_range.mp hk
    have offset : (18-(k+1)%18)%18=17-k:=by omega
    dsimp only [G,right];rw [offset]
  rw [align] at h
  have eq:=partition (fun k=>earned D (z k)) n m parts
  change fan+(∑k∈Finset.range n,F k)+(∑k∈Finset.range m,earned D (z (17-k)))=_ at eq
  rw [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOuter.near D A.i hb] at eq
  change _≤cut+_
  linarith only [h,eq]

theorem between (hb : M.diagram.B=18) (plain : Book false) (marked : Book true)
    {span : MixedSpan D} (A : Cut D span) (s : Fin P.size) (few : ears D≤1)
    (cnt : Planar.B18Actual.RunGeometry.steps M P whole s=3) (ordinary : ∀j,jump M P whole s j=1)
    (n m : Nat) (parts : n+m=13) (start : Planar.B18Actual.RunGeometry.first M P s=path D A.i (2+n)) :
    (due n m:ℝ)≤K9.Shell.Ears.NinePath.Retained.wedge D A.i (N D (N D A.i))-dueAt D (9/20) A.x.val-
      7.85*(edgeTurn D A.i+edgeTurn D (N D A.i))+(∑j∈Finset.univ\B17.Mothers.OneEar.slots D A.i,earned D j):=by
  have h:=between_at M P hb plain marked A s n m parts start (-4.698) (loss n) (loss m)
    (three M P whole s few cnt ordinary) (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.spill (key n) _) (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.spill (key m) _)
  unfold due
  push_cast
  linarith only [h]

include P whole in
theorem settle_bill {span : MixedSpan D} (A : Cut D span) (debt : ℝ)
    (paid : debt≤K9.Shell.Ears.NinePath.Retained.wedge D A.i (N D (N D A.i))-bill D A.x.val-
      7.85*(edgeTurn D A.i+edgeTurn D (N D A.i))+(∑j∈Finset.univ\B17.Mothers.OneEar.slots D A.i,earned D j)) :
    (7.85+0.45)*(2*Real.pi)+debt≤(∑f∈layer D (Q D) 3,area f upperRadius)+
      ∑f∈layer D (Q D) 2,(area f upperRadius-0.45*sector D (Finset.univ\Q D) f):=by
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
  have which:=subscribers D A
  change _≤C-bill D A.x.val-7.85*(edgeTurn D A.i+edgeTurn D (N D A.i))+
    ∑j∈E,(W j-amount D j-7.85*edgeTurn D j) at paid
  have full:=Classification.B17Profile.Outer.SeventeenProfile.layers D (fun f=>area f upperRadius)
  rw [A.original,Finset.sum_singleton] at full
  have angles:=Classification.B17Profile.SeventeenProfile.flux M P whole
  dsimp only at angles
  rw [whole] at angles
  simp only [TenEarRealEdges.bill,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at which paid ⊢
  linarith only [which,paid,angles,full,perimeter,corner,turns,sums]

include P whole in
theorem settle {span : MixedSpan D} (A : Cut D span) (debt : ℝ)
    (paid : debt≤K9.Shell.Ears.NinePath.Retained.wedge D A.i (N D (N D A.i))-dueAt D (9/20) A.x.val-
      7.85*(edgeTurn D A.i+edgeTurn D (N D A.i))+(∑j∈Finset.univ\B17.Mothers.OneEar.slots D A.i,earned D j)) :
    (7.85+0.45)*(2*Real.pi)+debt≤(∑f∈layer D (Q D) 3,area f upperRadius)+
      ∑f∈layer D (Q D) 2,(area f upperRadius-0.45*sector D (Finset.univ\Q D) f):=by
  have charge:=one_face D (9/20) (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius)
    (M.diagram.rho_lt.trans radius_lt_upperRadius).le A.x.property
  change bill D A.x.val≤dueAt D (9/20) A.x.val at charge
  apply settle_bill M P whole A debt
  linarith only [paid,charge]

theorem physical (hb : M.diagram.B=18) (plain : Book false) (marked : Book true)
    {span : MixedSpan D} (A : Cut D span) (s : Fin P.size) (few : ears D≤1)
    (cnt : Planar.B18Actual.RunGeometry.steps M P whole s=3) (ordinary : ∀j,jump M P whole s j=1)
    (n m : Nat) (parts : n+m=13) (start : Planar.B18Actual.RunGeometry.first M P s=path D A.i (2+n)) :
    (7.85+0.45)*(2*Real.pi)+(due n m:ℝ)≤(∑f∈layer D (Q D) 3,area f upperRadius)+
      ∑f∈layer D (Q D) 2,(area f upperRadius-0.45*sector D (Finset.univ\Q D) f):=by
  exact settle M P whole A _ (between M P whole hb plain marked A s few cnt ordinary n m parts start)

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths
