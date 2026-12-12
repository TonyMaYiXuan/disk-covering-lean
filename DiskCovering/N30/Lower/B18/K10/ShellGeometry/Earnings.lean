module

public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Original

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellEarnings
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_vsub_triangle vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars K9.Shell.Ears.TwoEars.Fan TwoEars.Fan K9.Shell.Ears.NinePath.Ring B17.OneDeep.Eleven
open DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBands DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellOriginal Ears.B18Actual.TenEarRealEdges
open scoped BigOperators Classical
noncomputable section

def discount (s : ℝ) :=max 0 (mass s-1/5000)
theorem credit_enough (j : Band) {s : ℝ} (s0 : 0≤s) (lo : (Bare.Circles.B18Actual.TenBareCircleBounds.unit (lowRad j):ℝ)≤s)
    (hi : s≤(Bare.Circles.B18Actual.TenBareCircleBounds.unit (highRad j):ℝ)) : discount s≤(credit j:ℝ):=by
  have positive : (0:ℚ)≤credit j:=le_max_left _ _
  exact max_le (Rat.cast_nonneg.mpr positive) (by linarith only [gain j s0 lo hi])

variable {n : Nat} (D : RadialStrictVoronoiCover n radius)

def subscriber (f : D.Face) (h : f∈layer D (Q D) 1) := singleLabel D (Finset.mem_filter.mp h).2
def rebate (f : D.Face) := if h:f∈layer D (Q D) 1 then discount (shellLength D (subscriber D f h)) else 0

theorem member (f : D.Face) (h : f∈layer D (Q D) 1) : subscriber D f h∈f.val∩Q D:=by
  have hc : (f.val ∩ Q D).card = 1 := (Finset.mem_filter.mp h).2
  exact (Finset.card_eq_one.mp hc).choose_spec.symm ▸ Finset.mem_singleton_self _

theorem floor (f : D.Face) (s : Fin D.m) (sm : s∈f.val) (i : Fin D.B) (a : O D i∈f.val) :
    1.586≤shellLength D s:=by
  have R:=D.rho_lt.trans radius_lt_upperRadius
  have far:=(K9.Shell.Ears.TwoEars.Fan.Double.region D R i).1
  change (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤length (D.center (O D i))/upperRadius at far
  have xy:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f a) (D.witness_rods f sm)
  change length (vsub (D.center (O D i)) (D.center s))≤2*D.rho at xy
  have above:=(le_div_iff₀ u_pos).mp far
  have tri:=length_vsub_triangle (D.center (O D i)) (D.center s) (0,0)
  rw [length_vsub_zero,length_vsub_zero] at tri
  have minq : (1.586:ℝ)*upperRadius≤((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-3)*upperRadius:=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]
  apply (le_div_iff₀ u_pos).mpr
  linarith only [above,xy,tri,R,minq]

private theorem flip {c : Bool} {j : Band} {g V d x y fee : ℝ} (F : Actual c j g V d x y fee) :
    Actual c j g V d y x fee:=
  ⟨F.right,F.left,by rw [add_comm];exact F.gap,F.chord,F.apex,F.ordinary⟩

theorem ordinary (plain : Ears.B18Actual.TenEarOriginal.Book false) (shelf : ∀j,Book false j) (i : Fin D.B) (dir : Fin 3) :
    -1.65146+Ears.B18Actual.TenEarOriginal.V D dir.succ i-Ears.B18Actual.TenEarOriginal.V D dir.castSucc (N D i)+rebate D (Classification.BoundaryFacePrices.face D i)≤earned D i ∧
    -1.65146+Ears.B18Actual.TenEarOriginal.V D dir.succ (N D i)-Ears.B18Actual.TenEarOriginal.V D dir.castSucc i+rebate D (Classification.BoundaryFacePrices.face D i)≤earned D i:=by
  let f:=Classification.BoundaryFacePrices.face D i
  let k:=N D i
  have base:=Ears.B18Actual.TenEarOriginal.regular D plain i dir
  have fee:=Ears.B18Actual.TenEarRealEdges.priced D i
  by_cases active:f∈layer D (Q D) 1
  · let s:=subscriber D f active
    have sm:=member D f active
    obtain ⟨af,bf,ab⟩:=boundary_labels D i
    have minRad:=floor D f s (Finset.mem_inter.mp sm).1 i af
    rcases band_or_empty minRad with ⟨j,lo,hi⟩|empty
    · have H:=DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellOriginal.from_face D false j i k s f active sm af bf ab hi (fun _=>⟨rfl,rfl⟩)
      have angle:edgeTurn D i=turn D i k:=ite_eq_left (Classification.OwnerEdgeGeometry.owner_gap_positive D i).le
      rw [←angle] at H
      have U:=D.rho_lt.trans radius_lt_upperRadius
      have geo:=ordinary_edge D U i
      have v:=Ears.B18Actual.TenEarVariance.square_gap D U.le i k
      have rev : (outerRadius D k-outerRadius D i)^2≤81/100:=by
        nlinarith only [v]
      have foot:=Ears.B18Actual.TenEarVariance.original_ordinary D U i
      obtain ⟨a,b,F,G,raw⟩:=foot
      have witness : ∃a b : ℝ,Ears.B18Actual.TenEarVariance.Foot (outerRadius D i) a ∧ Ears.B18Actual.TenEarVariance.Foot (outerRadius D k) b ∧
          edgeTurn D i≤a+b+(if false then 0.44 else 0):=⟨a,b,F,G,by simp only [Bool.false_eq_true,ite_false,add_zero];linarith only [raw]⟩
      have opposite : ∃a b : ℝ,Ears.B18Actual.TenEarVariance.Foot (outerRadius D k) a ∧ Ears.B18Actual.TenEarVariance.Foot (outerRadius D i) b ∧
          edgeTurn D i≤a+b+(if false then 0.44 else 0):=⟨b,a,G,F,by simp only [Bool.false_eq_true,ite_false,add_zero];linarith only [raw]⟩
      have L:=DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBands.root geo j H v witness (shelf j) dir
      have R:=DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBands.root geo.mirror j (flip H) rev opposite (shelf j) dir
      have enough:=credit_enough j (by linarith only [minRad] : 0≤shellLength D s) lo hi
      change 7.85*edgeTurn D i+(-1.65146+Ears.B18Actual.TenEarOriginal.V D dir.succ i-Ears.B18Actual.TenEarOriginal.V D dir.castSucc k)+
        (credit j:ℝ)≤edgeCross D i/(2*upperRadius^2)-bill D f at L
      change 7.85*edgeTurn D i+(-1.65146+Ears.B18Actual.TenEarOriginal.V D dir.succ k-Ears.B18Actual.TenEarOriginal.V D dir.castSucc i)+
        (credit j:ℝ)≤edgeCross D i/(2*upperRadius^2)-bill D f at R
      have rebateId : rebate D f=discount (shellLength D s):=dite_eq_left active
      change _+rebate D f≤_ ∧ _+rebate D f≤_
      rw [rebateId];unfold earned amount
      rw [ite_eq_left active]
      constructor <;> linarith only [L,R,enough]
    · have free : rebate D f=0:=by simp only [rebate,dite_eq_left active];change max 0 (mass (shellLength D s)-1/5000)=0;rw [empty];norm_num
      change _+rebate D f≤_ ∧ _+rebate D f≤_
      rw [free,add_zero,add_zero];exact ⟨base.1.trans fee,base.2.trans fee⟩
  · have free : rebate D f=0:=dite_eq_right active
    change _+rebate D f≤_ ∧ _+rebate D f≤_
    rw [free,add_zero,add_zero];exact ⟨base.1.trans fee,base.2.trans fee⟩

theorem cut (old : Ears.B18Actual.TenEarOriginal.Book true) (shelf : ∀j,Book true j)
    {i : Fin D.B} {f : Subscribers D} (e : Ear D f.val i) :
    let k:=N D (N D i)
    7.85*(edgeTurn D i+edgeTurn D (N D i))-2.3345-Ears.B18Actual.TenEarOriginal.V D 3 i-Ears.B18Actual.TenEarOriginal.V D 3 k+
      rebate D f.val≤K9.Shell.Ears.NinePath.Retained.wedge D i k-bill D f.val:=by
  let k:=N D (N D i);let s:=subscriber D f.val f.property
  have U:=D.rho_lt.trans radius_lt_upperRadius
  have base:=Ears.B18Actual.TenEarOriginal.cut_price D old e
  have paid:=one_face D (9/20) u_pos U.le f.property
  have sm:=member D f.val f.property
  have minRad:=floor D f.val s (Finset.mem_inter.mp sm).1 i e.endpoints.1
  rcases band_or_empty minRad with ⟨j,lo,hi⟩|empty
  · have H:=DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellOriginal.from_face D true j i k s f.val f.property sm e.endpoints.1 e.endpoints.2
      e.distinct hi (fun h=>by cases h)
    have angle : edgeTurn D i+edgeTurn D (N D i)=turn D i k:=Classification.OwnerTriangle.double_angle D i U
    rw [←angle] at H
    have geo:=cut_edge D U e
    have v:=Ears.B18Actual.TenEarVariance.square_gap D U.le i k
    have foot:=Ears.B18Actual.TenEarVariance.original_cut D U i
    have bound:=DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBands.root geo j H v foot (shelf j) 0
    have enough:=credit_enough j (by linarith only [minRad] : 0≤shellLength D s) lo hi
    have rebateId : rebate D f.val=discount (shellLength D s):=dite_eq_left f.property
    change 7.85*(edgeTurn D i+edgeTurn D (N D i))+(-2.3345-Ears.B18Actual.TenEarOriginal.V D 3 i-Ears.B18Actual.TenEarOriginal.V D 3 k)+
      (credit j:ℝ)≤K9.Shell.Ears.NinePath.Retained.wedge D i k-bill D f.val at bound
    dsimp only;rw [rebateId];linarith only [bound,enough]
  · have free : rebate D f.val=0:=by rw [rebate,dite_eq_left f.property];change max 0 (mass (shellLength D s)-1/5000)=0;rw [empty];norm_num
    dsimp only;rw [free,add_zero]
    change bill D f.val≤dueAt D (9/20) f.val at paid
    dsimp only at base
    linarith only [paid,base]

end
end DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellEarnings
