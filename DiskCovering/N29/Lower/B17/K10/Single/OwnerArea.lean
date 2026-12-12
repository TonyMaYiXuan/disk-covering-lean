module

public import DiskCovering.N29.Lower.B17.K10.Single.PairTurns

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (far)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot dot_comm length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)
open Geometry.Radial (length_vsmul_nonneg)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondFrontier DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle Geometry.Basic.OrthogonalPhase Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open Residual.Bridge.Receiver.BridgeLeaf (rim17)
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

private theorem positive_account {a weight : Slot10→ℝ} (one : (∑ j,a j)=2*Real.pi)
    (lim : ∀ j, |a j|≤4/3) (size : ∀ j,49/4≤weight j ∧ weight j≤41/2) :
    0<∑ j,weight j*Real.sin (a j) := by
  let y:=fun j=>max (a j) 0
  let z:=fun j=>max (-a j) 0
  have pair (j): y j-z j=a j:=by
    dsimp only [y,z]
    by_cases h:0≤a j
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h)),zero_sub,neg_neg]
  have bound (j): y j+z j≤4/3:=by
    dsimp [y,z];by_cases h:0≤a j
    · simpa [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h] using lim j
    · have neg:=le_of_not_ge h
      simpa [max_eq_right neg,max_eq_left (neg_nonneg.mpr neg),abs_of_nonpos neg] using lim j
  have money (j): (17/2:ℝ)*y j-(41/2:ℝ)*z j≤weight j*Real.sin (a j):=by
    by_cases h:0≤a j
    · have cap:=(abs_le.mp (lim j)).2
      have cube:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h cap 2) h
      have paid: (7/10:ℝ)*a j≤Real.sin (a j):=by nlinarith only [Real.sin_ge_sub_cube h,cube,h]
      have ok:=mul_le_mul (size j).1 paid (mul_nonneg (by norm_num) h) (by linarith only [(size j).1] : 0≤weight j)
      simp only [y,z,max_eq_left h,max_eq_right (neg_nonpos.mpr h),mul_zero,sub_zero]
      linarith only [ok,h]
    · have neg: a j≤0:=le_of_not_ge h
      have tk: 0≤ -a j:=neg_nonneg.mpr neg
      have lower:=Real.sin_le tk
      rw [Real.sin_neg] at lower
      have pay:=mul_le_mul_of_nonneg_left (show a j≤Real.sin (a j) by linarith only [lower]) (by linarith only [(size j).1] : 0≤weight j)
      have discount:=mul_le_mul_of_nonpos_right (size j).2 neg
      simp only [y,z,max_eq_right neg,max_eq_left tk,mul_zero,zero_sub,mul_neg,neg_neg]
      exact discount.trans pay
  have paid:=Finset.sum_le_sum (s:=Finset.univ) fun j _=>money j
  have cap:=Finset.sum_le_sum (s:=Finset.univ) fun j _=>bound j
  have spin : (∑ j,(y j-z j))=∑ j,a j:=Finset.sum_congr rfl (fun j _=>pair j)
  rw [one,Finset.sum_sub_distrib] at spin
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at cap
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at paid
  linarith only [paid,cap,spin,Real.pi_gt_three]

private theorem angle_cap {a z : Point} (rad : 7/2≤length a) (paid : sqDist z a≤4) :
    |Geometry.Basic.SignedAngle.value a z|≤2/3 ∧ |Geometry.Basic.SignedAngle.value z a|≤2/3 := by
  have lo : 0<length a:=by linarith
  have angle:=DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (r:=2) (by norm_num) (by linarith : 2<length a) (by norm_num at paid ⊢;exact paid)
  have frac : 2/length a≤4/7:=(div_le_iff₀ lo).mpr (by linarith only [rad])
  have small : Real.arcsin (4/7)≤2/3 := (Real.arcsin_le_iff_le_sin (by norm_num)
      (by constructor <;> linarith only [Real.pi_gt_three] : 2/3∈Set.Icc (-(Real.pi/2)) (Real.pi/2))).mpr
    (by linarith only [Real.sin_ge_sub_cube (by norm_num : (0:ℝ)≤2/3)])
  have cost:=angle.trans ((Real.arcsin_le_arcsin frac).trans small)
  exact ⟨by rwa [Geometry.Basic.SignedAngle.abs_value],by rwa [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.VectorAngle.angle_symm]⟩

theorem owner_incidence (A : Drawn C) (M : CappedMinimum 29 n r d) (_coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) :
    let o:=fun j : Slot10=>rho d (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j)
    (∀ j,A.V (ownerNode j)=reflected A.direction (o j)) ∧
    (∀ j,(B18.Classification.Eighteen.Chord.q:ℝ)-1≤length (o j) ∧ length (o j)≤4512/1000) ∧
    ∀ j,sqDist (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.circleSites C j) (o j)≤4 ∧ sqDist (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.circleSites C (j+1)) (o j)≤4 := by
  let o:=fun j : Slot10=>rho d (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j)
  let s:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.circleSites C
  let t:=finRotate 10
  have next (j : Slot10):t j=j+1:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.rotate_labels j
  have os (j : Slot10):A.V (ownerNode j)=reflected A.direction (o j):=by
    rw [A.raw _ ((node_index.1 j).1.trans (by decide : 10<22)),(original_sites C).1]
  have sh (j : Slot10):A.V (shellNode j)=reflected A.direction (s j):=by
    have id : shellNode j=coreNode (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j) := rfl
    rw [id,A.raw _ (node_index.2.1 (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j)).2.1,(original_sites C).2]
    rfl
  have own (j : Slot10):Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j∈positiveOwners d:=by
    unfold Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner;rw [owner_at_pose]
    rw [←(rim17 D hb).2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have rad (j : Slot10) : (B18.Classification.Eighteen.Chord.q:ℝ)-1≤length (o j) ∧ length (o j)≤4512/1000:=by
    have lim : (B18.Classification.Eighteen.Chord.q:ℝ)*r≤1:=(mul_le_mul_of_nonneg_left cap (by norm_num [B18.Classification.Eighteen.Chord.q] : 0≤(B18.Classification.Eighteen.Chord.q:ℝ))).trans (by norm_num [Root.cap,B18.Classification.Eighteen.Chord.q])
    have z:=DiskCovering.N29.Lower.Classification.EightPrice.owner_domain_at (by norm_num [B18.Classification.Eighteen.Chord.q]) M lim (own j)
    dsimp only [o,rho];rw [length_vsmul_nonneg _ _ (show 0≤B17Unit22.DeepCircle.Q by norm_num)]
    norm_num [DiskCovering.N29.Lower.Classification.EightPrice.radialAt,B18.Classification.Eighteen.Chord.q,B17Unit22.DeepCircle.Q] at z ⊢
    constructor <;> linarith only [z.1,z.2]
  have rods (j : Slot10):sqDist (s j) (o j)≤4 ∧ sqDist (s (t j)) (o j)≤4:=by
    let f:=faceSide j
    let w:=A.V (faceNode f)
    have id:=node_index.2.2.2.2.2.1 j
    have near (i) (m:i∈verts (named C.key f)):length (vsub w (A.V i))≤1:=
      length_le_of_sq_le (by norm_num) (by rw [one_pow];change sqDist w (A.V i)≤1;exact (A.legs f i m).1)
    have own:=near (ownerNode j) (by simp [f,named,id.1,id.2,verts])
    have shell (k : Slot10) (mem:shellNode k∈verts (named C.key f)):sqDist (s k) (o j)≤4:=by
      have a:=near _ mem
      have cost:=length_vsub_triangle (A.V (shellNode k)) w (A.V (ownerNode j))
      rw [length_vsub_swap (A.V (shellNode k)) w] at cost
      have bound : length (vsub (A.V (shellNode k)) (A.V (ownerNode j)))≤2:=by linarith only [a,own,cost]
      have sq:=pow_le_pow_left₀ (length_nonneg _) bound 2
      rw [length_sq] at sq
      change sqDist (A.V (shellNode k)) (A.V (ownerNode j))≤2^2 at sq
      rw [sh,os,reflected_distance] at sq;norm_num at sq;exact sq
    constructor
    · exact shell j (by simp [f,named,id.1,id.2,verts])
    · rw [next];exact shell (j+1) (by simp [f,named,id.1,id.2,verts])
  exact ⟨os,rad,fun j=>by simpa only [next] using rods j⟩

theorem owner_area (A : Drawn C) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) :
    0<∑ j : Slot10,cross (A.V (ownerNode j)) (A.V (ownerNode (j+1))) := by
  let o:=fun j : Slot10=>rho d (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j)
  let s:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.circleSites C
  let t:=finRotate 10
  have next (j : Slot10):t j=j+1:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.rotate_labels j
  obtain ⟨os,actual,paid⟩:=owner_incidence A M coarse cap
  have rad (j : Slot10) : 7/2≤length (o j) ∧ length (o j)≤4512/1000:=by
    exact ⟨(by norm_num [B18.Classification.Eighteen.Chord.q] : (7:ℝ)/2≤(B18.Classification.Eighteen.Chord.q:ℝ)-1).trans (actual j).1,(actual j).2⟩
  have rods (j : Slot10):sqDist (s j) (o j)≤4 ∧ sqDist (s (t j)) (o j)≤4:=by
    simpa only [next] using paid j
  have far (j) : 2<length (o j):=by linarith only [(rad j).1]
  have old (i):0<dot (o i) (s i):=by
    rw [dot_comm];apply Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=2) (by norm_num) (far i);norm_num;exact (rods i).1
  have new' (i):0<dot (o i) (s (t i)):=by
    rw [dot_comm];apply Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=2) (by norm_num) (far i);norm_num;exact (rods i).2
  let v:=fun j=>Geometry.Basic.SignedAngle.value (o j) (o (t j))
  let sign:=orientation A.direction
  have right : sign=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.poseSign C.pose:=by
    have pay:=chain_area A
    rw [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.posed_area C] at pay
    have good:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.canonical_area C M coarse
    cases b:A.direction <;> cases e:C.pose.2.1 <;> simp [sign,b,e,orientation,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.poseSign] at pay ⊢ <;> linarith
  have spin:=Geometry.Basic.CyclicCarrierWinding.turn_sum_eq t s o old new'
  have posed : (∑ j,Geometry.Basic.SignedAngle.turn (s j) (s (t j)))=sign:=by
    simp_rw [next];exact (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.wind_signed C).trans right.symm
  rw [posed] at spin
  change (∑ j,v j/(2*Real.pi))=sign at spin
  rw [←Finset.sum_div] at spin
  have sum:= (div_eq_iff (by positivity : 2*Real.pi≠0)).mp spin
  have one : (∑ j,sign*v j)=2*Real.pi:=by
    rw [←Finset.mul_sum,sum];cases b:A.direction <;> simp [sign,orientation,b]
  have bounds (j): |sign*v j|≤4/3:=by
    have eq:=Geometry.Basic.CyclicCarrierWinding.carrier_edge_insert (σ:=t) (p:=s) (c:=o) old new' j
    unfold Geometry.Basic.SignedAngle.turn at eq
    have v0 : v j=Geometry.Basic.SignedAngle.value (o j) (s (t j))+Geometry.Basic.SignedAngle.value (s (t j)) (o (t j)):=by
      rw [←add_div] at eq;exact ((div_left_inj₀ (by positivity : 2*Real.pi≠0)).mp eq).symm
    rw [abs_mul,v0];have abs1 : |sign|=1:=by cases b:A.direction <;> simp [sign,orientation,b]
    rw [abs1,one_mul]
    exact (abs_add_le ..).trans (((add_le_add (angle_cap (rad j).1 (rods j).2).1
      (angle_cap (rad (t j)).1 (rods (t j)).1).2)).trans (by norm_num))
  let weight:=fun j=>length (o j)*length (o (t j))
  have weights (j) : 49/4≤weight j ∧ weight j≤41/2:=by
    have a:=mul_le_mul (rad j).1 (rad (t j)).1 (by norm_num) (length_nonneg _)
    have b:=mul_le_mul (rad j).2 (rad (t j)).2 (length_nonneg _) (by norm_num)
    constructor <;> dsimp [weight] <;> linarith only [a,b]
  have bill:=positive_account one bounds weights
  have amount (j):cross (A.V (ownerNode j)) (A.V (ownerNode (j+1)))=weight j*Real.sin (sign*v j):=by
    rw [os,os,←next];have z:=Geometry.Basic.SignedAngle.cross_value (o j) (o (t j))
    cases b:A.direction <;> simp [sign,orientation,b,reflected,reflect_cross,v,weight] <;> linarith only [z]
  simp_rw [amount];exact bill
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
