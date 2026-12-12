module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.NonacuteCosts
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Unequal.Exit
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.NonacuteCosts
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Unequal.Exit

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Obtuse
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan Classification.B16Profile.SixteenProfile.LabelBalance Classification.B16Profile.SixteenProfile.Rim
open scoped BigOperators
noncomputable section

def tripleFees : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.SquaredAngles.Fees:=⟨0.333,0.333,0.247,0.247,1.5835⟩

theorem triangle_checks :
    DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.SquaredAngles.treeAt tripleFees 0.066 36 true 0 3.1416 0 3.1416=true ∧
    DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.faceTree 0.262 (-0.071) 0 0.06175 1.7032 36 true 0 3.1416 0 3.1416=true ∧
    DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.faceTree 0.262 0.262 0 0.0165 1.9058 36 true 0 3.1416 0 3.1416=true:=by native_decide

def markLeaf (l u : ℚ):=decide (|DiskCovering.N30.Lower.B18.TwoEars.Fan.mid l u|≤7 ∧
  (1+TwoEars.Fan.Single.cosHi l u)*max 0 (hiSin l u-0.614)+(hiSin l u)^2-0.448*l≤0.7901)
def markTree : ℕ→ℚ→ℚ→Bool
  | 0,l,u=>markLeaf l u
  | n+1,l,u=>markLeaf l u || (markTree n l (DiskCovering.N30.Lower.B18.TwoEars.Fan.mid l u) && markTree n (DiskCovering.N30.Lower.B18.TwoEars.Fan.mid l u) u)

theorem mark_checked : markTree 24 0 3.1416=true:=by native_decide

theorem mark_cost {a : ℝ} (domain : a∈Set.Icc 0 Real.pi) :
    (1+Real.cos a)*max 0 (Real.sin a-0.614)+(Real.sin a)^2-0.448*a≤0.7901:=by
  let good:=(1+Real.cos a)*max 0 (Real.sin a-0.614)+(Real.sin a)^2-0.448*a≤0.7901
  have leaf (l u : ℚ) (lo : (l:ℝ)≤a) (hi : a≤(u:ℝ)) (h : markLeaf l u=true) : good:=by
    obtain ⟨dom,price⟩:=of_decide_eq_true h
    have non:=Real.sin_nonneg_of_nonneg_of_le_pi domain.1 domain.2
    have s:=(enclosure l u dom lo hi non).2
    have delta : |a-(DiskCovering.N30.Lower.B18.TwoEars.Fan.mid l u:ℝ)|≤(half l u:ℝ):=by
      dsimp only [DiskCovering.N30.Lower.B18.TwoEars.Fan.mid,half];push_cast;rw [abs_le];constructor <;> linarith only [lo,hi]
    have angle:=(abs_le.mp ((Real.abs_cos_sub_cos_le a (DiskCovering.N30.Lower.B18.TwoEars.Fan.mid l u:ℝ)).trans delta)).2
    have c : Real.cos a≤(TwoEars.Fan.Single.cosHi l u:ℝ):=by
      simp only [TwoEars.Fan.Single.cosHi,Rat.cast_min,Rat.cast_one,Rat.cast_add,le_min_iff]
      exact ⟨Real.cos_le_one _,by linarith only [angle,(Exact.Interval.RationalTrig.cosRadian_enclosed (DiskCovering.N30.Lower.B18.TwoEars.Fan.mid l u) dom).2]⟩
    have pay:=mul_le_mul (show 1+Real.cos a≤1+(TwoEars.Fan.Single.cosHi l u:ℝ) by linarith only [c])
      (max_le_max_left 0 (sub_le_sub_right s 0.614)) (le_max_left _ _)
      (by linarith only [Real.neg_one_le_cos a,c] : 0≤1+(TwoEars.Fan.Single.cosHi l u:ℝ))
    have bound : (1+(TwoEars.Fan.Single.cosHi l u:ℝ))*max 0 ((hiSin l u:ℝ)-0.614)+(hiSin l u:ℝ)^2-0.448*(l:ℝ)≤0.7901:=by
      have hq : (((1+TwoEars.Fan.Single.cosHi l u)*max 0 (hiSin l u-0.614)+(hiSin l u)^2-0.448*l:ℚ):ℝ)≤((0.7901:ℚ):ℝ):=by exact_mod_cast price
      push_cast at hq
      norm_num at hq ⊢
      exact hq
    dsimp only [good];linarith only [bound,pay,pow_le_pow_left₀ non s 2,lo]
  have run (k : ℕ) (l u : ℚ) (lo : (l:ℝ)≤a) (hi : a≤(u:ℝ)) (h : markTree k l u=true) : good:=by
    induction k generalizing l u with
    | zero=>exact leaf l u lo hi h
    | succ k ih=>
      simp only [markTree,Bool.or_eq_true,Bool.and_eq_true] at h
      rcases h with yes|⟨left,right⟩
      · exact leaf l u lo hi yes
      rcases le_total a (DiskCovering.N30.Lower.B18.TwoEars.Fan.mid l u:ℝ) with lower|upper
      · exact ih _ _ lo lower left
      · exact ih _ _ upper hi right
  exact run 24 0 3.1416 (by simpa using domain.1) (by norm_num;linarith only [domain.2,Real.pi_lt_d6]) mark_checked

theorem near_pair {d : ℝ} (lo : 0≤d) (hi : d≤1) :
    chordCapacity (-0.071) d+chordCapacity (-0.528) d≤2.005:=by
  apply Classification.B16Profile.SixteenProfile.OnePath.joint_at (p:=0.528) (by norm_num) lo hi
  · intro a domain
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.2995) (C:=1.0025) (by norm_num) (by norm_num) (by native_decide) domain
  · intro a ha _
    linarith only [Real.sin_le_one a,ha,Real.pi_pos]

theorem far_pair {d : ℝ} (lo : 0≤d) (hi : d≤1) :
    chordCapacity 0.262 d+chordCapacity (-0.528) d≤2.3266:=by
  apply Classification.B16Profile.SixteenProfile.OnePath.joint_at (p:=0.528) (by norm_num) lo hi
  · intro a domain
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.133) (C:=1.1633) (by norm_num) (by norm_num) (by native_decide) domain
  · intro a ha _
    by_cases low : a≤1
    · linarith only [Real.sin_le ha,low,Real.pi_lt_d6]
    · linarith only [Real.sin_le_one a,le_of_not_ge low,Real.pi_lt_d6]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem three_square (hU : D.rho<upperRadius) (f : D.Face) {x y z : Fin D.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius-0.071*angleAt x f+0.262*angleAt y f+0.262*angleAt z f-
      0.06175*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D x z-0.06175*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D y x-0.0165*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D z y≤1.3605:=by
  obtain ⟨r,r0,r1,tri,ar,l,m,n'⟩:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.circle_data D hU f yf zf xf yz xy.symm xz.symm
  have X:=angle_domain xf;have Y:=angle_domain yf;have Z:=angle_domain zf
  have top : angleAt y f+angleAt z f≤Real.pi:=by linarith only [tri,X.1]
  have cap:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.SquaredAngles.angle_bill_at tripleFees 0.066 (by norm_num) (by norm_num [tripleFees]) (by norm_num [tripleFees]) (by norm_num [tripleFees]) (by norm_num [tripleFees])
    triangle_checks.1 Y.1 Z.1 top
  simp only [tripleFees,Rat.cast_ofScientific] at cap
  rw [show angleAt y f+angleAt z f=Real.pi-angleAt x f by linarith only [tri],Real.sin_pi_sub] at cap
  have base : 0.333*angleAt y f+0.333*angleAt z f≤1.5835:=by linarith only [top,Real.pi_lt_d6]
  have rr : r^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ r0 r1 2
  have w:=mul_le_mul_of_nonneg_left base (sub_nonneg.mpr rr)
  have c:=mul_le_mul_of_nonneg_left cap (sq_nonneg r)
  nlinarith only [w,c,ar,l,m,n',tri,Real.pi_gt_d6]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem middle_mark (i : Fin P.size) (z : Fin M.diagram.B) (owner : P.support i=O M.diagram z)
    (cnt : ((P.insideFace i).val∩deepSites M.diagram.center).card=1)
    (mark : Real.pi/2≤sector M.diagram (deepSites M.diagram.center) (P.insideFace i)) :
    let D:=M.diagram;let f:=P.insideFace i;let g:=P.outsideFace i
    area f upperRadius-0.071*sector D (deepSites D.center) f+TwoEars.Fan.Single.outer M g+
      0.08*angleAt (O D z) g-TwoEars.Fan.Single.legBill M P z i≤0.6788:=by
  let D:=M.diagram;let C:=O D z;let a:=P.vertex i;let b:=P.vertex (finRotate P.size i)
  let f:=P.insideFace i;let g:=P.outsideFace i;let Z:=deepSites D.center
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have ab : a≠b:=P.consecutive_ne D.normalizedCover i
  have nb (j : Fin P.size) : C≠P.vertex j:=fun e=>out D z (by rw [show O D z = P.vertex j from e]; exact originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem j)).1)
  have val : g.val={a,b,C}:=by rw [show g=P.outsideFace i from rfl,P.outside_vertices,owner]
  have cg : C∈g.val:=by rw [val];simp
  obtain ⟨legs,square⟩:=TwoEars.Fan.Single.leg_geometry D hU g cg (by rw [val];simp [a]) (by rw [val];simp [b,finRotate_apply]) (nb i) (nb _) ab
  have angular:=mark_cost (angle_domain cg)
  have cap:=nonacute_one_face D 0 ur hU.le (Q:=Z) (f:=f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cnt⟩) mark
  dsimp only at cap
  obtain ⟨af,bf⟩:=Classification.B16Profile.SixteenProfile.Shell.rim_inside M P i
  have no (k : Fin P.size) : P.vertex k∉Z:=fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem k)).2
  rw [chord_of_pair D cnt ab af bf (no _) (no _)] at cap
  let d:=length (vsub (D.center b) (D.center a))/(2*upperRadius)
  have rod:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f bf) (D.witness_rods f af)
  change length (vsub (D.center b) (D.center a))≤2*D.rho at rod
  have lo : 0≤d:=div_nonneg (length_nonneg _) (by linarith only [ur])
  have hi : d≤1:=(div_le_one (by linarith only [ur])).mpr (by linarith only [hU,rod])
  have rad : 0≤1-d^2:=by nlinarith only [lo,hi,mul_nonneg lo (sub_nonneg.mpr hi)]
  have q : 1-d≤Real.sqrt (1-d^2):=by
    apply (sq_le_sq₀ (sub_nonneg.mpr hi) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt rad]
    nlinarith only [mul_nonneg lo (sub_nonneg.mpr hi)]
  change area f upperRadius+0*_≤max (d^2+0*_) (d*(1-Real.sqrt (1-d^2))+0*_) at cap
  simp only [zero_mul,add_zero] at cap
  have ar:=cap.trans (max_le le_rfl (by linarith only [mul_le_mul_of_nonneg_left q lo]))
  dsimp only [TwoEars.Fan.Single.outer,TwoEars.Fan.Single.legBill]
  rw [TwoEars.Fan.Single.outer_corner M P i z owner]
  linarith only [angular,square,legs,mark,ar,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Obtuse
