module

public import DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTenFan
meta import DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTenFan

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Cap
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_swap vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile Classification.B16Profile.SixteenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open B16.StarFaceGeometry B16.StarAngleSupport B18.TwoEars.Fan B18.OriginalEars
open scoped BigOperators
noncomputable section

def shellFees : DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Angles.Fees:=⟨0,0,0.4,0.4,0.726⟩
def rimFees : ChordBill:=⟨0,0.4,-0.54,1.0405⟩
theorem shell_checked : DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Angles.tree shellFees 36 true 0 3.1416 0 3.1416=true:=by native_decide
theorem rim_checked : cutTree rimFees 15 0 32768=true:=by native_decide
theorem acute_checked : check ((0.27-0.54)/2) (2.3226/2) 18 0 3.142=true:=by native_decide
theorem flat_checked : check (-0.54/2) (2.0607/2) 18 0 3.142=true:=by native_decide
theorem single_checked : check 0.27 1.5965 18 0 3.142=true:=by native_decide
theorem opposite_checked : check (-0.27) 1.0305 18 0 3.142=true:=by native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem inside (hU : D.rho<upperRadius) (f : D.Face) {x y z : Fin D.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius-0.1*B18.TwoEars.Fan.Zero.sideSq D z y-0.1*B18.TwoEars.Fan.Zero.sideSq D x z≤0.726:=by
  obtain ⟨r,r0,r1,total,ar,zy,xz',_⟩:=B18.TwoEars.Fan.Zero.circle_data D hU f xf yf zf xy xz yz
  have X:=angle_domain xf;have Y:=angle_domain yf;have Z:=angle_domain zf
  have cap:=DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Angles.angle_bill shellFees (by norm_num [shellFees]) (by norm_num [shellFees]) (by norm_num [shellFees]) (by norm_num [shellFees]) shell_checked
    X.1 Y.1 (by linarith only [total,Z.1])
  norm_num only [shellFees,Rat.cast_ofScientific,Rat.cast_zero,zero_mul,add_zero] at cap
  rw [show angleAt x f+angleAt y f=Real.pi-angleAt z f by linarith only [total],Real.sin_pi_sub] at cap
  have unit : r^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ r0 r1 2
  nlinarith only [ar,zy,xz',mul_le_mul_of_nonneg_left cap (sq_nonneg r),unit]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem on_rim (whole : originalBlock M.root=Q M.diagram) (i : Fin P.size) :
    DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.High.outer M.diagram (P.outsideFace i)+0.1*B18.TwoEars.Fan.Zero.sideSq M.diagram
      (P.vertex (finRotate P.size i)) (P.vertex i)≤1.0405:=by
  let D:=M.diagram;let g:=P.outsideFace i
  let a:=P.vertex i;let b:=P.vertex (finRotate P.size i);let O:=Finset.univ\Q D
  have ao : a∉O:=fun h=>(Finset.mem_sdiff.mp h).2 (whole ▸ (Finset.mem_inter.mp (P.vertex_mem i)).1)
  have bo : b∉O:=fun h=>(Finset.mem_sdiff.mp h).2 (whole ▸ (Finset.mem_inter.mp (P.vertex_mem _)).1)
  have oo : P.support i∈O:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h=>mem_interiorSites.mp h (P.support_outer i)⟩
  have oc : g.val∩O={P.support i}:=by
    rw [P.outside_vertices i];ext p
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h,d⟩;exact (h.resolve_left (fun e=>ao (by subst e;exact d))).resolve_left (fun e=>bo (by subst e;exact d))
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),oo⟩
  have gc : (g.val∩O).card=1:=by rw [oc,Finset.card_singleton]
  have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have hu:=D.rho_lt.trans radius_lt_upperRadius
  have h:=one_face D (-0.54) u hu.le (Q:=O) (f:=g) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gc⟩)
  have ag : a∈g.val:=by rw [P.outside_vertices];simp [a]
  have bg : b∈g.val:=by rw [P.outside_vertices];simp [b]
  rw [chord_of_pair D gc (P.consecutive_ne D.normalizedCover i) ag bg ao bo upperRadius] at h
  let d:=length (vsub (D.center b) (D.center a))/(2*upperRadius)
  have rod:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods g bg) (D.witness_rods g ag)
  change length (vsub (D.center b) (D.center a))≤2*D.rho at rod
  have d0 : 0≤d:=by dsimp only [d];exact div_nonneg (length_nonneg _) (by linarith only [u])
  have d1 : d≤1:=(div_le_one (by positivity)).mpr (by linarith only [rod,hu])
  have cap:=chord_support rimFees (by norm_num [rimFees]) rim_checked d0 d1
  norm_num only [rimFees,Rat.cast_ofScientific,Rat.cast_zero,Rat.cast_neg,zero_mul,zero_add] at cap
  change area g upperRadius-0.54*sector D O g+0.1*B18.TwoEars.Fan.Zero.sideSq D b a≤1.0405
  have eq : B18.TwoEars.Fan.Zero.sideSq D b a=4*d^2:=by unfold B18.TwoEars.Fan.Zero.sideSq d;field_simp [u.ne'];ring
  rw [eq]
  change area g upperRadius+(-0.54)*sector D O g≤chordCapacity (-0.54) d at h
  linarith only [cap,h]

/-- When the unique SSS meets two different rim edges, the same two squares
are charged on the collar faces and deducted on their shared central face. -/
theorem two_rim (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10)
    (f : M.diagram.Face) {i j : Fin P.size} (ij : i≠j) (first : P.insideFace i=f) (second : P.insideFace j=f) :
    area f upperRadius+DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.High.outer M.diagram (P.outsideFace i)+DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.High.outer M.diagram (P.outsideFace j)≤2.807:=by
  let D:=M.diagram
  let rot:=finRotate P.size
  have ai:=Classification.B16Profile.SixteenProfile.Shell.rim_inside M P i;rw [first] at ai
  have aj:=Classification.B16Profile.SixteenProfile.Shell.rim_inside M P j;rw [second] at aj
  have sub : ({i,rot i,j,rot j}:Finset (Fin P.size)).image P.vertex⊆f.val:=by
    rw [Finset.image_insert,Finset.image_insert,Finset.image_insert,Finset.image_singleton]
    exact Finset.insert_subset ai.1 (Finset.insert_subset ai.2 (Finset.insert_subset aj.1 (Finset.singleton_subset_iff.mpr aj.2)))
  have c:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ P.vertex.injective,f.card] at c
  have starts (k : ℕ) (h : k=10) : ∀a b : Fin k,a≠b → ({a,finRotate k a,b,finRotate k b}:Finset _).card≤3 →
      finRotate k a=b ∨ finRotate k b=a:=by subst k;decide +kernel
  have once (v u : Fin P.size) (d : rot v=u) (a : P.insideFace v=f) (b : P.insideFace u=f) :
      area f upperRadius+DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.High.outer D (P.outsideFace v)+DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.High.outer D (P.outsideFace u)≤2.807:=by
    have ab:=Classification.B16Profile.SixteenProfile.Shell.rim_inside M P v;rw [a] at ab
    have bc:=Classification.B16Profile.SixteenProfile.Shell.rim_inside M P u;rw [b] at bc
    have vu : P.vertex v≠P.vertex u:=d ▸ P.consecutive_ne D.normalizedCover v
    have far (n : ℕ) (h : n=10) : ∀i : Fin n,i≠finRotate n (finRotate n i):=by subst n;decide +kernel
    have ve : P.vertex v≠P.vertex (rot u):=P.vertex.injective.ne (by rw [←d];exact far _ hk _)
    have spend:=inside D (D.rho_lt.trans radius_lt_upperRadius) f ab.1 bc.2 bc.1 ve vu (P.consecutive_ne D.normalizedCover u).symm
    have left:=on_rim M P whole v;have right:=on_rim M P whole u
    change _+0.1*B18.TwoEars.Fan.Zero.sideSq D (P.vertex (rot v)) (P.vertex v)≤_ at left
    rw [d] at left
    have flip (a b : Fin D.m) : B18.TwoEars.Fan.Zero.sideSq D a b=B18.TwoEars.Fan.Zero.sideSq D b a:=by unfold B18.TwoEars.Fan.Zero.sideSq;rw [length_vsub_swap]
    rw [flip (P.vertex u) (P.vertex (rot u)),flip (P.vertex v) (P.vertex u)] at spend
    linarith only [left,right,spend]
  rcases starts _ hk i j ij c with h|h
  · exact once i j h first second
  · linarith only [once j i h second first]

end
end DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Cap

namespace DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Cap
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
def depth (f : D.Face):=(f.val∩deepSites D.center).card
def group (k : ℕ):=(layer D (Q D) 3).filter fun f=>depth D f=k

theorem partition {A : Type*} [AddCommMonoid A] (cost : D.Face→A) :
    (∑f∈group D 0,cost f)+(∑f∈group D 1,cost f)+(∑f∈group D 2,cost f)+
      (∑f∈group D 3,cost f)=∑f∈layer D (Q D) 3,cost f:=by
  simp only [group,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  have hi : depth D f≤3:=(Finset.card_le_card Finset.inter_subset_left).trans f.card.le
  rcases (show depth D f=0 ∨ depth D f=1 ∨ depth D f=2 ∨ depth D f=3 by omega) with h|h|h|h <;>
    simp [h]

theorem pure : group D 0=shellTriangles D:=by
  ext f
  simp only [group,Finset.mem_filter,core_iff,shellTriangles,Finset.mem_univ,true_and,depth,Finset.card_eq_zero]
  constructor
  · rintro ⟨inner,none⟩ x hx
    by_contra missed
    have h : x∈f.val∩deepSites D.center:=Finset.mem_inter.mpr ⟨hx,Finset.mem_sdiff.mpr ⟨inner hx,missed⟩⟩
    simp only [none,Finset.notMem_empty] at h
  · intro entire
    refine ⟨entire.trans (fun _ h=>(Finset.mem_filter.mp h).1),Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro x hx
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2 (entire (Finset.mem_inter.mp hx).1)

theorem three (t : D.Face) (eq : t.val=deepSites D.center) : group D 3={t}:=by
  ext f;simp only [group,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨_,h⟩
    unfold depth at h
    have all : f.val∩deepSites D.center=f.val:=Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [f.card,h])
    apply Subtype.ext
    exact Finset.eq_of_subset_of_card_le (eq.symm ▸ Finset.inter_eq_left.mp all) (by rw [f.card,t.card])
  · intro h
    rw [h]
    have sub : t.val⊆Q D:=eq.symm ▸ Finset.sdiff_subset
    exact ⟨(core_iff D _).mpr sub,by unfold depth;rw [←eq,Finset.inter_self,t.card]⟩

theorem degree_sum : (∑f∈layer D (Q D) 3,depth D f)=∑v∈deepSites D.center,(neighbors D.center v).card:=by
  let F:=layer D (Q D) 3
  let Z:=deepSites D.center
  have one (f : D.Face) : depth D f=∑v∈Z,if v∈f.val then 1 else 0:=by
    have g : Z.filter (fun v=>v∈f.val)=f.val∩Z:=by ext v;simp [and_comm]
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,g];rfl
  have starEq (v : Fin D.m) (dv : v∈Z) : F.filter (fun f=>v∈f.val)=B16.StarFaceGeometry.star D.center v:=by
    ext f;simp only [Finset.mem_filter,mem_star,and_iff_right_iff_imp]
    exact fun h=>at_deep D dv h
  simp_rw [one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v dv
  change (∑f∈F,if v∈f.val then 1 else 0)=(neighbors D.center v).card
  rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,starEq v dv,
    star_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dv).1)]

theorem counts (nf : (layer D (Q D) 3).card=14) (nz : (deepSites D.center).card=3)
    (six : ∀v∈deepSites D.center,(neighbors D.center v).card=6)
    (s t : D.Face) (cap : shellTriangles D={s}) (full : t.val=deepSites D.center) :
    (group D 1).card=9 ∧ (group D 2).card=3:=by
  have zero : (group D 0).card=1:=by rw [pure,cap,Finset.card_singleton]
  have high : (group D 3).card=1:=by rw [three D t full,Finset.card_singleton]
  have sites:=partition D (fun _=>(1:ℕ))
  simp only [Finset.sum_const,smul_eq_mul,mul_one,zero,high,nf] at sites
  have load (k : ℕ) : (∑f∈group D k,depth D f)=(group D k).card*k:=by
    have each : ∀f∈group D k,depth D f=k:=fun f hf=>(Finset.mem_filter.mp hf).2
    rw [Finset.sum_congr rfl each,Finset.sum_const,smul_eq_mul]
  have total:=partition D (depth D)
  simp only [load,zero,high,degree_sum] at total
  rw [Finset.sum_congr rfl six,Finset.sum_const,smul_eq_mul,nz] at total
  omega

end
end DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Cap
