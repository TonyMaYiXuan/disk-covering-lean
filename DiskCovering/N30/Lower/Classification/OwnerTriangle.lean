module

public import DiskCovering.N30.Lower.Classification.BoundaryFacePrices
meta import DiskCovering.N30.Lower.Classification.BoundaryFacePrices

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerTriangle
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross dot dot_comm dot_self length length_nonneg vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N30.Lower.Classification.OwnerAreaBudget DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.TwoFiveStars
open scoped BigOperators
noncomputable section

def slope (b : Nat) : ℚ := if b=16 then 1554/1000 else 1119/1000
def offset (b : Nat) : ℚ := if b=16 then 31372/100000 else 14333/100000
def debit (b : Nat) : ℚ := if b=16 then 0 else DiskCovering.N30.Lower.Classification.BoundaryFacePrices.limit
def width : ℚ := 5652/10000
def chordRate : ℚ := (1-upperRadiusQ)^2*(1-width^2/6)
def A : ℚ := 12990382/10000000

private theorem rows : (DiskCovering.N30.Lower.Classification.AngleSupport.check (slope 16) (offset 16) 19 0 (1/2)=true) ∧
    (DiskCovering.N30.Lower.Classification.AngleSupport.check (slope 17) (offset 17) 19 0 (1/2)=true) := by native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def p (i : Fin D.B) := D.center (D.boundary.owner i)
def g (i : Fin D.B) := DiskCovering.Geometry.Basic.SignedAngle.value (p D i) (p D (D.boundary.next i))
def edge (i : Fin D.B) := cross (p D i) (p D (D.boundary.next i))

private theorem triple_set (f : D.Face) {a b z : Fin D.m} (ha : a∈f.val) (hb : b∈f.val)
    (hz : z∈f.val) (ab : a≠b) (az : a≠z) (bz : b≠z) : f.val={a,b,z} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  · rw [f.card]; simp [ab,az,bz]

private theorem length_floor (i : Fin D.B) (hU : D.rho<upperRadius) :
    1-upperRadius≤length (p D i) :=
  (sub_le_sub_left hU.le 1).trans (boundary_center_far D.covering (D.boundary.owner_boundary i))

private theorem neighbor_dot (i : Fin D.B) (hU : D.rho<upperRadius) :
    0<dot (p D i) (p D (D.boundary.next i)) := by
  have hg := (switch_angle_budget D hU i).1
  have hpos : 0<1-upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have ha := hpos.trans_le (length_floor D i hU)
  have hb := hpos.trans_le (length_floor D (D.boundary.next i) hU)
  rw [DiskCovering.Geometry.Basic.SignedAngle.gram_value]
  apply mul_pos (mul_pos ha hb)
  apply Real.cos_pos_of_mem_Ioo
  change |DiskCovering.Geometry.Basic.SignedAngle.value (p D i) (p D (D.boundary.next i))| ≤ 1 / 2 at hg
  obtain ⟨lo,hi⟩:=abs_le.mp hg
  constructor <;> linarith [Real.pi_gt_three]

theorem double_angle (i : Fin D.B) (hU : D.rho<upperRadius) :
    g D i+g D (D.boundary.next i)=DiskCovering.Geometry.Basic.VectorAngle.angle (p D i) (p D (D.boundary.next (D.boundary.next i))) := by
  let j:=D.boundary.next i
  have pos := DiskCovering.Geometry.Radial.BoundaryCenterWinding.owner_positive D.boundary D.normalizedCover D.rho_half j
  have hb : 0<dot (p D j) (p D j):=by rw [dot_self];exact pos
  have hj : 0<dot (p D j) (p D i):=by rw [dot_comm];exact neighbor_dot D i hU
  have eq : g D i+g D j=DiskCovering.Geometry.Basic.SignedAngle.value (p D i) (p D (D.boundary.next j)) :=
    DiskCovering.Geometry.Basic.SignedAngle.value_add_of_halfPlane hj hb (neighbor_dot D j hU)
  have ht := add_nonneg (DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry.edge_bounds D hU i).1 (DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry.edge_bounds D hU j).1
  change 0≤g D i+g D j at ht
  rw [eq] at ht ⊢
  exact (abs_of_nonneg ht).symm.trans (DiskCovering.Geometry.Basic.SignedAngle.abs_value _ _)

/-- If the endpoints of two consecutive turns share an original witness, its
chord bounds their total principal turn and pays its radial area. -/
theorem chord (i : Fin D.B) (hU : D.rho<upperRadius) (f : D.Face)
    (ha : D.boundary.owner i∈f.val) (hc : D.boundary.owner (D.boundary.next (D.boundary.next i))∈f.val) :
    let j:=D.boundary.next i
    let k:=D.boundary.next j
    let t:=g D i+g D j
    0≤t ∧ t≤(width:ℝ) ∧ (chordRate:ℝ)*t≤cross (p D i) (p D k) := by
  let j:=D.boundary.next i
  let k:=D.boundary.next j
  let t:=g D i+g D j
  have pos := DiskCovering.Geometry.Radial.BoundaryCenterWinding.owner_positive D.boundary D.normalizedCover D.rho_half j
  have hb : 0<dot (p D j) (p D j) := by rw [dot_self]; exact pos
  have hj : 0<dot (p D j) (p D i) := by rw [dot_comm]; exact neighbor_dot D i hU
  have eq : t=DiskCovering.Geometry.Basic.SignedAngle.value (p D i) (p D k) := DiskCovering.Geometry.Basic.SignedAngle.value_add_of_halfPlane hj hb (neighbor_dot D j hU)
  have h₁ := (DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry.edge_bounds D hU i).1
  have h₂ := (DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry.edge_bounds D hU j).1
  have h0 : 0≤t := add_nonneg h₁ h₂
  have e : t=DiskCovering.Geometry.Basic.VectorAngle.angle (p D i) (p D k) := by
    rw [eq] at h0 ⊢
    exact (abs_of_nonneg h0).symm.trans (DiskCovering.Geometry.Basic.SignedAngle.abs_value _ _)
  have hlen := Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (D.witness_rods f ha) (D.witness_rods f hc)
  change length (vsub (p D i) (p D k))≤2*D.rho at hlen
  have m0 : 0<1-upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hx:=length_floor D i hU
  have hy:=length_floor D k hU
  have H:=DiskCovering.N30.Lower.Classification.EightRim.chord (p:=p D i) (q:=p D k) (m0.trans_le hx)
  rw [←e] at H
  have ht : t≤(width:ℝ) := by
    by_contra! bad
    have hpi := (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc (p D i) (p D k)).2
    have hs:=Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2)≤(width:ℝ)/2 by norm_num [width]; linarith [Real.pi_pos])
      (show t/2≤Real.pi/2 by linarith only [e,hpi]) (show (width:ℝ)/2≤t/2 by linarith)
    have sin0 : 0≤(width:ℝ)/2-((width:ℝ)/2)^3/6 := by norm_num [width]
    have cost:=mul_le_mul (show 2*(1-upperRadius)≤length (p D i)+length (p D k) by linarith)
      ((Real.sin_ge_sub_cube (show 0≤(width:ℝ)/2 by norm_num [width])).trans hs)
      sin0 (add_nonneg (length_nonneg _) (length_nonneg _))
    have strict : 2*upperRadius<2*(1-upperRadius)*((width:ℝ)/2-((width:ℝ)/2)^3/6) := by
      norm_num [upperRadius,upperRadiusQ,width]
    linarith only [hlen,H,cost,strict,hU]
  refine ⟨h0,ht,?_⟩
  rw [DiskCovering.Geometry.Basic.SignedAngle.cross_value,←eq]
  have ht₂:=pow_le_pow_left₀ h0 ht 2
  have hs : (1-(width:ℝ)^2/6)*t≤Real.sin t := by
    nlinarith only [Real.sin_ge_sub_cube h0,mul_le_mul_of_nonneg_left ht₂ h0]
  have hprod : (1-upperRadius)^2≤length (p D i)*length (p D k) := by
    simpa only [sq] using mul_le_mul hx hy m0.le (length_nonneg _)
  have hsin : 0≤(1-(width:ℝ)^2/6)*t := mul_nonneg (by norm_num [width]) h0
  have HH:=mul_le_mul hprod hs hsin (mul_nonneg (length_nonneg _) (length_nonneg _))
  unfold chordRate; push_cast
  change (1-upperRadius)^2*(1-(width:ℝ)^2/6)*t≤_
  linarith only [HH]

/-- A repeated charge on two consecutive outer edges removes exactly one
triangle from the area budget. The two rods to its witness serve the same chord. -/
theorem repeated_budget (hm : D.m=29) (hB : D.B=16 ∨ D.B=17) (hU : D.rho<upperRadius) (i : Fin D.B)
    (same : face D i=face D (D.boundary.next i)) :
    (∑ f∈(Finset.univ.erase (face D i)),tax D.rho f)<(debit D.B:ℝ) := by
  let j:=D.boundary.next i
  let k:=D.boundary.next j
  let f:=face D i
  by_contra! bad
  have hj : face D j=f := same.symm
  obtain ⟨z,hz,ha,hb,ab,bz,az,hor⟩:=directed_edge_owners D.normalizedCover f (directed D i)
  obtain ⟨_,_,_,hc,bc,_⟩:=directed_edge_owners D.normalizedCover (face D j) (directed D j)
  change D.boundary.owner k∈(face D j).val at hc
  rw [hj] at hc
  have ij : i≠j := fun e => ab (congrArg _ e)
  have ac : D.boundary.owner i≠D.boundary.owner k := by
    intro h
    apply ij
    apply DiskCovering.N30.Lower.Classification.ShortCaps.outerRod_injective D
    apply Subtype.ext
    change ({D.boundary.owner i,D.boundary.owner j}:Finset _)={D.boundary.owner j,D.boundary.owner k}
    rw [←h]; exact Finset.pair_comm _ _
  have hh:=hc
  rw [triple_set D f ha hb hz ab az bz] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  have hcz : D.boundary.owner k=z := (hh.resolve_left ac.symm).resolve_left bc.symm
  rw [←hcz] at hor
  obtain ⟨h₀,ht,HC⟩:=chord D i hU f ha hc
  let s : Finset (Fin D.B):={i,j}
  let rem:=Finset.univ \ s
  have hcount : rem.card=D.B-2 := by simp [rem,s,Finset.card_sdiff_of_subset (Finset.subset_univ _),ij]
  have sumEdge (b : Fin D.B→ℝ) : (∑ x∈rem,b x)+b i+b j=∑ x,b x := by
    have h:=Finset.sum_sdiff (Finset.subset_univ s) (f:=b)
    change (∑ x∈rem,b x)+(∑ x∈s,b x)=_ at h
    simpa [s,ij,add_assoc] using h
  have G:=DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑ x,g D x/(2*Real.pi))=1 at G
  rw [←Finset.sum_div] at G
  have hturn : ∑ x,g D x=2*Real.pi := by
    simpa only [one_mul] using (div_eq_iff (by positivity : 2*Real.pi≠0)).mp G
  have hs:=sumEdge (g D)
  rw [hturn] at hs
  have row : DiskCovering.N30.Lower.Classification.AngleSupport.check (slope D.B) (offset D.B) 19 0 (1/2)=true := by
    rcases hB with h|h
    · simpa only [h] using rows.1
    · simpa only [h] using rows.2
  have one : 1≤slope D.B := by rcases hB with h|h <;> norm_num [h,slope]
  have off : 0≤offset D.B := by rcases hB with h|h <;> norm_num [h,offset]
  have raw (x : Fin D.B) : (slope D.B:ℝ)*g D x≤edge D x+(offset D.B:ℝ) := by
    obtain ⟨hg,hh,hu,geo,cr⟩:=switch_angle_budget D hU x
    change (slope D.B:ℝ)*g D x≤cross (p D x) (p D (D.boundary.next x))+(offset D.B:ℝ)
    change (slope D.B:ℝ)*g D x≤cross (D.center _) (D.center _)+(offset D.B:ℝ)
    rw [cr]
    exact DiskCovering.N30.Lower.Classification.AngleSupport.affine_support row one off hg hh hu geo
  have sumRaw:=Finset.sum_le_sum (s:=rem) (fun x _ => raw x)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hcount] at sumRaw
  have fluxS:=sumEdge (edge D)
  change (∑ x∈rem,edge D x)+edge D i+edge D j=flux D at fluxS
  rw [flux_eq D] at fluxS
  let T:=(Finset.univ : Finset D.Face).erase f
  have sumAreas:=Finset.sum_erase_add (Finset.univ : Finset D.Face) (fun u => area u D.rho) (Finset.mem_univ f)
  change (∑ u∈T,area u D.rho)+area f D.rho=_ at sumAreas
  rw [←sumAreas] at fluxS
  have hcnt : T.card=55-D.B := by
    have h:= (diagram_faces D).2
    have hfaces : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
    simp only [T, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hfaces]
    rcases hB with H|H <;> omega
  have maxA : maximumArea≤(A:ℝ) := by
    have hroot : Real.sqrt 3≤17320509/10000000 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
      rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]; norm_num
    unfold maximumArea A; push_cast; linarith only [hroot]
  change (debit D.B:ℝ)≤∑ u∈T,tax D.rho u at bad
  simp only [tax,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hcnt] at bad
  let cap:ℝ:=((55-D.B:ℕ):ℝ)*(A:ℝ)-(debit D.B:ℝ)
  have hhArea : (∑ u∈T,area u D.rho)≤cap := by
    dsimp only [cap]
    linarith only [bad,mul_le_mul_of_nonneg_left maxA (Nat.cast_nonneg (55-D.B))]
  have cap₀ : 0≤cap := by dsimp [cap]; rcases hB with H|H <;> norm_num [H,A,debit,limit]
  have hr:=positive_radius D
  have triangle : 2*D.rho^2*area f D.rho=edge D i+edge D j-cross (p D i) (p D k) := by
    rw [named_area ha hb hc ab ac bc,abs_of_pos hor,mul_div_cancel₀ _ (by positivity : 2*D.rho^2≠0)]
    dsimp [edge,orient,p,vsub,cross,j,k]; ring
  have areaCap:=mul_le_mul_of_nonneg_left hhArea (show 0≤2*D.rho^2 by positivity)
  have capU:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D.radius_nonneg hU.le 2)
    cap₀
  have hgap:=mul_le_mul_of_nonneg_left ht (show 0≤(slope D.B:ℝ)-(chordRate:ℝ) by rcases hB with H|H <;> norm_num [H,slope,chordRate,upperRadiusQ,width])
  have tval := congrArg (fun x : ℝ => (slope D.B:ℝ)*x) hs
  have strict : 2*upperRadius^2*cap <
      (slope D.B:ℝ)*(2*(3141592/1000000))-((D.B-2:ℕ):ℝ)*(offset D.B:ℝ)-((slope D.B:ℝ)-(chordRate:ℝ))*(width:ℝ) := by
    dsimp [cap]; rcases hB with H|H <;> norm_num [H,upperRadius,upperRadiusQ,slope,offset,chordRate,width,A,debit,limit]
  have piL:=mul_le_mul_of_nonneg_left (show 2*(3141592/1000000:ℝ)≤2*Real.pi by linarith [Real.pi_gt_d6])
    (show 0≤(slope D.B:ℝ) by exact Rat.cast_nonneg.mpr (by linarith))
  change (chordRate:ℝ)*(g D i+g D j)≤cross (p D i) (p D k) at HC
  change ((slope D.B:ℝ)-(chordRate:ℝ))*(g D i+g D j)≤_ at hgap
  linarith only [fluxS,triangle,areaCap,capU,HC,hgap,tval,strict,piL,sumRaw]

theorem adjacent_faces_ne (hm : D.m=29) (hB : D.B=16) (hU : D.rho<upperRadius) (i : Fin D.B) :
    face D i≠face D (D.boundary.next i) := by
  intro same
  have H:=repeated_budget D hm (Or.inl hB) hU i same
  have debit_zero : debit D.B = 0 := by simp [debit, hB]
  rw [debit_zero, Rat.cast_zero] at H
  exact H.not_ge (Finset.sum_nonneg (fun f _ => tax_nonneg D.normalizedCover (positive_radius D) f))

/-- Any two distinct edges of a directed boundary cycle carried by a single
three-element face must have consecutive indices. -/
theorem injective_of_next (diff : ∀ i,face D i≠face D (D.boundary.next i)) :
    Function.Injective (face D) := by
  intro i j h
  by_contra ne
  have no₁ : D.boundary.next i≠j := fun he =>
    diff i (h.trans (congrArg (face D) he.symm))
  have no₂ : i≠D.boundary.next j := fun he =>
    diff j (h.symm.trans (congrArg (face D) he))
  let f:=face D i
  obtain ⟨_,_,ha,hb,hab,_⟩:=directed_edge_owners D.normalizedCover f (directed D i)
  obtain ⟨_,_,hc,hd,hcd,_⟩:=directed_edge_owners D.normalizedCover (face D j) (directed D j)
  rw [←h] at hc hd
  let a:=D.boundary.owner i
  let b:=D.boundary.owner (D.boundary.next i)
  let c:=D.boundary.owner j
  let e:=D.boundary.owner (D.boundary.next j)
  have hac : a≠c := D.boundary.owner_injective.ne ne
  have hbc : b≠c := D.boundary.owner_injective.ne no₁
  have hae : a≠e := D.boundary.owner_injective.ne no₂
  have hbe : b≠e := D.boundary.owner_injective.ne (D.boundary.next_injective.ne ne)
  have eq : f.val={a,b,c} := triple_set D f ha hb hc hab hac hbc
  change e∈f.val at hd
  rw [eq] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with ea | eb | ec
  · exact hae ea.symm
  · exact hbe eb.symm
  · exact hcd ec.symm

theorem faces_injective (hm : D.m=29) (hB : D.B=16) (hU : D.rho<upperRadius) :
    Function.Injective (face D) := injective_of_next D (adjacent_faces_ne D hm hB hU)

def central : Finset D.Face :=
  Finset.univ.filter fun f => Disjoint f.val (unitBoundaryCells D.center)

private theorem central_outside : central D⊆outside D := by
  intro f hf
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  intro hm
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hm
  obtain ⟨_,_,ha,_⟩:=directed_edge_owners D.normalizedCover _ (directed D j)
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp hf).2 ha (D.boundary.owner_boundary j)

theorem central_budget (hm : D.m=29) (hb : D.B=16 ∨ D.B=17) (hU : D.rho<upperRadius) :
    (∑ f∈central D,tax D.rho f)<(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.limit:ℝ) := by
  have pos (f : D.Face) := tax_nonneg D.normalizedCover (positive_radius D) f
  classical
  by_cases unique : ∀ i,face D i≠face D (D.boundary.next i)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (central_outside D) (fun f _ _ => pos f)).trans_lt
      (residual_tax D hm hb hU (injective_of_next D unique))
  · push Not at unique
    obtain ⟨i,hi⟩:=unique
    have cap:=repeated_budget D hm hb hU i hi
    have sub : central D⊆Finset.univ.erase (face D i) := by
      intro f hf
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      intro e
      exact (Finset.mem_sdiff.mp (central_outside D hf)).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩)
    have cost:=(Finset.sum_le_sum_of_subset_of_nonneg sub (fun f _ _ => pos f)).trans_lt cap
    exact cost.trans_le (by rcases hb with h|h <;> norm_num [h,debit,DiskCovering.N30.Lower.Classification.BoundaryFacePrices.limit])

theorem star_central {z : Fin D.m} (hz : z∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center) :
    DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center z ⊆ central D := by
  obtain ⟨hi,hd⟩:=Finset.mem_sdiff.mp hz
  intro f hf
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Finset.disjoint_left.mpr ?_⟩
  intro a ha hb
  have hn:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hi
  have hza : z≠a := fun eq => hn (eq ▸ hb)
  exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (DiskCovering.Geometry.CentralPatch.CentralRootBlock.deep_neighbor_interior hi hd
    (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D _ hza ((mem_star _ _).mp hf) ha)) hb

theorem deep_degree_all (hm : D.m=29) (hb : D.B=16 ∨ D.B=17) (hU : D.rho<upperRadius)
    {z : Fin D.m} (hz : z∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center) :
    (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card≤8 := by
  let d:=(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card
  have hi:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  have H₀:=B16.Individual.StarPayments.star_credit D hi
  have H₁:=Finset.sum_le_sum_of_subset_of_nonneg (star_central D hz)
    (fun f _ _ => tax_nonneg D.normalizedCover (positive_radius D) f)
  have H:=H₀.trans_lt (H₁.trans_lt (central_budget D hm hb hU))
  change (B16.Individual.StarPayments.credit d:ℝ)/1000<(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.limit:ℝ) at H
  change d≤8
  by_contra! h
  rcases Nat.eq_or_lt_of_le (show 9≤d by omega) with h9|h10
  · rw [←h9] at H; norm_num [B16.Individual.StarPayments.credit,DiskCovering.N30.Lower.Classification.BoundaryFacePrices.limit] at H
  · have hk : 10≤d := by omega
    have dd : B16.Individual.StarPayments.credit d=2356 := by
      rw [show d = (d - 10) + 10 by omega]
      change (if 10 ≤ (d - 10) + 10 then 2356 else 0) = 2356
      exact ite_eq_left (by omega)
    rw [dd] at H; norm_num [DiskCovering.N30.Lower.Classification.BoundaryFacePrices.limit] at H

theorem deep_degree_bound (hm : D.m=29) (hB : D.B=16) (hU : D.rho<upperRadius)
    {z : Fin D.m} (hz : z∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center) :
    (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card≤8 :=
  degree_eight D hz hm (Or.inl hB) hU (faces_injective D hm hB hU)

end
end DiskCovering.N30.Lower.Classification.OwnerTriangle
