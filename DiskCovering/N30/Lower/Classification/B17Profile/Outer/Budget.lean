module

public import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Subscriptions

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (chordCapacity chord_of_pair layer normalizedChord physical)
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.StarAngleSupport
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def reserve (i : Fin D.B) := cross (D.center (O D i)) (D.center (O D (N D i)))/(2*upperRadius^2)-
  (Switch.SeventeenProfile.slope:ℝ)*DiskCovering.N30.Lower.Classification.OwnerTriangle.g D i+(Switch.SeventeenProfile.offset:ℝ)

def H (f : D.Face) := chordCapacity (1/2) (normalizedChord D upperRadius (Q D) f)
def earCost (e : D.Face) := area e upperRadius+51/100

private theorem capacity_upper {d : ℝ} (hd : 0≤d) (hu : d≤1) : chordCapacity (1/2) d≤93667/50000 := by
  let a:=Real.arcsin d
  have a0 : 0≤a:=Real.arcsin_nonneg.mpr hd
  have a1 : a≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have sa : Real.sin a=d:=Real.sin_arcsin (by linarith) hu
  have ca : Real.cos a=Real.sqrt (1-d^2):=Real.cos_arcsin _
  have A:=DiskCovering.N30.Lower.B16.StarAngleSupport.single (x:=a) ⟨a0,by linarith [Real.pi_pos]⟩
  have B:=DiskCovering.N30.Lower.B16.StarAngleSupport.single (x:=Real.pi-a) ⟨by linarith [Real.pi_pos],by linarith⟩
  simp only [faceSupport,Real.sin_pi_sub,Real.cos_pi_sub,sa,ca] at A B
  apply max_le <;> dsimp only [a] at A B <;> linarith only [A,B]

private theorem single_pay (hU : D.rho<upperRadius) {f : D.Face} (hf : f∈layer D (Q D) 1)
    (i : Fin D.B) (hi : face D i=f) : H D f≤reserve D i := by
  obtain ⟨a,b,ne⟩:=boundary_labels D i
  rw [hi] at a b
  have lengthEq:=chord_of_pair D (Finset.mem_filter.mp hf).2 ne a b (out D _) (out D _) upperRadius
  have bill:=Switch.SeventeenProfile.affine (Switch.SeventeenProfile.physical D i hU).some
  unfold H
  rw [lengthEq]
  dsimp only [reserve,DiskCovering.N30.Lower.Classification.OwnerTriangle.g,DiskCovering.N30.Lower.Classification.OwnerTriangle.p]
  linarith only [bill]

private theorem reserve_nonneg (hU : D.rho<upperRadius) (i : Fin D.B) : 0≤reserve D i := by
  let shape:=(Switch.SeventeenProfile.physical D i hU).some
  have bill:=Switch.SeventeenProfile.affine shape
  let d:=Switch.SeventeenProfile.chord D i
  have d0 : 0≤d:=div_nonneg (length_nonneg _) (by norm_num [upperRadius,upperRadiusQ])
  have c : 0≤chordCapacity (1/2) d:= (show 0≤d*(1+Real.sqrt (1-d^2))+(1/2)*Real.arcsin d from
    add_nonneg (mul_nonneg d0 (by positivity)) (mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr d0))).trans (le_max_left _ _)
  dsimp only [d,Switch.SeventeenProfile.chord] at c
  dsimp only [reserve,DiskCovering.N30.Lower.Classification.OwnerTriangle.g,DiskCovering.N30.Lower.Classification.OwnerTriangle.p]
  linarith only [c,bill]

theorem ear_identity {f : D.Face} {i : Fin D.B} (ear : Ear D f i) :
    2*upperRadius^2*area (face D i) upperRadius =
      cross (D.center (O D i)) (D.center (O D (N D i)))+
      cross (D.center (O D (N D i))) (D.center (O D (N D (N D i))))-
      cross (D.center (O D i)) (D.center (O D (N D (N D i)))) := by
  let e:=face D i
  obtain ⟨z,hz,ha,hb,ab,bz,az,sg⟩ := directed_edge_owners D.normalizedCover e (directed D i)
  have hc:=(boundary_labels D (N D i)).2.1
  rw [ear.same] at hc
  have bc:=(boundary_labels D (N D i)).2.2
  have eq:=face_vertices_of_three D.normalizedCover e ab az bz ha hb hz
  have x:=hc
  change O D (N D (N D i))∈e.val at x
  rw [eq,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at x
  have pivot : O D (N D (N D i))=z:=(x.resolve_left ear.distinct.symm).resolve_left bc.symm
  rw [←pivot] at sg
  rw [named_area ha hb hc ab ear.distinct bc,abs_of_pos sg,mul_div_cancel₀ _ (by norm_num [upperRadius,upperRadiusQ] : 2*upperRadius^2≠0)]
  dsimp [cross,vsub,orient]; ring

private theorem double_pay (hU : D.rho<upperRadius) {f : D.Face} (hf : f∈layer D (Q D) 1)
    {i : Fin D.B} (ear : Ear D f i) : H D f+earCost D (face D i)≤reserve D i+reserve D (N D i) := by
  let a:=D.center (O D i)
  let c:=D.center (O D (N D (N D i)))
  let t:=DiskCovering.N30.Lower.Classification.OwnerTriangle.g D i+DiskCovering.N30.Lower.Classification.OwnerTriangle.g D (N D i)
  let S:=2*upperRadius^2
  have s0 : 0<S:=by norm_num [S,upperRadius,upperRadiusQ]
  have Hc:=DiskCovering.N30.Lower.Classification.OwnerTriangle.chord D i hU f ear.endpoints.1 ear.endpoints.2
  change 0≤t ∧ t≤(DiskCovering.N30.Lower.Classification.OwnerTriangle.width:ℝ) ∧ (DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate:ℝ)*t≤cross a c at Hc
  obtain ⟨t0,tw,areaCh⟩:=Hc
  have c0 : 0≤(DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate:ℝ)/S:=by norm_num [S,DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate,DiskCovering.N30.Lower.Classification.OwnerTriangle.width,upperRadius,upperRadiusQ]
  have aff : (DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate:ℝ)/S≤(Switch.SeventeenProfile.slope:ℝ):=by
    norm_num [S,DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate,DiskCovering.N30.Lower.Classification.OwnerTriangle.width,upperRadius,upperRadiusQ,Switch.SeventeenProfile.slope]
  have strict : 93667/50000+(51/100:ℝ)+((Switch.SeventeenProfile.slope:ℝ)-(DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate:ℝ)/S)*(DiskCovering.N30.Lower.Classification.OwnerTriangle.width:ℝ)
      ≤2*(Switch.SeventeenProfile.offset:ℝ):=by norm_num [S,Switch.SeventeenProfile.slope,Switch.SeventeenProfile.offset,DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate,DiskCovering.N30.Lower.Classification.OwnerTriangle.width,upperRadius,upperRadiusQ]
  have arcCredit:=mul_le_mul_of_nonneg_left tw (sub_nonneg.mpr aff)
  have floor : (DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate:ℝ)/S*t≤cross a c/S:=by
    rw [div_mul_eq_mul_div₀]
    exact div_le_div_of_nonneg_right areaCh s0.le
  have len:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (D.witness_rods f ear.endpoints.2) (D.witness_rods f ear.endpoints.1)
  change length (vsub c a)≤2*D.rho at len
  have d1 : length (vsub c a)/(2*upperRadius)≤1:= (div_le_one (by norm_num [upperRadius,upperRadiusQ])).mpr (by linarith)
  have cost:=capacity_upper (div_nonneg (length_nonneg _) (by norm_num [upperRadius,upperRadiusQ])) d1
  have he:=chord_of_pair D (Finset.mem_filter.mp hf).2 ear.distinct ear.endpoints.1 ear.endpoints.2
    (out D _) (out D _) upperRadius
  have paid:=ear_identity D ear
  have bill : area (face D i) upperRadius=
      cross a (D.center (O D (N D i)))/S+cross (D.center (O D (N D i))) c/S-cross a c/S := by
    rw [←add_div,←sub_div]
    exact (eq_div_iff s0.ne').mpr (by simpa [S,mul_comm] using paid)
  unfold H earCost
  rw [he,bill]
  dsimp only [reserve]
  dsimp only [t] at arcCredit floor
  change chordCapacity (1/2) (length (vsub c a)/(2*upperRadius))≤_ at cost
  linarith only [strict,arcCredit,floor,cost]

theorem all_paid (span : MixedSpan D) (x : InteriorVertex D.center) (hU : D.rho<upperRadius) :
    (∑ f∈layer D (Q D) 1,H D f)+(∑ e∈layer D (Q D) 0,earCost D e)≤∑ i,reserve D i := by
  let L:=fun f : ↑(layer D (Q D) 1) => lists D span f
  have each (f : ↑(layer D (Q D) 1)) : H D f.val+(∑ e∈(L f).ears,earCost D e)≤∑ i∈(L f).edges,reserve D i := by
    rcases (L f).shape with ⟨i,hi,s,e⟩|⟨i,hi,s,e⟩
    · rw [s,e]; simpa using single_pay D hU f.property i hi
    · rw [s,e]
      have ne : i≠N D i:=fun h=>(boundary_labels D i).2.2 (congrArg (O D) h)
      simpa [ne] using double_pay D hU f.property hi
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun f _=>each f)
  rw [Finset.sum_add_distrib] at paid
  have hF : (∑ f : ↑(layer D (Q D) 1),H D f.val) = ∑ f∈layer D (Q D) 1,H D f :=
    (Finset.sum_subtype (layer D (Q D) 1) (fun _=>Iff.rfl) (H D)).symm
  rw [hF,←Finset.sum_biUnion (fun f _ g _ neq=>disjoint_ears D span neq),
    ←Finset.sum_biUnion (fun f _ g _ neq=>disjoint_edges D span neq),all_ears D span x] at paid
  exact paid.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _=>reserve_nonneg D hU i))

end
end DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
