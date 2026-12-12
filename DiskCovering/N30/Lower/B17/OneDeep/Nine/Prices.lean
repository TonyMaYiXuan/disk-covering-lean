module

public import DiskCovering.N30.Lower.B17.OneDeep.Nine.Mates
meta import DiskCovering.N30.Lower.B17.OneDeep.Nine.Mates

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.Nine
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier B16.StarFaceGeometry
open B16.StarAngleSupport DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

private theorem acute {d p : ℝ} (d0 : 0≤d) (d1 : d≤1) (np : p≤0) :
    chordCapacity p d=faceSupport (Real.arcsin d)+p*Real.arcsin d := by
  let a:=Real.arcsin d
  have sa : Real.sin a=d:=Real.sin_arcsin (by linarith only [d0]) d1
  have ca : Real.cos a=Real.sqrt (1-d^2):=Real.cos_arcsin _
  have dc:=mul_nonneg d0 (Real.sqrt_nonneg (1-d^2))
  have price:=mul_le_mul_of_nonpos_left (show a≤Real.pi-a by linarith only [Real.arcsin_le_pi_div_two d]) np
  change max (d*(1+Real.sqrt (1-d^2))+p*a) (d*(1-Real.sqrt (1-d^2))+p*(Real.pi-a))=faceSupport a+p*a
  rw [max_eq_left (by nlinarith only [dc,price]),faceSupport,sa,ca]

set_option maxRecDepth 2000 in
private theorem angles {x : ℝ} (hx : x∈Set.Icc 0 Real.pi) :
    faceSupport x-(19/20)*x≤0.472 ∧ faceSupport x-(7/10)*x≤0.6574 ∧ faceSupport x-x/2≤0.8224 := by
  have dom : ((0:ℚ):ℝ)≤x ∧ x≤((13/4:ℚ):ℝ):=by
    norm_num;exact ⟨hx.1,by linarith only [hx.2,Real.pi_lt_d2]⟩
  have h₁:=check_sound (k:=-19/20) (cap:=472/1000) 20 (a:=0) (b:=13/4) (x:=x) (by native_decide) dom
  have h₂:=check_sound (k:=-7/10) (cap:=6574/10000) 20 (a:=0) (b:=13/4) (x:=x) (by native_decide) dom
  have h₃:=check_sound (k:=-1/2) (cap:=8224/10000) 18 (a:=0) (b:=13/4) (x:=x) (by native_decide) dom
  norm_num at h₁ h₂ h₃
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃]⟩

theorem pairs {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity (-(7/5)) d+chordCapacity (-(1/2)) d≤0.944 ∧
    chordCapacity (-(7/5)) d+chordCapacity 0 d≤1.3148 := by
  have h:=angles (x:=Real.arcsin d) ⟨Real.arcsin_nonneg.mpr d0,by linarith only [Real.arcsin_le_pi_div_two d,Real.pi_pos]⟩
  rw [acute d0 d1 (by norm_num : -(7/5:ℝ)≤0),acute d0 d1 (by norm_num : -(1/2:ℝ)≤0),
    acute d0 d1 (le_refl (0:ℝ))]
  constructor <;> linarith only [h.1,h.2.1]

set_option maxRecDepth 2000 in
theorem pairs_eight {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity (-1) d+chordCapacity (-(1/2)) d≤1.237 ∧
    chordCapacity (-1) d+chordCapacity 0 d≤1.6448 := by
  let x:=Real.arcsin d
  have hx : x∈Set.Icc 0 Real.pi := ⟨Real.arcsin_nonneg.mpr d0,by
    dsimp only [x];linarith only [Real.arcsin_le_pi_div_two d,Real.pi_pos]⟩
  have dom : ((0:ℚ):ℝ)≤x ∧ x≤((13/4:ℚ):ℝ):=by
    norm_num;exact ⟨hx.1,by linarith only [hx.2,Real.pi_lt_d2]⟩
  have cut:=check_sound (k:=-3/4) (cap:=1237/2000) 19 (a:=0) (b:=13/4)
    (x:=x) (by native_decide) dom
  have edge:=(angles hx).2.2
  norm_num at cut
  rw [acute d0 d1 (by norm_num : (-1:ℝ)≤0),acute d0 d1 (by norm_num : -(1/2:ℝ)≤0),
    acute d0 d1 (le_refl (0:ℝ))]
  change _ + _ ≤ _ ∧ _ + _ ≤ _
  dsimp only [x] at cut edge
  constructor <;> linarith only [cut,edge]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
theorem triangle_at (U : ℝ) (pos : 0<U) (hU : D.rho≤U) (f : D.Face) {z a b : Fin D.m}
    (hz : z∈f.val) (ha : a∈f.val) (hb : b∈f.val) (an : a≠z) (bn : b≠z) (ab : a≠b) (p : ℝ) :
    area f U+p*angleAt z f≤chordCapacity p (length (vsub (D.center b) (D.center a))/(2*U)) := by
  have eq : f.val∩{z}={z}:=Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hz)
  have count : (f.val∩{z}).card=1:=by rw [eq,Finset.card_singleton]
  have cap:=one_face D p pos hU
    (f:=f) (Q:={z}) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,count⟩)
  rwa [chord_of_pair D count ab ha hb (by simpa only [Finset.mem_singleton] using an)
    (by simpa only [Finset.mem_singleton] using bn),sector,Finset.sum_singleton] at cap

def outerCharge (f : D.Face) := area f upperRadius-(1/2)*sector D (Finset.univ\Q D) f

theorem outer_price (hU : D.rho<upperRadius) (f : D.Face) (hf : f∈rim D) : outerCharge D f≤0.8224 :=
  two_face D (1/2) 0.8224 (fun x hx=>by linarith only [(angles hx).2.2])
    (by norm_num [upperRadius,upperRadiusQ]) hU.le hf

theorem inner_price (hU : D.rho<upperRadius) (f : D.Face) : area f upperRadius≤1.2991 := by
  have pr:=Classification.OwnerAreaBudget.positive_radius D
  have sc : area f upperRadius≤area f D.rho:=div_le_div_of_nonneg_left (abs_nonneg _)
    (by positivity) (by have hh:=pow_le_pow_left₀ D.radius_nonneg hU.le 2;linarith only [hh])
  have tax:=B16.TwoFiveStars.tax_nonneg D.normalizedCover pr f
  have sq : Real.sqrt 3≤17321/10000:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    norm_num
  unfold B16.TwoFiveStars.tax B16.TwoFiveStars.maximumArea at tax
  linarith only [tax,sc,sq]

theorem paid_pair_at (q cc cr : ℝ)
    (bounds : ∀ d : ℝ,0≤d → d≤1 → chordCapacity q d+chordCapacity (-(1/2)) d≤cr ∧
      chordCapacity q d+chordCapacity 0 d≤cc) {z : Fin D.m} (dz : z∈deepSites D.center) (hU : D.rho<upperRadius) (f : Star D z) :
    let g:=mate D dz f
    area f.val upperRadius+q*angleAt z f.val+
      (if g∈core D then area g upperRadius else outerCharge D g) ≤
      if g∈core D then cc else cr := by
  let g:=mate D dz f
  let a:=other f 0
  let b:=other f 1
  let d:=length (vsub (D.center b) (D.center a))/(2*upperRadius)
  obtain ⟨_,ag,bg⟩:=across_mate D dz f
  obtain ⟨v,vg,va,vb⟩:=face_exists_third_label g a b
  have e:=triangle_at D upperRadius (by norm_num [upperRadius,upperRadiusQ]) hU.le f.val f.property (other_mem f 0) (other_mem f 1) (other_ne f 0)
    (other_ne f 1) (other_distinct f) q
  have w (p : ℝ):=triangle_at D upperRadius (by norm_num [upperRadius,upperRadiusQ]) hU.le g vg ag bg va.symm vb.symm (other_distinct f) p
  have pos : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have rd:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods g bg) (D.witness_rods g ag)
  change length (vsub (D.center b) (D.center a))≤2*D.rho at rd
  have up:=bounds d (div_nonneg (length_nonneg _) (by positivity))
    ((div_le_one (by positivity)).mpr (by linarith only [rd,hU]))
  change area f.val upperRadius+q*angleAt z f.val≤chordCapacity q d at e
  change ∀p,area g upperRadius+p*angleAt v g≤chordCapacity p d at w
  change _+ (if g∈core D then _ else _) ≤ if g∈core D then _ else _
  by_cases inner : g∈core D
  · rw [ite_eq_left inner,ite_eq_left inner]
    linarith only [e,w 0,up.2]
  · rw [ite_eq_right inner,ite_eq_right inner,outerCharge]
    have sub:=(mem_core D _).mp (star_inside D dz f)
    have aa : a∈Q D:=sub (other_mem f 0)
    have bb : b∈Q D:=sub (other_mem f 1)
    have tril:=face_vertices_of_three D.normalizedCover g (other_distinct f) va.symm vb.symm ag bg vg
    have vv : v∉Q D:=fun h=>inner ((mem_core D _).mpr (by rw [tril];exact Finset.insert_subset aa (Finset.insert_subset bb (Finset.singleton_subset_iff.mpr h))))
    have cut : g.val∩(Finset.univ\Q D)={v}:=by
      rw [tril];ext j;simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_univ,true_and,
        Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨e₀,nj⟩;rcases e₀ with rfl|rfl|v₀
        · exact (nj aa).elim
        · exact (nj bb).elim
        · exact v₀
      · rintro rfl;exact ⟨Or.inr (Or.inr rfl),vv⟩
    rw [sector_on,cut,Finset.sum_singleton]
    linarith only [e,w (-(1/2)),up.1]

end
end DiskCovering.N30.Lower.B17.OneDeep.Nine
