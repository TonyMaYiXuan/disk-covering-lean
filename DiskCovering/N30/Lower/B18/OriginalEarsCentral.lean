module

public import DiskCovering.N30.Lower.B18.OriginalEarsThree
public import DiskCovering.N30.Lower.Classification.B17Profile.Path.Exclusion
meta import DiskCovering.N30.Lower.B18.OriginalEarsThree
meta import DiskCovering.N30.Lower.Classification.B17Profile.Path.Exclusion

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OriginalEars
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open B16.StarAngleSupport B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

private theorem determinant_bound (s t u v : ℝ) :
    s*v-t*u≤0.578*(s^2+t^2+u^2+v^2-s*u-t*v) := by
  have id : 0.578*(s^2+t^2+u^2+v^2-s*u-t*v)-(s*v-t*u) =
      0.578*((u-s/2+t/(2*0.578))^2+(v-t/2-s/(2*0.578))^2) +
        (0.578-0.578/4-1/(4*0.578))*(s^2+t^2) := by ring
  have h1 : 0≤0.578*((u-s/2+t/(2*0.578))^2+(v-t/2-s/(2*0.578))^2) := by positivity
  have h2 : 0≤(0.578-0.578/4-1/(4*0.578))*(s^2+t^2) := by
    apply mul_nonneg (by norm_num) (by positivity)
  linarith only [id,h1,h2]

private theorem area_energy (a b c : Point) :
    2*|orient a b c|≤0.578*(length (vsub b a)^2+length (vsub c a)^2+length (vsub c b)^2) := by
  have pos:=determinant_bound (b.1-a.1) (b.2-a.2) (c.1-a.1) (c.2-a.2)
  have neg:=determinant_bound (c.1-a.1) (c.2-a.2) (b.1-a.1) (b.2-a.2)
  simp only [length_sq,sqNorm,orient,cross,vsub] at *
  rw [show 2*|((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1))| =
    |2*((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1))| by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]]
  exact abs_le.mpr ⟨by linarith only [neg],by linarith only [pos]⟩

theorem equal_pair {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity (1/2) d+chordCapacity (-(1/2)) d≤2.599 := by
  let a:=Real.arcsin d
  let t:=Real.sqrt (1-d^2)
  have low : 0≤a:=Real.arcsin_nonneg.mpr d0
  have high : a≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have sine : Real.sin a=d:=Real.sin_arcsin (by linarith) d1
  have cosine : Real.cos a=t:=Real.cos_arcsin _
  have p:=check_sound (k:=0) (cap:=1.2995) 18 (a:=0) (b:=3.142) (x:=a)
    (by native_decide) (by norm_num;exact ⟨low,by linarith only [high,Real.pi_lt_d6]⟩)
  norm_num at p
  simp only [faceSupport,sine,cosine] at p
  have dt : 0≤d*t:=mul_nonneg d0 (Real.sqrt_nonneg _)
  change max (d*(1+t)+(1/2)*a) (d*(1-t)+(1/2)*(Real.pi-a))+
    max (d*(1+t)+(-(1/2))*a) (d*(1-t)+(-(1/2))*(Real.pi-a))≤2.599
  rw [max_eq_left (by linarith only [dt,high] : d*(1-t)+(-(1/2))*(Real.pi-a)≤d*(1+t)+(-(1/2))*a),
    ←max_add_add_right]
  apply max_le
  · linarith only [p]
  · by_cases left : a≤1
    · have h:=Real.sin_le low
      rw [sine] at h
      linarith only [left,h,Real.pi_lt_d6]
    · linarith only [d1,lt_of_not_ge left,Real.pi_lt_d6]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def halfEdge (a b : Fin D.m) := length (vsub (D.center b) (D.center a))/(2*upperRadius)
def deepBill (f : D.Face) := area f upperRadius+(1/2)*sector D (deepSites D.center) f

theorem central_bill {x y z : Fin D.m} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (t : D.Face) (deep : t.val=deepSites D.center) (tx : x∈t.val) (ty : y∈t.val) (tz : z∈t.val) :
    deepBill D t≤0.578*((halfEdge D x y)^2+(halfEdge D x z)^2+(halfEdge D y z)^2)+Real.pi/2 := by
  have angle : sector D (deepSites D.center) t=Real.pi:=by
    rw [sector_on,←deep,Finset.inter_self,face_angles]
  have support:=area_energy (D.center x) (D.center y) (D.center z)
  have paid:=div_le_div_of_nonneg_right support (by positivity : 0≤4*upperRadius^2)
  rw [deepBill,angle,named_area tx ty tz xy xz yz]
  dsimp only [halfEdge]
  have non : upperRadius≠0:=by norm_num [upperRadius,upperRadiusQ]
  rw [show |orient (D.center x) (D.center y) (D.center z)|/(2*upperRadius^2)=
      2*|orient (D.center x) (D.center y) (D.center z)|/(4*upperRadius^2) by field_simp [non]; ring]
  have rhs_id : 0.578*(length (vsub (D.center y) (D.center x))^2+length (vsub (D.center z) (D.center x))^2+
        length (vsub (D.center z) (D.center y))^2)/(4*upperRadius^2)+(1/2)*Real.pi =
      0.578*((length (vsub (D.center y) (D.center x))/(2*upperRadius))^2+
        (length (vsub (D.center z) (D.center x))/(2*upperRadius))^2+
        (length (vsub (D.center z) (D.center y))/(2*upperRadius))^2)+Real.pi/2 := by
    field_simp [non]; ring
  linarith only [paid,rhs_id]

theorem other_triangle (t : D.Face) {u v : Fin D.m} (uv : u≠v) (ut : u∈t.val) (vt : v∈t.val)
    (ud : u∈deepSites D.center) : ∃ f : D.Face,f≠t ∧ u∈f.val ∧ v∈f.val := by
  let F:=Finset.univ.filter (fun f : D.Face=>u∈f.val ∧ v∈f.val)
  have two : F.card=2:=interior_pair_faces_card D.normalizedCover
    (mem_interiorSites.mp (Finset.mem_sdiff.mp ud).1) (original_pair D uv ut vt)
  have center : t∈F:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ut,vt⟩
  obtain ⟨f,h⟩:=Finset.card_pos.mp (show 0<(F.erase t).card by rw [Finset.card_erase_of_mem center,two];decide)
  obtain ⟨ne,mem⟩:=Finset.mem_erase.mp h
  exact ⟨f,ne,(Finset.mem_filter.mp mem).2⟩

theorem side_bill_at (q cap : ℝ) (curve : ∀ d : ℝ,0≤d → d≤1 → chordCapacity (-q) d+0.578*d^2≤cap) (hU : D.rho≤upperRadius) {t f : D.Face} (deep : t.val=deepSites D.center)
    (ne : f≠t) {u v : Fin D.m} (uv : u≠v) (ut : u∈t.val) (vt : v∈t.val) (uf : u∈f.val) (vf : v∈f.val) :
    area f upperRadius+q*sector D (deepSites D.center) f+0.578*(halfEdge D u v)^2≤cap+q*Real.pi := by
  let Z:=deepSites D.center
  let O:=Finset.univ\Z
  obtain ⟨s,sf,su,sv⟩:=face_exists_third_label f u v
  have labels:=face_vertices_of_three D.normalizedCover f uv su.symm sv.symm uf vf sf
  have outside : s∉Z:=fun h=>ne (Subtype.ext (labels.trans (face_vertices_of_three D.normalizedCover t
      uv su.symm sv.symm ut vt (deep.symm ▸ h)).symm))
  have so : s∈O:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩
  have uo : u∉O:=fun h=>(Finset.mem_sdiff.mp h).2 (by dsimp only [Z]; rw [←deep]; exact ut)
  have vo : v∉O:=fun h=>(Finset.mem_sdiff.mp h).2 (by dsimp only [Z]; rw [←deep]; exact vt)
  have one : f.val∩O={s}:=by
    ext a
    rw [labels]
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|rfl,h⟩ <;> tauto
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),so⟩
  have count : (f.val∩O).card=1:=by rw [one,Finset.card_singleton]
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have p:=one_face D (-q) ur hU (f:=f) (Q:=O) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,count⟩)
  rw [chord_of_pair D count uv uf vf uo vo] at p
  have rod:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f vf) (D.witness_rods f uf)
  change length (vsub (D.center v) (D.center u))≤2*D.rho at rod
  let d:=halfEdge D u v
  have lo : 0≤d:=div_nonneg (length_nonneg _) (by positivity)
  have hi : d≤1:=(div_le_one (by positivity)).mpr (by change length _≤2*upperRadius;linarith only [rod,hU])
  have line:=curve d lo hi
  have split : sector D O f+sector D Z f=Real.pi:=by
    change (∑ i∈Finset.univ\Z,angleAt i f)+(∑ i∈Z,angleAt i f)=_
    rw [Finset.sum_sdiff (Finset.subset_univ Z)]
    change sector D Finset.univ f=_
    rw [sector_on,Finset.inter_univ,face_angles]
  change area f upperRadius+(-q)*sector D O f≤chordCapacity (-q) d at p
  change area f upperRadius+q*sector D Z f+0.578*d^2≤cap+q*Real.pi
  linarith only [line,p,congrArg (fun a : ℝ=>q*a) split]

theorem side_bill (hU : D.rho≤upperRadius) {t f : D.Face} (deep : t.val=deepSites D.center)
    (ne : f≠t) {u v : Fin D.m} (uv : u≠v) (ut : u∈t.val) (vt : v∈t.val) (uf : u∈f.val) (vf : v∈f.val) :
    deepBill D f+0.578*(halfEdge D u v)^2≤1.210+Real.pi/2 := by
  have reserve:=side_bill_at D (1/2) 1.210 (fun d lo hi=>by
    have line:=chord_support ⟨0,0.578,-(1/2),1.210⟩ (by norm_num) (by native_decide) lo hi
    norm_num at line;linarith only [line]) hU deep ne uv ut vt uf vf
  unfold deepBill;linarith only [reserve]

end
end DiskCovering.N30.Lower.B18.OriginalEars
