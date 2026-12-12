module

public import DiskCovering.N29.Lower.B17.Unit22Geometry
public import DiskCovering.Geometry.Wheel.WheelTriangleGeometry

@[expose] public section

/-! A common covering witness bounds an original triangle and its actual
opposite link simultaneously. This proves the two-tip DSS price in continuous
coordinates, including coincident endpoints, with no angle discretization. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.TipArea
open Geometry.Basic (cross dot length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsmul vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open Geometry.Wheel.WheelTriangleGeometry DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix

private theorem cross_bound (u v : Point) : |cross u v| ≤ length u*length v := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (length_nonneg _) (length_nonneg _))).mp
  rw [sq_abs,mul_pow,length_sq,length_sq]
  linarith only [cross_sq_add_dot_sq u v,sq_nonneg (dot u v)]

private noncomputable def midpoint (a b : Point) : Point := ((a.1+b.1)/2,(a.2+b.2)/2)

/-- The same midpoint radii pay both half the base and the distance from
the original face witness to that midpoint. -/
theorem midpoint_cap (a b c o : Point) (r : ℝ) (hr : 0 ≤ r)
    (ha : sqDist a o ≤ r^2) (hb : sqDist b o ≤ r^2) (hc : sqDist c o ≤ r^2) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 4*x^2=sqDist a b ∧ x^2+y^2≤r^2 ∧
      triangleArea a b c ≤ x*(r+y) := by
  let m := midpoint a b
  let x := length (vsub b a)/2
  let y := length (vsub o m)
  have hx : 0 ≤ x := div_nonneg (length_nonneg _) (by norm_num)
  have hy : 0 ≤ y := length_nonneg _
  have base : 4*x^2=sqDist a b := by
    dsimp only [x]
    rw [div_pow,length_sq]
    dsimp [vsub,sqNorm,sqDist]
    ring
  have energy : x^2+y^2=(sqDist a o+sqDist b o)/2 := by
    dsimp only [x,y]
    rw [div_pow,length_sq,length_sq]
    dsimp [m,midpoint,vsub,sqNorm,sqDist]
    ring
  have close : length (vsub c o) ≤ r := length_le_of_sq_le hr hc
  have height : length (vsub c m) ≤ r+y :=
    (length_vsub_triangle c o m).trans (add_le_add close le_rfl)
  have equalCross : cross (vsub b a) (vsub c a)=cross (vsub b a) (vsub c m) := by
    dsimp [m,midpoint,cross,vsub]
    ring
  refine ⟨x,y,hx,hy,base,by linarith only [ha,hb,energy],?_⟩
  rw [triangleArea,equalCross]
  have bound := (cross_bound (vsub b a) (vsub c m)).trans
    (mul_le_mul_of_nonneg_left height (length_nonneg _))
  dsimp only [x]
  linarith only [bound]

/-- Rational sum-of-squares support. The old table used 269/125. -/
theorem area_with_link (a b c o : Point) (r : ℝ) (hr : 0 ≤ r)
    (ha : sqDist a o ≤ r^2) (hb : sqDist b o ≤ r^2) (hc : sqDist c o ≤ r^2) :
    triangleArea a b c + sqDist a b/4 ≤ (200/93:ℝ)*r^2 := by
  obtain ⟨x,y,_,_,base,ball,area⟩ := midpoint_cap a b c o r hr ha hb hc
  nlinarith only [base,ball,area,sq_nonneg (y-3*x/10),sq_nonneg (x-30*r/31)]

/-- A rational upper support for the equilateral maximum, chosen below
1.29904 so fourteen instances retain the strict common two-tip cutoff. -/
theorem face_area (a b c o : Point) (r : ℝ) (hr : 0 ≤ r)
    (ha : sqDist a o ≤ r^2) (hb : sqDist b o ≤ r^2) (hc : sqDist c o ≤ r^2) :
    triangleArea a b c ≤ (129904/100000:ℝ)*r^2 := by
  obtain ⟨x,y,_,_,_,ball,area⟩ := midpoint_cap a b c o r hr ha hb hc
  let multiplier : ℝ := 866/1000
  let z : ℝ := multiplier-1/(4*multiplier)
  have s₁ := sq_nonneg (y-x/(2*multiplier))
  have s₂ := sq_nonneg (x-r/(2*z))
  norm_num [multiplier,z] at s₁ s₂
  nlinarith only [ball,area,s₁,s₂,sq_nonneg r]

/-- The signed sum of all four original faces adjacent to a tip can be
bounded independently of the orientation of the diagram. -/
noncomputable def fourStar (z a b c d : Point) : ℝ :=
  signedTriangleArea z a b+signedTriangleArea z b c+signedTriangleArea z c d+signedTriangleArea z d a

theorem link_bound (z a b c d : Point) :
    |fourStar z a b c d| ≤ (sqDist a b+sqDist b c+sqDist c d+sqDist d a)/4 := by
  let u := vsub c a
  let v := vsub d b
  have ident : fourStar z a b c d=cross u v/2 := by dsimp [fourStar,signedTriangleArea,u,v,vsub,cross]; ring
  have diag : sqNorm u+sqNorm v ≤ sqDist a b+sqDist b c+sqDist c d+sqDist d a := by
    dsimp [u,v,sqNorm,sqDist,vsub]
    nlinarith only [sq_nonneg (a.1+c.1-b.1-d.1),sq_nonneg (a.2+c.2-b.2-d.2)]
  have prod : 2*(length u*length v)≤sqNorm u+sqNorm v := by
    nlinarith only [sq_nonneg (length u-length v),length_sq u,length_sq v]
  rw [ident,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith only [cross_bound u v,prod,diag]

theorem star_with_opposite (z a b c d t o : Point) (r : ℝ) (hr : 0≤r)
    (ab₁ : sqDist a o ≤ r^2) (ab₂ : sqDist b o ≤ r^2) (ab₃ : sqDist t o ≤ r^2)
    (bc : sqDist b c≤(2*r)^2) (cd : sqDist c d≤(2*r)^2) (da : sqDist d a≤(2*r)^2) :
    |fourStar z a b c d|+triangleArea a b t≤(3+200/93:ℝ)*r^2 := by
  nlinarith only [area_with_link a b t o r hr ab₁ ab₂ ab₃,link_bound z a b c d,bc,cd,da]

theorem face_witness {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {label : Fin 29 ↪ Fin n} (freq : Recurs d mark r K) (cover : covers n d r)
    (w : List Int) (real : ∀ i : Fin 39, labelledTriangle label ((faceSites faces w).getD i.val []) ∈ K.1)
    (i : Fin 39) : ∃ o, ∀ a ∈ (faceSites faces w).getD i.val [], sqDist (d (label (site a))) o ≤ r^2 := by
  obtain ⟨_,o,ho,nearest⟩ := freq.face_incidences (real i)
  refine ⟨o,?_⟩
  intro a ha
  have ans := cell_distance_le cover (show VoronoiCell d (label (site a)) o from
    ⟨ho,nearest _ (Finset.mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩)⟩)
  have flip : sqDist (d (label (site a))) o = sqDist o (d (label (site a))) := by dsimp [sqDist]; ring
  exact flip.trans_le ans

/-- The DSS opposite shell tip 1 and the DSS opposite shell tip 4 are
respectively face slots 28 and 32 in the original 39-face numbering. -/
theorem actual_opposite_links {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {label : Fin 29 ↪ Fin n} (freq : Recurs d mark r K) (cover : covers n d r)
    (w : List Int) (real : ∀ i : Fin 39, labelledTriangle label ((faceSites faces w).getD i.val []) ∈ K.1) :
    let p := fun j => d (label (site j))
    triangleArea (p 17) (p 19) (p 27)+sqDist (p 17) (p 19)/4 ≤ (200/93:ℝ)*r^2 ∧
    triangleArea (p 20) (p 22) (p 28)+sqDist (p 20) (p 22)/4 ≤ (200/93:ℝ)*r^2 := by
  obtain ⟨o,ho⟩ := face_witness freq cover w real 28
  obtain ⟨q,hq⟩ := face_witness freq cover w real 32
  change ∀ a ∈ [17,19,27], _ at ho
  change ∀ a ∈ [20,22,28], _ at hq
  exact ⟨area_with_link _ _ _ o r cover.1 (ho 17 (by decide)) (ho 19 (by decide)) (ho 27 (by decide)),
    area_with_link _ _ _ q r cover.1 (hq 20 (by decide)) (hq 22 (by decide)) (hq 28 (by decide))⟩

def cut (w : List Int) (t : Nat) := ((w.getD t 0)%17).toNat

private theorem cut_lt (w : List Int) (t : Nat) : cut w t < 17 := by
  unfold cut
  omega

theorem same_ball {p q o : Point} {r : ℝ} (hp : sqDist p o≤r^2) (hq : sqDist q o≤r^2) :
    sqDist p q≤(2*r)^2 := by
  dsimp only [sqDist] at hp hq ⊢
  nlinarith only [hp,hq,sq_nonneg (p.1+q.1-2*o.1),sq_nonneg (p.2+q.2-2*o.2)]

private theorem sq_rev (p q : Point) : sqDist p q=sqDist q p := by unfold sqDist; ring

private theorem next_owner {n : Nat} {d : Fin n → Point} {r : ℝ} {label : Fin 29 ↪ Fin n}
    {t : TurnBox 17} (cover : covers n d r) (H : StrictArcFamily (rimOrder label) d t)
    (j : Fin 17) : sqDist (d (label (site ((j.val+1)%17)))) (d (label (site j.val)))≤(2*r)^2 := by
  have pair := H.closed_arcs.switch_cells j
  apply same_ball (o := switchPoint t j)
  · rw [sq_rev]
    exact cell_distance_le cover pair.2
  · rw [sq_rev]
    exact cell_distance_le cover pair.1

/-- Both actual five-face sums on the same covering. The two hypotheses
identify one-step advances at the original two tips. Each other link comes
from its own physical seam or the true common anchor of neighboring owners. -/
theorem actual_two_stars {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {label : Fin 29 ↪ Fin n} {t : TurnBox 17}
    (freq : Recurs d mark r K) (cover : covers n d r) (H : StrictArcFamily (rimOrder label) d t)
    (w : List Int) (real : ∀ i : Fin 39, labelledTriangle label ((faceSites faces w).getD i.val []) ∈ K.1)
    (step₁ : cut w 2=(cut w 1+1)%17) (step₄ : cut w 5=(cut w 4+1)%17) :
    let p := fun j => d (label (site j))
    |fourStar (p 18) (p 17) (p 19) (p (cut w 2)) (p (cut w 1))| +
      triangleArea (p 17) (p 19) (p 27)≤(3+200/93:ℝ)*r^2 ∧
    |fourStar (p 21) (p 20) (p 22) (p (cut w 5)) (p (cut w 4))| +
      triangleArea (p 20) (p 22) (p 28)≤(3+200/93:ℝ)*r^2 := by
  obtain ⟨o,ho⟩ := face_witness freq cover w real 28
  obtain ⟨q,hq⟩ := face_witness freq cover w real 32
  obtain ⟨z₀,h₀⟩ := face_witness freq cover w real 17
  obtain ⟨z₁,h₁⟩ := face_witness freq cover w real 18
  obtain ⟨z₃,h₃⟩ := face_witness freq cover w real 20
  obtain ⟨z₄,h₄⟩ := face_witness freq cover w real 21
  change ∀ a ∈ [17,19,27], _ at ho
  change ∀ a ∈ [20,22,28], _ at hq
  change ∀ a ∈ [17,18,cut w 1], _ at h₀
  change ∀ a ∈ [18,19,cut w 2], _ at h₁
  change ∀ a ∈ [20,21,cut w 4], _ at h₃
  change ∀ a ∈ [21,22,cut w 5], _ at h₄
  constructor
  · apply star_with_opposite _ _ _ _ _ _ o r cover.1 (ho 17 (by decide)) (ho 19 (by decide)) (ho 27 (by decide))
    · exact same_ball (h₁ 19 (by simp)) (h₁ (cut w 2) (by simp))
    · rw [step₁]
      exact next_owner cover H ⟨cut w 1,cut_lt _ _⟩
    · exact same_ball (h₀ (cut w 1) (by simp)) (h₀ 17 (by simp))
  · apply star_with_opposite _ _ _ _ _ _ q r cover.1 (hq 20 (by decide)) (hq 22 (by decide)) (hq 28 (by decide))
    · exact same_ball (h₄ 22 (by simp)) (h₄ (cut w 5) (by simp))
    · rw [step₄]
      exact next_owner cover H ⟨cut w 4,cut_lt _ _⟩
    · exact same_ball (h₃ (cut w 4) (by simp)) (h₃ 20 (by simp))

def otherSlots : List (Fin 39) := [19,22,23,24,25,26,29,30,33,34,35,36,37,38]

noncomputable def rawArea (p : Nat → Point) : List Nat → ℝ
  | [a,b,c] => triangleArea (p a) (p b) (p c)
  | _ => 0

theorem raw_bound (p : Nat → Point) (xs : List Nat) (o : Point) (r : ℝ)
    (hr : 0≤r) (contact : ∀ a ∈ xs, sqDist (p a) o ≤ r^2) :
    rawArea p xs≤(129904/100000:ℝ)*r^2 := by
  cases xs with
  | nil => simp [rawArea,sq_nonneg]
  | cons a rest =>
    cases rest with
    | nil => simp [rawArea,sq_nonneg]
    | cons b rest =>
      cases rest with
      | nil => simp [rawArea,sq_nonneg]
      | cons c rest =>
        cases rest with
        | nil => exact face_area _ _ _ o r hr (contact a (by simp)) (contact b (by simp)) (contact c (by simp))
        | cons d ds => simp [rawArea,sq_nonneg]

noncomputable def others (w : List Int) (p : Nat → Point) : ℝ :=
  (otherSlots.map (fun j => rawArea p ((faceSites faces w).getD j.val []))).sum

private theorem sum_upper {α : Type} (xs : List α) (f : α → ℝ) (c : ℝ) (h : ∀ a, f a≤c) :
    (xs.map f).sum ≤ xs.length*c := by
  induction xs with
  | nil => simp
  | cons a l ih => simp [List.length_cons,add_mul]; linarith [h a]

/-- The two single-step fans, their two opposite DSS triangles, and the
fourteen remaining original seam/central faces. Degenerations are allowed. -/
noncomputable def twoTipBudget (w : List Int) (p : Nat → Point) : ℝ :=
  others w p+|fourStar (p 18) (p 17) (p 19) (p (cut w 2)) (p (cut w 1))|+
    triangleArea (p 17) (p 19) (p 27)+
    |fourStar (p 21) (p 20) (p 22) (p (cut w 5)) (p (cut w 4))|+triangleArea (p 20) (p 22) (p 28)

theorem twentyFour_upper {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {label : Fin 29 ↪ Fin n} {t : TurnBox 17}
    (freq : Recurs d mark r K) (cover : covers n d r) (H : StrictArcFamily (rimOrder label) d t)
    (w : List Int) (real : ∀ i : Fin 39, labelledTriangle label ((faceSites faces w).getD i.val []) ∈ K.1)
    (step₁ : cut w 2=(cut w 1+1)%17) (step₄ : cut w 5=(cut w 4+1)%17) :
    twoTipBudget w (fun v => d (label (site v))) ≤ (8279219/290625:ℝ)*r^2 := by
  let p := fun v => d (label (site v))
  obtain ⟨first,second⟩ := actual_two_stars freq cover H w real step₁ step₄
  have upper (i : Fin 39) : rawArea p ((faceSites faces w).getD i.val [])≤(129904/100000:ℝ)*r^2 := by
    obtain ⟨o,h⟩ := face_witness freq cover w real i
    exact raw_bound p _ o r cover.1 h
  have rest := sum_upper otherSlots _ _ upper
  change others w p ≤ (14:ℝ)*((129904/100000:ℝ)*r^2) at rest
  change others w p+_+_+_+_ ≤ _
  linarith only [rest,first,second]

private theorem signed_scale (q : ℝ) (a b c : Point) :
    signedTriangleArea (vsmul q a) (vsmul q b) (vsmul q c)=q^2*signedTriangleArea a b c := by
  dsimp [signedTriangleArea,vsmul,vsub,cross]; ring

theorem triangle_scale (q : ℝ) (a b c : Point) :
    triangleArea (vsmul q a) (vsmul q b) (vsmul q c)=q^2*triangleArea a b c := by
  have abs_signed (u v w : Point) : triangleArea u v w=|signedTriangleArea u v w| := by
    simp [triangleArea,signedTriangleArea,abs_div]
  rw [abs_signed,abs_signed,signed_scale,abs_mul,abs_of_nonneg (sq_nonneg _)]

private theorem raw_scale (q : ℝ) (p : Nat→Point) (xs : List Nat) :
    rawArea (fun j => vsmul q (p j)) xs=q^2*rawArea p xs := by
  rcases xs with _ | ⟨a,xs⟩
  · simp [rawArea]
  rcases xs with _ | ⟨b,xs⟩
  · simp [rawArea]
  rcases xs with _ | ⟨c,xs⟩
  · simp [rawArea]
  cases xs <;> simp [rawArea,triangle_scale]

private theorem star_scale (q : ℝ) (a b c d z : Point) :
    fourStar (vsmul q z) (vsmul q a) (vsmul q b) (vsmul q c) (vsmul q d)=q^2*fourStar z a b c d := by
  simp only [fourStar,signed_scale]; ring

theorem twoTip_scale (q : ℝ) (w : List Int) (p : Nat→Point) :
    twoTipBudget w (fun j => vsmul q (p j))=q^2*twoTipBudget w p := by
  have listScale (xs : List (Fin 39)) :
      (xs.map (fun j => rawArea (fun v => vsmul q (p v)) ((faceSites faces w).getD j.val []))).sum =
      q^2*(xs.map (fun j => rawArea p ((faceSites faces w).getD j.val []))).sum := by
    induction xs with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih, raw_scale, mul_add]
  simp only [twoTipBudget,others,listScale,star_scale,triangle_scale,abs_mul,abs_of_nonneg (sq_nonneg q)]
  ring

end DiskCovering.N29.Lower.B17.B17Unit22.TipArea
