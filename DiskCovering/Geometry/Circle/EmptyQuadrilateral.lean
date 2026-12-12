module

public import DiskCovering.Geometry.Circle.EmptyEdgeScreen
public import DiskCovering.Geometry.Rod.MeshCertificate

@[expose] public section

/-!
# One additional disk fills an actual quadrilateral, also in the concave case

For a quadrilateral triangulated on a-c, choose the NEW center (a+c)/2.
Each of the four triangles at that center has the midpoint of its original
boundary edge as a common r-witness. This needs only the four actual edge
length bounds; no convexity, central Varignon parallelogram, winding number
or distance bound on the diagonal is assumed.
-/
namespace DiskCovering.Geometry.Circle.EmptyQuadrilateral
open DiskCovering.Geometry.Rod (orient orient_cyclic)
open DiskCovering.Geometry.Basic (InTriangle blend common_witness_covers cross midpoint_distance_le vsub)
open DiskCovering.Geometry.Circle.EmptyTriangle DiskCovering.Geometry.Circle.EmptyEdgeScreen Basic.AffineTriangle
open scoped BigOperators
noncomputable section

/-- A midpoint split is valid even for degenerate or reversed triangles. -/
theorem midpoint_split {a b c p : Point} (hp : InTriangle a b c p) :
    InTriangle a b (blend (1/2) a c) p ∨
      InTriangle b c (blend (1/2) a c) p := by
  obtain ⟨u,hu,hs,hx,hy⟩ := hp
  have hu0 := hu 0
  have hu1 := hu 1
  have hu2 := hu 2
  simp [Fin.sum_univ_succ] at hs hx hy
  by_cases h : u 2≤u 0
  · left
    refine ⟨![u 0-u 2,u 1,2*u 2],?_,?_,?_,?_⟩
    · intro j; fin_cases j <;> simp <;> linarith
    · simp [Fin.sum_univ_succ]; linarith
    · simp [Fin.sum_univ_succ,blend]; nlinarith only [hx]
    · simp [Fin.sum_univ_succ,blend]; nlinarith only [hy]
  · right
    refine ⟨![u 1,u 2-u 0,2*u 0],?_,?_,?_,?_⟩
    · intro j; fin_cases j <;> simp <;> linarith
    · simp [Fin.sum_univ_succ]; linarith
    · simp [Fin.sum_univ_succ,blend]; nlinarith only [hx]
    · simp [Fin.sum_univ_succ,blend]; nlinarith only [hy]

private theorem covered_at_three {a b c w p : Point} {r : ℝ}
    (ha : sqDist w a≤r^2) (hb : sqDist w b≤r^2) (hc : sqDist w c≤r^2)
    (hp : InTriangle a b c p) :
    sqDist p a≤r^2 ∨ sqDist p b≤r^2 ∨ sqDist p c≤r^2 := by
  obtain ⟨u,hu,hs,hx,hy⟩ := hp
  obtain ⟨j,_,hj⟩ := common_witness_covers Finset.univ u ![a,b,c] w p r
    (fun j _ => hu j) hs hx hy (by
      intro j _; fin_cases j
      · exact ha
      · exact hb
      · exact hc)
  fin_cases j
  · exact Or.inl hj
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inr hj)

/-- The triangle with two short incident sides needs only the midpoint
of its opposite side as an additional center. Its third side may be long. -/
theorem two_short_sides_fill {a b c p : Point} {r : ℝ}
    (hab : sqDist a b≤4*r^2) (hbc : sqDist b c≤4*r^2)
    (hp : InTriangle a b c p) :
    sqDist p a≤r^2 ∨ sqDist p b≤r^2 ∨ sqDist p c≤r^2 ∨
      sqDist p (blend (1/2) a c)≤r^2 := by
  let m := blend (1/2) a c
  have hd (x y : Point) : sqDist (blend (1/2) x y) x=sqDist x y/4 := by
    dsimp [sqDist,blend]; ring
  have he (x y : Point) : sqDist (blend (1/2) x y) y=sqDist x y/4 := by
    dsimp [sqDist,blend]; ring
  rcases midpoint_split hp with hleft | hright
  · have hma : sqDist (blend (1/2) a b) a≤r^2 := by rw [hd]; linarith
    have hmb : sqDist (blend (1/2) a b) b≤r^2 := by rw [he]; linarith
    have hmm : sqDist (blend (1/2) a b) m≤r^2 := by
      have hh : sqDist (blend (1/2) a b) m=sqDist b c/4 := by
        dsimp [sqDist,blend,m]; ring
      rw [hh]; linarith
    rcases covered_at_three hma hmb hmm hleft with ha | hb | hm
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inr hm))
  · have hmb : sqDist (blend (1/2) b c) b≤r^2 := by rw [hd]; linarith
    have hmc : sqDist (blend (1/2) b c) c≤r^2 := by rw [he]; linarith
    have hmm : sqDist (blend (1/2) b c) m≤r^2 := by
      have hh : sqDist (blend (1/2) b c) m=sqDist a b/4 := by
        dsimp [sqDist,blend,m]; ring
      rw [hh]; linarith
    rcases covered_at_three hmb hmc hmm hright with hb | hc | hm
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hm))

def region (a b c d : Point) : Set Point :=
  {p | InTriangle a b c p ∨ InTriangle a c d p}

def strictRegion (a b c d : Point) : Set Point :=
  {p | (0<orient a b p ∧ 0<orient b c p ∧ 0<orient c a p) ∨
    (0<orient a c p ∧ 0<orient c d p ∧ 0<orient d a p)}

/-- This fills a quadrilateral once an internal diagonal a-c is selected.
It is valid for convex and concave quadrilaterals and never bounds |a-c|. -/
theorem fill {a b c d p : Point} {r : ℝ}
    (hab : sqDist a b≤4*r^2) (hbc : sqDist b c≤4*r^2)
    (hcd : sqDist c d≤4*r^2) (hda : sqDist d a≤4*r^2)
    (hp : p∈region a b c d) :
    sqDist p a≤r^2 ∨ sqDist p b≤r^2 ∨ sqDist p c≤r^2 ∨
      sqDist p d≤r^2 ∨ sqDist p (blend (1/2) a c)≤r^2 := by
  rcases hp with hp | hp
  · rcases two_short_sides_fill hab hbc hp with ha | hb | hc | hm
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
  · have hp' : InTriangle a d c p := Rod.MeshCertificate.triangle_reverse.mp (Rod.MeshCertificate.triangle_cycle.mp hp)
    have hsym (x y : Point) : sqDist x y=sqDist y x := by dsimp [sqDist]; ring
    rcases two_short_sides_fill (by rwa [hsym]) (by rwa [hsym]) hp' with ha | hd | hc | hm
    · exact Or.inl ha
    · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hm)))

/-- The exact short-edge bound supplied by a real equal-distance witness. -/
theorem pair_length_le {n : ℕ} {v : Fin n→Point} {i j : Fin n} {r : ℝ}
    (W : PairWitness v i j r) : sqDist (v i) (v j)≤4*r^2 := by
  have hmid := midpoint_distance_le W.bound (W.equal.symm.trans_le W.bound)
  have hid : 4*sqDist (blend (1/2) (v i) (v j)) (v i)=sqDist (v i) (v j) := by
    dsimp [sqDist,blend]; ring
  nlinarith only [hid,hmid.1]

private theorem blend_composition (z p : Point) (s t : ℝ) :
    blend s (blend t z p) p=blend (s*t) z p := by
  apply Prod.ext <;> dsimp [blend] <;> ring

private theorem reverse_blend (a b : Point) (t : ℝ) :
    blend t b a=blend (1-t) a b := by
  apply Prod.ext <;> dsimp [blend] <;> ring

/-- A first-triangle exit through the internal diagonal is continued through
the second triangle. The resulting segment still starts at the SAME z and
ends at the SAME p. Endpoints of the diagonal are handled as boundary vertices. -/
theorem exit_first {a b c d z p : Point}
    (habc : 0<orient a b c) (hacd : 0<orient a c d)
    (hzab : 0<orient a b z) (hzbc : 0<orient b c z) (hzca : 0<orient c a z)
    (hp : p∉region a b c d) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧
      ((∃ l : ℝ, 0≤l ∧ l≤1 ∧ blend t z p=blend l a b) ∨
       (∃ l : ℝ, 0≤l ∧ l≤1 ∧ blend t z p=blend l b c) ∨
       (∃ l : ℝ, 0≤l ∧ l≤1 ∧ blend t z p=blend l c d) ∨
       (∃ l : ℝ, 0≤l ∧ l≤1 ∧ blend t z p=blend l d a)) := by
  have hp1 : ¬InTriangle a b c p := fun h => hp (Or.inl h)
  have hp2 : ¬InTriangle a c d p := fun h => hp (Or.inr h)
  obtain ⟨t,ht,ht1,hcross⟩ := Basic.AffineTriangle.exit habc hzab hzbc hzca hp1
  rcases hcross with hfirst | hsecond | ⟨l,hl,hl1,he⟩
  · exact ⟨t,ht,ht1,Or.inl hfirst⟩
  · exact ⟨t,ht,ht1,Or.inr (Or.inl hsecond)⟩
  · by_cases hl0 : l=0
    · refine ⟨t,ht,ht1,Or.inl ⟨1,by norm_num,by norm_num,?_⟩⟩
      simpa [hl0,blend] using he
    by_cases hlone : l=1
    · refine ⟨t,ht,ht1,Or.inr (Or.inl ⟨0,by norm_num,by norm_num,?_⟩)⟩
      simpa [hlone,blend] using he
    have hlpos : 0<l := lt_of_le_of_ne hl (Ne.symm hl0)
    have hlless : l<1 := lt_of_le_of_ne hl1 hlone
    have hpac : 0<orient a c p := by
      have heq : orient a c (blend t z p)=0 := by
        rw [he]
        dsimp [orient,cross,vsub,blend]; ring
      have hid : orient a c (blend t z p)=
          -t*orient c a z+(1-t)*orient a c p := by
        dsimp [orient,cross,vsub,blend]; ring
      have hh := mul_pos ht hzca
      by_contra hn
      have hpn := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ht1).le
        (le_of_not_gt hn)
      linarith only [heq,hid,hh,hpn]
    obtain ⟨s,hs,hs1,hout⟩ := Basic.AffineTriangle.exit_from_base hacd
      (show 0<1-l by linarith) (show 1-l<1 by linarith) hpac hp2
    have hprod : 0<s*t := mul_pos hs ht
    have hprod1 : s*t<1 := (mul_lt_mul_of_pos_right hs1 ht).trans (by simpa using ht1)
    have hline : blend (s*t) z p=blend s (blend (1-l) a c) p := by
      rw [← blend_composition,he,reverse_blend a c l]
    rcases hout with hc | hd
    · obtain ⟨u,hu,hu1,huq⟩ := hc
      exact ⟨s*t,hprod,hprod1,Or.inr (Or.inr (Or.inl ⟨u,hu,hu1,hline.trans huq⟩))⟩
    · obtain ⟨u,hu,hu1,huq⟩ := hd
      exact ⟨s*t,hprod,hprod1,Or.inr (Or.inr (Or.inr ⟨u,hu,hu1,hline.trans huq⟩))⟩

/-- True boundary exit for any point strictly inside either half of a
noncrossing quadrilateral. Convexity of the quadrilateral is not required. -/
theorem exit {a b c d z p : Point}
    (habc : 0<orient a b c) (hacd : 0<orient a c d)
    (hz : z∈strictRegion a b c d) (hp : p∉region a b c d) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧
      ((∃ l : ℝ, 0≤l ∧ l≤1 ∧ blend t z p=blend l a b) ∨
       (∃ l : ℝ, 0≤l ∧ l≤1 ∧ blend t z p=blend l b c) ∨
       (∃ l : ℝ, 0≤l ∧ l≤1 ∧ blend t z p=blend l c d) ∨
       (∃ l : ℝ, 0≤l ∧ l≤1 ∧ blend t z p=blend l d a)) := by
  rcases hz with ⟨hzab,hzbc,hzca⟩ | ⟨hzac,hzcd,hzda⟩
  · exact exit_first habc hacd hzab hzbc hzca hp
  · have hcda : 0<orient c d a := by rwa [← orient_cyclic]
    have hcab : 0<orient c a b := by rw [orient_cyclic]; exact habc
    have hp' : p∉region c d a b := by
      rintro (h | h)
      · exact hp (Or.inr (Rod.MeshCertificate.triangle_cycle.mpr h))
      · exact hp (Or.inl (Rod.MeshCertificate.triangle_cycle.mp h))
    obtain ⟨t,ht,ht1,hout⟩ := exit_first hcda hcab hzcd hzda hzac hp'
    refine ⟨t,ht,ht1,?_⟩
    rcases hout with hc | hd | ha | hb
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hd))
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)

/-- Strictly interior sites are not any of the four boundary vertices.
This remains true for a concave quadrilateral with the chosen internal diagonal. -/
theorem strict_ne_vertices {a b c d z : Point}
    (habc : 0<orient a b c) (hacd : 0<orient a c d)
    (hz : z∈strictRegion a b c d) : z≠a ∧ z≠b ∧ z≠c ∧ z≠d := by
  have hca_b : orient c a b=orient a b c := (orient_cyclic c a b)
  have hac_b : orient a c b= -orient a b c := by dsimp [orient,cross,vsub]; ring
  have hca_d : orient c a d= -orient a c d := by dsimp [orient,cross,vsub]; ring
  rcases hz with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · refine ⟨?_,?_,?_,?_⟩
    · intro he; subst z; simp at h1
    · intro he; subst z; simp at h1
    · intro he; subst z; simp at h2
    · intro he; subst z; rw [hca_d] at h3; linarith
  · refine ⟨?_,?_,?_,?_⟩
    · intro he; subst z; simp at h1
    · intro he; subst z; rw [hac_b] at h1; linarith
    · intro he; subst z; simp at h1
    · intro he; subst z; simp at h2

/-- All exterior responsibility of a real interior site is retained by
one of the four ORIGINAL boundary disks. -/
theorem screen {n : ℕ} {v : Fin n→Point} {i j k l z : Fin n} {r : ℝ}
    (habc : 0<orient (v i) (v j) (v k)) (hacd : 0<orient (v i) (v k) (v l))
    (hz : v z∈strictRegion (v i) (v j) (v k) (v l))
    (Wab : StrictPairWitness v i j r) (Wbc : StrictPairWitness v j k r)
    (Wcd : StrictPairWitness v k l r) (Wda : StrictPairWitness v l i r)
    {p : Point} (hnear : ∀q,sqDist p (v z)≤sqDist p (v q))
    (hp : p∉region (v i) (v j) (v k) (v l)) :
    sqDist p (v i)≤r^2 ∨ sqDist p (v j)≤r^2 ∨
      sqDist p (v k)≤r^2 ∨ sqDist p (v l)≤r^2 := by
  have hn := strict_ne_vertices habc hacd hz
  have hzi : z≠i := fun he => hn.1 (congrArg v he)
  have hzj : z≠j := fun he => hn.2.1 (congrArg v he)
  have hzk : z≠k := fun he => hn.2.2.1 (congrArg v he)
  have hzl : z≠l := fun he => hn.2.2.2 (congrArg v he)
  obtain ⟨t,ht,ht1,hout⟩ := exit habc hacd hz hp
  rcases hout with ⟨s,hs,hs1,he⟩ | ⟨s,hs,hs1,he⟩ | ⟨s,hs,hs1,he⟩ | ⟨s,hs,hs1,he⟩
  · rcases crossing_covered Wab.equal (Wab.strict z hzi hzj) Wab.bound
      (hnear i) (hnear j) ht ht1 hs hs1 he with hi | hj
    · exact Or.inl hi
    · exact Or.inr (Or.inl hj)
  · rcases crossing_covered Wbc.equal (Wbc.strict z hzj hzk) Wbc.bound
      (hnear j) (hnear k) ht ht1 hs hs1 he with hj | hk
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr (Or.inl hk))
  · rcases crossing_covered Wcd.equal (Wcd.strict z hzk hzl) Wcd.bound
      (hnear k) (hnear l) ht ht1 hs hs1 he with hk | hl
    · exact Or.inr (Or.inr (Or.inl hk))
    · exact Or.inr (Or.inr (Or.inr hl))
  · rcases crossing_covered Wda.equal (Wda.strict z hzl hzi) Wda.bound
      (hnear l) (hnear i) ht ht1 hs hs1 he with hl | hi
    · exact Or.inr (Or.inr (Or.inr hl))
    · exact Or.inl hi





end
end DiskCovering.Geometry.Circle.EmptyQuadrilateral
