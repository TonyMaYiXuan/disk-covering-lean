module

public import DiskCovering.Geometry.Rod.Triangulation

@[expose] public section

/-! Explicit affine coordinates, valid also outside a triangle. They are
used to construct a real segment/edge crossing, not an abstract polygon flag. -/
namespace DiskCovering.Geometry.Basic.AffineTriangle
open DiskCovering.Geometry.Rod (orient orient_sum)
open scoped BigOperators
noncomputable section

def coordinates (a b c p : Point) : Fin 3 → ℝ :=
  ![orient b c p / orient a b c,
    orient c a p / orient a b c,
    orient a b p / orient a b c]

theorem mass {a b c : Point} (ha : orient a b c ≠ 0) (p : Point) :
    (∑ i, coordinates a b c p i) = 1 := by
  simp only [coordinates,Fin.sum_univ_succ,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero]
  rw [← add_div,← add_div]
  have h := orient_sum a b c p
  rw [show orient b c p + (orient c a p + orient a b p) = orient a b c by linarith [h]]
  exact div_self ha

theorem x_coordinate {a b c : Point} (ha : orient a b c ≠ 0) (p : Point) :
    (∑ i, coordinates a b c p i * (![a,b,c] i).1) = p.1 := by
  simp [coordinates,Fin.sum_univ_succ]
  field_simp [ha]
  dsimp [orient,cross,vsub]
  ring

theorem y_coordinate {a b c : Point} (ha : orient a b c ≠ 0) (p : Point) :
    (∑ i, coordinates a b c p i * (![a,b,c] i).2) = p.2 := by
  simp [coordinates,Fin.sum_univ_succ]
  field_simp [ha]
  dsimp [orient,cross,vsub]
  ring

theorem of_nonneg {a b c p : Point} (ha : orient a b c ≠ 0)
    (hu : ∀ i, 0 ≤ coordinates a b c p i) : InTriangle a b c p :=
  ⟨coordinates a b c p,hu,mass ha p,x_coordinate ha p,y_coordinate ha p⟩

theorem blend_coordinates (a b c x y : Point) (t : ℝ) (i : Fin 3) :
    coordinates a b c (blend t x y) i =
      t*coordinates a b c x i+(1-t)*coordinates a b c y i := by
  fin_cases i <;> simp only [coordinates] <;> dsimp [orient, cross, vsub, blend] <;> ring

theorem base_coordinates {a b c : Point} (ha : orient a b c ≠ 0) (l : ℝ) :
    coordinates a b c (blend l a b) = ![l,1-l,0] := by
  funext i
  fin_cases i <;> simp [coordinates]
  · field_simp [ha]
    dsimp [orient,cross,vsub,blend]
    ring
  · field_simp [ha]
    dsimp [orient,cross,vsub,blend]
    ring
  · have hzero : orient a b (blend l a b) = 0 := by
      dsimp [orient,cross,vsub,blend]
      ring
    simp [hzero]

def gap (a z x : Point) : ℝ := sqDist x a-sqDist x z

theorem gap_blend (a z x y : Point) (t : ℝ) :
    gap a z (blend t x y) = t*gap a z x+(1-t)*gap a z y := by
  dsimp [gap,sqDist,blend]
  ring

theorem gap_barycentric {a b c p s z : Point} (u : Fin 3 → ℝ)
    (hm : (∑ i,u i)=1)
    (hx : (∑ i,u i*(![a,b,c] i).1)=p.1)
    (hy : (∑ i,u i*(![a,b,c] i).2)=p.2) :
    gap s z p = ∑ i,u i*gap s z (![a,b,c] i) := by
  simp [Fin.sum_univ_succ] at hm hx hy ⊢
  dsimp [gap,sqDist]
  linear_combination
    -(s.1^2+s.2^2-z.1^2-z.2^2)*hm -
    2*(z.1-s.1)*hx - 2*(z.2-s.2)*hy

theorem gap_coordinates {a b c : Point} (ha : orient a b c ≠ 0)
    (p s z : Point) :
    gap s z p = ∑ i,coordinates a b c p i*gap s z (![a,b,c] i) :=
  gap_barycentric _ (mass ha p) (x_coordinate ha p) (y_coordinate ha p)

/-- Disk convexity with an arbitrary squared-radius parameter. -/
theorem disk_of_triangle {a b c p w : Point} {s : ℝ}
    (hp : InTriangle a b c p) (ha : sqDist w a ≤ s)
    (hb : sqDist w b ≤ s) (hc : sqDist w c ≤ s) : sqDist w p ≤ s := by
  obtain ⟨u,hu,hm,hx,hy⟩ := hp
  have hid := weighted_sqDist_identity Finset.univ u ![a,b,c] w p hm hx hy
  have hnon : 0 ≤ ∑ i,u i*sqDist p (![a,b,c] i) := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hu i) (by dsimp [sqDist]; positivity)
  have hupp : (∑ i,u i*sqDist w (![a,b,c] i)) ≤ s := by
    calc
      _ ≤ ∑ i,u i*s := Finset.sum_le_sum (fun i _ => by
        apply mul_le_mul_of_nonneg_left _ (hu i)
        fin_cases i
        · exact ha
        · exact hb
        · exact hc)
      _ = s := by rw [← Finset.sum_mul,hm,one_mul]
  have hsym : sqDist p w=sqDist w p := by dsimp [sqDist]; ring
  rw [hsym] at hid
  linarith only [hid,hnon,hupp]

/-- A segment from a strict interior point to a point outside the closed
triangle crosses one of its ACTUAL three closed sides, before its endpoint.
This is an explicit minimum-ratio construction, not a Jordan-curve axiom. -/
theorem exit {a b c z p : Point}
    (ha : 0 < orient a b c)
    (hzab : 0 < orient a b z) (hzbc : 0 < orient b c z)
    (hzca : 0 < orient c a z) (hp : ¬ InTriangle a b c p) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ((∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ blend t z p=blend l a b) ∨
       (∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ blend t z p=blend l b c) ∨
       (∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ blend t z p=blend l c a)) := by
  classical
  let u := coordinates a b c z
  let v := coordinates a b c p
  have hu : ∀ i, 0 < u i := by
    intro i; fin_cases i
    · exact div_pos hzbc ha
    · exact div_pos hzca ha
    · exact div_pos hzab ha
  have hvneg : ∃ i, v i < 0 := by
    by_contra hh
    push Not at hh
    exact hp (of_nonneg ha.ne' hh)
  obtain ⟨bad,hbad⟩ := hvneg
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin 3 => v i/u i) Finset.univ_nonempty
  let m := v j/u j
  have hm : m < 0 := (hj bad (Finset.mem_univ bad)).trans_lt
    (div_neg_of_neg_of_pos hbad (hu bad))
  have hd : 0 < 1-m := by linarith
  let t := -m/(1-m)
  have ht : 0 < t := div_pos (neg_pos.mpr hm) hd
  have ht1 : t < 1 := by
    apply (div_lt_iff₀ hd).2
    linarith
  let q := blend t z p
  have hq (i : Fin 3) : coordinates a b c q i=(v i-m*u i)/(1-m) := by
    rw [show q=blend t z p from rfl,blend_coordinates]
    change t*u i+(1-t)*v i=(v i-m*u i)/(1-m)
    dsimp [t]
    field_simp [hd.ne']
    ring
  have hqnon (i : Fin 3) : 0 ≤ coordinates a b c q i := by
    rw [hq]
    apply div_nonneg _ hd.le
    have hbound : m*u i ≤ v i :=
      (le_div_iff₀ (hu i)).mp (hj i (Finset.mem_univ i))
    linarith
  have hzero : coordinates a b c q j=0 := by
    rw [hq]
    have he : m*u j=v j := div_mul_cancel₀ _ (hu j).ne'
    simp [he]
  have hmass := mass ha.ne' q
  have hx := x_coordinate ha.ne' q
  have hy := y_coordinate ha.ne' q
  simp [Fin.sum_univ_succ] at hmass hx hy
  have hq0 := hqnon 0
  have hq1 := hqnon 1
  have hq2 := hqnon 2
  refine ⟨t,ht,ht1,?_⟩
  fin_cases j
  · right; left
    change coordinates a b c q 0 = 0 at hzero
    refine ⟨coordinates a b c q 1,hq1,by linarith,?_⟩
    change q=blend (coordinates a b c q 1) b c
    apply Prod.ext <;> dsimp [blend]
    · linear_combination -hx + c.1 * hmass + (a.1 - c.1) * hzero
    · linear_combination -hy + c.2 * hmass + (a.2 - c.2) * hzero
  · right; right
    change coordinates a b c q 1 = 0 at hzero
    refine ⟨coordinates a b c q 2,hq2,by linarith,?_⟩
    change q=blend (coordinates a b c q 2) c a
    apply Prod.ext <;> dsimp [blend]
    · linear_combination -hx + a.1 * hmass + (b.1 - a.1) * hzero
    · linear_combination -hy + a.2 * hmass + (b.2 - a.2) * hzero
  · left
    change coordinates a b c q 2 = 0 at hzero
    refine ⟨coordinates a b c q 0,hq0,by linarith,?_⟩
    change q=blend (coordinates a b c q 0) a b
    apply Prod.ext <;> dsimp [blend]
    · linear_combination -hx + b.1 * hmass + (c.1 - b.1) * hzero
    · linear_combination -hy + b.2 * hmass + (c.2 - b.2) * hzero

/-- Enter through the strict interior of the base and leave through a
real outer side. The zero base coordinate is kept; no epsilon perturbation
or change of the physical segment is made. -/
theorem exit_from_base {a b c p : Point} {l : ℝ}
    (ha : 0<orient a b c) (hl : 0<l) (hl1 : l<1)
    (hpbase : 0<orient a b p) (hp : ¬InTriangle a b c p) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧
      ((∃ s : ℝ, 0≤s ∧ s≤1 ∧ blend t (blend l a b) p=blend s b c) ∨
       (∃ s : ℝ, 0≤s ∧ s≤1 ∧ blend t (blend l a b) p=blend s c a)) := by
  classical
  let v := coordinates a b c p
  let u : Fin 2→ℝ := ![l,1-l]
  have hu (i : Fin 2) : 0<u i := by fin_cases i <;> simp [u] <;> linarith
  have hv2 : 0<v 2 := div_pos hpbase ha
  have hbad : ∃ i : Fin 2, v i.castSucc<0 := by
    by_contra hh
    push Not at hh
    apply hp
    apply of_nonneg ha.ne'
    intro i; fin_cases i
    · exact hh 0
    · exact hh 1
    · exact hv2.le
  obtain ⟨bad,hbad⟩ := hbad
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin 2 => v i.castSucc/u i) Finset.univ_nonempty
  let m := v j.castSucc/u j
  have hm : m<0 := (hj bad (Finset.mem_univ bad)).trans_lt
    (div_neg_of_neg_of_pos hbad (hu bad))
  have hd : 0<1-m := by linarith
  let t := -m/(1-m)
  have ht : 0<t := div_pos (neg_pos.mpr hm) hd
  have ht1 : t<1 := by apply (div_lt_iff₀ hd).2; linarith
  let q := blend t (blend l a b) p
  have hcoord (i : Fin 2) : coordinates a b c q i.castSucc =
      (v i.castSucc-m*u i)/(1-m) := by
    rw [show q=blend t (blend l a b) p from rfl,blend_coordinates,
      base_coordinates ha.ne']
    fin_cases i <;> dsimp [u,t,v] <;> field_simp [hd.ne'] <;> ring
  have hqnon (i : Fin 2) : 0≤coordinates a b c q i.castSucc := by
    rw [hcoord]
    apply div_nonneg _ hd.le
    have hh := (le_div_iff₀ (hu i)).mp (hj i (Finset.mem_univ i))
    linarith
  have hzero : coordinates a b c q j.castSucc=0 := by
    rw [hcoord]
    have he : m*u j=v j.castSucc := div_mul_cancel₀ _ (hu j).ne'
    simp [he]
  have hq2 : 0<coordinates a b c q 2 := by
    rw [show q=blend t (blend l a b) p from rfl,blend_coordinates,
      base_coordinates ha.ne']
    simpa using mul_pos (sub_pos.mpr ht1) hv2
  have hmass := mass ha.ne' q
  have hx := x_coordinate ha.ne' q
  have hy := y_coordinate ha.ne' q
  have hq0 := hqnon 0
  have hq1 := hqnon 1
  simp only [Fin.castSucc_zero,Fin.castSucc_one] at hq0 hq1
  simp [Fin.sum_univ_succ] at hmass hx hy
  refine ⟨t,ht,ht1,?_⟩
  fin_cases j
  · left
    change coordinates a b c q 0 = 0 at hzero
    refine ⟨coordinates a b c q 1,hq1,by linarith,?_⟩
    change q=blend (coordinates a b c q 1) b c
    apply Prod.ext <;> dsimp [blend]
    · linear_combination -hx + c.1 * hmass + (a.1 - c.1) * hzero
    · linear_combination -hy + c.2 * hmass + (a.2 - c.2) * hzero
  · right
    change coordinates a b c q 1 = 0 at hzero
    refine ⟨coordinates a b c q 2,hq2.le,by linarith,?_⟩
    change q=blend (coordinates a b c q 2) c a
    apply Prod.ext <;> dsimp [blend]
    · linear_combination -hx + a.1 * hmass + (b.1 - a.1) * hzero
    · linear_combination -hy + a.2 * hmass + (b.2 - a.2) * hzero

end
end DiskCovering.Geometry.Basic.AffineTriangle
