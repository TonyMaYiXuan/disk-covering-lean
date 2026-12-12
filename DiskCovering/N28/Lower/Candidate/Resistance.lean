module

public import DiskCovering.N28.Lower.Candidate.RadialTransport
public import DiskCovering.Geometry.Basic.CoverStability

@[expose] public section

/-! The path certificate relates the same 113 positive weights and the
displacement of the same 71 vertices. No bound on each separate edge energy
is substituted for the sum. The AM-GM multiplier 38000 is fixed for U₀. -/
namespace DiskCovering.N28.Lower.Candidate
open Root (upperRadius)
open Geometry.Basic (dot length length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul vsub)
open Energy.Graph (divergence weightedEnergy weightedEnergy_expansion weightedEnergy_nonneg weightedForce)
open scoped BigOperators

private theorem length_follow (z : Fin 71 → Point) (es : List (Fin 113))
    (s a : Fin 71) (h : follow s es = some a) :
    length (vsub (z s) (z a)) ≤
      (es.map fun e => length (vsub (z (rods e).1) (z (rods e).2))).sum := by
  induction es generalizing s with
  | nil =>
    have he : s=a := by simpa [follow] using h
    subst s
    simp [vsub,length,sqNorm]
  | cons e es ih =>
    by_cases ha : s=(rods e).1
    · have htail : follow (rods e).2 es = some a := by simpa [follow,ha] using h
      rw [ha]
      simpa only [List.map_cons, List.sum_cons] using
        (length_vsub_triangle _ (z (rods e).2) _).trans (add_le_add_right (ih _ htail) _)
    · have hb : s=(rods e).2 := by
        by_contra hn
        simp [follow,ha,hn] at h
      have htail : follow (rods e).1 es = some a := by
        simpa only [follow, ite_eq_right ha, ite_eq_left hb] using h
      rw [hb]
      have ht := length_vsub_triangle (z (rods e).2) (z (rods e).1) (z a)
      rw [length_vsub_swap (z (rods e).2) (z (rods e).1)] at ht
      simpa only [List.map_cons, List.sum_cons] using
        ht.trans (add_le_add_right (ih _ htail) _)

private theorem sum_map_nodup (es : List (Fin 113)) (f : Fin 113 → ℝ)
    (h : es.Nodup) : (es.map f).sum = ∑ e ∈ es.toFinset, f e := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨hne,ht⟩ := List.nodup_cons.mp h
    simp [ih ht,hne]

private theorem edge_payment {u w x : ℝ} (hu : 0 < u) (hw : u ≤ w) :
    2*x ≤ 38000*(w*x^2)+(1/u)/38000 := by
  have hp : 0 ≤ (38000*u)*(38000*(u*x^2)+(1/u)/38000-2*x) := by
    have he : (38000*u)*(38000*(u*x^2)+(1/u)/38000-2*x) = (38000*u*x-1)^2 := by
      field_simp [hu.ne']
      ; ring
    rw [he]
    exact sq_nonneg _
  have h := nonneg_of_mul_nonneg_right hp (by positivity : 0 < 38000*u)
  nlinarith only [h, mul_le_mul_of_nonneg_right hw (sq_nonneg x)]

/-- The displacement of any of the 28 centers is bounded by the displacement
of one actual boundary anchor plus a charge for the total network energy. -/
theorem center_path_payment (z : Fin 71 → Point) (w : Fin 113 → ℝ) (i : Fin 28)
    (hw : ∀ e, (weightFloor e : ℝ) ≤ w e) :
    ∃ a ∈ boundaryNodes, 2*length (vsub (z (i.castLE (by decide))) (z a)) ≤
      38000*weightedEnergy rods w z + 400/38000 := by
  obtain ⟨hn,⟨a,ha,hfollow⟩,hR⟩ := route_bounds.2 i
  refine ⟨a,ha,?_⟩
  let es := route i
  let L := fun e : Fin 113 => length (vsub (z (rods e).1) (z (rods e).2))
  let energy := fun e : Fin 113 => w e*(L e)^2
  let price := fun e : Fin 113 => ((1 / weightFloor e : ℚ) : ℝ)
  have floor_pos (e : Fin 113) : 0 < (weightFloor e : ℝ) := by exact_mod_cast route_bounds.1 e
  have term e : 2*L e ≤ 38000*energy e+price e/38000 := by
    simpa [energy,price] using edge_payment (x := L e) (floor_pos e) (hw e)
  have ht := Finset.sum_le_sum (s := es.toFinset) (fun e _ => term e)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at ht
  have hlen := length_follow z (route i) _ _ hfollow
  change length (vsub (z _) (z a)) ≤ (es.map L).sum at hlen
  rw [sum_map_nodup es L hn] at hlen
  have henergy : (∑ e ∈ es.toFinset, energy e) ≤ weightedEnergy rods w z := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ es.toFinset)
      (fun e _ _ => mul_nonneg ((floor_pos e).le.trans (hw e)) (sq_nonneg (L e)))
    simpa only [energy,L,length_sq,weightedEnergy,vsub,sqNorm,sqDist] using h
  have hcast (l : List (Fin 113)) : (l.map price).sum =
      (((l.map fun e => 1/weightFloor e).sum : ℚ) : ℝ) := by
    induction l with
    | nil => simp
    | cons e l ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih, price]
  have hprice : (∑ e ∈ es.toFinset, price e) < 400 := by
    rw [← sum_map_nodup es price hn,hcast]
    exact_mod_cast hR
  linarith only [hprice, henergy, ht, hlen]

/-- Vary the root network with its actual radial reactions. Free-vertex
terms vanish because their reaction coefficient is zero. -/
theorem displacement_energy (w : Fin 113 → ℝ) (root z : Fin 71 → Point)
    (b : Fin 71 → ℝ) {r u d : ℝ}
    (hreal : weightedEnergy rods w z ≤ u^2)
    (hroot : weightedEnergy rods w root = r^2)
    (hb : ∀ v, 0 ≤ b v) (hbmass : ∑ v, b v = r^2)
    (hforce : ∀ v, divergence (fun e => (rods e).1) (fun e => (rods e).2)
      (weightedForce rods w root) v = vsmul (b v) (root v))
    (hsupport : ∀ v ∉ boundaryNodes, b v = 0)
    (hunit : ∀ v ∈ boundaryNodes, sqNorm (z v) = 1 ∧ sqNorm (root v) = 1)
    (hanchor : ∀ v ∈ boundaryNodes, sqDist (z v) (root v) ≤ d) :
    weightedEnergy rods w (fun v => vsub (z v) (root v)) ≤ u^2-r^2+r^2*d := by
  have term v : -(b v*d) ≤ 2*dot (vsmul (b v) (root v)) (vsub (z v) (root v)) := by
    by_cases ha : v ∈ boundaryNodes
    · obtain ⟨hz,hr⟩ := hunit v ha
      have he : 2*dot (root v) (vsub (z v) (root v)) = -sqDist (z v) (root v) := by
        dsimp [sqNorm] at hz hr
        dsimp [dot,vsub,sqDist]
        nlinarith only [hz,hr]
      have hh := mul_le_mul_of_nonneg_left (hanchor v ha) (hb v)
      have eqn : 2*dot (vsmul (b v) (root v)) (vsub (z v) (root v)) =
          b v * (2*dot (root v) (vsub (z v) (root v))) := by
        dsimp [dot,vsmul]
        ring
      rw [eqn,he]
      linarith
    · simp [hsupport v ha,vsmul,dot]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _ => term v
  simp only [Finset.sum_neg_distrib,← Finset.sum_mul,← Finset.mul_sum,hbmass] at hsum
  have hexp := weightedEnergy_expansion rods w root z
  simp only [hforce,hroot] at hexp
  linarith

/-- A single bound on the complete displacement energy yields a strict cap
for all centers using the 28 checked simple paths. -/
theorem centers_inside_of_energy (root z : Fin 71 → Point) (w : Fin 113 → ℝ) {r d : ℝ}
    (hlo : radiusFloor ≤ r) (hhi : r ≤ upperRadius)
    (hd : d ≤ 800000*upperRadius*(upperRadius-r))
    (hE : weightedEnergy rods w (fun v => vsub (z v) (root v)) ≤
      upperRadius^2-r^2+r^2*d)
    (hw : ∀ e, (weightFloor e : ℝ) ≤ w e)
    (hroot : ∀ i : Fin 28, length (root (i.castLE (by decide))) ≤ 189/200)
    (hanchor : ∀ a ∈ boundaryNodes, length (vsub (z a) (root a)) ≤ Real.sqrt d)
    (i : Fin 28) : length (z (i.castLE (by decide))) < 24/25 := by
  let delta := fun v => vsub (z v) (root v)
  let c : Fin 71 := i.castLE (by decide)
  let E := weightedEnergy rods w delta
  obtain ⟨a,ha,hpath⟩ := center_path_payment delta w i hw
  change 2*length (vsub (delta c) (delta a)) ≤ 38000*E + 400/38000 at hpath
  have hE₀ : 0 ≤ E := weightedEnergy_nonneg rods w delta (fun e =>
    (show (0:ℝ) ≤ (weightFloor e : ℝ) by exact_mod_cast (route_bounds.1 e).le).trans (hw e))
  have ⟨hang,henergy⟩ := numerical_transport hlo hhi hd hE
  have he' : 400*E < (11/1000 : ℝ)^2 :=
    (Real.sqrt_lt (by positivity : 0 ≤ 400*E) (by norm_num)).1 henergy
  have triangle (x y : Point) : length x ≤ length (vsub x y) + length y := by
    simpa only [vsub,sub_zero] using length_vsub_triangle x y (0,0)
  have hdiff := triangle (delta c) (delta a)
  have hall := triangle (z c) (root c)
  have hanchor' : length (delta a) ≤ Real.sqrt d := hanchor a ha
  change length (z c) < 24/25
  change length (z c) ≤ length (delta c) + length (root c) at hall
  have hroot' : length (root c) ≤ 189/200 := hroot i
  linarith only [hdiff,hall,hanchor',hroot',hang,he',hpath]

end DiskCovering.N28.Lower.Candidate
