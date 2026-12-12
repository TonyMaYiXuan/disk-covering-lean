module

public import DiskCovering.N29.Lower.B17.K10.DeepFarExit
public import DiskCovering.N29.Lower.B17.K10.Product

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners shrink)
open Geometry.Basic (cross length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqDist_pos unitDisk_iff vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg sqDist_vsmul)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- Two sharp, joint squared-radius inequalities for the same ordered
deep pair. The nonnegative products in the proof factor both endpoint
inequalities of the convex curve z ↦ (AE)²/z. -/
theorem square_budget {x y : ℝ} (xp : 0≤x) (order : x≤y) (upper : y<(shellR:ℝ))
    (prod : (eccentricity:ℝ)<x → x*y≤1-(testR:ℝ)^2 ∧ x+y<2) :
    (shellR:ℝ)*x^2+(eccentricity:ℝ)*y^2≤2*(shellR:ℝ)*(eccentricity:ℝ) ∧
      x^2+y^2≤(shellR:ℝ)^2+(eccentricity:ℝ)^2 ∧ x+y<2 := by
  have yp := xp.trans order
  by_cases h : x≤(eccentricity:ℝ)
  · have xs := pow_le_pow_left₀ xp h 2
    have ys := pow_le_pow_left₀ yp upper.le 2
    norm_num [shellR,eccentricity,B18.Classification.Eighteen.Chord.q] at xs ys h upper ⊢
    exact ⟨by linarith only [xs,ys],by linarith only [xs,ys],by linarith only [h,upper]⟩
  have ex := lt_of_not_ge h
  obtain ⟨xy,add⟩ := prod ex
  have xs := pow_le_pow_left₀ (show 0≤(eccentricity:ℝ) by norm_num [eccentricity,B18.Classification.Eighteen.Chord.q]) ex.le 2
  have a := mul_le_mul_of_nonneg_left order xp
  have z : x^2≤1-(testR:ℝ)^2 := by nlinarith only [a,xy]
  have xxyy := pow_le_pow_left₀ (mul_nonneg xp yp) xy 2
  have factor := mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr xs)
  have zb : x^2≤(shellR:ℝ)^2 := z.trans (by norm_num [testR,shellR,B18.Classification.Eighteen.Chord.q])
  have second := mul_nonneg (sub_nonneg.mpr zb) (sub_nonneg.mpr xs)
  have xpositive : 0<x := (by norm_num [eccentricity,B18.Classification.Eighteen.Chord.q] : 0<(eccentricity:ℝ)).trans ex
  have zz : 0<x^2 := sq_pos_of_pos xpositive
  refine ⟨le_of_mul_le_mul_left ?_ zz,le_of_mul_le_mul_left ?_ zz,add⟩
  · norm_num [shellR,eccentricity,testR,B18.Classification.Eighteen.Chord.q] at factor xxyy ⊢
    nlinarith only [factor,xxyy]
  · norm_num [shellR,eccentricity,testR,B18.Classification.Eighteen.Chord.q] at second xxyy ⊢
    nlinarith only [second,xxyy]

/-- Either sign of the determinant is retained at any certified physical
upper bound for this same deep edge. -/
theorem hermitian {x y : Fin n} (L : CappedMinimum 29 n r d) (ne : x≠y) (pair : Pair d D.labels.1 x y)
    {b : ℝ} (bound : length (vsub (scaled d y) (scaled d x))≤b) :
    let det := cross (scaled d x) (scaled d y)
    let coeff := 2*(testR:ℝ)/b
    length (scaled d x)^2+coeff*det≤1-(testR:ℝ)^2 ∧ length (scaled d x)^2-coeff*det≤1-(testR:ℝ)^2 := by
  let dist := length (vsub (scaled d y) (scaled d x))
  let det := cross (scaled d x) (scaled d y)
  have dp : 0<dist := Real.sqrt_pos.mpr (sqDist_pos ((scaled_injective L).ne ne.symm))
  have rp : 0≤2*(testR:ℝ) := by norm_num [testR,B18.Classification.Eighteen.Chord.q]
  have cp : 0≤2*(testR:ℝ)/b := div_nonneg rp (dp.trans_le bound).le
  have shrink := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left rp dp bound) (abs_nonneg det)
  have pos := mul_le_mul_of_nonneg_left (le_abs_self det) cp
  have neg := mul_le_mul_of_nonneg_left (neg_le_abs det) cp
  have h : length (scaled d x)^2+2*(testR:ℝ)/dist*|det|≤1-(testR:ℝ)^2 := pair.2.1
  constructor <;> linarith only [shrink,pos,neg,h]

def ShellCircle (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) : Prop :=
  (∀ p : Point,length p=(B18.Classification.Eighteen.Chord.q:ℝ)-2 → ∃ i∈shell Q (positiveOwners d) D.labels.1,sqDist p (scaled d i)<1) ∧
  (∀ p : Point,length p=(B18.Classification.Eighteen.Chord.q:ℝ)-2 → ∀ i∉shell Q (positiveOwners d) D.labels.1,1<length (vsub p (scaled d i))) ∧
  Real.pi≤∑ i∈shell Q (positiveOwners d) D.labels.1,beta ((B18.Classification.Eighteen.Chord.q:ℝ)-2) (length (scaled d i))

/-- Only the ten actual shell disks meet every required circle point. We
can use strict unit distances because the original stability threshold
gives q times the actual covering radius strictly below one. -/
theorem shell_circle (L : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    {x y : Fin n} (full : Q=Finset.univ \ positiveOwners d) (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    (pair : Pair d D.labels.1 x y) (compact : length (scaled d y)<(shellR:ℝ)) : ShellCircle D Q := by
  let q : ℝ := B18.Classification.Eighteen.Chord.q
  let S := shell Q (positiveOwners d) D.labels.1
  have qp : 0<q := by norm_num [q,B18.Classification.Eighteen.Chord.q]
  have rp : 0<q-2 := by norm_num [q,B18.Classification.Eighteen.Chord.q]
  have hr := cover_radius_pos L.covering
  have qr : q*r<1 := (lt_div_iff₀ hr).mp (scaled_target hr cap)
  have separated (p : Point) (hp : length p=q-2) (i : Fin n) (miss : i∉S) : 1<length (vsub p (scaled d i)) := by
    have exterior := length_vsub_triangle (scaled d i) p (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (scaled d i) p,hp] at exterior
    by_cases own : i∈positiveOwners d
    · have high := mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.Classification.NineDisk.far hr.le i (W.positive_touch own)) qp.le
      rw [radial] at exterior
      change q*length (d i)≤_ at exterior
      nlinarith only [qr,high,exterior]
    have iq : i∈Q := full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,own⟩
    have tag : i∈({x,y}:Finset (Fin n)) := deep ▸ Finset.mem_sdiff.mpr ⟨iq,miss⟩
    have inner := length_vsub_triangle p (scaled d i) (0,0)
    rw [length_vsub_zero,length_vsub_zero,hp] at inner
    have small : length (scaled d i)<q-3 := by
      rcases Finset.mem_insert.mp tag with rfl|tail
      · simpa [q,shellR] using pair.1.trans_lt compact
      · rcases Finset.mem_singleton.mp tail with rfl;simpa [q,shellR] using compact
    linarith only [small,inner]
  have physical (p : Point) (hp : length p=q-2) : ∃ i∈S,sqDist p (scaled d i)<1 := by
    let u := vsmul (1/q) p
    have back : vsmul q u=p := by ext <;> dsimp [vsmul,u] <;> field_simp [qp.ne']
    have disk : inUnitDisk u := by
      apply (unitDisk_iff _).mpr
      have b : length u≤1 := by
        dsimp only [u]
        rw [length_vsmul_nonneg _ _ (one_div_nonneg.mpr qp.le),hp,one_div_mul_eq_div]
        exact (div_le_one qp).mpr (by linarith)
      simpa only [length_sq,one_pow] using pow_le_pow_left₀ (length_nonneg _) b 2
    obtain ⟨i,leg⟩ := L.covering.2 u disk
    have sq : sqDist p (scaled d i)≤(q*r)^2 := by
      rw [←back];change sqDist (vsmul q u) (vsmul q (d i))≤_
      rw [sqDist_vsmul,mul_pow];exact mul_le_mul_of_nonneg_left leg (sq_nonneg _)
    have rod := (length_le_radius_of_sqDist_le (mul_nonneg qp.le hr.le) sq).trans_lt qr
    refine ⟨i,?_,sq.trans_lt ?_⟩
    · by_contra miss
      exact (not_lt_of_ge (separated p hp i miss).le) rod
    · nlinarith only [mul_pos (sub_pos.mpr qr) (show 0<1+q*r by positivity)]
  refine ⟨physical,separated,?_⟩
  have width := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths (fun i : S => scaled d i.val) (q-2) 1 rp (fun i => by
    have h := far D L W cap rfl i.val (Finset.mem_union_left _ i.property)
    norm_num [shellR,B18.Classification.Eighteen.Chord.q] at h;linarith only [h]) (by
      intro p h
      have eq : length p=q-2 := by nlinarith only [length_sq p,h,length_nonneg p,rp]
      obtain ⟨i,mem,leg⟩ := physical p eq
      exact ⟨⟨i,mem⟩,by simpa using leg.le⟩)
  have scaledWidth := mul_le_mul_of_nonneg_right width Real.pi_pos.le
  simp only [Finset.sum_mul,one_mul] at scaledWidth
  change Real.pi ≤ ∑ i ∈ S, Geometry.Circle.CircleDiskCapacity.width (q-2) 1 (length (scaled d i))*Real.pi
  rw [←Finset.sum_coe_sort S (fun i => Geometry.Circle.CircleDiskCapacity.width (q-2) 1 (length (scaled d i))*Real.pi)]
  exact scaledWidth

def CompactGeometry (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x y : Fin n) : Prop :=
  let a := length (scaled d x)
  let b := length (scaled d y)
  let det := cross (scaled d x) (scaled d y)
  (shellR:ℝ)*a^2+(eccentricity:ℝ)*b^2≤2*(shellR:ℝ)*(eccentricity:ℝ) ∧
    a^2+b^2≤(shellR:ℝ)^2+(eccentricity:ℝ)^2 ∧ a+b<2 ∧
    a^2+(testR:ℝ)*det≤1-(testR:ℝ)^2 ∧ a^2-(testR:ℝ)*det≤1-(testR:ℝ)^2 ∧ ShellCircle D Q

theorem compact_geometry (L : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    {x y : Fin n} (ne : x≠y) (full : Q=Finset.univ \ positiveOwners d)
    (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y}) (pair : Pair d D.labels.1 x y)
    (adj : y∈neighbors D.labels.1 x) (compact : length (scaled d y)<(shellR:ℝ)) : CompactGeometry D Q x y := by
  obtain ⟨pay,trace,short⟩ := square_budget (length_nonneg _) pair.1 compact (product_of_original L W cap full deep pair)
  have edge : length (vsub (scaled d y) (scaled d x))≤2 := by rw [length_vsub_swap];exact edge_legs D L.covering cap adj
  have ⟨plus,minus⟩ := hermitian L ne pair edge
  have factor : 2*(testR:ℝ)/2=(testR:ℝ) := by ring
  change length (scaled d x)^2+(2*(testR:ℝ)/2)*cross (scaled d x) (scaled d y)≤_ at plus
  change length (scaled d x)^2-(2*(testR:ℝ)/2)*cross (scaled d x) (scaled d y)≤_ at minus
  rw [factor] at plus minus
  exact ⟨pay,trace,short,plus,minus,shell_circle L W cap full deep pair compact⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
