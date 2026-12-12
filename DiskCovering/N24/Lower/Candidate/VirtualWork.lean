module

public import DiskCovering.N24.Lower.Candidate.WitnessBalance

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.VirtualWork
open Geometry.Basic (cross dot sqNorm vsmul vsub)
open Geometry.Rod (orient)
noncomputable section

/-- Directional derivative of the actual squared-norm radical-axis residual.
The last argument is the squared-radius velocity. -/
def pairDifferential (a b : Point) (t : ℝ) (u v : Point) (τ : ℝ) : ℝ :=
  let A := 1+sqNorm a-t
  let B := 1+sqNorm b-t
  let da := 2*dot a u-τ
  let db := 2*dot b v-τ
  2*A*da*sqNorm b + A^2*(2*dot b v) +
    2*B*db*sqNorm a + B^2*(2*dot a u) -
    2*((da*B+A*db)*dot a b + A*B*(dot u b+dot a v)) -
    8*cross a b*(cross u b+cross a v)

/-- Directional derivative of the cleared circumradius residual. -/
def triangleDifferential (a b c : Point) (t : ℝ) (u v w : Point) (τ : ℝ) : ℝ :=
  let ab := vsub a b
  let ac := vsub a c
  let bc := vsub b c
  let dab := 2*dot ab (vsub u v)
  let dac := 2*dot ac (vsub u w)
  let dbc := 2*dot bc (vsub v w)
  let d := orient a b c
  let dd := cross (vsub v u) (vsub c a) + cross (vsub b a) (vsub w u)
  dab*sqNorm ac*sqNorm bc + sqNorm ab*dac*sqNorm bc + sqNorm ab*sqNorm ac*dbc -
    4*τ*d^2-8*t*d*dd

private theorem radical_identities (a b : Point) (t : ℝ) (hd : cross a b ≠ 0) :
    let q := Upper.contactAnchor a b t
    1+sqNorm a-t = 2*dot q a ∧ 1+sqNorm b-t = 2*dot q b := by
  dsimp only
  constructor <;> dsimp [Upper.contactAnchor,dot] <;> field_simp [hd] <;> dsimp [cross,sqNorm] <;> ring

private theorem pair_spatial (a b q u v : Point) (t : ℝ)
    (ha : 1+sqNorm a-t = 2*dot q a) (hb : 1+sqNorm b-t = 2*dot q b)
    (hq : sqNorm q = 1) :
    pairDifferential a b t u v 0 =
      8*cross a b*(cross q b*dot (vsub a q) u - cross q a*dot (vsub b q) v) := by
  unfold pairDifferential
  dsimp only
  rw [ha,hb]
  dsimp [sqNorm,dot,cross,vsub] at *
  linear_combination
    8*(a.1*b.2-a.2*b.1)*(u.1*b.2-u.2*b.1+a.1*v.2-a.2*v.1)*hq

private theorem pair_time (a b q : Point) (t : ℝ)
    (ha : 1+sqNorm a-t = 2*dot q a) (hb : 1+sqNorm b-t = 2*dot q b) :
    pairDifferential a b t (0,0) (0,0) 1 = 4*cross a b*(cross q a-cross q b) := by
  unfold pairDifferential
  dsimp only
  rw [ha,hb]
  dsimp [sqNorm,dot,cross,vsub]
  ring

/-- The derivative of each physical pair's level is the weighted work of its
two rods. Both the root residual and the nonzero clamp denominator are used. -/
theorem pair_work (a b u v : Point) (t : ℝ) (hd : cross a b ≠ 0)
    (he : Upper.pairResidual a b t = 0)
    (hn : cross (Upper.contactAnchor a b t) a - cross (Upper.contactAnchor a b t) b ≠ 0) :
    let q := Upper.contactAnchor a b t
    let s := -cross q b/(cross q a-cross q b)
    pairDifferential a b t u v 0 +
      2*pairDifferential a b t (0,0) (0,0) 1*(s*dot (vsub a q) u+(1-s)*dot (vsub b q) v) = 0 := by
  let q := Upper.contactAnchor a b t
  obtain ⟨ha,hb⟩ := radical_identities a b t hd
  have hu := (Upper.anchor_incidences hd he).1
  dsimp only
  rw [pair_spatial a b q u v t ha hb hu,pair_time a b q t ha hb]
  change cross q a-cross q b ≠ 0 at hn
  change 8*cross a b*(cross q b*dot (vsub a q) u-cross q a*dot (vsub b q) v)+
    2*(4*cross a b*(cross q a-cross q b))*
    ((-cross q b/(cross q a-cross q b))*dot (vsub a q) u+
     (1-(-cross q b/(cross q a-cross q b)))*dot (vsub b q) v) = 0
  field_simp [hn]
  ring

/- Barycentric masses at the actual common point give the full first variation
of the cleared triangle residual, including its squared-radius partial. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem triangle_work (a b c u v w : Point) (t : ℝ) (hd : orient a b c ≠ 0)
    (he : Upper.triResidual a b c t = 0) :
    let q := Upper.faceWitness a b c
    let s := cross (vsub q a) (vsub c a)/orient a b c
    let h := cross (vsub b a) (vsub q a)/orient a b c
    triangleDifferential a b c t u v w 0 +
      2*triangleDifferential a b c t (0,0) (0,0) (0,0) 1*
        ((1-s-h)*dot (vsub a q) u + s*dot (vsub b q) v + h*dot (vsub c q) w) = 0 := by
  let B := vsub b a
  let C := vsub c a
  let Q : Point :=
    ((sqNorm B * C.2 - sqNorm C * B.2) / (2 * cross B C),
     (B.1 * sqNorm C - C.1 * sqNorm B) / (2 * cross B C))
  let q := Upper.faceWitness a b c
  have qOffset : vsub q a = Q := by
    apply Prod.ext <;> dsimp [q, Upper.faceWitness, vsub, Q, B, C, orient] <;> ring
  have reverse (x y : Point) : vsub x y = vsmul (-1) (vsub y x) := by
    apply Prod.ext <;> dsimp [vsub, vsmul] <;> ring
  have offset (x y : Point) : vsub x y = vsub (vsub x a) (vsub y a) := by
    apply Prod.ext <;> dsimp [vsub] <;> ring
  have ab : vsub a b = vsmul (-1) B := reverse a b
  have ac : vsub a c = vsmul (-1) C := reverse a c
  have bc : vsub b c = vsub B C := offset b c
  have aq : vsub a q = vsmul (-1) Q := (reverse a q).trans (congrArg (vsmul (-1)) qOffset)
  have bq : vsub b q = vsub B Q := (offset b q).trans (congrArg (vsub B) qOffset)
  have cq : vsub c q = vsub C Q := (offset c q).trans (congrArg (vsub C) qOffset)
  have ht := (triangle_exact hd he).1
  change sqNorm (vsub q a) = t at ht
  rw [qOffset] at ht
  change cross B C ≠ 0 at hd
  change triangleDifferential a b c t u v w 0 +
    2 * triangleDifferential a b c t (0, 0) (0, 0) (0, 0) 1 *
      ((1 - cross (vsub q a) C / cross B C - cross B (vsub q a) / cross B C) * dot (vsub a q) u +
       cross (vsub q a) C / cross B C * dot (vsub b q) v +
       cross B (vsub q a) / cross B C * dot (vsub c q) w) = 0
  rw [← ht, qOffset, aq, bq, cq]
  dsimp only [triangleDifferential, orient]
  rw [ab, ac, bc]
  have bOffset : vsub b a = B := rfl
  have cOffset : vsub c a = C := rfl
  rw [bOffset, cOffset]
  dsimp [Q, sqNorm, dot, vsub, vsmul, cross]
  norm_num only [sub_self, zero_mul, mul_zero, add_zero, zero_add, sub_zero, one_mul]
  dsimp [cross] at hd
  field_simp [hd]
  ring

end
end DiskCovering.N24.Lower.Candidate.VirtualWork
