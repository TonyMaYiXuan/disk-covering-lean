module

public import DiskCovering.Geometry.Rod.MeshRegionCoverage

@[expose] public section

namespace DiskCovering.N24.Upper
open Geometry.Rod (orient)
open Geometry.Basic (InTriangle common_witness_covers cross disk_contains_barycentric dot sqDist_eq sqNorm sqNorm_nonneg vadd vsub)
open Geometry.Circle (CircularCap)
noncomputable section

/-- Cleared squared-circumradius residual for an actual three-center contact. -/
def triResidual (a b c : Point) (t : ℝ) : ℝ :=
  sqDist a b * sqDist a c * sqDist b c - 4*t*(orient a b c)^2

/-- Cleared norm residual for the intersection of the two radical axes. -/
def pairResidual (a b : Point) (t : ℝ) : ℝ :=
  let A := 1 + sqNorm a - t
  let B := 1 + sqNorm b - t
  A^2*sqNorm b + B^2*sqNorm a - 2*A*B*dot a b - 4*(cross a b)^2

def contactAnchor (a b : Point) (t : ℝ) : Point :=
  let A := 1 + sqNorm a - t
  let B := 1 + sqNorm b - t
  ((A*b.2-B*a.2)/(2*cross a b),(a.1*B-b.1*A)/(2*cross a b))

theorem anchor_incidences {a b : Point} {t : ℝ}
    (hd : cross a b ≠ 0) (he : pairResidual a b t = 0) :
    sqNorm (contactAnchor a b t) = 1 ∧
    sqDist (contactAnchor a b t) a = t ∧ sqDist (contactAnchor a b t) b = t := by
  let q := contactAnchor a b t
  have unit : sqNorm q = 1 := by
    have identity : (sqNorm q-1)*(2*cross a b)^2 = pairResidual a b t := by
      dsimp [q,contactAnchor,pairResidual,sqNorm,dot]
      field_simp [hd]
      dsimp [cross]
      ring
    rw [he] at identity
    have hn : (2*cross a b)^2 ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) hd)
    exact sub_eq_zero.mp ((mul_eq_zero.mp identity).resolve_right hn)
  have leftDot : 2*dot q a = 1+sqNorm a-t := by
    dsimp [q,contactAnchor,dot]
    field_simp [hd]
    dsimp [cross]
    ring
  have rightDot : 2*dot q b = 1+sqNorm b-t := by
    dsimp [q,contactAnchor,dot]
    field_simp [hd]
    dsimp [cross]
    ring
  refine ⟨unit, ?_, ?_⟩
  · change sqDist q a = t
    rw [sqDist_eq,unit]
    linarith
  · change sqDist q b = t
    rw [sqDist_eq,unit]
    linarith

def faceWitness (a b c : Point) : Point :=
  let u := vsub b a
  let v := vsub c a
  (a.1 + (sqNorm u*v.2-sqNorm v*u.2)/(2*orient a b c),
   a.2 + (u.1*sqNorm v-v.1*sqNorm u)/(2*orient a b c))

theorem face_witness_distances {a b c : Point} {t : ℝ}
    (hd : orient a b c ≠ 0) (he : triResidual a b c t ≤ 0) :
    sqDist (faceWitness a b c) a ≤ t ∧
    sqDist (faceWitness a b c) b ≤ t ∧ sqDist (faceWitness a b c) c ≤ t := by
  have positive : 0 < (2*orient a b c)^2 :=
    sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hd)
  have first : (sqDist (faceWitness a b c) a - t)*(2*orient a b c)^2 =
      triResidual a b c t := by
    dsimp [faceWitness,triResidual,sqDist,sqNorm,vsub]
    field_simp [hd]
    dsimp [orient,cross,vsub]
    ring
  have lim : sqDist (faceWitness a b c) a ≤ t := by
    by_contra! h
    exact (not_lt_of_ge (first.trans_le he)) (mul_pos (sub_pos.mpr h) positive)
  refine ⟨lim, ?_, ?_⟩
  all_goals
    apply le_trans (le_of_eq ?_) lim
    dsimp [faceWitness,sqDist,sqNorm,vsub]
    field_simp [hd]
    dsimp [orient,cross,vsub]
    ring

theorem center_triangle_covered {a b c x : Point} {r : ℝ}
    (hd : orient a b c ≠ 0) (he : triResidual a b c (r^2) ≤ 0)
    (hx : InTriangle a b c x) :
    sqDist x a ≤ r^2 ∨ sqDist x b ≤ r^2 ∨ sqDist x c ≤ r^2 := by
  obtain ⟨ha,hb,hc⟩ := face_witness_distances hd he
  obtain ⟨w,hw,hs,h1,h2⟩ := hx
  have hbound : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      sqDist (faceWitness a b c) (![a,b,c] i) ≤ r^2 := by
    intro i _
    fin_cases i <;> first | exact ha | exact hb | exact hc
  obtain ⟨i,_,hi⟩ := common_witness_covers Finset.univ w ![a,b,c]
    (faceWitness a b c) x r (fun i _ => hw i) hs h1 h2 hbound
  fin_cases i <;> simp_all

theorem owner_triangle_covered {a b c x : Point} {r : ℝ}
    (hb : sqDist b a ≤ r^2) (hc : sqDist c a ≤ r^2)
    (hx : InTriangle a b c x) : sqDist x a ≤ r^2 := by
  obtain ⟨w,hw,hs,h1,h2⟩ := hx
  apply disk_contains_barycentric w ![a,b,c] x a r hw hs h1 h2
  intro i
  fin_cases i
  · simpa [sqDist] using sq_nonneg r
  · exact hb
  · exact hc

/-- The exterior half-plane of the positively oriented unit chord is its cap. -/
theorem cap_of_right {a b x : Point} (ha : sqNorm a = 1) (hb : sqNorm b = 1)
    (hcross : 0 < cross a b) (hp : inUnitDisk x) (hs : orient a b x ≤ 0) :
    CircularCap a b x := by
  refine ⟨hp,?_⟩
  let n := vadd a b
  let v := vsub b a
  let z := vsub x a
  have horth : dot v n = 0 := by
    dsimp [v,n,vadd,vsub,dot]
    dsimp [sqNorm] at ha hb
    nlinarith only [ha,hb]
  have hperp : cross v n = -(2*cross a b) := by
    dsimp [v,n,vadd,vsub,cross]
    ring
  have id : cross v z*sqNorm n = cross v n*dot n z + dot v n*cross n z := by
    dsimp [cross,dot,sqNorm]
    ring
  rw [horth,hperp,zero_mul,add_zero] at id
  have lhs := mul_nonpos_of_nonpos_of_nonneg hs (sqNorm_nonneg n)
  change cross v z*sqNorm n ≤ 0 at lhs
  rw [id] at lhs
  have hn : 0 ≤ dot n z := by
    by_contra! neg
    exact (not_lt_of_ge lhs) (mul_pos_of_neg_of_neg (by linarith) neg)
  change dot n a ≤ dot n x
  dsimp [z,vsub,dot] at hn ⊢
  linarith

end
end DiskCovering.N24.Upper
