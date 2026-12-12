module

public import DiskCovering.N26.Configuration

@[expose] public section

namespace DiskCovering.N26.Upper
open DiskCovering.N26.Root (reflectX reflectY antipode)
open Geometry.Basic (cross dot sqNorm vadd vsmul vsub)
noncomputable section

theorem dist_comm (p q : Point) : sqDist p q = sqDist q p := by unfold sqDist; ring

theorem translate_first (a b c : Point) :
    sqDist (vsub (vadd a b) c) a = sqDist b c := by dsimp [sqDist,vsub,vadd]; ring

theorem translate_second (a b c : Point) :
    sqDist (vsub (vadd a b) c) b = sqDist a c := by dsimp [sqDist,vsub,vadd]; ring

theorem axis_reflection (c q : Point) (hc : dot c c ≠ 0) :
    sqNorm (Root.axisReflection c q) = sqNorm q ∧
    sqDist (Root.axisReflection c q) c = sqDist q c := by
  let a := 2 * dot c q / dot c c
  have balance : a * dot c c = 2 * dot c q := div_mul_cancel₀ _ hc
  change sqNorm (vsub (vsmul a c) q) = sqNorm q ∧
    sqDist (vsub (vsmul a c) q) c = sqDist q c
  have norm_change :
      sqNorm (vsub (vsmul a c) q) - sqNorm q =
        a * (a * dot c c - 2 * dot c q) := by
    dsimp only [vsub, vsmul, dot, sqNorm]
    ring
  have dist_change :
      sqDist (vsub (vsmul a c) q) c - sqDist q c =
        (a - 2) * (a * dot c c - 2 * dot c q) := by
    dsimp only [vsub, vsmul, dot, sqDist]
    ring
  rw [balance, sub_self, mul_zero] at norm_change dist_change
  exact ⟨sub_eq_zero.mp norm_change, sub_eq_zero.mp dist_change⟩

theorem mid_lengths {u v r t : ℝ} (hgap : 0 ≤ t-(u-v)^2/4) :
    let p := Root.upperMid u v r t
    sqDist p (u,r) = t ∧ sqDist p (v,r) = t ∧
    sqDist (p.1,p.2-r) (u,0) = t ∧ sqDist (p.1,p.2-r) (v,0) = t := by
  have hh := Real.sq_sqrt hgap
  dsimp only [Root.upperMid,sqDist]
  constructor
  · nlinarith only [hh]
  constructor
  · nlinarith only [hh]
  constructor <;> nlinarith only [hh]

theorem axis_lengths {g r t : ℝ} (hgap : 0 ≤ t-g^2) :
    let p : Point := (0,r+Real.sqrt (t-g^2))
    sqDist p (g,r) = t ∧ sqDist (p.1,p.2-r) (g,0) = t ∧
    sqDist (p.1,p.2-r) (-g,0) = t := by
  have hh := Real.sq_sqrt hgap
  dsimp only [sqDist]
  constructor
  · nlinarith only [hh]
  constructor <;> nlinarith only [hh]

def lowerCenter (a b : Point) (t : ℝ) : Point :=
  let v := vsub b a
  let l := dot v v
  vsub (vsmul (1/2) (vadd a b)) (vsmul (Real.sqrt ((t-l/4)/l)) (-v.2,v.1))

theorem lower_center_lengths (a b : Point) (t : ℝ)
    (hL : 0 < dot (vsub b a) (vsub b a))
    (ht : 0 ≤ t - dot (vsub b a) (vsub b a)/4) :
    sqDist (lowerCenter a b t) a = t ∧ sqDist (lowerCenter a b t) b = t := by
  let v := vsub b a
  let L := dot v v
  let k := Real.sqrt ((t-L/4)/L)
  have hk : k^2 = (t-L/4)/L := Real.sq_sqrt (div_nonneg ht hL.le)
  have eq1 : sqDist (lowerCenter a b t) a = (1/4+k^2)*L := by
    change sqDist (vsub (vsmul (1/2) (vadd a b)) (vsmul k (-v.2,v.1))) a = _
    dsimp only [sqDist,vsub,vadd,vsmul,L,dot,v]
    ring
  have eq2 : sqDist (lowerCenter a b t) b = (1/4+k^2)*L := by
    change sqDist (vsub (vsmul (1/2) (vadd a b)) (vsmul k (-v.2,v.1))) b = _
    dsimp only [sqDist,vsub,vadd,vsmul,L,dot,v]
    ring
  have hLn : L ≠ 0 := ne_of_gt hL
  have e : (1/4+k^2)*L = t := by rw [hk]; field_simp [hLn] ; ring
  exact ⟨eq1.trans e,eq2.trans e⟩

theorem final_axis (q : Point) (t : ℝ) (hq : 0 ≤ t-q.1^2) :
    sqDist q (0,q.2-Real.sqrt (t-q.1^2)) = t := by
  dsimp [sqDist]
  nlinarith only [Real.sq_sqrt hq]

def circum (a b c : Point) : Point :=
  let u := vsub b a
  let v := vsub c a
  let D := 2*cross u v
  (a.1+(sqNorm u*v.2-sqNorm v*u.2)/D,a.2+(u.1*sqNorm v-v.1*sqNorm u)/D)

theorem circum_lengths (a b c : Point) (hD : cross (vsub b a) (vsub c a) ≠ 0) :
    sqDist (circum a b c) a = Root.circumSquared a b c ∧
    sqDist (circum a b c) b = Root.circumSquared a b c ∧
    sqDist (circum a b c) c = Root.circumSquared a b c := by
  dsimp [circum,Root.circumSquared,sqDist,sqNorm,cross,vsub] at hD ⊢
  constructor
  · field_simp [hD] ; ring
  constructor <;> field_simp [hD] <;> ring

theorem reflect_dist (p q : Point) :
    sqDist (reflectX p) (reflectX q) = sqDist p q ∧
    sqDist (reflectY p) (reflectY q) = sqDist p q ∧
    sqDist (antipode p) (antipode q) = sqDist p q := by
  dsimp [sqDist,reflectX,reflectY,antipode]
  constructor
  · ring
  constructor <;> ring

end
end DiskCovering.N26.Upper
