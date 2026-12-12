module

public import DiskCovering.N28.Root.Model
public import DiskCovering.N28.Upper.Trace
public import DiskCovering.Geometry.Circle.CircleIntersection
public import DiskCovering.Geometry.Rod.TriangleWitnessContainment
meta import DiskCovering.N28.Root.Model
meta import DiskCovering.N28.Upper.Trace
meta import DiskCovering.Geometry.Rod.TriangleWitnessContainment

@[expose] public section

namespace DiskCovering.N28.Upper
open Geometry.Circle (mirror mirror_involutive sqDist_mirror sqNorm_mirror)
open Geometry.Basic (cross dot sqNorm vadd vsub)
open Root Root.Expr
noncomputable section

@[simp] theorem eval_minus (x : Vector) (a b : Expr) :
    eval x (minus a b) = eval x a - eval x b := by simp [minus,sub_eq_add_neg]
@[simp] theorem eval_square (x : Vector) (a : Expr) :
    eval x (square a) = eval x a ^ 2 := by simp [square,pow_two]
@[simp] theorem eval_divide (x : Vector) (a b : Expr) :
    eval x (divide a b) = eval x a / eval x b := by simp [divide,eval,div_eq_mul_inv]
@[simp] theorem eval_normSq (x : Vector) (a : EPoint) :
    eval x (normSq a) = sqNorm (pointAt x a) := by simp [normSq,sqNorm,pointAt]
@[simp] theorem eval_distSq (x : Vector) (a b : EPoint) :
    eval x (normSq (subPoint a b)) = sqDist (pointAt x a) (pointAt x b) := by
  simp [subPoint,normSq,sqDist,pointAt]
@[simp] theorem eval_det (x : Vector) (a b : EPoint) :
    eval x (determinant a b) = cross (pointAt x a) (pointAt x b) := by
  simp [determinant,pointAt,cross]
@[simp] theorem eval_subPoint (x : Vector) (a b : EPoint) :
    pointAt x (subPoint a b) = vsub (pointAt x a) (pointAt x b) := by
  simp [pointAt,subPoint,vsub]

def witnessE : Contact → EPoint
  | .boundary i j => boundaryWitness (centerExpr i) (centerExpr j)
  | .interior i j k => Root.circumcenter (centerExpr i) (centerExpr j) (centerExpr k)
def members : Contact → List (Fin 28)
  | .boundary i j => [i,j]
  | .interior i j k => [i,j,k]
def firstOwner : Contact → Fin 28
  | .boundary i _ | .interior i _ _ => i
def isBoundary : Contact → Bool
  | .boundary _ _ => true
  | .interior _ _ _ => false

theorem level_distance (x : Vector) (c : Contact) :
    eval x (levelExpr c) = sqDist (pointAt x (witnessE c)) (centerAt x (firstOwner c)) := by
  cases c <;> exact eval_distSq _ _ _

def discr (a b : EPoint) : Expr :=
  minus (normSq (subPoint b a)) (square (prod (.lit (1/2)) (minus (normSq b) (normSq a))))
def areaExpr (a b c : EPoint) : Expr := determinant (subPoint b a) (subPoint c a)

def positive (e : Expr) : Bool :=
  match e.bounds inputBox with
  | some w => decide (0 < w.lo)
  | none => false

theorem positive_sound {e : Expr} {z : Vector} (hz : InBox z) (h : positive e = true) :
    0 < eval z e := by
  cases hb : e.bounds inputBox with
  | none => simp [positive,hb] at h
  | some w =>
    have hw : 0 < w.lo := of_decide_eq_true (by simpa only [positive,hb] using h)
    have hw' : (0 : ℝ) < (w.lo : ℝ) := by exact_mod_cast hw
    exact hw'.trans_le (bounds_sound hz _ hb).2.1

def domainCheck : Contact → Bool
  | .boundary i j => positive (discr (centerExpr i) (centerExpr j))
  | .interior i j k =>
    let e := areaExpr (centerExpr i) (centerExpr j) (centerExpr k)
    positive e || positive (negative e)
private theorem domains_checked : ∀ k : Fin 23, domainCheck (contact (representative k)) = true := by
  native_decide

/-- Equal distance on the bisector and membership of the positive radical
point on the unit circle. The sign of the perpendicular component is fixed. -/
theorem boundary_geometry (z : Vector) (a b : EPoint)
    (h : 0 < eval z (discr a b)) :
    sqNorm (pointAt z (boundaryWitness a b)) = 1 ∧
    sqDist (pointAt z (boundaryWitness a b)) (pointAt z a) =
      sqDist (pointAt z (boundaryWitness a b)) (pointAt z b) := by
  let A := pointAt z a
  let B := pointAt z b
  let dx := B.1 - A.1
  let dy := B.2 - A.2
  let D := dx^2 + dy^2
  let t := (sqNorm B - sqNorm A)/2
  let k := Real.sqrt ((D-t^2)/D^2)
  let W : Point := (dx*t/D + dy*k, dy*t/D - dx*k)
  have heq : pointAt z (boundaryWitness a b) = W := by
    simp [W,k,t,D,dx,dy,A,B,pointAt,boundaryWitness,subPoint,normSq,sqNorm,eval,div_eq_mul_inv]
    ring_nf
    trivial
  have hp : 0 < D - t^2 := by
    simpa [D,dx,dy,t,A,B,discr,pointAt,normSq,subPoint,sqNorm,eval,div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using h
  have hd : D ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg t])
  have hk : k^2 = (D-t^2)/D^2 := Real.sq_sqrt (div_nonneg hp.le (sq_nonneg _))
  rw [heq]
  constructor
  · calc
      sqNorm W = D * ((t/D)^2 + k^2) := by dsimp [W,sqNorm,D]; ring
      _ = 1 := by rw [hk]; field_simp [hd]; ring
  · have hdot : W.1*dx + W.2*dy = t := by
      calc
        _ = D*(t/D) := by dsimp [W,D]; ring
        _ = t := by field_simp [hd]
    change sqDist W A = sqDist W B
    dsimp [dx,dy,t,sqNorm] at hdot
    dsimp [sqDist]
    nlinarith only [hdot]

theorem circum_geometry (z : Vector) (a b c : EPoint)
    (h : eval z (areaExpr a b c) ≠ 0) :
    sqDist (pointAt z (Root.circumcenter a b c)) (pointAt z a) =
      sqDist (pointAt z (Root.circumcenter a b c)) (pointAt z b) ∧
    sqDist (pointAt z (Root.circumcenter a b c)) (pointAt z a) =
      sqDist (pointAt z (Root.circumcenter a b c)) (pointAt z c) := by
  let u := vsub (pointAt z b) (pointAt z a)
  let v := vsub (pointAt z c) (pointAt z a)
  let D := 2 * cross u v
  let w : Point := ((sqNorm u*v.2-sqNorm v*u.2)/D,(u.1*sqNorm v-v.1*sqNorm u)/D)
  have hd : cross u v ≠ 0 := by simpa [areaExpr,u,v] using h
  have hd' : D ≠ 0 := mul_ne_zero (by norm_num) hd
  have heq : pointAt z (Root.circumcenter a b c) = vadd (pointAt z a) w := by
    simp [pointAt,Root.circumcenter,subPoint,normSq,determinant,u,v,w,D,cross,vadd,vsub,sqNorm,eval]
  have hu : 2 * (w.1*u.1 + w.2*u.2) = sqNorm u := by
    dsimp only [w]
    field_simp [hd']
    dsimp only [D,cross]
    ring
  have hv : 2 * (w.1*v.1 + w.2*v.2) = sqNorm v := by
    dsimp only [w]
    field_simp [hd']
    dsimp only [D,cross]
    ring
  rw [heq]
  dsimp [u,v,vsub,sqNorm] at hu hv
  constructor <;> dsimp [sqDist,vadd] <;> nlinarith only [hu,hv]

theorem representative_facts {z : Vector} (hz : IsRoot z) (k : Fin 23) :
    let c := contact (representative k)
    (isBoundary c = true → sqNorm (pointAt z (witnessE c)) = 1) ∧
      ∀ j ∈ members c, sqDist (pointAt z (witnessE c)) (centerAt z j) = (z 28)^2 := by
  have hr := level_at_root hz k
  change eval z (levelExpr (contact (representative k))) = _ at hr
  rw [level_distance] at hr
  have hd := domains_checked k
  cases he : contact (representative k) with
  | boundary a b =>
    rw [he] at hd hr
    have hg := boundary_geometry z (centerExpr a) (centerExpr b) (positive_sound hz.1 hd)
    refine ⟨fun _ => hg.1, ?_⟩
    intro j hj
    rcases (by simpa [members] using hj : j = a ∨ j = b) with rfl | rfl
    · exact hr
    · exact hg.2.symm.trans hr
  | interior a b c =>
    rw [he] at hd hr
    have hh : eval z (areaExpr (centerExpr a) (centerExpr b) (centerExpr c)) ≠ 0 := by
      rcases Bool.or_eq_true_iff.mp hd with hp | hn
      · exact (positive_sound hz.1 hp).ne'
      · have hneg := positive_sound hz.1 hn
        have ht : eval z (areaExpr (centerExpr a) (centerExpr b) (centerExpr c)) < 0 := by
          simpa only [eval_negative,neg_pos] using hneg
        exact ht.ne
    have hg := circum_geometry z (centerExpr a) (centerExpr b) (centerExpr c) hh
    refine ⟨by simp [isBoundary], ?_⟩
    intro j hj
    rcases (by simpa [members] using hj : j = a ∨ j = b ∨ j = c) with rfl | rfl | rfl
    · exact hr
    · exact hg.1.symm.trans hr
    · exact hg.2.symm.trans hr

def mirrorE (p : EPoint) : EPoint := (p.1,negative p.2)
theorem mirrorE_eval (x : Vector) (p : EPoint) :
    pointAt x (mirrorE p) = mirror (pointAt x p) := by simp [pointAt,mirrorE,mirror]

theorem reflected_center (x : Vector) (i : Fin 28) :
    centerAt x (reflection i) = mirror (centerAt x i) := by
  fin_cases i <;> simp [centerAt,centerExpr,reflection,centerMap,coordinateExpr,pointAt,mirror,eval]

def contactWitness (i : Fin 43) : EPoint :=
  let k := representative (orbit i)
  if i = k then witnessE (contact k) else mirrorE (witnessE (contact k))
def preimage (i : Fin 43) (j : Fin 28) : Fin 28 :=
  if i = representative (orbit i) then j else reflection j

private theorem orbit_bindings : ∀ i : Fin 43,
    isBoundary (contact i) = isBoundary (contact (representative (orbit i))) ∧
    (∀ j : Fin 28, j ∈ members (contact i) →
      preimage i j ∈ members (contact (representative (orbit i)))) := by native_decide

theorem contact_unit {z : Vector} (hz : IsRoot z) (i : Fin 43) (h : isBoundary (contact i) = true) :
    sqNorm (pointAt z (contactWitness i)) = 1 := by
  have H := (representative_facts hz (orbit i)).1 ((orbit_bindings i).1.symm.trans h)
  by_cases hi : i = representative (orbit i)
  · simpa only [contactWitness,ite_eq_left hi] using H
  · simpa only [contactWitness,ite_eq_right hi,mirrorE_eval,sqNorm_mirror] using H

theorem contact_rod {z : Vector} (hz : IsRoot z) (i : Fin 43) (j : Fin 28)
    (h : j ∈ members (contact i)) :
    sqDist (pointAt z (contactWitness i)) (centerAt z j) = (z 28)^2 := by
  have H := (representative_facts hz (orbit i)).2 _ ((orbit_bindings i).2 j h)
  by_cases hi : i = representative (orbit i)
  · simpa only [contactWitness,preimage,ite_eq_left hi] using H
  · rw [contactWitness,ite_eq_right hi,mirrorE_eval]
    rw [preimage,ite_eq_right hi,reflected_center] at H
    calc
      _ = sqDist (mirror (pointAt z (witnessE (contact (representative (orbit i))))))
          (mirror (mirror (centerAt z j))) := by rw [mirror_involutive]
      _ = _ := (sqDist_mirror _ _).trans H

def nonzero (e : Expr) := positive e || positive (negative e)
theorem nonzero_sound {e : Expr} {x : Vector} (hx : InBox x) (h : nonzero e = true) :
    eval x e ≠ 0 := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact (positive_sound hx h).ne'
  · have H : eval x e < 0 := by simpa only [eval_negative,neg_pos] using positive_sound hx h
    exact H.ne

def addPoint (a b : EPoint) : EPoint := (plus a.1 b.1,plus a.2 b.2)
theorem pointAt_add (x : Vector) (a b : EPoint) :
    pointAt x (addPoint a b) = vadd (pointAt x a) (pointAt x b) := by
  simp [pointAt,addPoint,vadd]

/-- The nonparallel check distinguishes the direct plus branch from the other
intersection with the unit circle, for the actual reflected witness as well. -/
def directCheck (i : Fin 43) : Bool :=
  match contact i with
  | .boundary a b =>
    positive (discr (centerExpr a) (centerExpr b)) &&
    nonzero (determinant (subPoint (centerExpr b) (centerExpr a))
      (addPoint (witnessE (.boundary a b)) (contactWitness i)))
  | .interior a b c => nonzero (areaExpr (centerExpr a) (centerExpr b) (centerExpr c))

private theorem direct_checked : ∀ i : Fin 43, directCheck i = true := by native_decide

private theorem orthogonal_unique {P Q u v : Point} (hc : cross u v ≠ 0)
    (hu : dot (vsub P Q) u = 0) (hv : dot (vsub P Q) v = 0) : P = Q := by
  have hx : cross u v * (P.1-Q.1) = 0 := by
    calc
      _ = v.2 * dot (vsub P Q) u - u.2 * dot (vsub P Q) v := by dsimp [dot,vsub,cross]; ring
      _ = 0 := by rw [hu,hv]; ring
  have hy : cross u v * (P.2-Q.2) = 0 := by
    calc
      _ = u.1 * dot (vsub P Q) v - v.1 * dot (vsub P Q) u := by dsimp [dot,vsub,cross]; ring
      _ = 0 := by rw [hu,hv]; ring
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hc))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hc))

/-- The representative incidence and the direct analytic formula at any of
the 43 source contacts produce exactly the same point at an isolated root. -/
theorem direct_witness_eq {x : Vector} (hx : IsRoot x) (i : Fin 43) :
    pointAt x (witnessE (contact i)) = pointAt x (contactWitness i) := by
  have hd := direct_checked i
  cases he : contact i with
  | boundary a b =>
    simp only [directCheck,he,Bool.and_eq_true] at hd
    have hg := boundary_geometry x (centerExpr a) (centerExpr b) (positive_sound hx.1 hd.1)
    have ha := contact_rod hx i a (by simp [he,members])
    have hb := contact_rod hx i b (by simp [he,members])
    have hunit := contact_unit hx i (by simp [he,isBoundary])
    have hc := nonzero_sound hx.1 hd.2
    simp only [eval_det,eval_subPoint,pointAt_add] at hc
    apply orthogonal_unique hc
    · have h1 := hg.2
      change sqDist (pointAt x (witnessE (.boundary a b))) (centerAt x a) =
        sqDist (pointAt x (witnessE (.boundary a b))) (centerAt x b) at h1
      change dot (vsub (pointAt x (witnessE (.boundary a b))) (pointAt x (contactWitness i)))
        (vsub (centerAt x b) (centerAt x a)) = 0
      dsimp only [dot,vsub,sqDist] at h1 ha hb ⊢
      nlinarith only [h1,ha,hb]
    · have h1 := hg.1
      change sqNorm (pointAt x (witnessE (.boundary a b))) = 1 at h1
      dsimp only [dot,vsub,vadd,sqNorm] at h1 hunit ⊢
      nlinarith only [h1,hunit]
  | interior a b c =>
    simp only [directCheck,he] at hd
    have hc := nonzero_sound hx.1 hd
    have hg := circum_geometry x (centerExpr a) (centerExpr b) (centerExpr c) hc
    have ha := contact_rod hx i a (by simp [he,members])
    have hb := contact_rod hx i b (by simp [he,members])
    have hcc := contact_rod hx i c (by simp [he,members])
    apply Geometry.Rod.TriangleWitnessContainment.gap_injective
      (v := centerAt x a) (a := centerAt x b) (b := centerAt x c)
    · simpa only [areaExpr,eval_det,eval_subPoint,centerAt] using hc
    · unfold Geometry.Rod.TriangleWitnessContainment.gap
      rw [ha, hb]
      simp only [witnessE, centerAt, ← hg.1, sub_self]
    · unfold Geometry.Rod.TriangleWitnessContainment.gap
      rw [ha, hcc]
      simp only [witnessE, centerAt, ← hg.2, sub_self]

theorem direct_contact_rod {x : Vector} (hx : IsRoot x) (i : Fin 43) (j : Fin 28)
    (hj : j ∈ members (contact i)) :
    sqDist (pointAt x (witnessE (contact i))) (centerAt x j) = (x 28)^2 := by
  rw [direct_witness_eq hx i]
  exact contact_rod hx i j hj

end
end DiskCovering.N28.Upper
