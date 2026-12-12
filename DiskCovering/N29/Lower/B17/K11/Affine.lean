module

public import DiskCovering.N29.Lower.B17.K11.Domains

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered
open Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators Classical

def mid (A : Bounds) : ℚ := (A.lo+A.hi)/2
def off (A : Bounds) := subBounds A (pointBounds (mid A))

/-- The six order-two monomials, using the source coefficient indices. -/
def quad {α : Type*} (add mul : α → α → α) (weighted : α → Fin 10 → α)
    (x y z : α) : α :=
  add (add (add (add (add (weighted (mul x x) 4) (weighted (mul y y) 5))
    (weighted (mul z z) 6)) (weighted (mul x y) 7)) (weighted (mul x z) 8))
    (weighted (mul y z) 9)

def curve {α : Type*} [CommRing α] (c : Fin 10 → α) (x y z : α) :=
  quad (·+·) (·*·) (fun t i => t*c i) x y z
def poly {α : Type*} [CommRing α] (c : Fin 10 → α) (x y z : α) :=
  c 0+x*c 1+y*c 2+z*c 3+curve c x y z
def gx {α : Type*} [CommRing α] (c : Fin 10 → α) (x y z : α) := c 1+2*x*c 4+y*c 7+z*c 8
def gy {α : Type*} [CommRing α] (c : Fin 10 → α) (x y z : α) := c 2+2*y*c 5+x*c 7+z*c 9
def gz {α : Type*} [CommRing α] (c : Fin 10 → α) (x y z : α) := c 3+2*z*c 6+x*c 8+y*c 9

theorem translate {α : Type*} [CommRing α] (c : Fin 10 → α) (x y z dx dy dz : α) :
    poly c (x+dx) (y+dy) (z+dz)=poly c x y z+
    dx*gx c x y z+dy*gy c x y z+dz*gz c x y z+curve c dx dy dz := by
  unfold poly curve gx gy gz quad
  ring

theorem original (b : Bool) (s v a : ℝ) :
    pot b s v a=poly (fun i => (coeff b i:ℝ))
      ((s-((B18.Classification.Eighteen.Chord.q-3:ℚ):ℝ))*(1/3:ℚ)) (v-((B18.Classification.Eighteen.Chord.q-1:ℚ):ℝ)) (a*(100/61:ℚ)) := by
  simp [pot,realFeatures,features,poly,curve,quad,Fin.sum_univ_succ,Vector.get]
  ring

structure Expansion where
  center : ℚ
  x : ℚ
  y : ℚ
  z : ℚ
  error : Bounds

def expand (b : Bool) (S V A : Bounds) : Expansion :=
  let c := coeff b
  let x := (mid S-(B18.Classification.Eighteen.Chord.q-3))*(1/3)
  let y := mid V-(B18.Classification.Eighteen.Chord.q-1)
  let z := mid A*(100/61)
  ⟨poly c x y z,gx c x y z*(1/3),gy c x y z,gz c x y z*(100/61),
    quad addBounds mulBounds (fun t i => scaleBounds t (c i))
      (scaleBounds (off S) (1/3)) (off V) (scaleBounds (off A) (100/61))⟩

theorem off_contains {A : Bounds} {a : ℝ} (h : Contains A a) :
    Contains (off A) (a-(mid A:ℝ)) := subBounds_contains h (pointBounds_contains _)

theorem expansion {b : Bool} {S V A : Bounds} {s v a : ℝ} (hs : Contains S s)
    (hv : Contains V v) (ha : Contains A a) :
    ∃ r : ℝ, Contains (expand b S V A).error r ∧
      pot b s v a=((expand b S V A).center:ℝ)+(s-(mid S:ℝ))*(expand b S V A).x+
        (v-(mid V:ℝ))*(expand b S V A).y+(a-(mid A:ℝ))*(expand b S V A).z+r := by
  let C (i : Fin 10) : ℝ := coeff b i
  let dx := (s-(mid S:ℝ))*((1/3:ℚ):ℝ)
  let dy := v-(mid V:ℝ)
  let dz := (a-(mid A:ℝ))*((100/61:ℚ):ℝ)
  refine ⟨curve C dx dy dz,?_,?_⟩
  · have x := scaleBounds_contains (off_contains hs) (1/3)
    have y := off_contains hv
    have z := scaleBounds_contains (off_contains ha) (100/61)
    unfold curve quad
    exact addBounds_contains (addBounds_contains (addBounds_contains (addBounds_contains (addBounds_contains
      (scaleBounds_contains (mulBounds_contains x x) _) (scaleBounds_contains (mulBounds_contains y y) _))
      (scaleBounds_contains (mulBounds_contains z z) _)) (scaleBounds_contains (mulBounds_contains x y) _))
      (scaleBounds_contains (mulBounds_contains x z) _)) (scaleBounds_contains (mulBounds_contains y z) _)
  · rw [original]
    dsimp only [expand,poly,curve,quad,gx,gy,gz,C,dx,dy,dz]
    push_cast
    ring

def linear5 (B : FaceBox) (h a b u v : ℚ) :=
  addBounds (addBounds (addBounds (addBounds (scaleBounds (off B.hold) h)
    (scaleBounds (off B.old) a)) (scaleBounds (off B.new) b)) (scaleBounds (off B.angleOld) u))
    (scaleBounds (off B.angleNew) v)

theorem linear5_sound {B : FaceBox} {t : Vars} (H : Inside B t) (h a b u v : ℚ) :
    Contains (linear5 B h a b u v) ((t.h-(mid B.hold:ℝ))*h+(t.a-(mid B.old:ℝ))*a+
      (t.b-(mid B.new:ℝ))*b+(t.u-(mid B.angleOld:ℝ))*u+(t.v-(mid B.angleNew:ℝ))*v) :=
  addBounds_contains (addBounds_contains (addBounds_contains (addBounds_contains
    (scaleBounds_contains (off_contains H.1) _) (scaleBounds_contains (off_contains H.2.1) _))
    (scaleBounds_contains (off_contains H.2.2.1) _)) (scaleBounds_contains (off_contains H.2.2.2.1) _))
    (scaleBounds_contains (off_contains H.2.2.2.2) _)

/-- Subtract the outgoing and incoming polynomials on the same five physical coordinates
before rounding the affine part. Both quadratic remainders use the exact source prices. -/
def range (k : Kind) (p q : Bool) (B : FaceBox) : Bounds :=
  if k=.shell then
    let l := expand p B.old B.hold B.angleOld
    let r := expand q B.new B.hold B.angleNew
    addBounds (addBounds (pointBounds (cost 1+r.center-l.center))
      (linear5 B (r.y-l.y) (-l.x) r.x (-l.z) r.z)) (subBounds r.error l.error)
  else
    let l := expand p B.hold B.old B.angleOld
    let r := expand p B.hold B.new B.angleNew
    addBounds (addBounds (pointBounds (cost (tag k)+r.center-l.center-adv*(mid B.angleNew-mid B.angleOld)))
      (linear5 B (r.x-l.x) (-l.y) r.y (adv-l.z) (r.z-adv))) (subBounds r.error l.error)

noncomputable def income (k : Kind) (p q : Bool) (t : Vars) : ℝ :=
  if k=.shell then (cost 1:ℝ)+pot q t.b t.h t.v-pot p t.a t.h t.u
  else (cost (tag k):ℝ)+pot p t.h t.b t.v-pot p t.h t.a t.u-(adv:ℝ)*(t.v-t.u)

theorem range_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} (H : Inside B t) :
    Contains (range k p q B) (income k p q t) := by
  obtain ⟨h,a,b,u,v⟩ := H
  by_cases kind : k=.shell
  · let L := expand p B.old B.hold B.angleOld
    let R := expand q B.new B.hold B.angleNew
    obtain ⟨rl,hl,el⟩ := expansion (b:=p) a h u
    obtain ⟨rr,hr,er⟩ := expansion (b:=q) b h v
    have lin := linear5_sound (B:=B) (t:=t) ⟨h,a,b,u,v⟩ (R.y-L.y) (-L.x) R.x (-L.z) R.z
    have box := addBounds_contains (addBounds_contains
      (pointBounds_contains (cost 1+R.center-L.center)) lin) (subBounds_contains hr hl)
    rw [range,ite_eq_left kind,income,ite_eq_left kind,er,el]
    convert box using 1; push_cast; dsimp only [R,L]; ring
  · let L := expand p B.hold B.old B.angleOld
    let R := expand p B.hold B.new B.angleNew
    obtain ⟨rl,hl,el⟩ := expansion (b:=p) h a u
    obtain ⟨rr,hr,er⟩ := expansion (b:=p) h b v
    have lin := linear5_sound (B:=B) (t:=t) ⟨h,a,b,u,v⟩ (R.x-L.x) (-L.y) R.y (adv-L.z) (R.z-adv)
    have box := addBounds_contains (addBounds_contains
      (pointBounds_contains (cost (tag k)+R.center-L.center-adv*(mid B.angleNew-mid B.angleOld))) lin)
      (subBounds_contains hr hl)
    rw [range,ite_eq_right kind,income,ite_eq_right kind,er,el]
    convert box using 1; push_cast; dsimp only [R,L]; ring

def room (k : Kind) (p q : Bool) (B : FaceBox) :=
  (range k p q B).lo+tol (tag k)-(if k=.shell then shellCap B.old else fixedCap B.old)

def check (k : Kind) (p q : Bool) (B : FaceBox) (depth : ℕ) : Bool :=
  if k=.shell then
    decide (∀ i : Fin 2,(angleRow B.old (R (i.castAdd 1))).check B.old (R (i.castAdd 1))=true) &&
      (if p then momentRun B.old (room k p q B) ⟨B.old.lo-eccentricity,2⟩ depth
       else decide (0≤room k p q B))
  else decide ((∀ i,(angleRow B.old (R i)).check B.old (R i)=true) ∧ 0≤room k p q B)

theorem sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ}
    (hit : Inside B t) (m : MarkDebit k p t l y) {depth : ℕ} (ok : check k p q B depth=true) :
    -(tol (tag k):ℝ)≤fee k p q t l y := by
  have incoming := (range_sound (k:=k) (p:=p) (q:=q) hit).1
  by_cases kind : k=.shell
  · subst k
    obtain ⟨rs,pr⟩ := Bool.and_eq_true_iff.mp ok
    have rows := of_decide_eq_true rs
    have each (i : Fin 2) := mul_le_mul_of_nonneg_left
      ((angleRow B.old (R (i.castAdd 1))).sound (rows i) hit.2.1)
      (show 0≤(w (i.castAdd 1):ℝ) by exact_mod_cast (price_checks.1 _).1)
    have fixed : shellPay t.a≤(shellCap B.old:ℝ) := by
      unfold shellPay shellCap bound;push_cast;exact add_le_add (each 0) (each 1)
    have pay : (if p then markPay t.a l y else 0)≤(room .shell p q B:ℝ) := by
      cases p with
      | false => simpa using (show 0≤(room .shell false q B:ℝ) by exact_mod_cast of_decide_eq_true pr)
      | true =>
        obtain ⟨a,b,c,d⟩ := m rfl rfl
        exact moment_sound depth pr hit.2.1
          ⟨by
            change ((B.old.lo-eccentricity:ℚ):ℝ)≤l
            rw [Rat.cast_sub]
            exact (sub_le_sub_right hit.2.1.1 _).trans a,
            by simpa using b⟩ c d
    simp only [income,ite_true] at incoming
    simp only [room,tag,ite_true,Rat.cast_sub,Rat.cast_add] at pay
    simp only [fee,ite_true,shellLocal,tag]
    linarith only [incoming,fixed,pay]
  · rw [check,ite_eq_right kind] at ok
    obtain ⟨rows,margin⟩ := of_decide_eq_true ok
    have pay := owner_bound hit.2.1 rows
    have bound : (0:ℝ)≤(room k p q B:ℝ) := by exact_mod_cast margin
    simp only [room,kind,ite_false,Rat.cast_sub,Rat.cast_add] at bound
    simp only [income,kind,ite_false] at incoming
    simp only [fee,kind,ite_false,ordinaryNet]
    linarith only [incoming,pay,bound]

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered
