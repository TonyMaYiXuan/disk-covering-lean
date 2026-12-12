module

public import DiskCovering.N29.Lower.B17.StarOuter

@[expose] public section

/-! Each quadrilateral is supported on four actual pairs of sites. An
optional third site and original face index charge the opposite triangle
and the squared link in one application of the common-disk bound. The
oriented boundary identity is checked independently on the original word. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.StarPatch
open Geometry.Basic (cross length)
open DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Geometry.Wheel.WheelTriangleGeometry

structure Side where
  face : Fin 39
  apex : Option Nat
deriving DecidableEq, Inhabited

namespace Side

def extra (s : Side) (a b : Nat) : List Edge :=
  match s.apex with
  | none => []
  | some c => polygon [b,a,c]

def cost (s : Side) : ℚ := if s.apex.isSome then 200/93 else 1

def fits (s : Side) (w : List Int) (a b : Nat) : Bool :=
  let f := fs w s.face.val
  decide (a∈f ∧ b∈f ∧ ∀ c∈s.apex.toList, c∈f)

theorem bound {w : List Int} {p : Nat→Point} (D : Ring w p) (s : Side) (a b : Nat)
    (ok : s.fits w a b=true) : flux p (s.extra a b)+sqDist (p a) (p b)/4 ≤ (s.cost:ℝ) := by
  obtain ⟨o,h⟩ := D.common s.face
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true ok
  have nearA := h a ha
  have nearB := h b hb
  cases e : s.apex with
  | none =>
    have l := same_ball (r:=1) (p:=p a) (q:=p b) (o:=o) (by simpa using nearA) (by simpa using nearB)
    simp [extra,cost,e,flux]
    linarith only [l]
  | some c =>
    have nearC := h c (hc c (by simp [e]))
    have pay := area_with_link (p b) (p a) (p c) o 1 (by norm_num)
      (by simpa using nearB) (by simpa using nearA) (by simpa using nearC)
    have swap : sqDist (p b) (p a)=sqDist (p a) (p b) := by dsimp [sqDist]; ring
    rw [swap] at pay
    simp [extra,cost,e,trig_flux]
    linarith only [pay,signedTriangleArea_le (p b) (p a) (p c)]

end Side

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  ab : Side
  bc : Side
  cd : Side
  da : Side
deriving DecidableEq, Inhabited

namespace Quad

def edges (Q : Quad) := polygon [Q.a,Q.b,Q.c,Q.d] ++ Q.ab.extra Q.a Q.b ++ Q.bc.extra Q.b Q.c ++
    Q.cd.extra Q.c Q.d ++ Q.da.extra Q.d Q.a

def cost (Q : Quad) := Q.ab.cost+Q.bc.cost+Q.cd.cost+Q.da.cost

def fits (Q : Quad) (w : List Int) := decide (Q.ab.fits w Q.a Q.b=true ∧ Q.bc.fits w Q.b Q.c=true ∧
    Q.cd.fits w Q.c Q.d=true ∧ Q.da.fits w Q.d Q.a=true)

theorem bound {w : List Int} {p : Nat→Point} (D : Ring w p) (Q : Quad) (ok : Q.fits w=true) :
    flux p Q.edges≤(Q.cost:ℝ) := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true ok
  have lim := (le_abs_self _).trans (link_bound (p Q.a) (p Q.a) (p Q.b) (p Q.c) (p Q.d))
  rw [←star_flux p Q.a Q.b Q.c Q.d Q.a] at lim
  simp only [edges,flux_append,cost,Rat.cast_add]
  linarith only [lim,Q.ab.bound D Q.a Q.b a,Q.bc.bound D Q.b Q.c b,
    Q.cd.bound D Q.c Q.d c,Q.da.bound D Q.d Q.a d]

end Quad

structure Packet where
  quads : List Quad
  bare : List Nat
  core : List (Fin 39)
deriving DecidableEq, Inhabited

namespace Packet

def body (P : Packet) (w : List Int) :=
  (paid P.bare).flatMap (fun j => triangleEdges (fs w j)) ++ P.core.flatMap (otherEdges w) ++ P.quads.flatMap DiskCovering.N29.Lower.B17.B17Unit22.StarPatch.Quad.edges

def cost (P : Packet) : ℚ := P.core.length*(129904/100000:ℚ)+(P.quads.map DiskCovering.N29.Lower.B17.B17Unit22.StarPatch.Quad.cost).sum

def valid (P : Packet) (w : List Int) : Bool :=
  let darts := rim++reverse (P.body w)
  decide (darts.Perm (reverse darts) ∧ (∀ Q∈P.quads,Q.fits w=true) ∧ ordinaryShape w=true ∧
    P.cost+totalTariff P.bare<20*(31415/10000:ℚ))

private theorem sum_bound {α : Type} (xs : List α) (f g : α→ℝ) (h : ∀ x∈xs, f x≤g x) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simpa only [List.map_cons,List.sum_cons] using add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- A priced interior chain sharing the very same exterior polygon. -/
theorem boundary_contradiction {w : List Int} {p : Nat→Point} (D : Ring w p)
    (bare : List Nat) (sites : List (Fin 39)) (inside : List Edge) (price : ℚ)
    (perm : let r := rim++reverse ((paid bare).flatMap (fun j => triangleEdges (fs w j)) ++
      sites.flatMap (otherEdges w) ++ inside); r.Perm (reverse r))
    (shape : ordinaryShape w=true) (budget : flux p inside≤(price:ℝ))
    (gap : (sites.length:ℚ)*(129904/100000:ℚ)+price+totalTariff bare<20*(31415/10000:ℚ)) : False := by
  let es := (paid bare).flatMap (fun j => triangleEdges (fs w j)) ++ sites.flatMap (otherEdges w) ++ inside
  let darts := rim++reverse es
  have equal : flux p darts=flux p (reverse darts) := by
    unfold flux
    exact (perm.map (fun e : Edge => cross (p e.1) (p e.2) / 2)).sum_eq
  rw [reversed] at equal
  change flux p (rim++reverse es)= -flux p (rim++reverse es) at equal
  rw [flux_append,reversed] at equal
  have eqn : flux p rim=flux p es := by linarith only [equal]
  have outer := exterior D shape bare
  have outerCap := sum_bound (paid bare) (fun j => flux p (triangleEdges (fs w j))) (fun j => rawArea p (fs w j))
    (fun j _ => (le_abs_self _).trans_eq (triangle_abs _ _))
  have coreCap (j : Fin 39) : flux p (otherEdges w j)≤(129904/100000:ℝ) := by
    obtain ⟨o,h⟩ := D.common j
    have l := raw_bound p (fs w j.val) o 1 (by norm_num) (fun a ha => by simpa using h a ha)
    have l' : rawArea p (fs w j.val) ≤ (129904/100000:ℝ) := by linarith only [l]
    dsimp only [otherEdges]
    split
    · rw [reversed]
      exact ((neg_le_abs _).trans_eq (triangle_abs _ _)).trans l'
    · exact ((le_abs_self _).trans_eq (triangle_abs _ _)).trans l'
  have core := sum_bound sites (fun j => flux p (otherEdges w j)) (fun _ => (129904/100000:ℝ)) (fun j _ => coreCap j)
  have constant (xs : List (Fin 39)) : (xs.map (fun _ => (129904/100000:ℝ))).sum=xs.length*(129904/100000:ℝ) := by
    induction xs with
    | nil => simp
    | cons a xs _ => simp [add_mul, add_comm]
  rw [constant] at core
  have strict : (sites.length:ℝ)*(129904/100000:ℝ)+(price:ℝ)+(totalTariff bare:ℝ)<20*(31415/10000:ℝ) := by
    have b : (((sites.length : ℚ) * (129904/100000) + price + totalTariff bare : ℚ) : ℝ) <
        ((20 * (31415/10000) : ℚ) : ℝ) := Rat.cast_lt.mpr gap
    push_cast at b
    exact b
  simp only [es,flux_append,flat_flux] at eqn
  linarith only [eqn,core,budget,outerCap,outer,strict,Real.pi_gt_d4]

theorem contradiction {w : List Int} {p : Nat→Point} (D : Ring w p) (P : Packet) (ok : P.valid w=true) : False := by
  obtain ⟨perm,quads,shape,gap⟩ := of_decide_eq_true ok
  refine boundary_contradiction D P.bare P.core (P.quads.flatMap DiskCovering.N29.Lower.B17.B17Unit22.StarPatch.Quad.edges) (P.quads.map DiskCovering.N29.Lower.B17.B17Unit22.StarPatch.Quad.cost).sum perm shape ?_ gap
  have quad := sum_bound P.quads (fun Q => flux p Q.edges) (fun Q => (Q.cost:ℝ)) (fun Q h => Q.bound D (quads Q h))
  have qsum (xs : List Quad) : ((xs.map DiskCovering.N29.Lower.B17.B17Unit22.StarPatch.Quad.cost).sum:ℝ)=(xs.map (fun Q => (Q.cost:ℝ))).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih]
  rw [flat_flux,qsum]
  exact quad


end Packet
end DiskCovering.N29.Lower.B17.B17Unit22.StarPatch
