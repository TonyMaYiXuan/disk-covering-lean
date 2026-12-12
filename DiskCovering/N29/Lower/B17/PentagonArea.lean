module

public import DiskCovering.N29.Lower.B17.StarPatchExit

@[expose] public section

/-! A five-sided boundary with arbitrary physical coordinates. The rational
Gram identity below is completed after subtracting the fifth vertex, so
translations and degeneracies require no separate case. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.Pentagon
open Geometry.Basic (cross length)
open DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Geometry.Wheel.WheelTriangleGeometry DiskCovering.N29.Lower.B17.B17Unit22.StarPatch

theorem polygon_area (a b c d e : Point) :
    (cross a b+cross b c+cross c d+cross d e+cross e a)/2 ≤ (3441/10000:ℝ)*
      (sqDist a b+sqDist b c+sqDist c d+sqDist d e+sqDist e a) := by
  have id : (3441/10000:ℝ)*(sqDist a b+sqDist b c+sqDist c d+sqDist d e+sqDist e a) -
      (cross a b+cross b c+cross c d+cross d e+cross e a)/2 =
      (3441/5000)*((a.1-e.1)+(-1/2)*(b.1-e.1)+(-1250/3441)*(b.2-e.2))^2 +
      (3441/5000)*((a.2-e.2)+(1250/3441)*(b.1-e.1)+(-1/2)*(b.2-e.2))^2 +
      (29271443/68820000)*((b.1-e.1)+(-23680962/29271443)*(c.1-e.1)+(-17205000/29271443)*(c.2-e.2))^2 +
      (29271443/68820000)*((b.2-e.2)+(17205000/29271443)*(c.1-e.1)+(-23680962/29271443)*(c.2-e.2))^2 +
      (19236845121/73178607500)*((c.1-e.1)+(-29271443/22361924)*(d.1-e.1)+(-18294651875/19236845121)*(d.2-e.2))^2 +
      (19236845121/73178607500)*((c.2-e.2)+(18294651875/19236845121)*(d.1-e.1)+(-29271443/22361924)*(d.2-e.2))^2 +
      (3477811361/153894760968000)*((d.1-e.1))^2 +
      (3477811361/153894760968000)*((d.2-e.2))^2 := by
    dsimp only [cross,sqDist]
    ring
  apply sub_nonneg.mp
  rw [id]
  positivity

/-- Common original disk, paying the same squared link as the pentagon. -/
theorem side_area (a b c o : Point) (ha : sqDist a o≤1) (hb : sqDist b o≤1) (hc : sqDist c o≤1) :
    triangleArea a b c+(3441/10000:ℝ)*sqDist a b≤25009/10000 := by
  obtain ⟨x,y,_,_,link,ball,area⟩ := midpoint_cap a b c o 1 (by norm_num)
    (by simpa using ha) (by simpa using hb) (by simpa using hc)
  let t : ℝ := 12403/100000
  let k : ℝ := 1/(4*t)-4*(3441/10000)-t
  have s₁ := sq_nonneg (y-2*t*x)
  have s₂ := sq_nonneg (x-1/(2*k))
  norm_num [t,k] at s₁ s₂
  nlinarith only [link,ball,area,s₁,s₂]


def sideCost (h : Side) : ℚ := if h.apex.isSome then 25009/10000 else 4*(3441/10000)

private theorem side_bound {w : List Int} {p : Nat→Point} (D : Ring w p) (s : Side) (a b : Nat)
    (ok : s.fits w a b=true) : flux p (s.extra a b)+(3441/10000:ℝ)*sqDist (p a) (p b)≤(sideCost s:ℝ) := by
  obtain ⟨o,h⟩ := D.common s.face
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true ok
  have nearA := h a ha
  have nearB := h b hb
  cases e : s.apex with
  | none =>
    have l := same_ball (r:=1) (p:=p a) (q:=p b) (o:=o) (by simpa using nearA) (by simpa using nearB)
    simp [StarPatch.Side.extra,sideCost,e,flux]
    linarith only [l]
  | some c =>
    have pay := side_area (p b) (p a) (p c) o nearB nearA (h c (hc c (by simp [e])))
    have swap : sqDist (p b) (p a)=sqDist (p a) (p b) := by dsimp [sqDist]; ring
    rw [swap] at pay
    simp [StarPatch.Side.extra,sideCost,e,trig_flux]
    linarith only [pay,signedTriangleArea_le (p b) (p a) (p c)]

structure Patch where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  ab : Side
  bc : Side
  cd : Side
  de : Side
  ea : Side
  bare : List Nat
  core : List (Fin 39)
deriving DecidableEq, Inhabited

namespace Patch

def edges (h : Patch) := polygon [h.a,h.b,h.c,h.d,h.e] ++ h.ab.extra h.a h.b ++ h.bc.extra h.b h.c ++
  h.cd.extra h.c h.d ++ h.de.extra h.d h.e ++ h.ea.extra h.e h.a

def cost (h : Patch) := sideCost h.ab+sideCost h.bc+sideCost h.cd+sideCost h.de+sideCost h.ea

def valid (h : Patch) (w : List Int) : Bool :=
  let es := (paid h.bare).flatMap (fun j => triangleEdges (fs w j)) ++ h.core.flatMap (otherEdges w) ++ h.edges
  let r := rim++reverse es
  decide (r.Perm (reverse r) ∧ ordinaryShape w=true ∧
    (h.core.length:ℚ)*(129904/100000:ℚ)+h.cost+totalTariff h.bare<20*(31415/10000:ℚ) ∧
    h.ab.fits w h.a h.b=true ∧ h.bc.fits w h.b h.c=true ∧ h.cd.fits w h.c h.d=true ∧
    h.de.fits w h.d h.e=true ∧ h.ea.fits w h.e h.a=true)

theorem contradiction {w : List Int} {p : Nat→Point} (D : Ring w p) (h : Patch) (ok : h.valid w=true) : False := by
  obtain ⟨perm,shape,gap,ab,bc,cd,de,ea⟩ := of_decide_eq_true ok
  refine StarPatch.Packet.boundary_contradiction D h.bare h.core h.edges h.cost perm shape ?_ gap
  have l := polygon_area (p h.a) (p h.b) (p h.c) (p h.d) (p h.e)
  have area : flux p (polygon [h.a,h.b,h.c,h.d,h.e])=(cross (p h.a) (p h.b)+cross (p h.b) (p h.c)+
      cross (p h.c) (p h.d)+cross (p h.d) (p h.e)+cross (p h.e) (p h.a))/2 := by
    have pairs : polygon [h.a,h.b,h.c,h.d,h.e] =
        [(h.a,h.b),(h.b,h.c),(h.c,h.d),(h.d,h.e),(h.e,h.a)] := rfl
    rw [pairs]
    simp only [flux,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  simp only [edges,flux_append,area,cost,Rat.cast_add]
  linarith only [l,side_bound D _ _ _ ab,side_bound D _ _ _ bc,side_bound D _ _ _ cd,
    side_bound D _ _ _ de,side_bound D _ _ _ ea]

end Patch
end DiskCovering.N29.Lower.B17.B17Unit22.Pentagon
