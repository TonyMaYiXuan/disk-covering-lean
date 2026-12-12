module

public import DiskCovering.N29.Lower.B17.TwoTipExit

@[expose] public section

/-! Any selected subset of the sixteen original boundary faces can be
assigned to the interior calculation. Both prices use the same signed angle,
common Voronoi vertex and original switch (when the owners are successive). -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.StarPatch
open Geometry.Basic (length_nonneg length_sq sqNorm)
open DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Classification.B17Unit22.OrdinaryFoot Geometry.Wheel.WheelTriangleGeometry Geometry.Basic.SignedAngle

def active (bare : List Nat) (j : Nat) : Bool := decide (j ∉ bare)
def tariff (bare : List Nat) (j : Nat) : ℚ :=
  if j=1 then (if active bare j then 18/5 else 49/20)
  else if active bare j then 221/100 else 1

def ordinaryShape (w : List Int) := decide (∀ k : Fin 15, let j := k.val+2
  fs w j=[(fs w j).getD 0 0,j,(j+1)%17])

private theorem row {w : List Int} {p : Nat→Point} (D : Ring w p) (ok : ordinaryShape w=true)
    (bare : List Nat) (j : Nat) (hj : j∈1::ordinary) :
    -(tariff bare j:ℝ) ≤ edgeArea p j-10*angle p j-(if active bare j then rawArea p (fs w j) else 0) := by
  rcases List.mem_cons.mp hj with rfl | mem
  · obtain ⟨o,h⟩ := D.common 1
    change ∀ a ∈ [17,0,2],sqDist (p a) o≤1 at h
    have pa := D.radial 0
    have pb := D.radial 2
    have x := h 0 (by decide)
    have y := h 2 (by decide)
    have z := h 17 (by decide)
    have e : fs w 1=[17,0,2] := rfl
    cases s : active bare 1 with
    | true =>
      have b := jump_price (p 0) (p 2) (p 17) o pa.1 pb.1 pa.2 pb.2 x y z
      simpa [tariff,s,edgeArea,angle,chord,e,rawArea,cyclic_area (p 17) (p 0) (p 2)] using b
    | false =>
      have b := bare_jump (p 0) (p 2) (p 17) o pa.1 pb.1 pa.2 pb.2 x y z
      simpa [tariff,s,edgeArea,angle,chord] using b
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    have small := List.mem_range.mp hk
    let j := k+2
    let b := (j+1)%17
    let v := (fs w j).getD 0 0
    let i : Fin 17 := ⟨j,by dsimp [j]; omega⟩
    let i' : Fin 17 := ⟨b,Nat.mod_lt _ (by decide)⟩
    unfold ordinaryShape at ok
    have entries := of_decide_eq_true ok
    have vertices : fs w j=[v,j,b] := entries ⟨k,small⟩
    obtain ⟨o,h⟩ := D.common ⟨j,by dsimp [j]; omega⟩
    change ∀ a∈fs w j,sqDist (p a) o≤1 at h
    rw [vertices] at h
    obtain ⟨Z,z,hitA,hitB⟩ := D.switches i
    have norm (u : Fin 17) : sqNorm (p u.val)≤(q:ℝ)^2 := by
      rw [←length_sq]
      exact (sq_le_sq₀ (length_nonneg _) (by norm_num [q])).mpr (D.radial u).2
    obtain ⟨full,free⟩ := original_prices (p j) (p b) (p v) o Z z hitA hitB (norm i) (norm i')
      (h j (by simp)) (h b (by simp)) (h v (by simp))
    have j1 : j≠1 := by dsimp [j]; omega
    have pair : chord j=(j,b) := by simp [chord,j1,b]
    have area : rawArea p (fs w j)=triangleArea (p j) (p b) (p v) := by
      rw [vertices]
      exact cyclic_area _ _ _
    change -(tariff bare j:ℝ)≤edgeArea p j-10*angle p j-_
    cases e : active bare j with
    | false => simpa [tariff,j1,edgeArea,angle,pair,e] using free
    | true =>
      have area' : rawArea p (fs w (k + 2)) = triangleArea (p j) (p b) (p v) := area
      rw [ite_eq_left rfl, area']
      simpa [tariff,j1,edgeArea,angle,pair,e] using full

def paid (bare : List Nat) := (1::ordinary).filter (active bare)
def totalTariff (bare : List Nat) := ((1::ordinary).map (tariff bare)).sum

theorem exterior {w : List Int} {p : Nat→Point} (D : Ring w p) (ok : ordinaryShape w=true)
    (bare : List Nat) : 20*Real.pi-(totalTariff bare:ℝ) ≤
      flux p rim-((paid bare).map (fun j => rawArea p (fs w j))).sum := by
  have acc (xs : List Nat) (sub : ∀ j∈xs, j∈1::ordinary) :
      -((xs.map (tariff bare)).sum:ℝ) ≤ flux p (xs.map chord)-10*(xs.map (angle p)).sum-
        ((xs.filter (active bare)).map (fun j => rawArea p (fs w j))).sum := by
    induction xs with
    | nil => simp [flux]
    | cons a xs ih =>
      have head := row D ok bare a (sub a (by simp))
      have tail := ih (fun j h => sub j (by simp [h]))
      have fee : flux p ((a::xs).map chord)=edgeArea p a+flux p (xs.map chord) := rfl
      rw [fee]
      cases e : active bare a
      · simp only [e, Bool.false_eq_true, ite_false] at head
        simp only [List.map_cons, List.sum_cons, Rat.cast_add, List.filter_cons, e,
          Bool.false_eq_true, ite_false]
        linarith only [head, tail]
      · simp only [e, ite_true] at head
        simp only [List.map_cons, List.sum_cons, Rat.cast_add, List.filter_cons, e, ite_true]
        linarith only [head, tail]
  have h := acc (1::ordinary) (fun _ hi => hi)
  rw [closed_angles D] at h
  unfold totalTariff rim paid
  linarith only [h]

end DiskCovering.N29.Lower.B17.B17Unit22.StarPatch
