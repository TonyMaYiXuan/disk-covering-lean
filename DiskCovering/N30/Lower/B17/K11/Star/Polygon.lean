module

public import DiskCovering.N30.Lower.B17.K11.Star.Block000
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

namespace DiskCovering.N30.Lower.B17.K11.Star.ElevenLow
open Geometry.Basic (cross vsub)
open Energy.Graph.IntegerGram
open scoped BigOperators
noncomputable section

private theorem coords_x (v : Node→Point) (i : Node) : Energy.Graph.Physical.coords v (Fin.castAdd 9 i)=(v i).1 :=
  Fin.addCases_left i
private theorem coords_y (v : Node→Point) (i : Node) : Energy.Graph.Physical.coords v (Fin.natAdd 9 i)=(v i).2 :=
  Fin.addCases_right i

def charge (k : Key) (v : Node→Point) (e : Energy.Graph.Physical.Edge 9) : ℝ :=
  4*(coefficient k:ℝ)*sqDist (v e.1) (v e.2)-200000*cross (v e.1) (v e.2)

private theorem charged (k : Key) (v : Node→Point) (e : Energy.Graph.Physical.Edge 9) :
    value (edgeForm k e) (Energy.Graph.Physical.coords v)=charge k v e:=by
  simp only [edgeForm,Energy.Graph.Physical.rod,Energy.Graph.Physical.turn,value_append,value_scale,value_outer,linear,
    Energy.Graph.Physical.dx,Energy.Graph.Physical.dy,Energy.Graph.Physical.vx,Energy.Graph.Physical.vy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    coords_x,coords_y,charge,cross,sqDist]
  push_cast;ring

private theorem cycle_value (k : Key) (v : Node→Point) (es : List (Energy.Graph.Physical.Edge 9)) :
    value (es.flatMap (edgeForm k)) (Energy.Graph.Physical.coords v)=(es.map (charge k v)).sum:=by
  induction es with
  | nil=>simp [value]
  | cons e rest ih=>rw [List.flatMap_cons,value_append,charged,ih,List.map_cons,List.sum_cons]

private theorem anchored (v : Node→Point) (h : v 0=(0,0)) :
    value (Energy.Graph.Physical.diagonal (0,100000)) (Energy.Graph.Physical.coords v)=0:=by
  have hx : Energy.Graph.Physical.coords v (0 : Fin 18) = 0 := by
    change Energy.Graph.Physical.coords v (Fin.castAdd 9 (0 : Node)) = 0
    rw [coords_x, h]
  have hy : Energy.Graph.Physical.coords v (9 : Fin 18) = 0 := by
    change Energy.Graph.Physical.coords v (Fin.natAdd 9 (0 : Node)) = 0
    rw [coords_y, h]
  simp [Energy.Graph.Physical.diagonal, value_scale, value_append, value_outer, linear, Energy.Graph.Physical.vx, Energy.Graph.Physical.vy, hx, hy]

/-- The signed polygonal area uses the same consecutive edges as its energy.
Translation is removed once, before evaluating the checked Gram form. -/
theorem polygon (k : Key) (v : Fin (degree k)→Point) :
    (∑i,cross (v i) (v (finRotate _ i)))/2≤
      ((coefficient k:ℝ)/100000)*∑i,sqDist (v i) (v (finRotate _ i)):=by
  let o : Fin (degree k):=⟨0,by unfold degree;omega⟩
  let z (i : Node) : Point:=if h:i.val<degree k then vsub (v ⟨i.val,h⟩) (v o) else (0,0)
  have atSite (i : Fin (degree k)) : z (named (k:=k) i)=vsub (v i) (v o):=by
    simp only [z,named,dite_eq_left i.isLt]
  have z0 : z 0=(0,0):=by
    have e : named (k:=k) o=0:=Fin.ext rfl
    rw [←e,atSite];simp [vsub]
  obtain ⟨r,rk,valid⟩:=Block000.member k
  have paid:=Energy.Graph.IntegerGram.check_sound r.scaleSq (form r.key) r.columns valid (Energy.Graph.Physical.coords z)
  rw [rk,form,value_append,anchored z z0,add_zero,cycle_value,cycle,List.map_map,
    ←List.ofFn_eq_map,List.sum_ofFn] at paid
  let e (i : Fin (degree k)):=sqDist (v i) (v (finRotate _ i))
  let a (i : Fin (degree k)):=cross (v i) (v (finRotate _ i))
  let b (i : Fin (degree k)):=cross (v o) (v i)
  have term (i : Fin (degree k)) :
      charge k z (named (k:=k) i,named (k:=k) (finRotate _ i))=
      4*(coefficient k:ℝ)*e i-200000*(a i+b i-b (finRotate _ i)):=by
    simp only [charge,atSite,e,a,b,cross,sqDist,vsub];ring
  change 0≤∑i : Fin (degree k),charge k z (named (k:=k) i,named (k:=k) (finRotate _ i)) at paid
  simp only [term,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Equiv.sum_comp (finRotate _) b,add_sub_cancel_right] at paid
  change (∑i,a i)/2≤((coefficient k:ℝ)/100000)*∑i,e i
  linarith only [paid]

end
end DiskCovering.N30.Lower.B17.K11.Star.ElevenLow
