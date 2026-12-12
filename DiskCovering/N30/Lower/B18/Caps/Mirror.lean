module

public import DiskCovering.N30.Lower.B18.Caps.RodPrice
public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusMotion
meta import DiskCovering.N30.Lower.B18.Caps.RodPrice
meta import DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusMotion

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror
open Root (radius)
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B17.Whole.Nine.NineAnnulus.Prices
open scoped BigOperators

/-- On a reflected owner cycle j ↦ -j, switch j lies between -j and -j-1.
A central face witness keeps its face slot because all three entries in that
same slot are reflected together. -/
def vertex (v : Nat) :=
  if v<18 then 17-v else if v<36 then 18+(18-(v-18)%18)%18
  else if v<46 then 36+(10-(v-36)%10)%10 else v

def faces (fs : List (List Nat)) := fs.map (List.map vertex)
def pins := (List.range 18).flatMap (fun j=>[(j,K9.Shell.B18Actual.NineSource.own j),(j,K9.Shell.B18Actual.NineSource.own (j+1))])

private theorem pin_legs (e : Nat × Nat) (he : e∈pins) : (vertex e.1,vertex e.2)∈pins := by
  have checked : pins.all (fun t=>decide ((vertex t.1,vertex t.2)∈pins))=true:=by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp checked e he)

theorem wire {fs : List (List Nat)} (e : Nat × Nat) (h : e∈K9.Shell.B18Actual.NineSource.wireRows fs) :
    (vertex e.1,vertex e.2)∈K9.Shell.B18Actual.NineSource.wireRows (faces fs) := by
  rcases List.mem_append.mp h with outer|inside
  · exact List.mem_append_left _ (pin_legs _ outer)
  · obtain ⟨j,hj,he⟩:=List.mem_flatMap.mp inside
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨j,by simpa [faces] using hj,?_⟩
    have lt:=List.mem_range.mp hj
    have actual : ((faces fs)[j]?).getD []=((fs[j]?).getD []).map vertex:=by
      simp [faces,List.getElem?_eq_getElem lt,List.getElem?_map]
    rw [actual]
    apply List.mem_map.mpr
    refine ⟨vertex v,List.mem_map_of_mem hv,?_⟩
    simp [vertex,show ¬48+j<18 by omega,show ¬48+j<36 by omega,show ¬48+j<46 by omega]

private theorem pin_reverse : ∀i : Fin 18,vertex i.val=(shift (17:Fin 18) true i).val:=by native_decide

noncomputable section
variable {n : ℕ} {V : RadialStrictVoronoiCover n radius} {hB : V.B=18} {fs : List (List Nat)}

def measurements (T : K9.Shell.B18Actual.NineSource.Table V hB (faces fs)) : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.Measurements V.rho fs where
  point i:=B17.Whole.Nine.NineAnnulus.Prices.mirror true (T.point (vertex i))
  wires e h:=by
    rw [B17.Whole.Nine.NineAnnulus.Prices.mirror_dist]
    exact T.wire_bound (vertex e.1,vertex e.2) (wire e h)
  unit i:=by
    rw [pin_reverse,T.pin_point]
    have raw:=V.boundary.switch_unit (T.pinIndex (shift 17 true i))
    dsimp [B17.Whole.Nine.NineAnnulus.Prices.mirror,sqNorm] at raw ⊢
    nlinarith only [raw]
  area:=by
    have hcirc : (∑i : Fin 18,cross (B17.Whole.Nine.NineAnnulus.Prices.mirror true (T.point (vertex i.val)))
        (B17.Whole.Nine.NineAnnulus.Prices.mirror true (T.point (vertex (i+1).val))))=
        ∑i : Fin 18,cross (T.point i.val) (T.point (i+1).val):=by
      simp_rw [pin_reverse]
      exact circulation (17:Fin 18) true (fun j=>T.point j.val)
    exact (K10.B18Actual.TenFaceMap.floor T).trans_eq (congrArg (fun u : ℝ=>(1/2)*u) hcirc.symm)

end
end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror
