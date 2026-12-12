module

public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Simplex
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Simplex
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
open Geometry.UnitDiskVoronoi

def unit : ℤ := 1000000
def turnQ (i : Fin 16) : ℚ := (i.val:ℚ)/16
def slotAxis (i : Fin 16) (b : Bool) : Fin 16 := ⟨(i.val+(if b then 3 else 13))%16,Nat.mod_lt _ (by decide)⟩
def slotDiff (i j : Fin 16) : Fin 16 := ⟨(i.val+31-j.val)%16,Nat.mod_lt _ (by decide)⟩
def argument (d : Fin 16) (b : Bool) : ℚ := (3/400)*((d.val:ℚ)-15/2)-offset b
def unitX : Fin 16→ℤ := (fun _vidx : Fin 16 => (#[1000000, 923880, 707107, 382683, 0, -382683, -707107, -923880, -1000000, -923880, -707107, -382683, 0, 382683, 707107, 923880]).getD _vidx.val 0)
def unitY : Fin 16→ℤ := (fun _vidx : Fin 16 => (#[0, 382683, 707107, 923880, 1000000, 923880, 707107, 382683, 0, -382683, -707107, -923880, -1000000, -923880, -707107, -382683]).getD _vidx.val 0)
def highCos : Fin 16→ℤ := (fun _vidx : Fin 16 => (#[39258, 86285, 133120, 179659, 225800, 271439, 316475, 360809, 404342, 446977, 488620, 529178, 568560, 606681, 643454, 678799]).getD _vidx.val 0)
def lowCos : Fin 16→ℤ := (fun _vidx : Fin 16 => (#[678799, 643454, 606681, 568560, 529178, 488620, 446977, 404342, 360809, 316475, 271439, 225800, 179659, 133120, 86285, 39258]).getD _vidx.val 0)

def cosine (d : Fin 16) (b : Bool) : ℤ := if b then highCos d else lowCos d

private theorem axes_grid : ∀ i : Fin 16,
    Exact.Interval.RationalTrig.checkCosTurn (turnQ i) (((unitX i:ℚ)-1)/1000000) (((unitX i:ℚ)+1)/1000000)=true ∧
    Exact.Interval.RationalTrig.checkSinTurn (turnQ i) (((unitY i:ℚ)-1)/1000000) (((unitY i:ℚ)+1)/1000000)=true := by native_decide

private theorem canonical_columns : ∀ d : Fin 16,
    Exact.Interval.RationalTrig.checkCosTurn |argument d true| ((cosine d true:ℚ)/1000000) 2=true := by native_decide

private theorem columns_grid (d : Fin 16) (b : Bool) :
    Exact.Interval.RationalTrig.checkCosTurn |argument d b| ((cosine d b:ℚ)/1000000) 2=true := by
  cases b
  · have reflected : ∀ k : Fin 16,argument k false= -(argument (Fin.rev k) true) ∧
        cosine k false=cosine (Fin.rev k) true:=by decide +kernel
    rw [(reflected d).1,abs_neg,(reflected d).2]
    exact canonical_columns _
  · exact canonical_columns d

theorem axis_eq (i : Fin 16) (b : Bool) : axis i b=boundaryPoint (turnQ (slotAxis i b):ℝ) := by
  have val : ∀ i : Fin 16,∀ b : Bool,(turnQ i+offset b=turnQ (slotAxis i b)) ∨
    (turnQ i+offset b+1=turnQ (slotAxis i b)) ∨ (turnQ i+offset b=turnQ (slotAxis i b)+1):=by decide +kernel
  have T : (turnQ i:ℝ)=baseTurn i:=by norm_num [turnQ,baseTurn]
  rcases val i b with a|a|a
  · have eq : (turnQ i:ℝ)+(offset b:ℝ)=(turnQ (slotAxis i b):ℝ):=by exact_mod_cast a
    rw [axis,←T,eq]
  · have eq : (turnQ i:ℝ)+(offset b:ℝ)+1=(turnQ (slotAxis i b):ℝ):=by exact_mod_cast a
    rw [axis,←T,←eq,boundaryPoint_period_one]
  · have eq : (turnQ i:ℝ)+(offset b:ℝ)=(turnQ (slotAxis i b):ℝ)+1:=by exact_mod_cast a
    rw [axis,←T,eq,boundaryPoint_period_one]

theorem axes_error (i : Fin 16) (b : Bool) :
    |1000000*(axis i b).1-(unitX (slotAxis i b):ℝ)|≤1 ∧
    |1000000*(axis i b).2-(unitY (slotAxis i b):ℝ)|≤1 := by
  let k:=slotAxis i b
  have c:=Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ (axes_grid k).1
  have s:=Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ (axes_grid k).2
  push_cast at c s
  rw [axis_eq]
  change |1000000*Real.cos (2*Real.pi*(turnQ k:ℝ))-(unitX k:ℝ)|≤1 ∧
    |1000000*Real.sin (2*Real.pi*(turnQ k:ℝ))-(unitY k:ℝ)|≤1
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [c.1,c.2,s.1,s.2]

theorem column_lower (i j : Fin 16) (b : Bool) :
    (cosine (slotDiff i j) b:ℝ)≤1000000*Real.cos (2*Real.pi*((drift i j:ℝ)-(offset b:ℝ))) := by
  let q:=argument (slotDiff i j) b
  have eq : (q:ℝ)=(drift i j:ℝ)-(offset b:ℝ):=by
    change ((drift i j-offset b:ℚ):ℝ)=_
    push_cast; rfl
  have h:=(Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ (columns_grid (slotDiff i j) b)).1
  change (( (cosine (slotDiff i j) b:ℚ)/1000000:ℚ):ℝ)≤Real.cos (2*Real.pi*((|q|:ℚ):ℝ)) at h
  push_cast at h
  rw [←abs_of_pos (show 0<2*Real.pi by positivity),←abs_mul,Real.cos_abs,eq] at h
  linarith only [h]

end DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
