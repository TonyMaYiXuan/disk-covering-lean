module

public import DiskCovering.N21.Lower.Residual.B12Exclusion
meta import DiskCovering.N21.Lower.Residual.B12Exclusion
public import DiskCovering.N21.Lower.Residual.B12Sound
meta import DiskCovering.N21.Lower.Residual.B12Sound
public import DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork
meta import DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork

@[expose] public section

/-! The literal B12 37-vertex/43-rod source with all eight guards bound
to the chosen physical cyclic frame, including a reflected endpoint order. -/

namespace DiskCovering.N21.Lower.Classification.B12CyclicTransport

open DiskCovering.N21.Lower.Residual
open scoped BigOperators

def anchorVertex (i : Fin 12) : Fin 37 := ⟨i.val, by omega⟩

set_option maxHeartbeats 0 in
theorem guard_range_all : ∀ (j : Fin 38) (i : Fin 8),
    Residual.PhysicalGraphs.b12Guard (Residual.B12Data.zeroSet j) i.val < 12 := by
  native_decide

def guardIndex (j : Fin 38) (i : Fin 8) : Fin 12 :=
  ⟨Residual.PhysicalGraphs.b12Guard (Residual.B12Data.zeroSet j) i.val, guard_range_all j i⟩

def vertex (j : Fin 38) (v : Fin 37) : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Vertex 12 8 9 :=
  if h₀ : v.val<12 then .anchor ⟨v.val,h₀⟩
  else if h₁ : v.val<20 then .center ⟨v.val-12,by omega⟩
  else if h₂ : v.val<28 then
    .center ⟨8+(guardIndex j ⟨v.val-20,by omega⟩).val,by omega⟩
  else .face ⟨v.val-28,by omega⟩

def faceSite (j : Fin 38) (f : Fin 9) (h : Fin 3) : Fin 20 :=
  if hf : f.val<8 then
    if h.val=0 then ⟨8+(guardIndex j ⟨f.val,hf⟩).val,by omega⟩
    else if h.val=1 then ⟨f.val,by omega⟩
    else ⟨(f.val+1)%8,by omega⟩
  else if h.val=0 then 7 else if h.val=1 then 0 else 1

def layout (j : Fin 38) : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Data 12 8 9 37 43 where
  vertex := vertex j
  faceSite := faceSite j
  rods := Residual.B12Data.rods j
  anchor := anchorVertex

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout_check_all : ∀ j : Fin 38, DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.check (layout j)=true := by
  native_decide

noncomputable section
variable {R : ℝ} {D : StrictVoronoiCover R} {hB : D.B=12}
    {j : Fin 38} {frame : Fin 12} {reversed : Bool}

abbrev Incidences :=
  DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.Incidences D hB (layout j) frame reversed

theorem impossible
    (L : Incidences (D:=D) (hB:=hB) (j:=j) (frame:=frame) (reversed:=reversed))
    (hR : R≤(upperRadius : ℝ)) : False := by
  have hc : boundaryArcCap≤Residual.B12Data.cap := by
    norm_num [boundaryArcCap,Residual.B12Data.cap]
  let reference : Fin 12 → ℚ := fun i => Residual.B12Data.slack*(i.val : ℚ)/12
  have hb (i : Fin 12) : (Residual.B12Data.angles j).base i=
      (i.val : ℚ)*Residual.B12Data.cap-reference i := by
    dsimp [Residual.B12Data.angles,reference,Residual.B12Data.slack]
    ring
  have hd (i h : Fin 12) : (Residual.B12Data.angles j).displacement i h=
      reference i-((12 : ℚ)*Residual.B12Data.cap-1)*(if h.val < i.val then 1 else 0) := by
    dsimp [Residual.B12Data.angles,reference,Residual.B12Data.slack]
    ring
  let x := DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit D hB Residual.B12Data.cap frame reversed
  have he := Residual.B12Sound.sound_distances j (Residual.B12Exclusion.actual_check j) x
    (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_nonneg D hB hR Residual.B12Data.cap hc frame reversed)
    (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_sum D hB hR Residual.B12Data.cap hc frame reversed)
    L.position (D.rho^2)
    (fun k => L.anchor_distances hR (layout_check_all j) (Residual.B12Data.angles j)
      Residual.B12Data.cap hc reference hb hd _ _) (L.rods_from_cover (layout_check_all j))
  have hsmall : D.rho≤(Residual.B12Data.U : ℝ) := by
    have h := D.rho_lt.trans_le hR
    simpa only [upperRadius,Residual.B12Data.U] using h.le
  have hsq := pow_le_pow_left₀ D.radius_nonneg hsmall 2
  have htarget : ((Residual.B12Data.angles j).target : ℝ)=(Residual.B12Data.U : ℝ)^2 := by
    simp only [Residual.B12Data.angles,Rat.cast_pow]
  rw [htarget] at he
  exact (not_lt_of_ge hsq) he

end
end DiskCovering.N21.Lower.Classification.B12CyclicTransport
