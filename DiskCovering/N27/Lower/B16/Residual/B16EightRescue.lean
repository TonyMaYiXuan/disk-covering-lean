module

public import DiskCovering.N27.Lower.B16.Residual.B16EightGraphTransport
meta import DiskCovering.N27.Lower.B16.Residual.B16EightGraphTransport
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.Domain
meta import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.Domain
public import DiskCovering.N27.Lower.Residual.BoundaryGraphRealization
meta import DiskCovering.N27.Lower.Residual.BoundaryGraphRealization
public import DiskCovering.N27.Lower.Residual.FramedSourceGraphMap
meta import DiskCovering.N27.Lower.Residual.FramedSourceGraphMap
public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual
meta import DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Rescue.Catalog
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Rescue.Catalog
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Catalog
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Catalog

@[expose] public section

/-! Four nonuniform remnants of the original Hermitian area census use their
full deficit domains. The uniform word enters the balanced central filling. -/
namespace DiskCovering.N27.Residual.B16EightRescue
open B16EightRelabel Classification
set_option maxHeartbeats 0

def entries : Fin 5 → GeneralOrdinaryPhysical.Entry 16 :=
  ![AdditionalOrdinary.B16Rescue.entries 0,
    AdditionalOrdinary.B16Moment.entries 0,
    AdditionalOrdinary.B16Moment.entries 1,
    AdditionalOrdinary.B16Moment.entries 2,
    AdditionalOrdinary.B16Rescue.entries 1]
def data : Fin 5 → Data :=
  ![AdditionalOrdinary.B16Rescue.data 0,
    AdditionalOrdinary.B16Moment.data 0,
    AdditionalOrdinary.B16Moment.data 1,
    AdditionalOrdinary.B16Moment.data 2,
    AdditionalOrdinary.B16Rescue.data 1]

theorem data_binding (i : Fin 5) : data i = (entries i).certificate.data := by
  fin_cases i
  · exact AdditionalOrdinary.B16Rescue.data_binding 0
  · exact AdditionalOrdinary.B16Moment.data_binding 0
  · exact AdditionalOrdinary.B16Moment.data_binding 1
  · exact AdditionalOrdinary.B16Moment.data_binding 2
  · exact AdditionalOrdinary.B16Rescue.data_binding 1

theorem actual_check (i : Fin 5) : (entries i).check (upperRadiusQ^2)=true := by
  fin_cases i
  · exact AdditionalOrdinary.B16Rescue.actual_check 0
  · exact AdditionalOrdinary.B16Moment.actual_check 0
  · exact AdditionalOrdinary.B16Moment.actual_check 1
  · exact AdditionalOrdinary.B16Moment.actual_check 2
  · exact AdditionalOrdinary.B16Rescue.actual_check 1

def canonical (i : Fin 5) : SourceGraphMap.Map 24 where
  center := fun v => ⟨v%24,Nat.mod_lt _ (by decide)⟩
  image := fun f j =>
    ⟨(((data i).geometry.faces.getD f []).getD j.val 0)%24,Nat.mod_lt _ (by decide)⟩

def mapping (i : Fin 5) (r : B16EightRelabel.Data) : SourceGraphMap.Map 24 :=
  B16EightGraphTransport.relabel r (canonical i)

private theorem base_maps : ∀ i : Fin 5, B16EightGraphTransport.baseGate
    (canonical i) (BoundaryGraphRealization.graph (B16EightTargets.support i.castSucc)) (data i)=true := by
  native_decide

theorem mapping_check (i : Fin 5) (r : B16EightRelabel.Data) :
    (mapping i r).check
      ((BoundaryGraphRealization.graph (transport r (B16EightTargets.support i.castSucc))).reframe
        (frame r)) (data i)=true :=
  B16EightGraphTransport.checked r _ _ _
    (B16EightGraphTransport.base_checked _ _ _ (base_maps i))

noncomputable section
theorem excluded {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=16) (hk : C.interfaceShell.card=8)
    (i : Fin 5) (r : B16EightRelabel.Data)
    (h : Relabels r (B16EightTargets.support i.castSucc) (BoundaryLabels.support C hB hk)) : False := by
  have checked := mapping_check i r
  rw [transport_eq r h] at checked
  let I := ((BoundaryGraphRealization.realization C hB hk).reframe (frame r)).incidence
    (mapping i r) (data i) checked
  exact GeneralOrdinaryActual.excluded C (BoundaryLabels.ownerCount C hB)
    (entries i) (actual_check i) (frame r) (frame_valid r)
    (by simpa only [data_binding i] using I)

theorem actual_balanced {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=16) (hk : C.interfaceShell.card=8) :
    ∃ r : B16EightRelabel.Data,
      Relabels r (B16EightTargets.support 5) (BoundaryLabels.support C hB hk) := by
  obtain ⟨i,r,_,hr⟩ := B16AreaEight.remaining C hB hk
  by_cases hi : i.val<5
  · let j : Fin 5 := ⟨i.val,hi⟩
    have he : j.castSucc=i := Fin.ext rfl
    exact False.elim (excluded C hB hk j r (by simpa only [he] using hr))
  · have he : i=5 := by apply Fin.ext; have := i.isLt; omega
    exact ⟨r,by simpa only [he] using hr⟩

end
end DiskCovering.N27.Residual.B16EightRescue
