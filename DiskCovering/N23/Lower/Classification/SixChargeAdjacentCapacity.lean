module

public import DiskCovering.N23.Lower.Classification.EarSixChargeAdjacentCycle
public import DiskCovering.N23.Lower.Classification.OriginEarChordDistance

public import DiskCovering.N23.Lower.Classification.R1OwnerBudget

@[expose] public section

/-! Four original faces and six original charge arcs. The two patch
faces keep their actual mate ports and one phase each. No scalar term
later added to an inequality is counted as an original face or charge.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

/-- Every original star port represents one of the selected charges.
A normal face's two ports represent its same original normal charge. -/
theorem portOwner_mem_selected (hz : ShellNeighbors D S) (p : Port D S) :
    D.supportOwner (portEdge D S hz p.1 p.2)∈selectedUsedOwners D S hz := by
  apply Finset.mem_image.mpr
  by_cases hn : normal D S p.1
  · refine ⟨.inl ⟨p.1,hn⟩,Finset.mem_univ _,?_⟩
    change D.supportOwner (normalIndex D S p.1 hn)=
      D.supportOwner (portEdge D S hz p.1 p.2)
    rw [normal_portEdge D S hz p.1 hn p.2]
  · exact ⟨.inr (⟨p.1,hn⟩,p.2),Finset.mem_univ _,rfl⟩

namespace SixChargeAdjacentCycle
variable {D S} {fC : PatchFace D S} (C : SixChargeAdjacentCycle D S fC)

/-- Order: N2, N3, P0's PP port, P1's PP port, P0's NP port,
P1's NP port. There are six entries, all original charges. -/
def arcs (hz : ShellNeighbors D S) : Fin 6→ℝ :=
  ![portArc D S hz (C.face 2,0),portArc D S hz (C.face 3,0),
    portArc D S hz (C.face 0,C.outgoing 0),
    portArc D S hz (C.face 1,C.incoming 1),
    portArc D S hz (C.face 0,C.incoming 0),
    portArc D S hz (C.face 1,C.outgoing 1)]

def phases : Fin 4→ℝ := fun i=>edgePhase D S (C.face i)

def portOwner (hz : ShellNeighbors D S) (i : Fin 4) (j : Fin 2) : Fin D.B :=
  D.supportOwner (portEdge D S hz (C.face i) j)

@[simp] theorem arcs_zero (hz : ShellNeighbors D S) :
    C.arcs hz 0=portArc D S hz (C.face 2,0) := rfl
@[simp] theorem arcs_one (hz : ShellNeighbors D S) :
    C.arcs hz 1=portArc D S hz (C.face 3,0) := rfl
@[simp] theorem arcs_two (hz : ShellNeighbors D S) :
    C.arcs hz 2=portArc D S hz (C.face 0,C.outgoing 0) := rfl
@[simp] theorem arcs_three (hz : ShellNeighbors D S) :
    C.arcs hz 3=portArc D S hz (C.face 1,C.incoming 1) := rfl
@[simp] theorem arcs_four (hz : ShellNeighbors D S) :
    C.arcs hz 4=portArc D S hz (C.face 0,C.incoming 0) := rfl
@[simp] theorem arcs_five (hz : ShellNeighbors D S) :
    C.arcs hz 5=portArc D S hz (C.face 1,C.outgoing 1) := rfl

theorem arcs_mem (hz : ShellNeighbors D S) (i : Fin 6) :
    C.arcs hz i∈physicalDomain U := by
  fin_cases i <;> exact portArc_mem D S hz _

theorem phases_mem (i : Fin 4) : C.phases i∈Set.Icc (0 : ℝ) (1/2) :=
  edgePhase_mem D S _

theorem phases_sum : (∑ i : Fin 4,C.phases i)≤2 := by
  change (∑ i : Fin 4,edgePhase D S (C.face i))≤2
  rw [Equiv.sum_comp C.face (edgePhase D S)]
  exact edgePhase_budget D S

theorem portOwner_selected (hz : ShellNeighbors D S) (i : Fin 4) (j : Fin 2) :
    C.portOwner hz i j∈selectedUsedOwners D S hz :=
  portOwner_mem_selected D S hz (C.face i,j)

theorem paired_left_pp (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 0,C.outgoing 0)=max (C.arcs hz 2) (C.arcs hz 3) := by
  rw [pairedArc,C.mate_outgoing,show finRotate 4 0=(1 : Fin 4) from by decide]
  rfl

theorem paired_right_pp (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 1,C.incoming 1)=max (C.arcs hz 2) (C.arcs hz 3) := by
  rw [pairedArc,C.mate_incoming,show (finRotate 4).symm 1=(0 : Fin 4) from by decide]
  change max (C.arcs hz 3) (C.arcs hz 2)=max (C.arcs hz 2) (C.arcs hz 3)
  exact max_comm _ _

theorem paired_left_np (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 0,C.incoming 0)=max (C.arcs hz 1) (C.arcs hz 4) := by
  rw [pairedArc,C.mate_incoming,show (finRotate 4).symm 0=(3 : Fin 4) from by decide,
    normal_portArc_shared D S hz (C.face 3) C.normal_three (C.outgoing 3)]
  change max (C.arcs hz 4) (C.arcs hz 1)=max (C.arcs hz 1) (C.arcs hz 4)
  exact max_comm _ _

theorem paired_right_np (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 1,C.outgoing 1)=max (C.arcs hz 0) (C.arcs hz 5) := by
  rw [pairedArc,C.mate_outgoing,show finRotate 4 1=(2 : Fin 4) from by decide,
    normal_portArc_shared D S hz (C.face 2) C.normal_two (C.incoming 2)]
  change max (C.arcs hz 5) (C.arcs hz 0)=max (C.arcs hz 0) (C.arcs hz 5)
  exact max_comm _ _

theorem pp_common_endpoint :
    other (C.face 0) (C.outgoing 0)=other (C.face 1) (C.incoming 1) := by
  have h:=mate_endpoint D S (C.face 0,C.outgoing 0)
  rw [C.mate_outgoing,show finRotate 4 0=(1 : Fin 4) from by decide] at h
  exact h.symm

theorem sum_four (v : Fin 4→ℝ) :
    (∑ i,v i)=v 0+v 1+v 2+v 3 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue]
  change v 0+(v 1+(v 2+(v 3+(0)))) = v 0+v 1+v 2+v 3
  ring

theorem sum_six (v : Fin 6→ℝ) :
    (∑ i,v i)=v 0+v 1+v 2+v 3+v 4+v 5 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue]
  change v 0+(v 1+(v 2+(v 3+(v 4+(v 5+(0)))))) = v 0+v 1+v 2+v 3+v 4+v 5
  ring

/-- All six original charge arcs occur exactly once. -/
theorem charge_arc_sum (hz : ShellNeighbors D S) :
    (∑ c : Charge D S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))=∑ i : Fin 6,C.arcs hz i := by
  have hc:=port_cost_sum D S hz (fun a=>a)
  have hs:=Equiv.sum_comp C.face (fun f : Face D S=>
    if normal D S f then portArc D S hz (f,0) else
      ∑ j : Fin 2,portArc D S hz (f,j))
  rw [←hc,←hs,sum_four]
  simp only [ite_eq_right C.patch_zero,ite_eq_right C.patch_one,ite_eq_left C.normal_two,
    ite_eq_left C.normal_three,Fin.sum_univ_two]
  rw [C.port_sum 0 (fun j=>portArc D S hz (C.face 0,j)),
    C.port_sum 1 (fun j=>portArc D S hz (C.face 1,j)),sum_six]
  simp only [C.arcs_zero,C.arcs_one,C.arcs_two,C.arcs_three,C.arcs_four,C.arcs_five]
  ring

/-- Demand for the actual four faces accepts an arbitrary proved whole
patch bound on each of the two original patches. -/
theorem capacity_demand_of_patch_bounds (hz : ShellNeighbors D S) {b0 b1 : ℝ}
    (h0 : edgeView D S (C.face 0)≤b0)
    (h1 : edgeView D S (C.face 1)≤b1) :
    1≤E U (C.arcs hz 0) (C.phases 2)+E U (C.arcs hz 1) (C.phases 3)+b0+b1 := by
  have h2 : edgeView D S (C.face 2)≤E U (C.arcs hz 0) (C.phases 2) := by
    rw [C.arcs_zero,normal_portArc D S hz (C.face 2) C.normal_two 0]
    exact normal_capacity D S ⟨C.face 2,C.normal_two⟩
  have h3 : edgeView D S (C.face 3)≤E U (C.arcs hz 1) (C.phases 3) := by
    rw [C.arcs_one,normal_portArc D S hz (C.face 3) C.normal_three 0]
    exact normal_capacity D S ⟨C.face 3,C.normal_three⟩
  have hd:=edgeView_demand D S hz
  have hs:=Equiv.sum_comp C.face (edgeView D S)
  rw [←hs,sum_four] at hd
  linarith only [hd,h0,h1,h2,h3]

/-- The phase sum contains exactly the same four original faces.
No numerical embedding creates a fifth phase. -/
theorem priced_demand_of_patch_bounds (hz : ShellNeighbors D S) {η b0 b1 : ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10))
    (h0 : edgeView D S (C.face 0)≤b0+η*C.phases 0)
    (h1 : edgeView D S (C.face 1)≤b1+η*C.phases 1) :
    1≤pricedEnvelope .E U η (C.arcs hz 0)+pricedEnvelope .E U η (C.arcs hz 1)+
      b0+b1+η*(∑ i : Fin 4,C.phases i) := by
  have hd:=C.capacity_demand_of_patch_bounds hz h0 h1
  have hE0:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
    (C.arcs_mem hz 0) hη (C.phases_mem 2)
  have hE1:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
    (C.arcs_mem hz 1) hη (C.phases_mem 3)
  rw [sum_four]
  nlinarith only [hd,hE0,hE1]

end SixChargeAdjacentCycle

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
