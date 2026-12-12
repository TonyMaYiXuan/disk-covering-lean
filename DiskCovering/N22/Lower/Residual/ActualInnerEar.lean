module

public import DiskCovering.N22.Lower.Residual.ActualSameOwner
public import DiskCovering.N22.Lower.Residual.Compact.InnerEarGate
public import DiskCovering.N22.Lower.Residual.InnerEarBudget
public import DiskCovering.N22.Lower.Classification.GeneralMarkedVertex
public import DiskCovering.N22.Lower.Classification.InnerEar

@[expose] public section

/-!
The actual D3 inner-ear ledger.  Its two outside supports retain their
physical owner arcs; its three vertices retain one actual III-face witness.
The fixed-U normalization is justified by the proved strict lower bound
U < |vertex| for every vertex of a B=14, k=7 actual cycle.
-/

namespace DiskCovering.N22.Lower.Residual.Classification
open DiskCovering.N22.Lower.Classification (StrictVoronoiCover boundaryArcCap signedAngle)
open Root (radius_pos)
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
open Compact.RectangleGate DiskCovering.N22.Lower.Residual.RadialCalculus DiskCovering.N22.Lower.Residual.MarkedCalculus
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle (K arcPartition cycle_vertex_gt_U_of_fourteen_seven edgeEnd edgeStart mem_supportFiber multiplicity_one_of_equal_count next_previous normalizedRadius origin_angular_lower_explicit outsideWitness outside_witness_avoids_origin outside_witness_length_lower previous previous_ne_self supportFiber usedOwner)
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover (ActualAngularCycle arc_lt_cap physical_capacity_domain witness_rod_U)

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def earEdgeArc (i : Fin C.cycle.length) : ℝ := (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner

def earEdgeNet (i : Fin C.cycle.length) : ℝ :=
  signedAngle (C.edgeStart i) (C.edgeEnd i)/(2*Real.pi)

def earEndpointGeometry (e : (Endpoint C)) :
    Geometry .ordinary ((earEdgeArc C) e.1) (C.normalizedRadius ((endpointVertex C) e)) :=
  Compact.RectangleGate.Geometry.ofOrdinary (normalizeU (C.outsideWitness e.1)) (normalizeU ((endpointPoint C) e))
    ((normalized_endpoint_positive C) e) ((normalized_endpoint_radius C) e) (by
      rw [normalizeU_length]
      apply (le_div_iff₀ (by norm_num [U] : (0 : ℝ)<U)).2
      rw [mul_comm]
      exact C.outside_witness_length_lower e.1)
    (normalizeU_contact (by
      have he : sqDist (C.outsideWitness e.1) ((endpointPoint C) e)=
          sqDist ((endpointPoint C) e) (C.outsideWitness e.1) := by dsimp [sqDist]; ring
      rw [he]
      exact (endpoint_rods C) e))

theorem earEndpointGeometry_angle (e : (Endpoint C)) :
    ((earEndpointGeometry C) e).angle=(endpointAngle C) e := by
  dsimp [earEndpointGeometry,Compact.RectangleGate.Geometry.ofOrdinary,Compact.RectangleGate.Geometry.angle,endpointAngle]
  rw [normalizeU_angle
    (lt_trans (by norm_num [U] : (0 : ℝ)<U) (C.outside_witness_avoids_origin e.1))
    ((endpoint_positive C) e)]

theorem earEdgeArc_physical (i : Fin C.cycle.length) : (earEdgeArc C) i∈physical U :=
  D.physical_capacity_domain (C.support i).owner

theorem earEdgeArc_le_cap (i : Fin C.cycle.length) : (earEdgeArc C) i≤arcCap := by
  have hh := (D.arc_lt_cap (C.support i).owner).le
  norm_num [earEdgeArc,boundaryArcCap,arcCap] at hh ⊢
  exact hh

theorem earEdgeArc_sum (hcount : C.cycle.length=C.K) :
    (∑ i,(earEdgeArc C) i)=∑ j,C.arcPartition.usedArc j := by
  classical
  rw [← (sum_supportFibers C) (fun i => (earEdgeArc C) i)]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ i∈C.supportFiber j,(earEdgeArc C) i)=
        ∑ _i∈C.supportFiber j,C.arcPartition.usedArc j := by
      apply Finset.sum_congr rfl
      intro i hi
      change (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)
      rw [(C.mem_supportFiber i j).mp hi]
    _ = C.arcPartition.usedArc j := by
      have hm := C.multiplicity_one_of_equal_count hcount j
      change (C.supportFiber j).card=1 at hm
      simp [hm]

theorem earEdgeArc_sum_lower (hB : D.B=14) (hk : C.cycle.length=7) (hK : C.K=7) :
    1-7*arcCap≤∑ i,(earEdgeArc C) i := by
  rw [(earEdgeArc_sum C) (by omega)]
  have hh := C.arcPartition.used_sum_lower
  have hcount : D.B-C.K=7 := by omega
  simpa only [hcount,Nat.cast_ofNat] using hh

theorem one_le_sum_earEdgeNet : 1≤∑ i,(earEdgeNet C) i := by
  simp only [earEdgeNet]
  rw [← Finset.sum_div]
  apply (le_div_iff₀ (by positivity : 0<2*Real.pi)).2
  simpa [edgeStart,edgeEnd] using C.origin_angular_lower_explicit

theorem normalized_endpoint_gt_one (hB : D.B=14) (hk : C.cycle.length=7)
    (e : (Endpoint C)) : 1<length (normalizeU ((endpointPoint C) e)) := by
  rw [normalizeU_length]
  apply (lt_div_iff₀ (by norm_num [U] : (0 : ℝ)<U)).2
  simpa [endpointPoint,edgeStart] using
    C.cycle_vertex_gt_U_of_fourteen_seven hB hk ((endpointVertex C) e)

/-- All four endpoint occurrences have the same physical face witness.
The middle vertex occurs twice, with its two genuine outside supports. -/
structure InnerEarGeometry (o : Fin C.cycle.length) where
  witness : Point
  rods : ∀ e : (Endpoint C),e.1=C.previous o ∨ e.1=o →
    sqDist ((endpointPoint C) e) witness≤U^2

def InnerEarGeometry.ofFace (o : Fin C.cycle.length) (f : D.Face)
    (hf : f.val={C.cycle.vertex (C.previous o),C.cycle.vertex o,
      C.cycle.vertex (finRotate C.cycle.length o)}) : (InnerEarGeometry C) o := by
  refine ⟨D.witness f,?_⟩
  rintro ⟨e,b⟩ he
  have hm : C.cycle.vertex ((endpointVertex C) (e,b))∈f.val := by
    rw [hf]
    rcases he with rfl | rfl <;> fin_cases b <;>
      simp [endpointVertex,C.next_previous]
  have hr := D.witness_rod_U f hm
  have heq : sqDist ((endpointPoint C) (e,b)) (D.witness f)=
      sqDist (D.witness f) ((endpointPoint C) (e,b)) := by dsimp [sqDist]; ring
  rw [heq]
  exact hr

variable {C}

def InnerEarGeometry.innerAngle {o : Fin C.cycle.length} (E : (InnerEarGeometry C) o)
    (e : (Endpoint C)) : ℝ :=
  DiskCovering.Geometry.Basic.VectorAngle.angle (normalizeU E.witness) (normalizeU ((endpointPoint C) e))/Real.pi

def InnerEarGeometry.witnessRadius {o : Fin C.cycle.length} (E : (InnerEarGeometry C) o) : ℝ :=
  length (normalizeU E.witness)

theorem InnerEarGeometry.normalized_contact {o : Fin C.cycle.length}
    (E : (InnerEarGeometry C) o) (e : (Endpoint C)) (he : e.1=C.previous o ∨ e.1=o) :
    sqDist (normalizeU ((endpointPoint C) e)) (normalizeU E.witness)≤1 :=
  normalizeU_contact (E.rods e he)

theorem InnerEarGeometry.witness_positive {o : Fin C.cycle.length}
    (E : (InnerEarGeometry C) o) (hB : D.B=14) (hk : C.cycle.length=7) :
    0<length E.witness := by
  have hy : U<length ((endpointPoint C) (o,0)) := by
    simpa [endpointPoint,endpointVertex,edgeStart] using
      C.cycle_vertex_gt_U_of_fourteen_seven hB hk o
  exact (DiskCovering.N22.Lower.Residual.InnerEarEndpoint.projection_positive (by norm_num [U]) hy
    (E.rods (o,0) (Or.inr rfl))).1

theorem InnerEarGeometry.radius_pos {o : Fin C.cycle.length}
    (E : (InnerEarGeometry C) o) (hB : D.B=14) (hk : C.cycle.length=7) :
    0<E.witnessRadius := by
  rw [InnerEarGeometry.witnessRadius,normalizeU_length]
  exact div_pos (E.witness_positive hB hk) (by norm_num [U])

theorem InnerEarGeometry.net_le {o : Fin C.cycle.length}
    (E : (InnerEarGeometry C) o) (hB : D.B=14) (hk : C.cycle.length=7) :
    (earEdgeNet C) (C.previous o)+(earEdgeNet C) o≤
      (E.innerAngle (C.previous o,0)+E.innerAngle (o,1))/2 := by
  have hprev : C.edgeEnd (C.previous o)=C.edgeStart o := by
    simp [edgeEnd,edgeStart,C.next_previous]
  have hp := C.cycle_vertex_gt_U_of_fourteen_seven hB hk (C.previous o)
  have hq := C.cycle_vertex_gt_U_of_fourteen_seven hB hk o
  have hs : U<length (C.edgeEnd o) := by
    simpa [edgeEnd,edgeStart] using
      C.cycle_vertex_gt_U_of_fourteen_seven hB hk (finRotate C.cycle.length o)
  have hcp : sqDist (C.edgeStart (C.previous o)) E.witness≤U^2 := by
    simpa [endpointPoint,endpointVertex,edgeStart] using E.rods (C.previous o,0) (Or.inl rfl)
  have hcq : sqDist (C.edgeStart o) E.witness≤U^2 := by
    simpa [endpointPoint,endpointVertex,edgeStart] using E.rods (o,0) (Or.inr rfl)
  have hcs : sqDist (C.edgeEnd o) E.witness≤U^2 := by
    simpa [endpointPoint,endpointVertex,edgeEnd] using E.rods (o,1) (Or.inr rfl)
  have hh := DiskCovering.N22.Lower.Residual.InnerEarEndpoint.ear_net_le (by norm_num [U]) hp hq hs hcp hcq hcs
  have hw := E.witness_positive hB hk
  have hp0 : 0<length (C.edgeStart (C.previous o)) := by
    exact (by norm_num [U] : (0 : ℝ)<U).trans hp
  have hs0 : 0<length (C.edgeEnd o) := by
    exact (by norm_num [U] : (0 : ℝ)<U).trans hs
  have hl : E.innerAngle (C.previous o,0)=
      DiskCovering.Geometry.Basic.VectorAngle.angle E.witness (C.edgeStart (C.previous o))/Real.pi := by
    simp only [InnerEarGeometry.innerAngle,endpointPoint,endpointVertex,ite_true]
    exact congrArg (fun x : ℝ => x/Real.pi) (normalizeU_angle hw hp0)
  have hr : E.innerAngle (o,1)=DiskCovering.Geometry.Basic.VectorAngle.angle E.witness (C.edgeEnd o)/Real.pi := by
    simp only [InnerEarGeometry.innerAngle,endpointPoint,endpointVertex,
      show (1 : Fin 2)≠0 by decide,ite_false]
    exact congrArg (fun x : ℝ => x/Real.pi) (normalizeU_angle hw hs0)
  rw [hl,hr]
  simpa only [earEdgeNet,hprev,add_div] using hh

variable (C)

theorem ear_free_endpoint_line {na nd} (c : Compact.InnerEarGate.Certificate na nd)
    (hc : Compact.InnerEarGate.check c=true) (e : (Endpoint C)) :
    (endpointAngle C) e+(c.price : ℝ)*(earEdgeArc C) e.1≤(c.interceptF : ℝ) := by
  have hh := Compact.InnerEarGate.free_bound c hc ((earEdgeArc_physical C) e.1) ((earEndpointGeometry C) e)
  rwa [(earEndpointGeometry_angle C)] at hh

theorem ear_free_edge_line {na nd} (c : Compact.InnerEarGate.Certificate na nd)
    (hc : Compact.InnerEarGate.check c=true) (i : Fin C.cycle.length) :
    (earEdgeNet C) i+(c.price : ℝ)*(earEdgeArc C) i≤(c.interceptF : ℝ) := by
  have h0 := (ear_free_endpoint_line C) c hc (i,0)
  have h1 := (ear_free_endpoint_line C) c hc (i,1)
  have hn := (edge_net_le_endpoints C) i
  change (earEdgeNet C) i≤((endpointAngle C) (i,0)+(endpointAngle C) (i,1))/2 at hn
  linarith

variable {C}

theorem InnerEarGeometry.outer_line {o : Fin C.cycle.length} (E : (InnerEarGeometry C) o)
    (hB : D.B=14) (hk : C.cycle.length=7)
    {na nd} (c : Compact.InnerEarGate.Certificate na nd) (hc : Compact.InnerEarGate.check c=true)
    (hs : (c.sLo : ℝ)≤E.witnessRadius ∧ E.witnessRadius≤(c.sHi : ℝ))
    (e : (Endpoint C)) (he : e.1=C.previous o ∨ e.1=o) :
    (c.mixing : ℝ)*(endpointAngle C) e+(1-(c.mixing : ℝ))*E.innerAngle e+
      (c.price+c.transfer : ℚ)*(earEdgeArc C) e.1≤(c.interceptA : ℝ) := by
  have hh := Compact.InnerEarGate.outer_bound c hc ((earEdgeArc_physical C) e.1)
    ((earEndpointGeometry C) e) (normalizeU E.witness)
    ((normalized_endpoint_gt_one C) hB hk e) (E.normalized_contact e he) hs
  rwa [(earEndpointGeometry_angle C)] at hh

theorem InnerEarGeometry.middle_line {o : Fin C.cycle.length} (E : (InnerEarGeometry C) o)
    {na nd} (c : Compact.InnerEarGate.Certificate na nd) (hc : Compact.InnerEarGate.check c=true)
    (hs : E.witnessRadius≤(c.sHi : ℝ))
    (e : (Endpoint C)) (he : e.1=C.previous o ∨ e.1=o) :
    (c.mixing : ℝ)*(endpointAngle C) e+(c.price-c.transfer : ℚ)*(earEdgeArc C) e.1≤
      (c.interceptB : ℝ) := by
  have hd : C.normalizedRadius ((endpointVertex C) e)≤(c.sHi : ℝ)+1 := by
    rw [← (normalized_endpoint_radius C)]
    exact Compact.InnerEarGate.endpoint_radius_upper (E.normalized_contact e he) hs
  have hh := Compact.InnerEarGate.middle_bound c hc ((earEdgeArc_physical C) e.1)
    ((earEndpointGeometry C) e) hd
  rwa [(earEndpointGeometry_angle C)] at hh

theorem InnerEarGeometry.block_line {o : Fin C.cycle.length} (E : (InnerEarGeometry C) o)
    (hB : D.B=14) (hk : C.cycle.length=7)
    {na nd} (c : Compact.InnerEarGate.Certificate na nd) (hc : Compact.InnerEarGate.check c=true)
    (hs : (c.sLo : ℝ)≤E.witnessRadius ∧ E.witnessRadius≤(c.sHi : ℝ)) :
    (earEdgeNet C) (C.previous o)+(earEdgeNet C) o+
      (c.price : ℝ)*((earEdgeArc C) (C.previous o)+(earEdgeArc C) o)≤
      (c.interceptA : ℝ)+(c.interceptB : ℝ) := by
  have hA₀ := E.outer_line hB hk c hc hs (C.previous o,0) (Or.inl rfl)
  have hB₀ := E.middle_line c hc hs.2 (C.previous o,1) (Or.inl rfl)
  have hB₁ := E.middle_line c hc hs.2 (o,0) (Or.inr rfl)
  have hA₁ := E.outer_line hB hk c hc hs (o,1) (Or.inr rfl)
  have hE := add_le_add ((edge_net_le_endpoints C) (C.previous o)) ((edge_net_le_endpoints C) o)
  change (earEdgeNet C) (C.previous o)+(earEdgeNet C) o≤
    ((endpointAngle C) (C.previous o,0)+(endpointAngle C) (C.previous o,1))/2+
      ((endpointAngle C) (o,0)+(endpointAngle C) (o,1))/2 at hE
  have hL := E.net_le hB hk
  obtain ⟨_,_,_,_,hα0,hα1,_,_,_,_,_,_⟩ := Compact.InnerEarGate.basic_of_check c hc
  have hα0R : (0 : ℝ)≤c.mixing := by exact_mod_cast hα0
  have hα1R : (c.mixing : ℝ)≤1 := by exact_mod_cast hα1
  have hmE := mul_le_mul_of_nonneg_left hE hα0R
  have hmL := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hα1R)
  push_cast at hA₀ hB₀ hB₁ hA₁
  nlinarith

theorem InnerEarGeometry.band_impossible {o : Fin C.cycle.length} (E : (InnerEarGeometry C) o)
    (hB : D.B=14) (hk : C.cycle.length=7) (hK : C.K=7)
    {na nd} (c : Compact.InnerEarGate.Certificate na nd) (hc : Compact.InnerEarGate.check c=true)
    (hs : (c.sLo : ℝ)≤E.witnessRadius ∧ E.witnessRadius≤(c.sHi : ℝ))
    (hstrict : 5*(c.interceptF : ℝ)+(c.interceptA : ℝ)+(c.interceptB : ℝ)-
      (c.price : ℝ)*(1-7*arcCap)<1) : False := by
  obtain ⟨_,_,_,_,_,_,ht0,htp,_,_,_,_⟩ := Compact.InnerEarGate.basic_of_check c hc
  have hp : (0 : ℝ)≤c.price := by exact_mod_cast ht0.trans htp
  exact DiskCovering.N22.Lower.Residual.InnerEarBudget.finite_band_impossible hk (C.previous o) o (C.previous_ne_self o)
    (earEdgeArc C) (earEdgeNet C) (c.price : ℝ) (c.interceptF : ℝ)
    (c.interceptA : ℝ) (c.interceptB : ℝ) hp (one_le_sum_earEdgeNet C)
    ((earEdgeArc_sum_lower C) hB hk hK) (fun i _ _ => (ear_free_edge_line C) c hc i)
    (E.block_line hB hk c hc hs) hstrict

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Residual.Classification
