module

public import DiskCovering.N22.Lower.Residual.ActualSameOwner
public import DiskCovering.N22.Lower.Compact.Residual.InnerEarGate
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

namespace DiskCovering.N22.Classification

open scoped BigOperators
open Residual RectangleGate RadialCalculus MarkedCalculus
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def earEdgeArc (i : Fin C.cycle.length) : ℝ := D.arc (C.support i).owner

def earEdgeNet (i : Fin C.cycle.length) : ℝ :=
  signedAngle (C.edgeStart i) (C.edgeEnd i)/(2*Real.pi)

def earEndpointGeometry (e : C.Endpoint) :
    Geometry .ordinary (C.earEdgeArc e.1) (C.normalizedRadius (C.endpointVertex e)) :=
  Geometry.ofOrdinary (normalizeU (C.outsideWitness e.1)) (normalizeU (C.endpointPoint e))
    (C.normalized_endpoint_positive e) (C.normalized_endpoint_radius e) (by
      rw [normalizeU_length]
      apply (le_div_iff₀ (by norm_num [U] : (0 : ℝ)<U)).2
      rw [mul_comm]
      exact C.outside_witness_length_lower e.1)
    (normalizeU_contact (by
      have he : sqDist (C.outsideWitness e.1) (C.endpointPoint e)=
          sqDist (C.endpointPoint e) (C.outsideWitness e.1) := by dsimp [sqDist]; ring
      rw [he]
      exact C.endpoint_rods e))

theorem earEndpointGeometry_angle (e : C.Endpoint) :
    (C.earEndpointGeometry e).angle=C.endpointAngle e := by
  dsimp [earEndpointGeometry,Geometry.ofOrdinary,Geometry.angle,endpointAngle]
  rw [normalizeU_angle
    (lt_trans (by norm_num [U] : (0 : ℝ)<U) (C.outside_witness_avoids_origin e.1))
    (C.endpoint_positive e)]

theorem earEdgeArc_physical (i : Fin C.cycle.length) : C.earEdgeArc i∈physical U :=
  D.physical_capacity_domain (C.support i).owner

theorem earEdgeArc_le_cap (i : Fin C.cycle.length) : C.earEdgeArc i≤arcCap := by
  have hh := (D.arc_lt_cap (C.support i).owner).le
  norm_num [earEdgeArc,boundaryArcCap,arcCap] at hh ⊢
  exact hh

theorem earEdgeArc_sum (hcount : C.cycle.length=C.K) :
    (∑ i,C.earEdgeArc i)=∑ j,C.arcPartition.usedArc j := by
  classical
  rw [← C.sum_supportFibers (fun i => C.earEdgeArc i)]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ i∈C.supportFiber j,C.earEdgeArc i)=
        ∑ _i∈C.supportFiber j,C.arcPartition.usedArc j := by
      apply Finset.sum_congr rfl
      intro i hi
      change D.arc (C.support i).owner=D.arc (C.usedOwner j)
      rw [(C.mem_supportFiber i j).mp hi]
    _ = C.arcPartition.usedArc j := by
      have hm := C.multiplicity_one_of_equal_count hcount j
      change (C.supportFiber j).card=1 at hm
      simp [hm]

theorem earEdgeArc_sum_lower (hB : D.B=14) (hk : C.cycle.length=7) (hK : C.K=7) :
    1-7*arcCap≤∑ i,C.earEdgeArc i := by
  rw [C.earEdgeArc_sum (by omega)]
  have hh := C.arcPartition.used_sum_lower
  have hcount : D.B-C.K=7 := by omega
  simpa only [hcount,Nat.cast_ofNat] using hh

theorem one_le_sum_earEdgeNet : 1≤∑ i,C.earEdgeNet i := by
  simp only [earEdgeNet]
  rw [← Finset.sum_div]
  apply (le_div_iff₀ (by positivity : 0<2*Real.pi)).2
  simpa [edgeStart,edgeEnd] using C.origin_angular_lower_explicit

theorem normalized_endpoint_gt_one (hB : D.B=14) (hk : C.cycle.length=7)
    (e : C.Endpoint) : 1<length (normalizeU (C.endpointPoint e)) := by
  rw [normalizeU_length]
  apply (lt_div_iff₀ (by norm_num [U] : (0 : ℝ)<U)).2
  simpa [endpointPoint,edgeStart] using
    C.cycle_vertex_gt_U_of_fourteen_seven hB hk (C.endpointVertex e)

/-- All four endpoint occurrences have the same physical face witness.
The middle vertex occurs twice, with its two genuine outside supports. -/
structure InnerEarGeometry (o : Fin C.cycle.length) where
  witness : Point
  rods : ∀ e : C.Endpoint,e.1=C.previous o ∨ e.1=o →
    sqDist (C.endpointPoint e) witness≤U^2

def InnerEarGeometry.ofFace (o : Fin C.cycle.length) (f : D.Face)
    (hf : f.val={C.cycle.vertex (C.previous o),C.cycle.vertex o,
      C.cycle.vertex (finRotate C.cycle.length o)}) : C.InnerEarGeometry o := by
  refine ⟨D.witness f,?_⟩
  rintro ⟨e,b⟩ he
  have hm : C.cycle.vertex (C.endpointVertex (e,b))∈f.val := by
    rw [hf]
    rcases he with rfl | rfl <;> fin_cases b <;>
      simp [endpointVertex,C.next_previous]
  have hr := D.witness_rod_U f hm
  have heq : sqDist (C.endpointPoint (e,b)) (D.witness f)=
      sqDist (D.witness f) (C.endpointPoint (e,b)) := by dsimp [sqDist]; ring
  rw [heq]
  exact hr

variable {C}

def InnerEarGeometry.innerAngle {o : Fin C.cycle.length} (E : C.InnerEarGeometry o)
    (e : C.Endpoint) : ℝ :=
  VectorAngle.angle (normalizeU E.witness) (normalizeU (C.endpointPoint e))/Real.pi

def InnerEarGeometry.witnessRadius {o : Fin C.cycle.length} (E : C.InnerEarGeometry o) : ℝ :=
  length (normalizeU E.witness)

theorem InnerEarGeometry.normalized_contact {o : Fin C.cycle.length}
    (E : C.InnerEarGeometry o) (e : C.Endpoint) (he : e.1=C.previous o ∨ e.1=o) :
    sqDist (normalizeU (C.endpointPoint e)) (normalizeU E.witness)≤1 :=
  normalizeU_contact (E.rods e he)

theorem InnerEarGeometry.witness_positive {o : Fin C.cycle.length}
    (E : C.InnerEarGeometry o) (hB : D.B=14) (hk : C.cycle.length=7) :
    0<length E.witness := by
  have hy : U<length (C.endpointPoint (o,0)) := by
    simpa [endpointPoint,endpointVertex,edgeStart] using
      C.cycle_vertex_gt_U_of_fourteen_seven hB hk o
  exact (InnerEarEndpoint.projection_positive (by norm_num [U]) hy
    (E.rods (o,0) (Or.inr rfl))).1

theorem InnerEarGeometry.radius_pos {o : Fin C.cycle.length}
    (E : C.InnerEarGeometry o) (hB : D.B=14) (hk : C.cycle.length=7) :
    0<E.witnessRadius := by
  rw [InnerEarGeometry.witnessRadius,normalizeU_length]
  exact div_pos (E.witness_positive hB hk) (by norm_num [U])

theorem InnerEarGeometry.net_le {o : Fin C.cycle.length}
    (E : C.InnerEarGeometry o) (hB : D.B=14) (hk : C.cycle.length=7) :
    C.earEdgeNet (C.previous o)+C.earEdgeNet o≤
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
  have hh := InnerEarEndpoint.ear_net_le (by norm_num [U]) hp hq hs hcp hcq hcs
  have hw := E.witness_positive hB hk
  have hp0 : 0<length (C.edgeStart (C.previous o)) := by
    exact (by norm_num [U] : (0 : ℝ)<U).trans hp
  have hs0 : 0<length (C.edgeEnd o) := by
    exact (by norm_num [U] : (0 : ℝ)<U).trans hs
  have hl : E.innerAngle (C.previous o,0)=
      VectorAngle.angle E.witness (C.edgeStart (C.previous o))/Real.pi := by
    simp only [InnerEarGeometry.innerAngle,endpointPoint,endpointVertex,ite_true]
    exact congrArg (fun x : ℝ => x/Real.pi) (normalizeU_angle hw hp0)
  have hr : E.innerAngle (o,1)=VectorAngle.angle E.witness (C.edgeEnd o)/Real.pi := by
    simp only [InnerEarGeometry.innerAngle,endpointPoint,endpointVertex,
      show (1 : Fin 2)≠0 by decide,ite_false]
    exact congrArg (fun x : ℝ => x/Real.pi) (normalizeU_angle hw hs0)
  rw [hl,hr]
  simpa only [earEdgeNet,hprev,add_div] using hh

variable (C)

theorem ear_free_endpoint_line {na nd} (c : InnerEarGate.Certificate na nd)
    (hc : InnerEarGate.check c=true) (e : C.Endpoint) :
    C.endpointAngle e+(c.price : ℝ)*C.earEdgeArc e.1≤(c.interceptF : ℝ) := by
  have hh := InnerEarGate.free_bound c hc (C.earEdgeArc_physical e.1) (C.earEndpointGeometry e)
  rwa [C.earEndpointGeometry_angle] at hh

theorem ear_free_edge_line {na nd} (c : InnerEarGate.Certificate na nd)
    (hc : InnerEarGate.check c=true) (i : Fin C.cycle.length) :
    C.earEdgeNet i+(c.price : ℝ)*C.earEdgeArc i≤(c.interceptF : ℝ) := by
  have h0 := C.ear_free_endpoint_line c hc (i,0)
  have h1 := C.ear_free_endpoint_line c hc (i,1)
  have hn := C.edge_net_le_endpoints i
  change C.earEdgeNet i≤(C.endpointAngle (i,0)+C.endpointAngle (i,1))/2 at hn
  linarith

variable {C}

theorem InnerEarGeometry.outer_line {o : Fin C.cycle.length} (E : C.InnerEarGeometry o)
    (hB : D.B=14) (hk : C.cycle.length=7)
    {na nd} (c : InnerEarGate.Certificate na nd) (hc : InnerEarGate.check c=true)
    (hs : (c.sLo : ℝ)≤E.witnessRadius ∧ E.witnessRadius≤(c.sHi : ℝ))
    (e : C.Endpoint) (he : e.1=C.previous o ∨ e.1=o) :
    (c.mixing : ℝ)*C.endpointAngle e+(1-(c.mixing : ℝ))*E.innerAngle e+
      (c.price+c.transfer : ℚ)*C.earEdgeArc e.1≤(c.interceptA : ℝ) := by
  have hh := InnerEarGate.outer_bound c hc (C.earEdgeArc_physical e.1)
    (C.earEndpointGeometry e) (normalizeU E.witness)
    (C.normalized_endpoint_gt_one hB hk e) (E.normalized_contact e he) hs
  rwa [C.earEndpointGeometry_angle] at hh

theorem InnerEarGeometry.middle_line {o : Fin C.cycle.length} (E : C.InnerEarGeometry o)
    {na nd} (c : InnerEarGate.Certificate na nd) (hc : InnerEarGate.check c=true)
    (hs : E.witnessRadius≤(c.sHi : ℝ))
    (e : C.Endpoint) (he : e.1=C.previous o ∨ e.1=o) :
    (c.mixing : ℝ)*C.endpointAngle e+(c.price-c.transfer : ℚ)*C.earEdgeArc e.1≤
      (c.interceptB : ℝ) := by
  have hd : C.normalizedRadius (C.endpointVertex e)≤(c.sHi : ℝ)+1 := by
    rw [← C.normalized_endpoint_radius]
    exact InnerEarGate.endpoint_radius_upper (E.normalized_contact e he) hs
  have hh := InnerEarGate.middle_bound c hc (C.earEdgeArc_physical e.1)
    (C.earEndpointGeometry e) hd
  rwa [C.earEndpointGeometry_angle] at hh

theorem InnerEarGeometry.block_line {o : Fin C.cycle.length} (E : C.InnerEarGeometry o)
    (hB : D.B=14) (hk : C.cycle.length=7)
    {na nd} (c : InnerEarGate.Certificate na nd) (hc : InnerEarGate.check c=true)
    (hs : (c.sLo : ℝ)≤E.witnessRadius ∧ E.witnessRadius≤(c.sHi : ℝ)) :
    C.earEdgeNet (C.previous o)+C.earEdgeNet o+
      (c.price : ℝ)*(C.earEdgeArc (C.previous o)+C.earEdgeArc o)≤
      (c.interceptA : ℝ)+(c.interceptB : ℝ) := by
  have hA₀ := E.outer_line hB hk c hc hs (C.previous o,0) (Or.inl rfl)
  have hB₀ := E.middle_line c hc hs.2 (C.previous o,1) (Or.inl rfl)
  have hB₁ := E.middle_line c hc hs.2 (o,0) (Or.inr rfl)
  have hA₁ := E.outer_line hB hk c hc hs (o,1) (Or.inr rfl)
  have hE := add_le_add (C.edge_net_le_endpoints (C.previous o)) (C.edge_net_le_endpoints o)
  change C.earEdgeNet (C.previous o)+C.earEdgeNet o≤
    (C.endpointAngle (C.previous o,0)+C.endpointAngle (C.previous o,1))/2+
      (C.endpointAngle (o,0)+C.endpointAngle (o,1))/2 at hE
  have hL := E.net_le hB hk
  obtain ⟨_,_,_,_,hα0,hα1,_,_,_,_,_,_⟩ := InnerEarGate.basic_of_check c hc
  have hα0R : (0 : ℝ)≤c.mixing := by exact_mod_cast hα0
  have hα1R : (c.mixing : ℝ)≤1 := by exact_mod_cast hα1
  have hmE := mul_le_mul_of_nonneg_left hE hα0R
  have hmL := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hα1R)
  push_cast at hA₀ hB₀ hB₁ hA₁
  nlinarith

theorem InnerEarGeometry.band_impossible {o : Fin C.cycle.length} (E : C.InnerEarGeometry o)
    (hB : D.B=14) (hk : C.cycle.length=7) (hK : C.K=7)
    {na nd} (c : InnerEarGate.Certificate na nd) (hc : InnerEarGate.check c=true)
    (hs : (c.sLo : ℝ)≤E.witnessRadius ∧ E.witnessRadius≤(c.sHi : ℝ))
    (hstrict : 5*(c.interceptF : ℝ)+(c.interceptA : ℝ)+(c.interceptB : ℝ)-
      (c.price : ℝ)*(1-7*arcCap)<1) : False := by
  obtain ⟨_,_,_,_,_,_,ht0,htp,_,_,_,_⟩ := InnerEarGate.basic_of_check c hc
  have hp : (0 : ℝ)≤c.price := by exact_mod_cast ht0.trans htp
  exact InnerEarBudget.finite_band_impossible hk (C.previous o) o (C.previous_ne_self o)
    C.earEdgeArc C.earEdgeNet (c.price : ℝ) (c.interceptF : ℝ)
    (c.interceptA : ℝ) (c.interceptB : ℝ) hp C.one_le_sum_earEdgeNet
    (C.earEdgeArc_sum_lower hB hk hK) (fun i _ _ => C.ear_free_edge_line c hc i)
    (E.block_line hB hk c hc hs) hstrict

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Classification
