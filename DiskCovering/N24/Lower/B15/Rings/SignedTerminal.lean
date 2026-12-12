module

public import DiskCovering.N24.Lower.B15.Rings.Boundary
meta import DiskCovering.N24.Lower.B15.Rings.Boundary
meta import DiskCovering.N24.Lower.B15.Stresses.Catalog

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (sqNorm)
open B14.PlacedStress B16.StressPacket DiskCovering.N24.Lower.Exact.Kernels DiskCovering.N24.Lower.Exact.Kernels.SignedBudget DiskCovering.Energy.Schur.Exact.HermitianSchur

theorem signed_count : DiskCovering.N24.Lower.B15.Stresses.checkedRows.val.size=970 := by native_decide
def signed (i : Fin 970) : DiskCovering.N24.Lower.B15.Packet.Row := DiskCovering.N24.Lower.B15.Stresses.checkedRows.val.get (i.cast signed_count.symm)
theorem signed_checked (i : Fin 970) : DiskCovering.N24.Lower.B15.Packet.check (signed i)=true :=
  DiskCovering.N24.Lower.B15.Stresses.checkedRows.property (i.cast signed_count.symm)


deriving instance DecidableEq for Span

/-- The span list used by the stress is the projection of its certified axes. -/
theorem signed_spans : ∀ i : Fin 970,
    (signed i).base.spans = (signed i).axes.map B16.StressPacket.Axis.span := by
  native_decide

def signedOK (g : Graph) (i : Fin 970) :=
  let r:=signed i
  ((((decide (r.word=g.word) && pinsOK r g.faces) && unitOK r) && originOK r) &&
    decide (r.base.polygon=ring15))

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15}
variable {g : Graph} (P : Placed D hb g.faces) (i : Fin 970)

def placedCoords (v : Fin 80) := view P.reversed (coords P (signed i) v)
def Angles : Prop := ∀ a∈(signed i).base.spans,(a.lower:ℝ)≤projection (placedCoords P i) a
def Regions : Prop := ∀ c∈(signed i).caps,0≤c.price →
  DiskCovering.Energy.Schur.Exact.HermitianSchur.eval (placedCoords P i) (DiskCovering.N24.Lower.B14.rimAtoms c.price c.edges)≤(c.cost:ℝ)

theorem signed_refute (hu : D.rho≤comparisonRadius) (ok : signedOK g i=true)
    (originBound : sqNorm (D.center (P.site 23)) ≤ D.rho^2)
    (axis : Angles P i) (regions : Regions P i) : False := by
  let r:=signed i
  let z:=coords P r
  let Z:=placedCoords P i
  have accept:=DiskCovering.N24.Lower.B15.Packet.checked (signed_checked i)
  obtain ⟨num,psd⟩:=Bool.and_eq_true_iff.mp accept
  obtain ⟨hg,hi,hs,hc,hcost⟩:=of_decide_eq_true num
  simp only [signedOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,rods⟩,un⟩,deep⟩,poly⟩:=ok
  have U : D.rho^2≤(comparisonQ:ℝ)^2:=pow_le_pow_left₀ D.radius_nonneg hu 2
  have budget:=physical_budget r.base (u:=comparisonQ) hg hi hs Z (by
    intro a mem
    obtain ⟨t,b,eq⟩:=DiskCovering.N24.Lower.B16.pins_have_one_radius D z a (pins P r rods a mem)
    refine ⟨t,b.trans U,?_⟩
    intro j p hp
    change sqDist (view P.reversed (z a.witness)) (view P.reversed (z j))=t
    rw [view_dist];exact eq _ _ hp)
    (by intro e m;obtain ⟨j,h⟩:=units P r un e m
        change sqNorm (view P.reversed (z e.1))=1
        rw [view_norm]
        change sqNorm (coords P r e.1) = 1
        rw [h]
        exact D.boundary.switch_unit j)
    (by intro e m;obtain ⟨j,eq,h⟩:=origin P r deep originBound e m
        change sqNorm (view P.reversed (z e.1))≤_
        rw [view_norm]
        change sqNorm (coords P r e.1) ≤ _
        rw [eq]
        exact h.trans U) axis
  have caps := sum_bound r.caps (fun c=>eval Z (DiskCovering.N24.Lower.B14.rimAtoms c.price c.edges))
    (fun c=>(c.cost:ℝ)) (fun c mem=>regions c mem (hc c mem))
  have floor : (energyFloor:ℝ)≤(r.base.polygon.map (edgeEnergy Z)).sum := by
    rw [show r.base.polygon=ring15 from poly]
    exact polygon_floor P r hu
  apply schur_refutes r.stress.atoms Z psd (cost:=(r.stress.cost:ℝ)) (limit:=(energyFloor:ℝ))
    ?_ floor (by exact_mod_cast hcost)
  rw [DiskCovering.N24.Lower.B15.SectorStress.atoms,eval_append,eval_flat]
  unfold DiskCovering.N24.Lower.B15.SectorStress.cost
  push_cast
  simp only [List.map_map]
  change eval Z r.base.terms + (r.caps.map (fun c => eval Z (DiskCovering.N24.Lower.B14.rimAtoms c.price c.edges))).sum +
    (r.base.polygon.map (edgeEnergy Z)).sum ≤
    (r.base.cost comparisonQ : ℝ) + (r.caps.map (fun c => (c.cost : ℝ))).sum
  linarith only [budget,caps]

theorem plain_refute (hu : D.rho≤comparisonRadius) (ok : signedOK g i=true)
    (originBound : sqNorm (D.center (P.site 23)) ≤ D.rho^2)
    (plain : (signed i).base.spans=[] ∧ (signed i).caps=[]) : False := by
  apply signed_refute P i hu ok originBound
  · intro a mem
    rw [plain.1] at mem
    contradiction
  · intro c mem
    rw [plain.2] at mem
    contradiction

end
end DiskCovering.N24.Lower.B15.Rings
