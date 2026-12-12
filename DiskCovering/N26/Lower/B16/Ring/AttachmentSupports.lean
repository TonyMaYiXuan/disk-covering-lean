module

public import DiskCovering.N26.Lower.B16.Ring.AttachmentPrices
public import DiskCovering.N26.Lower.Residual.StarGroupSix
meta import DiskCovering.N26.Lower.B16.Ring.AttachmentPrices
meta import DiskCovering.N26.Lower.Residual.StarGroupSix

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentDomain
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Minimality DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Residual.Star DiskCovering.N26.Lower.Residual.Star.RepeatArc DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators

def mixOK (row : DiskCovering.N26.Lower.Residual.Sources.Tree) : Bool :=
  match prices row with | some p => decide (p.mix≤1000000) | none => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_mix : rows.all mixOK=true := by native_decide

private theorem support_choices : ∀ K v : Fin 9, supported 16 8 K v=true →
    K.val=7 ∨ K.val=8 := by decide +kernel

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (cap : R≤workingUpper) (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap)))

def paidEndpoints (p : Prices) : Prop :=
  let O := ownerLabel C
  let t : ℝ := p.mix/1000000
  ((used O).card=8 ∧ (∀i,multiplicity O (O i)=1) ∧
      2*Real.pi≤∑ i,endpointTotal C i) ∨
    ((used O).card=7 ∧ ∃o : Fin (atCap D cap).B, multiplicity O o=2 ∧
      (∀i,O i≠o → multiplicity O (O i)=1) ∧
      2*Real.pi≤2*t*ownerHalf (D:=atCap D cap) o+
        ∑ i,(if O i=o then 1-t else 1)*endpointTotal C i)

theorem original_endpoints (hb : D.B=16) (hm : D.m=26) (s8 : A.rim.size=8)
    (p : Prices) (mix : p.mix≤1000000) :
    (∃ e : Fin C.cycle.length ≃ Fin A.rim.size, ∀i,
      A.rim.vertex (e i)=C.cycle.vertex i ∧
      A.rim.vertex (finRotate A.rim.size (e i))=C.cycle.vertex (finRotate C.cycle.length i) ∧
      A.supportOwner (e i)=(C.support i).owner) ∧ paidEndpoints D cap C p := by
  obtain ⟨e,same⟩ := rim_equiv_labels D A hb cap hm C
  refine ⟨⟨e,same⟩,?_⟩
  have k : C.cycle.length=8 := (by
    simpa only [Fintype.card_fin] using Fintype.card_congr e : C.cycle.length=A.rim.size).trans s8
  let O := ownerLabel C
  have pool := repeat_budget (C:=C)
  have limit : (usedOwners C).card+(repeatedOwners C).card≤8 := pool.trans_eq k
  have valid := actual_supported_at (atCap D cap) C (b:=16) hb
  rw [k] at valid
  let K : Fin 9 := ⟨(usedOwners C).card,by omega⟩
  let v : Fin 9 := ⟨(repeatedOwners C).card,by omega⟩
  rcases support_choices K v valid with seven|eight
  · change (used O).card=7 at seven
    obtain ⟨o,rep,single⟩ := DiskCovering.N26.Lower.Residual.Star.GroupCircle.select_owner C k seven
    have mt : (p.mix:ℝ)≤1000000 := by exact_mod_cast mix
    have u : (p.mix/1000000:ℝ)∈Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), (div_le_iff₀ (by norm_num)).mpr (by linarith)⟩
    exact Or.inr ⟨seven,o,rep,single,blended C o u⟩
  · change (used O).card=8 at eight
    refine Or.inl ⟨eight,?_,endpoint_winding C⟩
    have card : Fintype.card (Fin C.cycle.length)=8 := by simp [k]
    have one : Fintype.card (Fin C.cycle.length)≤(used O).card+1 := by rw [card,eight]; decide
    intro i
    rcases mult_le_two O one (used_mem O i) with single|twice
    · exact single
    · have zero := repeated_count O one
      rw [card,eight] at zero
      norm_num at zero
      exact (zero twice).elim

/-- The same original cycle supplies the endpoint winding and the actual
repeated-owner cone for the eccentricity row's blend. -/
theorem actual_budget (hb : D.B=16) (hm : D.m=26) (s8 : A.rim.size=8)
    {u : Fin D.m} (extra : interiorSites D.center\originalBlock A.root={u})
    (single : deepSites D.center={A.root.val}) :
    ∃ row∈rows, located row (length (D.center A.root.val)/workingUpper) ∧
      ∃p,prices row=some p ∧ weighted D A p ∧ paidEndpoints D cap C p := by
  obtain ⟨row,member,hit,p,read,paid⟩ := actual_weighted D A extra cap single
  have mix := List.all_eq_true.mp all_mix row member
  have u : p.mix≤1000000 := of_decide_eq_true (by simpa only [mixOK,read] using mix)
  exact ⟨row,member,hit,p,read,paid,(original_endpoints D A cap C hb hm s8 p u).2⟩

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentDomain
