module

public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical
public import DiskCovering.N27.Lower.Residual.PhaseSupportGap

@[expose] public section

/-!
The arbitrary-owner version of the ordinary-source bridge.  It uses the
same actual responsibility angles, common phase and physical center map as
the phase bridge, while consuming a rational harmonic certificate on its
complete radian deficit simplex.  There is no hypothesis asserting that
the source's continuous energy inequality is valid.
-/
namespace DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual
open DiskCovering.N27.Root (upperRadiusQ upperRadius)
open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical DiskCovering.N27.Lower.Residual.OrdinaryEnergy
open DiskCovering.Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators
noncomputable section

def deficits {B : ℕ} (g : Fin B → ℝ) : Fin B → ℝ := fun i => (cap : ℝ)-g i

theorem deficits_domain {B : ℕ} {g : Fin B → ℝ} (hg : Domain cap g) :
    Deficits (deficits g) := by
  constructor
  · intro i
    have h := hg.1 i
    dsimp [deficits]
    constructor <;> linarith
  · simp only [deficits,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hg.2]

private theorem prefixAt_const {B : ℕ} (c : ℝ) (m : ℕ) (hm : m≤B) :
    DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt (fun _ : Fin B => c) m=(m : ℝ)*c := by
  induction m with
  | zero => simp [DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt_zero]
  | succ m ih =>
    rw [DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt_succ _ m (by omega),ih (by omega)]
    push_cast
    ring

private theorem prefixAt_sub {B : ℕ} (f g : Fin B → ℝ) (m : ℕ) :
    DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt (fun i => f i-g i) m=
      DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt f m-DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt g m := by
  unfold DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem deficit_angles {B : ℕ} (g : Fin B → ℝ) (i : Fin B) :
    DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.angles (deficits g) i=DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.anglePrefix g i := by
  have hd : DiskCovering.N27.Lower.Residual.OrdinaryEnergy.dot (DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.prefix i) (deficits g)=
      DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt (deficits g) i.val := by
    unfold DiskCovering.N27.Lower.Residual.OrdinaryEnergy.dot DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.prefix DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  rw [DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.angles,hd,DiskCovering.N27.Lower.Residual.PhaseFrame.prefix_eq_prefixAt]
  change (i.val : ℝ)*(cap : ℝ)-
    DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt (fun j => (cap : ℝ)-g j) i.val=
      DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt g i.val
  rw [prefixAt_sub,prefixAt_const _ _ i.isLt.le]
  ring

private theorem reflect_twice (reverse : Bool) (p : Point) :
    reflect reverse (reflect reverse p)=p := by
  cases reverse <;> simp [reflect]

theorem actual_anchor_framed_of {n : ℕ}
    (anchor : Fin (n+1) → Point) (g : Fin (n+1) → ℝ) (φ : ℝ)
    (hgsum : ∑ i, g i = 2*Real.pi)
    (hanchor : ∀ i, anchor i = circle (φ+DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.anglePrefix g i))
    (frame : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) (hf : frame.Valid) (i : Fin (n+1)) :
    anchor (frame.anchor i) =
      (Real.cos (framedAngle (φ+DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.anglePrefix g frame.base)
        frame.reverse (DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.angles (deficits (fun j => g (frame.gap j))) i)),
       Real.sin (framedAngle (φ+DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.anglePrefix g frame.base)
        frame.reverse (DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.angles (deficits (fun j => g (frame.gap j))) i))) := by
  rw [hanchor (frame.anchor i), deficit_angles]
  have ht := circle_transport frame hf g hgsum φ i
  have hh := congrArg (reflect frame.reverse) ht
  rw [reflect_twice, reflect_circle] at hh
  change circle (φ+DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.anglePrefix g (frame.anchor i))=_
  rw [hh]
  apply congrArg circle
  cases hr : frame.reverse <;>
    simp [DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data.sign, framedAngle, hr] ; ring

variable {R : ℝ} {n : ℕ} (C : ActualCompetitor R)

theorem actual_domain (hc : C.ownerCycle.count=n+1) :
    Domain cap (DiskCovering.N27.Lower.Residual.PhaseSupportGap.gaps C hc) := DiskCovering.N27.Lower.Residual.PhaseSupportGap.actual_domain C hc

theorem actual_anchor_framed (hc : C.ownerCycle.count=n+1)
    (frame : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) (hf : frame.Valid) (i : Fin (n+1)) :
    DiskCovering.N27.Lower.Residual.CompetitorGeometry.anchor C hc (frame.anchor i)=
      (Real.cos (framedAngle
        (DiskCovering.N27.Lower.Residual.PhaseSupportGap.phase C hc+
          DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.anglePrefix (DiskCovering.N27.Lower.Residual.PhaseSupportGap.gaps C hc) frame.base)
        frame.reverse
        (DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.angles
          (deficits (fun j => DiskCovering.N27.Lower.Residual.PhaseSupportGap.gaps C hc (frame.gap j))) i)),
       Real.sin (framedAngle
        (DiskCovering.N27.Lower.Residual.PhaseSupportGap.phase C hc+
          DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.anglePrefix (DiskCovering.N27.Lower.Residual.PhaseSupportGap.gaps C hc) frame.base)
        frame.reverse
        (DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.angles
          (deficits (fun j => DiskCovering.N27.Lower.Residual.PhaseSupportGap.gaps C hc (frame.gap j))) i))) :=
  actual_anchor_framed_of (DiskCovering.N27.Lower.Residual.CompetitorGeometry.anchor C hc)
    (DiskCovering.N27.Lower.Residual.PhaseSupportGap.gaps C hc) (DiskCovering.N27.Lower.Residual.PhaseSupportGap.phase C hc)
    (actual_domain C hc).2 (DiskCovering.N27.Lower.Residual.PhaseSupportGap.anchor_circle C hc) frame hf i

/-- A checked finite source and its one physical incidence exclude the
actual competitor, at any owner count.  The complete continuous domain
and its angle binding are constructed from that competitor here. -/
theorem excluded (hc : C.ownerCycle.count=n+1)
    (entry : DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.Entry (n+1))
    (checked : entry.check (upperRadiusQ^2)=true)
    (frame : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) (hf : frame.Valid)
    (I : DiskCovering.N27.Lower.Residual.CompetitorGeometry.FramedIncidence C hc entry.certificate.data frame) : False := by
  let g := fun j => DiskCovering.N27.Lower.Residual.PhaseSupportGap.gaps C hc (frame.gap j)
  let x := deficits g
  have hg : Domain cap g := frame.domain hf (actual_domain C hc)
  have hx : Deficits x := deficits_domain hg
  have hs : C.coveringRadius^2≤((upperRadiusQ^2 : ℚ) : ℝ) := by
    have h := mul_self_le_mul_self C.radius_nonneg C.below_upper.le
    simpa only [upperRadius,Rat.cast_pow,pow_two,Rat.cast_mul] using h
  apply entry.certificate.sound_framed (upperRadiusQ^2) checked C.centers
    I.placement C.coveringRadius x
    (DiskCovering.N27.Lower.Residual.PhaseSupportGap.phase C hc+
      DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.anglePrefix (DiskCovering.N27.Lower.Residual.PhaseSupportGap.gaps C hc) frame.base)
    frame.reverse I.toCellIncidence.premises _ hx hs
  intro j
  rw [I.anchors]
  exact actual_anchor_framed C hc frame hf j

end
end DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual
