module

public import DiskCovering.N27.Lower.Residual.CellIncidence
public import DiskCovering.N27.Lower.Classification.BoundarySourceRealization

@[expose] public section

/-! Exact negative cycles made of proved physical path rows.

The finite checker cancels every coefficient of the ONE common turn vector.
Each retained row is separately derived from its literal required-arm path,
or from a consecutive-gap bound.  No input supplies the angular inequality
itself.  In particular, repeated source labels keep one physical center,
anchor, and common face witness throughout the entire certificate.
-/
namespace DiskCovering.N27.Lower.Residual.ActualPathFarkas
open DiskCovering.N27.Root (upperRadius)
open DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.N27.Lower.Residual.CompetitorGeometry DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open scoped BigOperators

structure Certificate (B : ℕ) where
  data : Data
  count : ℕ
  rules : Fin count → Rule data B

namespace Certificate

def check {B : ℕ} (c : Certificate B) : Bool :=
  c.data.check && SourcePathDomain.Cyclic.check B && decide (
    (∀ i,(c.rules i).check=true) ∧
    (∀ j : Fin B, (∑ i,SourcePathDomain.Cyclic.coefficient (c.rules i).row.left
      (c.rules i).row.right j)=0) ∧
    (∑ i,(c.rules i).row.upper)<0)

noncomputable section

theorem check_sound {B n : ℕ} (c : Certificate B) (hc : c.check=true)
    (p : Placement n) (centers : Fin n → Point) (s : ℝ)
    (hs : 0≤s) (hsU : s≤upperRadius) (hp : p.Premises c.data centers s)
    (turn : Fin B → ℝ) (hturn : SourcePathDomain.Cyclic.Domain turn)
    (ha : ∀ i : Fin B,p.anchors i.val=unitPoint (2*Real.pi*turn i)) : False := by
  have hh : c.data.check=true ∧ SourcePathDomain.Cyclic.check B=true ∧
      (∀ i,(c.rules i).check=true) ∧
      (∀ j : Fin B,(∑ i,SourcePathDomain.Cyclic.coefficient (c.rules i).row.left
        (c.rules i).row.right j)=0) ∧
      (∑ i,(c.rules i).row.upper)<0 := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
  obtain ⟨_,hcyclic,hrules,hflow,hstrict⟩ := hh
  have hrow (i : Fin c.count) : (c.rules i).row.Holds turn :=
    (c.rules i).check_sound (hrules i) hcyclic p centers s hs hsU hp turn hturn ha
  have hflowR (j : Fin B) :
      (∑ i,(SourcePathDomain.Cyclic.coefficient (c.rules i).row.left
        (c.rules i).row.right j : ℝ))=0 := by
    exact_mod_cast hflow j
  have hcancel : (∑ i,(turn (c.rules i).row.right-turn (c.rules i).row.left))=0 := by
    calc
      _ = ∑ i,∑ j,(SourcePathDomain.Cyclic.coefficient (c.rules i).row.left
          (c.rules i).row.right j : ℝ)*turn j := by
        apply Finset.sum_congr rfl
        intro i _
        exact (SourcePathDomain.Cyclic.coefficient_action turn _ _).symm
      _ = ∑ j,(∑ i,(SourcePathDomain.Cyclic.coefficient (c.rules i).row.left
          (c.rules i).row.right j : ℝ))*turn j := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = 0 := by simp only [hflowR,zero_mul,Finset.sum_const_zero]
  have hsum : (∑ i,(turn (c.rules i).row.right-turn (c.rules i).row.left))≤
      ∑ i,((c.rules i).row.upper : ℝ) :=
    Finset.sum_le_sum (fun i _ => hrow i)
  have hstrictR : (∑ i,((c.rules i).row.upper : ℝ))<0 := by
    exact_mod_cast hstrict
  rw [hcancel] at hsum
  exact (not_lt_of_ge hsum) hstrictR

theorem excluded {R : ℝ} {n : ℕ} (c : Certificate (n+1))
    (checked : c.check=true) (C : ActualCompetitor R)
    (hc : C.ownerCycle.count=n+1)
    (frame : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) (hf : frame.Valid)
    (I : FramedIncidence C hc c.data frame) : False := by
  have hframe : frame.check=true := by
    simpa only [DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data.check,decide_eq_true_eq] using hf
  exact c.check_sound checked I.normalizedPlacement
    (CompetitorGeometry.FramedIncidence.centers C hc frame) C.coveringRadius C.radius_nonneg C.below_upper.le
    I.normalizedPremises (DiskCovering.N27.Lower.Residual.SourcePhysical.turns (CompetitorGeometry.FramedIncidence.coordinates C hc frame))
    (CompetitorGeometry.FramedIncidence.normalizedDomain hframe) (I.normalizedAnchor hframe)

/-- A convenient source-map entry point.  Both the negative-cycle rows and
their common-cell incidence are transported by the same checked owner frame. -/
theorem faces_excluded {R : ℝ} {n : ℕ} (c : Certificate (n+1))
    (checked : c.check=true) (C : ActualCompetitor R)
    (hc : C.ownerCycle.count=n+1)
    (owner : Fin (n+1) ≃ Fin (n+1))
    (frame : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) (hframe : frame.Valid)
    (faces : Finset (Finset ℕ)) (map : DiskCovering.N27.Lower.Residual.SourceGraphMap.Map 27)
    (hmap : map.check (Classification.BoundarySourceRealization.faceGraph owner frame faces) c.data=true)
    (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ j : Fin (n+1),vertex (Classification.BoundarySourceRealization.ownerLabel j)=
      DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C hc (owner j))
    (hf : Classification.BoundarySourceRealization.FacesRealized C vertex faces) : False := by
  let actual := Classification.BoundarySourceRealization.facesRealization C hc owner frame faces vertex ho hf
  exact c.excluded checked C hc frame hframe (actual.incidence map c.data hmap)

end
end Certificate



end DiskCovering.N27.Lower.Residual.ActualPathFarkas
