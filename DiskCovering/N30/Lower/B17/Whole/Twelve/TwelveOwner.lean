module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N30.Lower.Classification Classification.TwoFanFootprints DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B17.OneDeep
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (z : Fin M.diagram.m)

def count (o : Fin M.diagram.B) (k : OneDeep.EdgeGroups.Kind) := OneDeep.EdgeGroups.group M.diagram P z o k
def theta (o : Fin M.diagram.B) : ℝ := DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.theta (count M P z o .neighbors)
  (count M P z o .exterior) (count M P z o .mixed)
def eta (o : Fin M.diagram.B) : ℝ := DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.eta (count M P z o .neighbors)
  (count M P z o .exterior) (count M P z o .mixed)
def q (o : Fin M.diagram.B) : ℝ := 1-eta M P z o / DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu

theorem theta_range (o : Fin M.diagram.B) : theta M P z o∈Set.Icc (0:ℝ) DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w :=
  DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.theta_range _ _ _

theorem q_range (o : Fin M.diagram.B) : q M P z o∈Set.Icc (0:ℝ) 1 := by
  have h := DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.eta_range (count M P z o .neighbors)
    (count M P z o .exterior) (count M P z o .mixed)
  change eta M P z o∈Set.Icc (0:ℝ) DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu at h
  have pos : 0<DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu := by norm_num [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu]
  have hi := (div_le_one pos).mpr h.2
  have lo := div_nonneg h.1 pos.le
  unfold q
  exact ⟨by linarith only [hi],by linarith only [lo]⟩

/-- A boundary owner supporting no shell edge still receives its own actual boundary and test-circle bill. -/
theorem empty_owner (o : Fin M.diagram.B) (no : B16.OneDeep.edges M.diagram P o=∅) :
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerBill M P z (theta M P z) (q M P z) o ≤ DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.price M P z o := by
  have noEdge (i : Fin P.size) : owner M.diagram P i≠o := by
    intro eq
    have yes : i∈B16.OneDeep.edges M.diagram P o := Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
    rw [no] at yes
    exact Finset.notMem_empty _ yes
  have legs (i : Fin P.size) : OneDeep.GroupWindow.legs M.diagram P o i=0 := by
    simp [OneDeep.GroupWindow.legs,noEdge]
  have zero (k : OneDeep.EdgeGroups.Kind) : OneDeep.EdgeGroups.group M.diagram P z o k=0 := by
    simp [OneDeep.EdgeGroups.group,no]
  have t0 : theta M P z o=0 := by simp [theta,count,zero,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.theta]
  have e0 : eta M P z o=0 := by simp [eta,count,zero,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.eta]
  have q1 : q M P z o=1 := by simp [q,e0]
  have sh (i : Fin P.size) : OneDeep.GroupWindow.share M.diagram P z o i=0 := by simp [OneDeep.GroupWindow.share,legs]
  have src : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.source M P z (q M P z) o=0 := by simp [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.source,q1,sh]
  have share : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.shellShare M P o=0 := by simp [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.shellShare,legs]
  have rim : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.rim M P (theta M P z) o=0 := by
    simp [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.rim,t0,OneDeep.MixedRim.totalFee,no]
  let t:=length (scaledSite M.diagram (M.diagram.boundary.owner o))
  have ob:=OneDeep.Eleven.owner_range M o
  have tp : 0<t := lt_of_lt_of_le (by norm_num [OneDeep.Eleven.Scalar.Q] : (0:ℝ)<((OneDeep.Eleven.Scalar.Q-1 : ℚ):ℝ)) ob.1
  have bill:=OneDeep.Eleven.Scalar.check_sound tp 7 ob DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.empty_checked
  rw [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.owner_eq] at bill
  simpa [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerBill,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.price,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerPhi,src,share,rim,zero,t] using bill

/-- Summing the prices of the actual owners eliminates their arbitrary order. -/
theorem excludes_of_prices (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=12)
    (whole : originalBlock M.root=M.diagram.interiorSites) (shape : Classification.OriginalShape.Shape M P)
    (one : ∀ x : Fin M.diagram.m,deepSites M.diagram.center={x} → OneDeep.EdgeGroups.total M.diagram P x .exterior≤1)
    (paid : ∀x : Fin M.diagram.m,deepSites M.diagram.center={x} → ∀o : Fin M.diagram.B,
      (B16.OneDeep.edges M.diagram P o).Nonempty →
      DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerBill M P x (theta M P x) (q M P x) o≤DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.price M P x o) : False := by
  obtain ⟨x,single,counts,_,window⟩ := DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveLedger.physical M P hm hb whole shape hk
  have bound := DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.lower M P whole shape (by omega) single window
    (theta M P x) (q M P x) (theta_range M P x) (q_range M P x)
  have each (o : Fin M.diagram.B) :
      DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerBill M P x (theta M P x) (q M P x) o≤DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.price M P x o := by
    by_cases h : (B16.OneDeep.edges M.diagram P o).Nonempty
    · exact paid x single o h
    · exact empty_owner M P x o (Finset.not_nonempty_iff_eq_empty.mp h)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun o _=>each o)
  rw [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.pooled M P hb x] at sum
  dsimp only at counts
  obtain ⟨_,upper,_,first,second⟩ := counts
  have impossible:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveLedger.mass_gap upper (one x single) first second
  linarith only [bound,sum,impossible]

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner
