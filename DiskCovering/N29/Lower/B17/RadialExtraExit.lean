module

public import DiskCovering.N29.Lower.B17.RadialExtraFixed

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle Classification.TenInnerRadial
open scoped BigOperators Classical
noncomputable section

def ordinarySites (a b : Fin 2) := (rest a).erase (deep b)
def markedSites (a b : Fin 2) := (marked a).erase (deep b)
theorem vertices (a b : Fin 2) (ne : a≠b) : deep b∈rest a ∧ deep b∈marked a ∧
    (ordinarySites a b).card=27 ∧ (markedSites a b).card=5 := by fin_cases a <;> fin_cases b <;> first | contradiction | decide

noncomputable def remainingMass (z : Fin 29→Point) (a b : Fin 2) :=
  (∑ j∈ordinarySites a b,fixedMass (length (z j)))+(∑ j : Fin 17,rimMass (length (z (site j.val))))+
    ∑ j∈markedSites a b,(lam:ℝ)*harmonic (z j) (z (deep a))
def placed {n : Nat} (d : Fin n→Point) (label : Fin 29 ↪ Fin n) : Prop :=
  ∃ a b : Fin 2,a≠b ∧ length (pairAt d label a)≤E ∧ A<length (pairAt d label b) ∧
    (demand:ℝ)*Real.pi-(cap:ℝ)≤remainingMass (scaledSite d label) a b

theorem original_net {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) {i : Nat}
    (hit : words[i]?=some T.word) (special : Fan.B17Unit22.FanFine.isRadial T.word i=true) (out : DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.outlier d T.label) :
    placed d T.label := by
  obtain ⟨a,b,ne,near,far,high,paid⟩ := original_supply D.incidences.recurs L.covering hu hit special out T.arcs T.faces_mem
  refine ⟨a,b,ne,near,far,?_⟩
  let z := scaledSite d T.label
  have debt := original_budget T L hu special a near
  have parts := vertices a b ne
  have A := Finset.sum_erase_add (rest a) (fun j => fixedMass (length (z j))) parts.1
  have B := Finset.sum_erase_add (marked a) (fun j => (lam:ℝ)*harmonic (z j) (z (deep a))) parts.2.1
  change fixedMass (length (z (deep b)))+(lam:ℝ)*harmonic (z (deep b)) (z (deep a))≤(cap:ℝ) at paid
  change (demand:ℝ)*Real.pi≤(∑ j∈rest a,fixedMass (length (z j)))+(∑ j : Fin 17,rimMass (length (z (site j.val))))+
      ∑ j∈marked a,(lam:ℝ)*harmonic (z j) (z (deep a)) at debt
  change (demand:ℝ)*Real.pi-(cap:ℝ)≤_
  unfold remainingMass ordinarySites markedSites
  linarith only [A,B,debt,paid]

end
end DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra
