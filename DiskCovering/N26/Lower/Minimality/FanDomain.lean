module

public import DiskCovering.N26.Lower.Minimality.NineFans
meta import DiskCovering.N26.Lower.Minimality.NineFans

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.FanDomain
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N26.Lower.Minimality.OwnerCuts DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N26.Lower.Minimality.FullRim
open B15.Macro.Residual.B15Macro
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=15) (full : originalBlock A.root=interiorSites D.center)

def steps (i : Fin A.rim.size) := List.ofFn (DiskCovering.N26.Lower.Minimality.NineFans.width D A hb full i)
def fans (b : Fin A.rim.size) := List.ofFn (fun j : Fin A.rim.size => steps D A hb full (sector A b j.val))
def skipped := Finset.univ.filter (fun v : Steps A => DiskCovering.N26.Lower.Minimality.NineFans.width D A hb full v.1 v.2=2)

private theorem two_forward : ∀ a b : Fin 15, distance a b=2 → b=finRotate 15 (finRotate 15 a) := by native_decide
private theorem iterate_exact : ∀ a b : Fin 15, (finRotate 15)^[distance a b] a=b := by native_decide

theorem skipped_count (hR : R≤workingUpper) : (skipped D A hb full).card≤1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  let B := D.boundary
  let first := fun (z : Steps A) => A.ownerAt full z.1 z.2.castSucc
  let last := fun (z : Steps A) => A.ownerAt full z.1 z.2.succ
  have eq (z : Steps A) (hz : z∈skipped D A hb full) : last z=B.next (B.next (first z)) := by
    have general {n : Nat} (hn : n=15) (a b : Fin n) (hit : distance (finCongr hn a) (finCongr hn b)=2) :
        b=finRotate n (finRotate n a) := by subst n; exact two_forward a b hit
    have moved := general hb (first z) (last z) (Finset.mem_filter.mp hz).2
    simpa only [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate B)] using moved
  have start_mem (z : Steps A) (hz : z∈skipped D A hb full) : first z∈DiskCovering.N26.Lower.Minimality.BoundaryCaps26.earStarts B := by
    obtain ⟨f,shape,_⟩ := DiskCovering.N26.Lower.Minimality.NineFans.ear D A hb full hR z.1 z.2 (Finset.mem_filter.mp hz).2
    have ne : B.owner (B.next (B.next (first z)))≠B.owner (first z) :=
      B.owner_injective.ne (B.next_next_ne_self (by change 3≤D.B; omega) _)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,ne,f.witness,f.witness_mem D.normalizedCover.no_three_collinear _ (by rw [shape]; simp [first,B]),
      f.witness_mem D.normalizedCover.no_three_collinear _ (by rw [shape]; simp [first,B])⟩
  have one := DiskCovering.N26.Lower.Minimality.BoundaryCaps26.fifteen_at_most_one_two_step_chord D hR D.within_budget hb
  have same : first u=first v := Finset.card_le_one.mp one _ (start_mem _ hu) _ (start_mem _ hv)
  have finish : last u=last v := by rw [eq _ hu,eq _ hv,same]
  have directed (z : Steps A) : (B.owner (first z), B.owner (last z))∈directedEdges (positiveTriangle (A.middleFace z.1 z.2)) := by
    have row := DiskCovering.N26.Lower.Minimality.NineFans.row D A hb full z.1 z.2
    dsimp only at row
    rw [DiskCovering.N26.Lower.Minimality.NineFans.owner_site D A hb full,DiskCovering.N26.Lower.Minimality.NineFans.owner_site D A hb full] at row
    exact row.2
  apply A.middle_injective full
  apply directed_edge_unique D.normalizedCover _ _ _ (directed u)
  simpa only [←same,←finish] using directed v

theorem step_sum (hR : R≤workingUpper) (i : Fin A.rim.size) :
    (steps D A hb full i).sum=DiskCovering.N26.Lower.Minimality.EightSteps.step D A hb i := by
  rw [steps,List.sum_ofFn]
  exact (DiskCovering.N26.Lower.Minimality.NineFans.total D A hb full hR i).1

theorem «macro» (hR : R≤workingUpper) (b : Fin A.rim.size) :
    (fans D A hb full b).map List.sum=DiskCovering.N26.Lower.Minimality.NineRings.word D A hb b := by
  rw [fans,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  exact step_sum D A hb full hR _

theorem budget (hR : R≤workingUpper) (hm : D.m=26) (b : Fin A.rim.size) :
    (fans D A hb full b).length=A.rim.size ∧
    ((fans D A hb full b).map List.sum).sum=15 ∧
    ∀ w∈fans D A hb full b, w.sum≤4 ∧ ∀ x∈w,x=1 ∨ x=2 := by
  refine ⟨by simp [fans],by rw [«macro» D A hb full hR]; exact DiskCovering.N26.Lower.Minimality.NineRings.sum D A hb hR hm b,?_⟩
  intro w hw
  obtain ⟨i,ei⟩ := List.mem_ofFn.mp hw
  subst w
  refine ⟨(step_sum D A hb full hR _).le.trans (DiskCovering.N26.Lower.Minimality.NineFans.total D A hb full hR _).2,?_⟩
  intro x hx
  obtain ⟨j,ej⟩ := List.mem_ofFn.mp hx
  exact ej ▸ DiskCovering.N26.Lower.Minimality.NineFans.micro D A hb full hR _ j

theorem «prefix» (i : Fin A.rim.size) (j : Nat) (h : j≤A.advance i) :
    DiskCovering.N26.Lower.Minimality.NineFans.ownerAt D A hb full i ⟨j,by omega⟩=
      (finRotate 15)^[advanceBefore (steps D A hb full i) j]
        (DiskCovering.N26.Lower.Minimality.EightOrder.mark D hb A (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) := by
  induction j with
  | zero =>
    simp only [advanceBefore,Function.iterate_zero_apply]
    have zero : (⟨0,by omega⟩ : Fin (A.advance i+1))=0 := Fin.ext (by simp)
    rw [zero]
    exact congrArg (finCongr hb) (A.ownerAt_first full i)
  | succ j ih =>
    let a : Fin (A.advance i) := ⟨j,by omega⟩
    have prev := ih (by omega)
    have eq := iterate_exact (DiskCovering.N26.Lower.Minimality.NineFans.ownerAt D A hb full i a.castSucc) (DiskCovering.N26.Lower.Minimality.NineFans.ownerAt D A hb full i a.succ)
    change (finRotate 15)^[DiskCovering.N26.Lower.Minimality.NineFans.width D A hb full i a] (DiskCovering.N26.Lower.Minimality.NineFans.ownerAt D A hb full i a.castSucc)=_ at eq
    have entry : ((steps D A hb full i)[j]?).getD 0=DiskCovering.N26.Lower.Minimality.NineFans.width D A hb full i a := by
      have bound : j<A.advance i := a.isLt
      rw [steps,List.getElem?_ofFn,dite_eq_left bound,Option.getD_some]
    change DiskCovering.N26.Lower.Minimality.NineFans.ownerAt D A hb full i a.castSucc=_ at prev
    rw [advanceBefore,entry,Nat.add_comm (advanceBefore (steps D A hb full i) j),
      Function.iterate_add_apply,←prev]
    exact eq.symm

end
end DiskCovering.N26.Lower.Minimality.FanDomain
