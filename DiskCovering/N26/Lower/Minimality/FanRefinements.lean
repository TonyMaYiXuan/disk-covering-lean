module

public import DiskCovering.N26.Lower.Minimality.FanTransport

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.FanRefinements
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality.FullRim DiskCovering.N26.Lower.Minimality.FanDomain B15.Macro.Residual.B15Macro
open scoped Classical BigOperators
noncomputable section

def single : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => [[1]]
  | n+2 => (single (n+1)).map (1::·) ++ (single n).map (2::·)

theorem single_complete (ws : List Nat) (valid : ∀ x∈ws,x=1 ∨ x=2) : ws∈single ws.sum := by
  induction ws with
  | nil => simp [single]
  | cons x xs ih =>
    have tail := ih (fun y hy => valid y (.tail _ hy))
    rcases valid x (.head _) with rfl|rfl
    · rw [List.sum_cons,Nat.add_comm]
      cases len : xs.sum with
      | zero =>
        have eq : xs=[] := by simpa only [len,single,List.mem_singleton] using tail
        simp [eq,single]
      | succ n =>
        rw [single]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨xs,by simpa only [len] using tail,rfl⟩)
    · rw [List.sum_cons,Nat.add_comm,single]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨xs,tail,rfl⟩)

def products : List Nat → List (List (List Nat))
  | [] => [[]]
  | n::ns => (single n).flatMap fun a => (products ns).map (a::·)

theorem complete_product (rows : List (List Nat)) (valid : ∀ w∈rows,∀ x∈w,x=1 ∨ x=2) :
    rows∈products (rows.map List.sum) := by
  induction rows with
  | nil => simp [products]
  | cons row tail ih =>
    apply List.mem_flatMap.mpr
    exact ⟨row,single_complete row (valid row (.head _)),List.mem_map.mpr
      ⟨tail,ih (fun t ht => valid t (.tail _ ht)),rfl⟩⟩

def flags (w : List Nat) : Nat := (w.map (fun t => if t=2 then 1 else 0)).sum
def capCount (w : List (List Nat)) : Nat := (w.map flags).sum
def refinements (word : List Nat) := (products word).filter (fun m => decide (capCount m≤1))

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=15) (full : originalBlock A.root=interiorSites D.center)

theorem exact_count (b : Fin A.rim.size) : capCount (fans D A hb full b)=(skipped D A hb full).card := by
  let score := fun i : Fin A.rim.size =>
    ∑ j : Fin (A.advance i), if DiskCovering.N26.Lower.Minimality.NineFans.width D A hb full i j=2 then 1 else 0
  have eq : capCount (fans D A hb full b)=∑ i : Fin A.rim.size, score (rotateAt b i) := by
    simp only [capCount,fans,steps,List.map_ofFn,List.sum_ofFn,flags,Function.comp_apply,score,sector,rotateAt]
  have rearrange : (∑ i,score (rotateAt b i))=∑ i,score i :=
    (Equiv.ofBijective (rotateAt b) (rotateAt_bijective b)).sum_comp score
  rw [eq,rearrange,skipped,Finset.card_filter]
  change (∑ i,∑ j,if DiskCovering.N26.Lower.Minimality.NineFans.width D A hb full i j=2 then 1 else 0)=
    ∑ u : Steps A, if DiskCovering.N26.Lower.Minimality.NineFans.width D A hb full u.1 u.2=2 then 1 else 0
  exact (Fintype.sum_sigma (fun u : Steps A => if DiskCovering.N26.Lower.Minimality.NineFans.width D A hb full u.1 u.2=2 then 1 else 0)).symm

/-- All refinements of an actual macro can now be enumerated in integers.
The distinct original two-step chord bound is applied after all two-step
occurrences have been counted in the same ring. -/
theorem contains (hR : R≤workingUpper) (hm : D.m=26) (b : Fin A.rim.size) :
    fans D A hb full b∈refinements (DiskCovering.N26.Lower.Minimality.NineRings.word D A hb b) := by
  obtain ⟨_,_,rows⟩ := budget D A hb full hR hm b
  have prod := complete_product (fans D A hb full b) (fun w hw => (rows w hw).2)
  rw [«macro» D A hb full hR b] at prod
  apply List.mem_filter.mpr
  exact ⟨prod,decide_eq_true ((exact_count D A hb full b).symm ▸ skipped_count D A hb full hR)⟩

end
end DiskCovering.N26.Lower.Minimality.FanRefinements
