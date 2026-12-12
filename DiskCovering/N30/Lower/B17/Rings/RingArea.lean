module

public import DiskCovering.N30.Lower.B17.Rings.RingRows
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalTerms

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Rings.RingArea
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.N30.Lower.B17.Rings.RingRows DiskCovering.N30.Lower.B17.Rings.RingMesh
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators

structure Packet where
  cells : Fin 41→Fin 3→Fin 30
  rodGrid : ℕ
  rod : Array ℕ
  pinGrid : ℕ
  pin : Array ℤ

def rodPrice (p : Packet) (n : ℕ) : ℚ := (p.rod.getD n 0:ℚ)/p.rodGrid
def pinPrice (p : Packet) (j : Fin 17) : ℚ := (p.pin.getD j.val 0:ℚ)/p.pinGrid
def pinRows (p : Packet) : List (Classification.UnifiedKernels.HermitianBudget.Row 88) :=
  (List.finRange 17).flatMap fun i=>[Classification.UnifiedKernels.HermitianBudget.rodRow (pinNode i) (centerNode (ownerId i)) (rodPrice p (2*i.val)) 1,
    Classification.UnifiedKernels.HermitianBudget.rodRow (pinNode i) (centerNode (ownerId (i+1))) (rodPrice p (2*i.val+1)) 1]
def faceRows (p : Packet) : List (Classification.UnifiedKernels.HermitianBudget.Row 88) :=
  (List.finRange 41).flatMap fun i=>(List.finRange 3).map fun j=>
    Classification.UnifiedKernels.HermitianBudget.rodRow (faceNode i) (centerNode (p.cells i j))
      (rodPrice p (34+3*i.val+j.val)) 1
def unitRows (p : Packet) : List (Classification.UnifiedKernels.HermitianBudget.Row 88) :=
  (List.finRange 17).map fun i=>Classification.UnifiedKernels.HermitianBudget.pinRow (pinNode i) (pinPrice p i)
def system (p : Packet) := (pinRows p ++ faceRows p) ++ unitRows p
def objective := Classification.UnifiedKernels.OriginalTerms.polygon (n:=88) 0 ((List.finRange 17).map fun i=>(pinNode i,pinNode (i+1)))

def accept (p : Packet) : Bool :=
  decide (0<p.rodGrid ∧ p.rodGrid≤1024 ∧ 0<p.pinGrid ∧ p.rod.size=157 ∧ p.pin.size=17) &&
  Classification.UnifiedKernels.HermitianBudget.check upperRadiusQ DiskCovering.N30.Lower.B17.FourDeep.anchorFloor (system p) objective

theorem local_sound (p : Packet) (ok : accept p=true) (z : Fin 88→Point)
    (pins : ∀i,sqNorm (z (pinNode i))=1)
    (before : ∀i,sqDist (z (pinNode i)) (z (centerNode (ownerId i)))≤(upperRadiusQ:ℝ)^2)
    (after : ∀i,sqDist (z (pinNode i)) (z (centerNode (ownerId (i+1))))≤(upperRadiusQ:ℝ)^2)
    (faces : ∀i j,sqDist (z (faceNode i)) (z (centerNode (p.cells i j)))≤(upperRadiusQ:ℝ)^2)
    (floor : (DiskCovering.N30.Lower.B17.FourDeep.anchorFloor:ℝ)≤(1/2)*∑i : Fin 17,cross (z (pinNode i)) (z (pinNode (i+1)))) : False := by
  apply Classification.UnifiedKernels.HermitianBudget.sound upperRadiusQ DiskCovering.N30.Lower.B17.FourDeep.anchorFloor _ _ (Bool.and_eq_true_iff.mp ok).2 z
  · intro r hr
    have rod (a b : Fin 88) (q : ℚ) (h : sqDist (z a) (z b)≤(upperRadiusQ:ℝ)^2) :
        Classification.UnifiedKernels.HermitianBudget.Realizes upperRadiusQ z (Classification.UnifiedKernels.HermitianBudget.rodRow a b q 1) := by
      simpa [Classification.UnifiedKernels.HermitianBudget.rodRow,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,Classification.UnifiedKernels.HermitianBudget.Realizes,
        Energy.Schur.Exact.HermitianSchur.eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using h
    simp only [system,List.mem_append] at hr
    rcases hr with (hp|hf)|hu
    · obtain ⟨i,_,hr⟩:=List.mem_flatMap.mp hp
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
      rcases hr with rfl|rfl
      · exact rod _ _ _ (before i)
      · exact rod _ _ _ (after i)
    · obtain ⟨i,_,hr⟩:=List.mem_flatMap.mp hf
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp hr
      exact rod _ _ _ (faces i j)
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp hu
      exact Classification.UnifiedKernels.HermitianBudget.pin_at_unit _ _ _ _ (pins i)
  · rw [objective,Classification.UnifiedKernels.OriginalTerms.eval_polygon]
    simpa only [List.map_map,Function.comp_apply,Rat.cast_zero,zero_div,zero_mul,mul_zero,add_zero,
      ←List.ofFn_eq_map,List.map_ofFn,List.sum_ofFn,div_eq_mul_inv,one_mul,←Finset.mul_sum,←Finset.sum_mul,mul_comm] using floor

open scoped Classical
noncomputable section
variable {k : ℕ} [NeZero k] {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k)
variable (hb : M.diagram.B=17) (p : Motion k) (inside : Fin 13→Fin M.diagram.m)
local notation "D" => M.diagram

/-- Every accepted shared price on an original receiver ring debits only the physical
17 anchor pairs and the 41 original triangular witnesses of the current strict cover. -/
theorem physical (ts : Finset (Finset (Fin 13)))
    (core : ts.image (Finset.image inside)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D))
    (shell : ∀j : Fin k,inside (shellLabel j)=P.vertex (receiver hk p j))
    (w : Code k) (net : Mesh M P hk hb p w) (packet : Packet) (ok : accept packet=true)
    (select : Fin 41→DiskCovering.N30.Lower.B17.Rings.RingRows.Row k) (good : ∀i,(select i).good w ts=true)
    (rows : ∀i j,packet.cells i j=(select i).corners w j) : False := by
  let face (i : Fin 41):=actual_face M P hk hb p inside ts core shell w net (select i) (good i)
  let fs (i : Fin 41):= (face i).choose
  let z:=points M P hk hb p inside fs
  have hU : M.diagram.rho^2≤(upperRadiusQ:ℝ)^2 := by
    have le:M.diagram.rho≤upperRadius:=(M.diagram.rho_lt.trans radius_lt_upperRadius).le
    exact pow_le_pow_left₀ M.diagram.radius_nonneg le 2
  apply local_sound packet ok z
  · intro i;rw [show z (pinNode i)=_ from points_pin M P hk hb p inside fs i,pinPoint,mirror_unit]
    exact (net.pins i).1
  · intro i
    rw [show z (pinNode i)=_ from points_pin M P hk hb p inside fs i,
      show z (centerNode (ownerId i))=_ from points_center M P hk hb p inside fs _,pinPoint,mirror_dist,outer_name]
    exact (net.pins i).2.1.trans hU
  · intro i
    rw [show z (pinNode i)=_ from points_pin M P hk hb p inside fs i,
      show z (centerNode (ownerId (i+1)))=_ from points_center M P hk hb p inside fs _,pinPoint,mirror_dist,outer_name]
    exact (net.pins i).2.2.trans hU
  · intro i j
    rw [rows,show z (faceNode i)=_ from points_face M P hk hb p inside fs _,
      show z (centerNode ((select i).corners w j))=_ from points_center M P hk hb p inside fs _,mirror_dist]
    exact (M.diagram.witness_rods (fs i) ((face i).choose_spec j)).trans hU
  · simpa only [z,points_pin] using pin_area M P hk hb p

end
end DiskCovering.N30.Lower.B17.Rings.RingArea
