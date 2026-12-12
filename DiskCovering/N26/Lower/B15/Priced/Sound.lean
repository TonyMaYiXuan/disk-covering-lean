module

public import DiskCovering.N26.Lower.B15.Priced.Budgets
public import DiskCovering.N26.Lower.B15.Priced.Prices.Catalog
public import DiskCovering.N26.Lower.Minimality.NineRings

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (Rotation length length_sq sqNorm)
open Macro.Residual.B15Macro DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Minimality Minimality.FullRim Minimality.OriginalAreaLedger
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Energy.Schur.Exact.HermitianSchur
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary)
  (p : Packet) (T : Realization D p.spec.chart.pattern)

/-- After identifying the literal labels on the original rim it suffices to
transport three oriented polygon sums. The prices, radial inequalities,
and common-circle rotations are proved independently below. -/
structure Identification (hb : D.B=15) (b : Fin A.rim.size) : Prop where
  label : T.label=labels D A hb (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim b)) b A.root.val
  owner : ∀ ref, eval (points T ref) (formArea owners)=ownerArea D
  shell : ∀ ref, eval (points T ref) (formArea (shellList p.spec.chart.word))=rimArea D A
  outside : ∀ ref, eval (points T ref) (exterior p.spec.chart.word)=exteriorArea D A

theorem radial {hb : D.B=15} {b : Fin A.rim.size} (cap : R≤workingUpper)
    (w : Within D A p.spec) (I : Identification A p T hb b) (v : Center) (hv : v.val<15+p.spec.k) (ref : Point) :
    (1-(if v.val<15 then 1 else 3)*workingUpper)^2≤sqNorm (points T ref (site v)) := by
  rw [mapped_site,I.label,←length_sq]
  by_cases h : v.val<15
  · have self : centerOf (v.val%15)=v := Fin.ext (by simp [centerOf,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt v.isLt])
    have eq := lab_owner D A hb (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim b)) b A.root.val v.val
    rw [self] at eq
    rw [ite_eq_left h,eq]
    have actual := (owner_bounds_at_cap D.boundary D.normalizedCover (D.rho_lt.trans_le cap).le
      (arcOf D hb (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim b)) (pinOf v.val))).1
    simpa [sq] using mul_self_le_mul_self (by norm_num [workingUpper] : (0:ℝ)≤1-workingUpper) actual
  · let j := v.val-15
    have H := w.2.1
    have size := w.1
    have small : A.rim.size≤10 := by omega
    have hj : j<A.rim.size := by dsimp [j]; omega
    have self : centerOf (15+j)=v := by apply Fin.ext; dsimp [centerOf,j]; omega
    have eq := lab_shell D A hb (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim b)) b A.root.val small j hj
    rw [self] at eq
    rw [ite_eq_right h,eq]
    have far := shell_far D.covering (Finset.mem_inter.mp (A.rim.vertex_mem (sector A b j))).2
    have bound : 1-3*workingUpper≤length (D.center (A.rim.vertex (sector A b j))) := by linarith [D.rho_lt.trans_le cap]
    simpa [sq] using mul_self_le_mul_self (by norm_num [workingUpper] : (0:ℝ)≤1-3*workingUpper) bound

theorem local_cost {hb : D.B=15} {b : Fin A.rim.size} (hm : D.m=26) (cap : R≤workingUpper)
    (w : Within D A p.spec) (I : Identification A p T hb b) (ref : Point) (i : Fin 6) :
    eval (points T ref) (p.spec.row (.area i)).terms≤((p.spec.row (.area i)).fixed:ℝ)+
      ((p.spec.row (.area i)).radiusSq:ℝ)*D.rho^2 := by
  have c00 := complement D A hm hb w false false
  have c01 := complement D A hm hb w false true
  have c10 := complement D A hm hb w true false
  have c11 := complement D A hm hb w true true
  simp only [Bool.false_eq_true,ite_true,ite_false,Nat.sub_zero] at c00 c01 c10 c11
  norm_num at c00
  have paid := reserve D A hm hb cap w
  push_cast at paid
  have empty : eval (points T ref) []=0 := rfl
  fin_cases i <;> norm_num [RowSpec.row,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,empty,
    I.owner ref,I.shell ref,I.outside ref] <;>
    first
    | linarith only [c00]
    | linarith only [c01]
    | linarith only [c10]
    | linarith only [c11]
    | linarith only [inside D A hm hb w]
    | linarith only [paid]

theorem original_excludes {hb : D.B=15} {b : Fin A.rim.size} (hm : D.m=26) (cap : R≤workingUpper)
    (w : Within D A p.spec) (I : Identification A p T hb b) (stored : p∈Prices.Residual.B15Priced.packets) : False := by
  obtain ⟨z,pins,norm,turn⟩ := all_rotations p.spec.chart T cap
  let P := points T (z 0)
  have embeds (i : Fin 16) : P (support i)=z i := by
    by_cases h : i.val=0
    · have h0 : i=0 := Fin.ext h
      simp [h0,P,points,support]
    · let j : Pin := ⟨i.val-1,by omega⟩
      have it : node j=i := Fin.ext (by dsimp [node,j]; omega)
      rw [←it]
      have e : support (node j)=pin j := by apply Fin.ext; dsimp [support,node,pin,addr]; omega
      rw [e]
      exact (mapped_pin T (z 0) j).trans (pins j).symm
  have allUnit (i : Fin 16) : sqNorm (z i)=1 := by
    by_cases h : i.val=0
    · simpa only [show i=0 from Fin.ext h] using norm
    · let j : Pin := ⟨i.val-1,by omega⟩
      have it : node j=i := Fin.ext (by dsimp [node,j]; omega)
      rw [←it,pins]
      exact D.boundary.switch_unit _
  have range := actual_radius (D:=D) cap hb
  apply p.sound (Prices.Residual.B15Priced.checked_mem stored) P (D.rho^2) range.1 range.2 (lower_goal T _ cap hb)
  intro item _ legal
  obtain ⟨weight,a⟩ := item
  change p.spec.allowed a=true at legal
  cases a with
  | edge i rt =>
    simpa [RowSpec.row,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,P] using edge_bound T (z 0) i rt
  | corner j v =>
    simpa [RowSpec.row,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,P] using corner_bound T (z 0) j v legal
  | norm i sign =>
    cases sign <;> simp [RowSpec.row,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,embeds,allUnit]
  | turn a r =>
    obtain ⟨ok,domain⟩ := Bool.and_eq_true_iff.mp legal
    obtain ⟨lo,hi⟩ := of_decide_eq_true domain
    have h := turn a r ok lo hi
    simpa only [RowSpec.row,DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced.Rotation.terms,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,embeds,Rat.cast_zero,zero_mul,add_zero] using h
  | radial v =>
    have far := radial A p T cap w I v (of_decide_eq_true legal) (z 0)
    have hu : (DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u:ℝ)=workingUpper := by norm_num [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper]
    simp only [RowSpec.row,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,Rat.cast_neg,Rat.cast_one,Rat.cast_pow,Rat.cast_sub, Rat.cast_zero,
      Rat.cast_mul,hu,zero_mul,add_zero,neg_one_mul]
    split_ifs at far ⊢ <;> norm_num at * <;> linarith only [far]
  | area i => exact local_cost A p T hm cap w I _ i

end
end DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
