module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePay
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineChart

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPay
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (cross)

open K9.LeafNinePay DiskCovering.N30.Lower.Classification B16.Individual.Classification K9.LeafNineTariff K9.LeafNineWords K9.LeafNineMount DiskCovering.Geometry.UnitDiskVoronoi
open Energy.Schur.Exact.HermitianSchur DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (h17 : M.diagram.B=17) (hk : P.size=10)
local notation "G" => M.diagram

theorem ring {k : Fin 4} {w : Word} (C : Chart G h17 (ringSource 10 k w))
    (start : Fin 10) (shells : ∀i : Fin 10,
      C.site (34+i.val)=P.vertex ((shifted start C.back i).cast hk.symm))
    (S : Classification.OriginalShape.Shape M P) (deep : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
    (excludes : Mount (ringSource 10 k w) → False) : False := by
  let s:=ringSource 10 k w
  apply excludes
  apply mount G h17 C (M.diagram.rho_lt.trans radius_lt_upperRadius)
  let z:=point G h17 C
  let v:=fun i : Fin 10=>M.diagram.center (P.vertex (i.cast hk.symm))
  have x (i : Fin 10) : z (node (34+i.val))=K9.LeafNineMount.mirror C.back (v (shifted start C.back i)):=by
    have lim:34+i.val<(ringSource 10 k w).witnessStart:=by change _<45;have h:=i.isLt;omega
    rw [show z (node (34+i.val))=_ from site G h17 C _ (by omega) lim,shells]
  let ringWord:=(List.range 10).map (34+·)
  have series : ringWord.zip (ringWord.tail++ringWord.take 1)=(List.finRange 10).map (fun i=>(34+i.val,34+(i+1).val)):=by decide
  have next (i : Fin 10) : finRotate P.size (i.cast hk.symm)=(i+1).cast hk.symm:=by
    apply Fin.ext;simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hk,Fin.val_add,Fin.val_one,Fin.val_cast]
  have same : (∑i : Fin 10,cross (v i) (v (i+1)))=B16.Individual.RimFlux.flux G P:=by
    simpa only [v,B16.Individual.RimFlux.flux,finCongr_apply,next] using (finCongr hk.symm).sum_comp
      (fun i=>cross (M.diagram.center (P.vertex i)) (M.diagram.center (P.vertex (finRotate P.size i))))
  have size : (faces M.diagram.center (originalBlock M.root)).card=12:=by
    rw [B16.Individual.RimFlux.count_eq]
    have budget:=S.faces;have partition:=S.partition;omega
  have cap:=K9.LeafNineArea.shell G P (K9.LeafNineArea.original_radius M)
  rw [size] at cap
  change eval z (cycle 1 ringWord++[])≤(12:ℝ)*_ *_
  rw [List.append_nil,cycle,eval_line,series,←List.ofFn_eq_map,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,x,oriented,Rat.cast_one,same]
  linarith only [cap]

end
end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPay
