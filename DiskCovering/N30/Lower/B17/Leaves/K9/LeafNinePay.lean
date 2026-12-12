module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineChart

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePay
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount DiskCovering.Geometry.UnitDiskVoronoi
open Energy.Schur.Exact.HermitianSchur DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section

def shifted {k : ℕ} [NeZero k] (a : Fin k) (back : Bool) (i : Fin k) := if back then a-i else a+i

theorem oriented {k : ℕ} [NeZero k] (v : Fin k→Point) (a : Fin k) (back : Bool) :
    (∑i : Fin k,cross (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror back (v (shifted a back i))) (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror back (v (shifted a back (i+1)))))=
      ∑i,cross (v i) (v (i+1)) := by
  let F:=fun i : Fin k=>cross (v i) (v (i+1))
  cases back
  · simpa [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror,shifted,F,add_assoc] using Equiv.sum_comp (Equiv.addLeft a) F
  · have inverse (i : Fin k) : a - (a - (i + 1) + 1) = i := by
      rw [sub_add_eq_sub_sub, sub_sub_cancel, add_sub_cancel_right]
    let E : Fin k≃Fin k:=⟨fun i=>a-(i+1),fun i=>a-(i+1),inverse,inverse⟩
    calc _=∑i,F (E i):=by
             apply Finset.sum_congr rfl;intro i _
             have step : E i+1=a-i:=by change a-(i+1)+1=_;rw [← sub_sub, sub_add_cancel]
             change cross (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror true (v (a-i))) (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror true (v (a-(i+1))))=cross (v (a-(i+1))) (v (E i+1))
             rw [step];dsimp only [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror,cross];simp only [↓reduceIte];ring
         _=_:=E.sum_comp F

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=17)

theorem owner {s : Source} (C : Chart D hb s) :
    eval (point D hb C) (cycle 1 ((List.range 17).map (17+·)))=Classification.OwnerAreaBudget.flux D/2 := by
  let z:=point D hb C
  let v:=fun i : Fin 17=>D.center (D.boundary.owner (i.cast hb.symm))
  have x (i : Fin 17) : z (node (17+i.val))=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror C.back (v (shifted C.start C.back i)):=by
    rw [show z (node (17+i.val))=_ from site D hb C _ (by omega) (by have a:=C.first;have h:=i.isLt;omega),C.owner]
    rfl
  let w:=(List.range 17).map (17+·)
  have series : w.zip (w.tail++w.take 1)=(List.finRange 17).map (fun i=>(17+i.val,17+(i+1).val)):=by decide
  change eval z (cycle 1 w)=_
  rw [cycle,eval_line,series,←List.ofFn_eq_map,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,x,oriented,Rat.cast_one]
  have next (i : Fin 17) : D.boundary.next (i.cast hb.symm)=(i+1).cast hb.symm:=by
    rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary];apply Fin.ext
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hb,Fin.val_add,Fin.val_one,Fin.val_cast]
  have same : (∑i : Fin 17,cross (v i) (v (i+1)))=Classification.OwnerAreaBudget.flux D:=by
    simpa only [v,Classification.OwnerAreaBudget.flux,finCongr_apply,next] using (finCongr hb.symm).sum_comp
      (fun i=>cross (D.center (D.boundary.owner i)) (D.center (D.boundary.owner (D.boundary.next i))))
  rw [same];ring

/-- A restored short pattern subtracts only the positively oriented original faces on its list. -/
def short {s : Source} (C : Chart D hb s) (hm : D.m=30) (hu : D.rho<upperRadius)
    (outer : s.outer=(List.range 17).map (17+·)) (sub : s.subtractFaces=true)
    (cap : s.capacity=41-s.faces.length)
    (f : Fin s.faces.length ↪ D.Face)
    (same : eval (point D hb C) (s.faces.flatMap (faceCycle (-1)))=
      -(D.rho^2*∑i,area (f i) D.rho)) : Mount s := by
  apply mount D hb C hu
  simp only [LeafNineTariff.Source.area,outer,sub,↓reduceIte,Classification.UnifiedKernels.HermitianBudget.eval_append,owner D hb C,same,cap,←sub_eq_add_neg]
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineArea.complement D f hb hm hu.le

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (h17 : M.diagram.B=17) (hk : P.size=9)
local notation "G" => M.diagram

theorem ring {k : Fin 4} {w : Word} (C : Chart G h17 (ringSource 9 k w))
    (start : Fin 9) (shells : ∀i : Fin 9,
      C.site (34+i.val)=P.vertex ((shifted start C.back i).cast hk.symm))
    (S : Classification.OriginalShape.Shape M P) (deep : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
    (inWords : w∈words 9 k) : False := by
  let s:=ringSource 9 k w
  apply DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineReceipts.ring k (List.mem_map.mpr ⟨w,inWords,rfl⟩)
  apply mount G h17 C (M.diagram.rho_lt.trans radius_lt_upperRadius)
  let z:=point G h17 C
  let v:=fun i : Fin 9=>M.diagram.center (P.vertex (i.cast hk.symm))
  have x (i : Fin 9) : z (node (34+i.val))=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror C.back (v (shifted start C.back i)):=by
    have lim:34+i.val<(ringSource 9 k w).witnessStart:=by change _<44;have h:=i.isLt;omega
    rw [show z (node (34+i.val))=_ from site G h17 C _ (by omega) lim,shells]
  let ringWord:=(List.range 9).map (34+·)
  have series : ringWord.zip (ringWord.tail++ringWord.take 1)=(List.finRange 9).map (fun i=>(34+i.val,34+(i+1).val)):=by decide
  have next (i : Fin 9) : finRotate P.size (i.cast hk.symm)=(i+1).cast hk.symm:=by
    apply Fin.ext;simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hk,Fin.val_add,Fin.val_one,Fin.val_cast]
  have same : (∑i : Fin 9,cross (v i) (v (i+1)))=B16.Individual.RimFlux.flux G P:=by
    simpa only [v,B16.Individual.RimFlux.flux,finCongr_apply,next] using (finCongr hk.symm).sum_comp
      (fun i=>cross (M.diagram.center (P.vertex i)) (M.diagram.center (P.vertex (finRotate P.size i))))
  have size : (faces M.diagram.center (originalBlock M.root)).card=13:=by
    rw [B16.Individual.RimFlux.count_eq]
    have budget:=S.faces;have partition:=S.partition;omega
  have cap:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineArea.shell G P (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineArea.original_radius M)
  rw [size] at cap
  change eval z (cycle 1 ringWord++[])≤(13:ℝ)*_ *_
  rw [List.append_nil,cycle,eval_line,series,←List.ofFn_eq_map,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,x,oriented,Rat.cast_one,same]
  linarith only [cap]

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePay
