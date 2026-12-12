module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarSwitch

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarArea
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount Rings.RingMesh Unmarked.ZeroLocal
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Energy.Schur.Exact.HermitianSchur DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {k : ℕ} [NeZero k] {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k) (hb : M.diagram.B=17)
variable (p : Motion k) (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) (net : Mesh M P hk hb p r.word)
variable (valid : genuine (k:=k) r) (tip : trueTip M P hk hb p r)
local notation "D" => M.diagram
local notation "C" => DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip
local notation "z" => point D hb C
local notation "sh" => Unmarked.Model.ZeroFaceSign.physical M P hk p

theorem center (j : Fin k) : z (node (34+j.val))=sh j:=by
  rw [site D hb C _ (by omega) (by change 34+j.val<34+k;have x:=j.isLt;omega)]
  change Leaves.K9.LeafNineMount.mirror p.back (M.diagram.center (addr M P hk hb p (34+j.val)))=_
  rw [rimName];rfl

theorem outer (j : Fin 17) :
    z (node (17+j.val))=Leaves.K9.LeafNineMount.mirror p.back (M.diagram.center (owner M P hk hb p j)):=by
  rw [site D hb C _ (by omega) (by change 17+j.val<34+k;have x:=j.isLt;omega)]
  change Leaves.K9.LeafNineMount.mirror p.back (M.diagram.center (addr M P hk hb p (17+j.val)))=_
  rw [ownName]

theorem price_floor (hm : M.diagram.m=30) (one : ears D=1) :
    (Ears.EarPartition.target:ℝ)≤eval z Unmarked.ZeroCapRows.objective:=by
  have pinEq (j : Fin 17) : z (node j.val)=Rings.RingRows.pinPoint M P hk hb p j:=by
    rw [pin D hb C j]
    change Leaves.K9.LeafNineMount.mirror p.back (M.diagram.boundary.switch (Leaves.K9.LeafNineMount.pinIndex D hb (entry M P hk hb p 0) p.back j))=_
    cases b:p.back <;> simp [Leaves.K9.LeafNineMount.pinIndex,Rings.RingRows.pinPoint,Rings.RingMesh.pinIndex,shift,b,Rings.RingRows.mirror,Leaves.K9.LeafNineMount.mirror]
  have edges : Unmarked.ZeroCapRows.pinEdges=(List.finRange 17).map (fun i=>(node i.val,node (i+1).val)):=by decide
  have sum:=Rings.RingTariff.physical M P hk hb p hm
  rw [Unmarked.ZeroCapRows.objective,Classification.UnifiedKernels.OriginalTerms.eval_polygon,edges,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  simp only [Function.comp_apply,pinEq]
  simp only [one,ite_true] at sum
  convert sum using 1
  apply Finset.sum_congr rfl;intro i _
  unfold Rings.RingTariff.fee;push_cast;ring

theorem frameArea (sz : k=10 ∨ k=11) :
    eval z (Unmarked.ZeroCapRows.shellPolygon k)=B16.Individual.RimFlux.flux D P/2:=by
  let v:=fun j : Fin k=>M.diagram.center (P.vertex (j.cast hk.symm))
  let w:=(List.range k).map (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell k)
  have series : w.zip (w.tail++w.take 1)=(List.finRange k).map (fun i=>(34+i.val,34+(i+1).val)):=by
    dsimp only [w]
    rcases sz with rfl|rfl
    · have hi : ‹NeZero 10› = Nat.instNeZeroSucc := Subsingleton.elim _ _; rw [hi]; decide
    · have hi : ‹NeZero 11› = Nat.instNeZeroSucc := Subsingleton.elim _ _; rw [hi]; decide
  have next (j : Fin k) : finRotate P.size (j.cast hk.symm)=(j+1).cast hk.symm:=(rim_step M P hk j).symm
  have total : (∑i : Fin k,cross (v i) (v (i+1)))=B16.Individual.RimFlux.flux D P:=by
    simpa only [v,B16.Individual.RimFlux.flux,finCongr_apply,next] using (finCongr hk.symm).sum_comp
      (fun j=>cross (M.diagram.center (P.vertex j)) (M.diagram.center (P.vertex (finRotate P.size j))))
  have values (i : Fin k) : sh i=Leaves.K9.LeafNineMount.mirror p.back (v (Leaves.K9.LeafNinePay.shifted p.start p.back i)):=rfl
  change eval z (cycle 1 w)=_
  rw [cycle,eval_line,series,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  simp only [Function.comp_apply,center,values,Leaves.K9.LeafNinePay.oriented,Rat.cast_one,total]
  ring

theorem flank (j : Fin k) :
    let t:=Unmarked.ZeroLocal.rim r.word j
    eval z (faceCycle 1 (t.1,t.2.2,t.2.1))=M.diagram.rho^2*area (Unmarked.Model.ZeroFaceSign.rimFace M P hk p j) M.diagram.rho:=by
  simp only [Unmarked.ZeroLocal.rim,Leaves.K9.LeafNineOriented.one,center,outer,net.support,Rat.cast_one]
  have h:=Unmarked.Model.ZeroFaceSign.outside M P hk p j
  dsimp only [Unmarked.Model.ZeroFaceSign.apex] at h
  linarith only [h]

private theorem eval_flat (pts : Fin 88→Point) (ts : List Triangle) (g : Triangle→Terms 88) :
    eval pts (ts.flatMap g)=(ts.map (fun t=>eval pts (g t))).sum:=by
  induction ts with
  | nil=>rfl
  | cons a as ih=>simp only [List.flatMap_cons,Classification.UnifiedKernels.HermitianBudget.eval_append,List.map_cons,List.sum_cons,ih]

theorem flank_total :
    eval z ((r.rims k).flatMap (fun t=>faceCycle 1 (t.1,t.2.2,t.2.1)))=
      M.diagram.rho^2*∑i : Fin P.size,area (P.outsideFace i) M.diagram.rho:=by
  rw [valid.2.1,eval_flat,List.map_map,←List.ofFn_eq_map,List.sum_ofFn,Finset.mul_sum]
  let eq:Fin k≃Fin P.size:=(portEquiv p).trans (finCongr hk.symm)
  rw [←eq.sum_comp (fun i=>M.diagram.rho^2*area (P.outsideFace i) M.diagram.rho)]
  exact Finset.sum_congr rfl (fun j _=>flank M P hk hb p r net valid tip j)

def pairs (xs : List Nat) := xs.zip (xs.tail++xs.take 1)
def spliced (xs : List Nat) (a b c : Nat) : Prop :=
  (pairs xs++[(a,c)]).Perm (pairs (xs.erase b)++[(a,b),(b,c)])
instance (xs : List Nat) (a b c : Nat) : Decidable (spliced xs a b c):=by unfold spliced;infer_instance

theorem removal (pts : Fin 88→Point) (xs : List Nat) (a b c : Nat) (H : spliced xs a b c) :
    eval pts (cycle 1 (xs.erase b))=eval pts (cycle 1 xs)-eval pts (faceCycle 1 (a,b,c)):=by
  let flow : Nat×Nat→ℝ:=fun e=>cross (pts (node e.1)) (pts (node e.2))
  have e:=(H.map flow).sum_eq
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  rw [Leaves.K9.LeafNineOriented.one,cycle,cycle,eval_line,eval_line]
  have det:orient (pts (node a)) (pts (node b)) (pts (node c))=
      flow (a,b)+flow (b,c)-flow (a,c):=by dsimp [flow,orient,cross,vsub];ring
  rw [det]
  norm_num only [Rat.cast_one]
  change 1/2*((pairs (xs.erase b)).map flow).sum=1/2*((pairs xs).map flow).sum-1/2*_
  linarith only [e]

theorem owner_removal :
    eval z (cycle 1 (((List.range 17).map DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.own).erase 18))=
      Classification.OwnerAreaBudget.flux D/2-eval z (faceCycle 1 (17,18,19)):=by
  rw [removal z _ 17 18 19 (by decide)]
  have map:((List.range 17).map DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.own)=((List.range 17).map (17+·)):=by decide
  rw [map,Leaves.K9.LeafNinePay.owner D hb C]

theorem pure_value :
    ∃f∈layer D (Q D) 0,eval z (faceCycle 1 (17,18,19))=M.diagram.rho^2*area f M.diagram.rho:=by
  obtain ⟨f,labels,pure⟩:=net.ear 0 0 (by rfl)
  have pos:location r.word (0:Fin k) 0=0:=by simp [location,walked,edgeOffset,MarkedEarRows.Price.word]
  dsimp only [Fin.val_zero] at labels
  rw [pos] at labels
  let idx:=Leaves.K9.LeafNineMount.pinIndex D hb ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start) ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).back) 0
  let v:=fun i : Fin 17=>M.diagram.center (owner M P hk hb p i)
  have equiv (i : Fin 17):owner M P hk hb p i=M.diagram.boundary.owner (ownerIndex D hb ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start) ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).back) i):=rfl
  have outerPt (i : Fin 17) : z (node (17+i.val))=Leaves.K9.LeafNineMount.mirror p.back (v i):=outer M P hk hb p r net valid tip i
  rw [show eval z (faceCycle 1 (17,18,19))=(1:ℝ)/2*orient (z (node 17)) (z (node 18)) (z (node 19)) by
     simpa only [Rat.cast_one] using Leaves.K9.LeafNineOriented.one z (17,18,19) 1]
  change ∃f∈layer D (Q D) 0,1/2*orient (z (node (17+(0:Fin 17).val))) (z (node (17+(1:Fin 17).val)))
    (z (node (17+(2:Fin 17).val)))=M.diagram.rho^2*area f M.diagram.rho
  refine ⟨f,pure,?_⟩
  rw [outerPt,outerPt,outerPt]
  have original:=labels
  change f.val={owner M P hk hb p 0,owner M P hk hb p 1,owner M P hk hb p 2} at original
  have A:=show owner M P hk hb p 0∈f.val by rw [original];simp
  have B:=show owner M P hk hb p 1∈f.val by rw [original];simp
  cases back:p.back
  · have a:ownerIndex D hb ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start) ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).back) 0=idx:=by simp [idx,ownerIndex,Leaves.K9.LeafNineMount.pinIndex,DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart,back]
    have b:ownerIndex D hb ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start) ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).back) 1=M.diagram.boundary.next idx:=by
      change (if p.back then ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start)-1 else ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start)+1).cast hb.symm=M.diagram.boundary.next idx
      simpa [back,idx,DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart,Leaves.K9.LeafNineMount.pinIndex,Ears.EarOriginal.ix] using
        (Ears.EarOriginal.nextIx D hb ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start)).symm
    rw [equiv,a] at A
    rw [equiv,b] at B
    have dir:=DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed M.diagram.boundary M.diagram.normalizedCover M.diagram.rho_half idx f A B
    rw [←b,←a,←equiv,←equiv] at dir
    have bill:=Unmarked.Model.ZeroFaceSign.positive_original M dir original
    simpa [back,Leaves.K9.LeafNineMount.mirror,v,div_eq_mul_inv,mul_comm] using bill
  · have a:ownerIndex D hb ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start) ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).back) 1=idx:=by simp [idx,ownerIndex,Leaves.K9.LeafNineMount.pinIndex,DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart,back]
    have b:ownerIndex D hb ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start) ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).back) 0=M.diagram.boundary.next idx:=by
      change (if p.back then ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start)-0 else ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start)+0).cast hb.symm=M.diagram.boundary.next idx
      simpa [back,idx,DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart,Leaves.K9.LeafNineMount.pinIndex,Ears.EarOriginal.ix] using
        (Ears.EarOriginal.nextIx D hb (((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start)-1)).symm
    rw [equiv,b] at A
    rw [equiv,a] at B
    have dir:=DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed M.diagram.boundary M.diagram.normalizedCover M.diagram.rho_half idx f B A
    rw [←b,←a,←equiv,←equiv] at dir
    have bill:=Unmarked.Model.ZeroFaceSign.positive_original M dir (original.trans (Finset.insert_comm _ _ _))
    have flip (u v w : Point) : orient (Leaves.K9.LeafNineMount.mirror true u) (Leaves.K9.LeafNineMount.mirror true v) (Leaves.K9.LeafNineMount.mirror true w)=orient v u w:=by
      dsimp [Leaves.K9.LeafNineMount.mirror,orient,cross,vsub];ring
    rw [flip]
    simpa [v,div_eq_mul_inv,mul_comm] using bill

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarArea
