module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroJointLimit

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCapPhysical
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows Rings.RingMesh Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount Classification.UnifiedKernels
open Energy.Schur.Exact.HermitianSchur DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {k : ℕ} [NeZero k] {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k) (hb : M.diagram.B=17)
variable (p : Motion k) {r : Rate} (net : Mesh M P hk hb p (code r))
variable (valid : chartOK k r) (caps : RawCaps M P hk p r)
local notation "D" => M.diagram
local notation "C" => chart M P hk hb p net valid caps
local notation "z" => point D hb C
local notation "sh" => DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFaceSign.physical M P hk p

theorem center (j : Fin k) : z (node (34+j.val))=sh j:=by
  rw [site D hb C _ (by omega) (by change 34+j.val<34+k;have x:=j.isLt;omega)]
  change Leaves.K9.LeafNineMount.mirror p.back (M.diagram.center (addr M P hk hb p (34+j.val)))=_
  rw [rimName];rfl

theorem outer (j : Fin 17) :
    z (node (17+j.val))=Leaves.K9.LeafNineMount.mirror p.back (M.diagram.center (owner M P hk hb p j)):=by
  rw [site D hb C _ (by omega) (by change 17+j.val<34+k;have x:=j.isLt;omega)]
  change Leaves.K9.LeafNineMount.mirror p.back (M.diagram.center (addr M P hk hb p (17+j.val)))=_
  rw [ownName]

theorem price_floor (hm : M.diagram.m=30) (none : ears D=0) :
    (BareCollar.ChordFloor.lower:ℝ)≤eval z DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective:=by
  have pinEq (j : Fin 17) : z (node j.val)=Rings.RingRows.pinPoint M P hk hb p j:=by
    rw [pin D hb C j]
    change Leaves.K9.LeafNineMount.mirror p.back (M.diagram.boundary.switch (Leaves.K9.LeafNineMount.pinIndex D hb (entry M P hk hb p 0) p.back j))=_
    cases b:p.back <;> simp [Leaves.K9.LeafNineMount.pinIndex,Rings.RingRows.pinPoint,Rings.RingMesh.pinIndex,shift,b,Rings.RingRows.mirror,Leaves.K9.LeafNineMount.mirror]
  have edges : pinEdges=(List.finRange 17).map (fun i=>(node i.val,node (i+1).val)):=by decide
  have sum:=Rings.RingTariff.physical M P hk hb p hm
  rw [DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective,Classification.UnifiedKernels.OriginalTerms.eval_polygon,edges,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  simp only [Function.comp_apply,pinEq]
  simp only [none,Nat.zero_ne_one,ite_false] at sum
  convert sum using 1
  apply Finset.sum_congr rfl;intro i _
  unfold Rings.RingTariff.fee;push_cast;ring

theorem frameArea (sz : k=10 ∨ k=11) :
    eval z (shellPolygon k)=B16.Individual.RimFlux.flux D P/2:=by
  let v:=fun j : Fin k=>M.diagram.center (P.vertex (j.cast hk.symm))
  let w:=(List.range k).map (shell k)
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

def chosen (h : RawCaps M P hk p r) (i : Fin r.caps.length) :=
  (h _ (r.caps.get_mem i)).choose
theorem chosen_info (h : RawCaps M P hk p r) (i : Fin r.caps.length) :
  chosen M P hk p h i∈DiskCovering.N30.Lower.B17.Leaf.core M ∧
    (chosen M P hk p h i).val=capSites M P hk p (r.caps.get i):=(h _ (r.caps.get_mem i)).choose_spec

private theorem vertex_inj : Function.Injective (DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFaceSign.vertex M P hk p):=by
  intro a b eq
  apply (rimOrder hk p).injective
  simpa only [order_apply] using P.vertex.injective eq

include valid in
theorem selected_inj : Function.Injective (chosen M P hk p caps):=by
  let u:=DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFaceSign.vertex M P hk p
  let inv:=fun v : Fin M.diagram.m=>(Function.invFun u v).val
  have undo (j : Fin k) : inv (u j)=j.val:=congrArg Fin.val (Function.leftInverse_invFun (vertex_inj M P hk p) j)
  have digits (t : Triangle) (tm : t∈r.caps) : (capSites M P hk p t).image inv=names t:=by
    obtain ⟨ab,bc,ck,_⟩:=valid.2.2.2.1 t tm
    have ak:t.1<k:=by omega
    have bk:t.2.1<k:=by omega
    change ({u (t.1:Fin k),u (t.2.1:Fin k),u (t.2.2:Fin k)}:Finset _).image inv=_
    simp only [Finset.image_insert,Finset.image_singleton,undo,Fin.val_natCast,Nat.mod_eq_of_lt ak,
      Nat.mod_eq_of_lt bk,Nat.mod_eq_of_lt ck,names]
  intro i j same
  have raw:=congrArg (fun f : M.diagram.Face=>f.val.image inv) same
  rw [(chosen_info M P hk p caps i).2,(chosen_info M P hk p caps j).2,
    digits _ (r.caps.get_mem i),digits _ (r.caps.get_mem j)] at raw
  apply Fin.ext
  apply (valid.2.2.2.2.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)).mp
  simpa only [List.getElem_map,List.get_eq_getElem] using raw

theorem paid_cap (i : Fin r.caps.length) :
    eval z (faceCycle (-1) (capRow k (r.caps.get i)))= -(M.diagram.rho^2*area (chosen M P hk p caps i) M.diagram.rho):=by
  let t:=r.caps.get i
  obtain ⟨_,_,_,edge⟩:=valid.2.2.2.1 t (r.caps.get_mem i)
  obtain ⟨inside,labels⟩:=chosen_info M P hk p caps i
  have a:=DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFaceSign.cap M P hk p (t.1:Fin k) (t.2.1:Fin k) (t.2.2:Fin k) _ (Finset.mem_filter.mp inside).2 labels edge
  have value (n : ℕ) : z (node (shell k n))=sh (n:Fin k):=by
    simpa only [Fin.val_natCast,shell] using center M P hk hb p net valid caps (n:Fin k)
  rw [Leaves.K9.LeafNineOriented.one];simp only [capRow,value,Rat.cast_neg,Rat.cast_one]
  linarith only [a]

theorem flank (j : Fin k) :
    let t:=DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.rim (code r) j
    eval z (faceCycle 1 (t.1,t.2.2,t.2.1))=M.diagram.rho^2*area (DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFaceSign.rimFace M P hk p j) M.diagram.rho:=by
  simp only [DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.rim,Leaves.K9.LeafNineOriented.one,center,outer,net.support,Rat.cast_one]
  have h:=DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFaceSign.outside M P hk p j
  dsimp only [DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFaceSign.apex] at h
  linarith only [h]

private theorem eval_flat (pts : Fin 88→Point) (ts : List Triangle) (g : Triangle→Terms 88) :
    eval pts (ts.flatMap g)=(ts.map (fun t=>eval pts (g t))).sum:=by
  induction ts with
  | nil=>rfl
  | cons a as ih=>simp only [List.flatMap_cons,Classification.UnifiedKernels.HermitianBudget.eval_append,List.map_cons,List.sum_cons,ih]

theorem cap_total : eval z ((r.caps.map (capRow k)).flatMap (faceCycle (-1)))=
    -(M.diagram.rho^2*∑i : Fin r.caps.length,area (chosen M P hk p caps i) M.diagram.rho):=by
  rw [eval_flat,List.map_map,←List.ofFn_getElem_eq_map,List.sum_ofFn,Finset.mul_sum,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _=>paid_cap M P hk hb p net valid caps i)

theorem flank_total :
    eval z ((rimRows k r).flatMap (fun t=>faceCycle 1 (t.1,t.2.2,t.2.1)))=
      M.diagram.rho^2*∑i : Fin P.size,area (P.outsideFace i) M.diagram.rho:=by
  rw [valid.2.1,eval_flat,List.map_map,←List.ofFn_eq_map,List.sum_ofFn,Finset.mul_sum]
  let eq:Fin k≃Fin P.size:=(portEquiv p).trans (finCongr hk.symm)
  rw [←eq.sum_comp (fun i=>M.diagram.rho^2*area (P.outsideFace i) M.diagram.rho)]
  exact Finset.sum_congr rfl (fun j _=>flank M P hk hb p net valid caps j)

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCapPhysical
