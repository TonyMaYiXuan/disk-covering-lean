module

public import DiskCovering.N29.Lower.B15.K11.WalletGeometry
meta import DiskCovering.N29.Lower.B15.K11.WalletGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Wallet
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (bind)
open Geometry.Basic (cross dot sqNorm vadd vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open DiskCovering.Exact.Certificate.CompactStream
open scoped BigOperators Classical
noncomputable section
theorem polygon_value {k : Nat} [NeZero k] (z : Node→Point) (v : Fin k→Node) :
    value z (poly v)=polygon (z∘v) := by simp [poly,polygon,Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.polygon,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value];ring
theorem port_value (z : Node→Point) (k : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Band) :
    value z (port k)=DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.raw k (z∘shellN) := by
  simp only [port,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_intCast,Rat.cast_neg,neg_mul,
    ←sub_eq_add_neg,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.raw,Function.comp_apply]
theorem affine_value (z : Node→Point) (idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id) (i : Hand) :
    value z (affine idx i)=DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine (z (anchor i)) (z (shellN (sector idx i))) (z (ownerN i)) (z (ownerN (i+1)))+
      (49/10)*sqDist (z (anchor i)) (z (ownerN i)) := by
  simp [affine,Fin.sum_univ_succ,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,square,DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine,sqNorm,vadd,vsub,dot];ring

theorem physical {p : Plan} {c : Row} (compatible : compatible p c) {r : ℝ} (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (gAt p.ring) r)
    (C : Crown U) (M : Marked p U) (rp : 0<r) (wall : r≤(Root.cap:ℝ))
    (ports : ∀ j∈p.ports,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.raw j (U.center∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside)≤(DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.den j:ℝ)*r^2)
    (Z : Placed p U M) : ∀f∈menu p,value Z.z (terms p f)≤(cap p f:ℝ)*r^2 := by
  obtain ⟨_,_,_,_,_,_,sites,_,_,semantic⟩:=compatible
  have shells : Z.z∘shellN=U.center∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside := funext Z.shells
  have owners : Z.z∘ownerN=U.center∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside := funext Z.owners
  have sh : value Z.z (poly shellN)=innerArea U := by rw [polygon_value,shells];rfl
  have ow : value Z.z (poly ownerN)=outerArea U := by rw [polygon_value,owners];rfl
  have step (i : Hand) : value Z.z (crossed p.ring i)=leg U i := by simp [crossed,square,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Z.anchors,Z.shells,leg]
  have side (i : Hand) : value Z.z (Wallet.side i)=widthSq U i := by simp [Wallet.side,square,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Z.owners,widthSq]
  have fees:=crossed_prices U C rp wall
  have evalCell (t : Triangle) (mem:t∈p.faces) :
      value Z.z (cellArea t)=areaAt (localCenter U M.deep) t := by
    have a:=Z.center _ (sites t mem t.1 (by simp))
    have b:=Z.center _ (sites t mem t.2.1 (by simp))
    have c:=Z.center _ (sites t mem t.2.2 (by simp))
    simp [cellArea,polygon_value,polygon,Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.polygon,Fin.sum_univ_succ,a,b,c,areaAt,Geometry.Rod.orient,cross,vsub];ring
  have cells {fs : List Triangle} (inside:∀t∈fs,t∈p.faces) :
      value Z.z (fs.flatMap cellArea)=(fs.map (areaAt (localCenter U M.deep))).sum := by
    induction fs with
    | nil=>simp
    | cons t ts ih=>simp only [List.flatMap_cons,value_append,List.map_cons,List.sum_cons,evalCell t (inside _ (by simp))]
                    rw [ih (fun q h=>inside q (List.mem_cons_of_mem _ h))]
  intro f hf
  have meaning:=semantic f hf
  cases f with
  | leg e=>simpa [terms,cap,square,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value] using Z.annulus e
  | spoke k v=>
    obtain ⟨⟨t,i⟩,mem,eq,atv⟩:=meaning
    change i=k at eq
    subst i
    simpa [terms,cap,square,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value] using Z.patch t k mem v atv
  | inner=>simpa [terms,cap,sh] using C.inner
  | outer=>simpa [terms,cap,ow] using C.outer
  | difference=>simpa [terms,cap,ow,sh,sub_eq_add_neg] using C.difference
  | average=>simpa [terms,cap,step] using fees.1
  | pair i b=>cases b
              · simpa [terms,cap,step,side] using (fees.2 i).1
              · simpa [terms,cap,step,side] using (fees.2 i).2
  | affine i=>simpa [terms,cap,affine_value,Z.anchors,Z.shells,Z.owners] using C.affine i
  | marked=>
    have paid:=M.budget meaning
    simpa [terms,cap,sh,cells (fs:=p.faces) (fun _ h=>h),sub_eq_add_neg] using paid
  | port j=>simpa [terms,cap,port_value,shells] using ports j meaning

theorem eliminate {b : Page} {ps : List Plan} {cs : List Row} (source : ledger b=some ps)
    (stored : readPage (payload b) b=some cs) {j : Nat} {p : Plan} {c : Row}
    (hp : ps[j]?=some p) (hc : cs[j]?=some c) {r : ℝ} (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (gAt p.ring) r)
    (C : Crown U) (M : Marked p U) (rp : 0<r) (wall : r≤(Root.cap:ℝ))
    (ports : ∀ k∈p.ports,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.raw k (U.center∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside)≤(DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.den k:ℝ)*r^2) : False := by
  obtain ⟨geometry,matrix⟩:=accounting_at source stored hp hc
  obtain ⟨Z⟩:=place geometry U M
  have limit:=budget geometry matrix Z.z (physical geometry U C M rp wall ports Z)
  have ordered : Bridge.Classification.FifteenBridgeTrace.RunBook.Ordered (Z.z∘anchor) U.angle := by rw [show Z.z∘anchor=U.anchor from funext Z.anchors];exact U.order
  exact excludes (row_checked b stored (List.mem_of_getElem? hc)) rp.le wall Z.z U.angle ordered limit
abbrev Index := Fin 591
def slots : Array (Page×Nat) := ((List.finRange 17).flatMap (fun b=>(List.range (size b)).map (fun j=>(b,j)))).toArray
def slot (i : Index) : Page×Nat := slots.getD i.val (0,0)
def planPage (b : Page) := ledger b
def rowPage (b : Page) := readPage (payload b) b
def planPages : Vector (Option (List Plan)) 17 := Vector.ofFn planPage
def rowPages : Vector (Option (List Row)) 17 := Vector.ofFn rowPage
def planAt (i : Index) : Option Plan := planPages[(slot i).1.val].bind (fun ps=>ps[(slot i).2]?)
def rowAt (i : Index) : Option Row := rowPages[(slot i).1.val].bind (fun ps=>ps[(slot i).2]?)
set_option maxHeartbeats 0 in
theorem addresses : ∀ i : Index,(planAt i).isSome ∧ (rowAt i).isSome := by native_decide
theorem plan_exists (i : Index) : ∃p,planAt i=some p := by
  have yes:=(addresses i).1
  cases hp:planAt i with
  | none=>simp [hp] at yes
  | some p=>exact ⟨p,rfl⟩

theorem reject_at {i : Index} {p : Plan} (hp : planAt i=some p) {r : ℝ}
    (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (gAt p.ring) r) (C : Crown U) (M : Marked p U) (rp : 0<r)
    (wall : r≤(Root.cap:ℝ)) (ports : ∀k∈p.ports,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.raw k (U.center∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside)≤(DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.den k:ℝ)*r^2) : False := by
  have live:=(addresses i).2
  cases hc:rowAt i with
  | none=>simp [hc] at live
  | some c=>
    cases pq:ledger (slot i).1 with
    | none=>simp [planAt,planPages,planPage,pq] at hp
    | some ps=>
      have a : ps[(slot i).2]?=some p := by simpa only [planAt,planPages,Vector.getElem_ofFn,planPage,pq,Option.bind_some] using hp
      cases cq:rowPage (slot i).1 with
      | none=>simp [rowAt,rowPages,cq] at hc
      | some cs=>
        have b : cs[(slot i).2]?=some c := by simpa only [rowAt,rowPages,Vector.getElem_ofFn,cq,Option.bind_some] using hc
        exact eliminate pq cq a b U C M rp wall ports

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Wallet
