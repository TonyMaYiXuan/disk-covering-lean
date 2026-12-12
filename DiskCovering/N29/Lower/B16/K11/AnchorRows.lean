module

public import DiskCovering.N29.Lower.B16.K11.DirectSites
meta import DiskCovering.N29.Lower.B16.K11.DirectSites

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (dot sqNorm)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Classical
noncomputable section
def unsigned (i : Id) :=let v:=(anchored i).getD #[]
  (List.finRange 200).all (fun t=>decide (0≤v.getD t.val 0))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem signs : ∀ i : Id,(anchored i).isSome=true → unsigned i=true:=by native_decide

variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}

theorem legs {i : Id} (live : (anchored i).isSome=true) (Z : Placed W (g i) b a) (t : Fin 27) (k : Fin 3) :
    value Z.z (legTerm (g i) t k)≤r^2 ∧ value Z.z (legTerm (g i) t k)=value Z.z (legTerm (g i) t 0):=by
  let w:=g i;let j:=atFace w t;let f:=corners w t
  have seen (u : Fin 3) : vertex f u∈Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((table w).get j):=
    (actual_faces i live).2 t ▸ member f u
  simp only [legTerm,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.sq,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value]
  exact ⟨Z.faceCost j _ (seen k),Z.equalFace j _ (seen k) _ (seen 0)⟩

theorem paid_row {i : Id} (live : (anchored i).isSome=true) (Z : Placed W (g i) b a) (hr : 0≤r)
    (cap : r≤(Root.cap:ℝ)) (rad : Radial Z.z) (areas : AreaWallet (g i) Z.z r) (fees : Charges (g i) Z.z r)
    (t : Item) (allowed : named t) :
    let w:=g i;let m:=matrixAt w;let x:=value Z.z (term w m t);let c:ℝ:=cost w m t
    x≤c ∧ (equality t=true → x=c):=by
  let w:=g i;let m:=matrixAt w
  have rr:=pow_le_pow_left₀ hr cap 2
  have same (u : Node) : dot (Z.z u) (Z.z u)=sqNorm (Z.z u):=by dsimp [dot,sqNorm];ring
  cases t with
  | hand j=>
    refine ⟨?_,by simp [equality]⟩
    obtain ⟨l,h⟩:=Z.seams j
    simp only [term,termWith,cost,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.sq,value_append,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
    rw [sqDist_swap (Z.z (anchor j)) (Z.z (own j)),sqDist_swap (Z.z (anchor j)) (Z.z (own (j+1)))]
    linarith only [l,h,rr]
  | face j=>
    refine ⟨?_,by simp [equality]⟩
    simp only [term,termWith,cost,value_all,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
    have h:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>(legs live Z j k).1)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
    linarith only [h,rr]
  | area j=>exact ⟨area_cap hr cap areas m j,by simp [equality]⟩
  | port p=>
    refine ⟨?_,by simp [equality]⟩
    have val : value Z.z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.centralForm p)=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.raw p (Z.z∘inn):=by
      simp only [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.centralForm,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.det,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,
        Rat.cast_intCast,Rat.cast_neg,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.raw,Function.comp_apply,neg_mul,sub_eq_add_neg]
    simp only [term,termWith,cost,value_weight,val,Rat.cast_div,Rat.cast_one,
      Rat.cast_natCast,Rat.cast_pow,one_div_mul_eq_div]
    have denPos : 0<(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.den p:ℝ):=by exact_mod_cast DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.read_ok.2 p
    apply (div_le_iff₀ denPos).mpr
    exact (fees.central p).trans ((mul_le_mul_of_nonneg_left rr denPos.le).trans_eq (mul_comm _ _))
  | outerR j=>
    have h:=neg_le_neg (rad.outer j)
    constructor
    · simpa [term,termWith,cost,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,same] using h
    · simp [equality]
  | innerR s=>
    have h:=neg_le_neg (rad.inner s)
    constructor
    · simpa [term,termWith,cost,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,same] using h
    · simp [equality]
  | direction p=>
    obtain ⟨u,j⟩:=p
    have h:=angles Z hr cap live u j allowed
    refine ⟨?_,by simp [equality]⟩
    simpa only [term,termWith,cost,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.det,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_neg,
      neg_mul,sub_eq_add_neg] using h
  | equalFace j rev=>
    have eq:=(legs live Z j (if rev then 2 else 1)).2
    simp [term,termWith,cost,equality,eq]
  | equalHand j=>
    simp [term,termWith,cost,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.sq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,equality,Z.equalHand j]
  | unit j=>
    have unit:=Z.order.unit_length j
    have eq : sqNorm (Z.z (anchor j))=1:=unit
    simp [term,termWith,cost,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,equality,same,eq]
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
