module

public import DiskCovering.N29.Lower.B17.K10.Zero.JointRows
public import DiskCovering.N29.Lower.B17.K10.WholeCertified
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (backwards indexAt receipt step width)
open Geometry.Basic (cross dot dot_self length_nonneg length_sq sqNorm)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix
open SparseSource.Box.Schur BoxBlocks.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows DiskCovering.N29.Lower.Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows
open DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped BigOperators Fin.NatCast

variable {r : ℝ}

abbrev J := Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Node

structure Charges {i : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) : Prop where
  sites : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.SiteCosts U
  crossed : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.Paid U
  areas : Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Costs U i
  moments : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.Charges U
  inner : (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.target:ℝ)*(Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.q:ℝ)^2<Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.complement U
def point (z : J→Point) (i : Nat) := z (i:Fin 72)
private theorem atJ (z : J→Point) (j : J) : coord (point z) (node j.val)=z j := by
  rw [at_node _ (by have h:=j.isLt;omega : j.val<85)]
  simp only [point,Fin.cast_val_eq_self]

def translate (v : ℚ × Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom 72) : Terms 85 :=
  let (q,f):=v
  match f with
  | .sq i j => [(q,.rod (node i.val) (node j.val))]
  | .determinant i j => [(q,.cross (node i.val) (node j.val))]
  | .scalar i j => [(q/2,.norm (node i.val)),(q/2,.norm (node j.val)),(-q/2,.rod (node i.val) (node j.val))]

theorem translate_value (z : J→Point) (ts : Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Terms 72) :
    eval (coord (point z)) (ts.flatMap translate)=Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value z ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨q,a⟩
    simp only [List.flatMap_cons,eval_append,ih]
    change _ = (q:ℝ)*a.value z+Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value z ts
    congr 1
    cases a <;>
      simp only [translate,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,atJ,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,sqDist,sqNorm,dot] <;> push_cast <;> ring

inductive Fee where
  | hand (j : Slot) (next : Bool)
  | face (j : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Face) (k : Fin 3)
  | area (k : Fin 6)
  | floor (k : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Site)
  | side (j : Slot)
  deriving Inhabited

def account (i : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) : Fee → Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Terms 72
  | .hand j b => Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.oa j) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.own (if b then j+1 else j))
  | .face j k => Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.witness j) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.vertex (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) j k)
  | .area k => Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.form i #[] (.area k)
  | .floor k => Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.form i #[] (.floor k)
  | .side j => Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.form i #[] (.side j 2)

def cost (i : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) : Fee → ℚ
  | .hand _ _ | .face _ _ => Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.q^2
  | .area k => Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.cost i #[] (.area k)
  | .floor k => Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.cost i #[] (.floor k)
  | .side j => Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.cost i #[] (.side j 2)

theorem row_paid {i : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r)
    (Z : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Placement _ U) (P : Charges U) (hr : 0≤r) (cap : r≤(Root.cap:ℝ)) (f : Fee) :
    Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value Z.z (account i f) ≤ (cost i f:ℝ) := by
  cases f with
  | hand j b =>
    have hands (a : Slot) : Z.z (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.oa a)=U.points a.val := Z.hands a
    obtain ⟨owns,_⟩:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.names Z
    have tip:=U.tips j (Central.Classification.SeventeenCentral.Annular.o (if b then j+1 else j)) (by cases b <;> simp [Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.touches])
    have h:=pow_le_pow_left₀ (length_nonneg _) (tip.trans cap) 2
    rw [length_sq] at h
    change sqDist _ _ ≤ _ at h
    simpa only [account,cost,Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,hands,owns,
      Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.q,Rat.cast_pow,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner] using h
  | face j k =>
    have h:=(Z.face_rods j k).trans (pow_le_pow_left₀ hr cap 2)
    simpa only [account,cost,Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.vertex,
      Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.q,Rat.cast_pow] using h
  | area k => exact Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.area_bill_of_costs U Z P.areas P.inner hr cap k #[]
  | side j => exact Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.side_bill_of_costs U Z P.crossed P.moments hr cap j 2 #[]
  | floor j =>
    simp only [account,cost,Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.form,Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.cost,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_weight,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_one,
      Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Z.sites,dot_self,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    by_cases h:j.val<17
    · let t : Slot := ⟨j.val,h⟩
      have eq:Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.label j=Central.Classification.SeventeenCentral.Annular.o t:=Fin.ext rfl
      simpa [h,eq,Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.q] using neg_le_neg (P.sites.owner_radius t)
    · let t : Central.Classification.SeventeenCentral.Annular.ShellSlot := ⟨j.val-17,by omega⟩
      have eq:Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.label j=Central.Classification.SeventeenCentral.Annular.sh t:=by apply Fin.ext;change j.val=17+(j.val-17);omega
      simpa [h,eq,Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.q] using neg_le_neg (P.sites.shell_radius t)

structure Row where
  id : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id
  winding : Nat
  moment : Nat
  diagonal : List Int
  fees : List (Nat × Fee)
  deriving Inhabited

def charges (i : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (xs : List (Nat × Fee)) : Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Terms 72 :=
  xs.flatMap (fun p=>Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (p.1:ℚ) (account i p.2))

def bill (i : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (xs : List (Nat × Fee)) : ℚ := (xs.map (fun p=>(p.1:ℚ)*cost i p.2)).sum

theorem paid {i : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r)
    (Z : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Placement _ U) (P : Charges U) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (xs : List (Nat×Fee)) : Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value Z.z (charges i xs)≤(bill i xs:ℝ) := by
  induction xs with
  | nil => simp [charges,bill,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value]
  | cons v xs ih =>
    rcases v with ⟨w,f⟩
    have h:=mul_le_mul_of_nonneg_left (row_paid U Z P hr cap f) (Nat.cast_nonneg w : (0:ℝ)≤w)
    simp only [charges,List.flatMap_cons,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_append,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_weight,bill,List.map_cons,
      List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast] at ih ⊢
    exact add_le_add h ih

def certificate (c : Row) := terms ⟨[],0,0,c.diagonal,true⟩ ++ SparseSource.Box.Schur.Paired.centeredTerms c.winding w2 ++
  SparseSource.Box.Schur.Whole.momentTerms c.moment ++ (Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight 2 (charges c.id c.fees)).flatMap translate

def valid (c : Row) := decide (SparseSource.Dual.Shape ⟨[],0,0,c.diagonal,true⟩ ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.named (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g c.id) ∧
  bill c.id c.fees+c.diagonal.sum-c.moment*SparseSource.OuterMoment.floor<0) && DiskCovering.Energy.Schur.Exact.HermitianSchur.check (certificate c)

theorem original_moment {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
    (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r) (located : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U) :
    (SparseSource.OuterMoment.floor:ℝ)≤∑ j : Slot,sqNorm (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U j) := by
  let b:=backwards C.cumulative.flip p
  let e:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d
  let o:=rimOrder (indexAt C p)
  have L : CappedMinimum 29 n r e := by
    cases h : b
    · simpa only [e,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers,h,Bool.false_eq_true,ite_false] using M
    · simpa only [e,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers,h,ite_true] using DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum M
  obtain ⟨_,listed,_,sites,_⟩:=located
  have id (j : Slot) : indexAt C p (Central.Classification.SeventeenCentral.Annular.o j)=o j:=by
    congr 1;exact (by decide : ∀ j : Slot,Central.Classification.SeventeenCentral.Annular.o j=site j.val) j
  have f (j : Slot) : Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U j=e (o j):=by rw [Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner,sites,id]
  have count : (positiveOwners e).card=17 := by
    rw [←listed.2.1,Finset.card_image_of_injective _ listed.1]
    simp
  have h:=SparseSource.OuterMoment.original L cap count
  rw [←listed.2.1,Finset.sum_image listed.1.injOn] at h
  simpa only [f] using h

theorem demands {i : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r)
    (P : Charges U) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (moment : (SparseSource.OuterMoment.floor:ℝ)≤∑ j : Slot,sqNorm (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U j))
    (c : Row) (same : c.id=i) (aux : Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Terms 72) (extra : ℚ)
    (shape : SparseSource.Dual.Shape ⟨[],0,0,c.diagonal,true⟩) (named : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.named (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i))
    (cash : bill c.id c.fees+c.diagonal.sum+extra-c.moment*SparseSource.OuterMoment.floor<0)
    (mat : DiskCovering.Energy.Schur.Exact.HermitianSchur.check (certificate c ++ (Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight 2 aux).flatMap translate)=true) :
    ∃ Z : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Placement _ U, (extra:ℝ)<Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value Z.z aux := by
  subst i
  obtain ⟨Z⟩:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.place U named
  let p:=point Z.z
  have hand (j : Slot) : p j.val=U.points j.val := by
    change Z.z (j.val:Fin 72)=_
    have ids : ∀ j : Slot,(j.val:Fin 72)=Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.oa j := by decide
    rw [ids];exact Z.hands j
  have owner (j : Slot) : p (17+j.val)=Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U j := by
    change Z.z ((17+j.val:Nat):Fin 72)=_
    have ids : ∀ j : Slot,((17+j.val:Nat):Fin 72)=Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.own j := by decide
    rw [ids];exact (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.names Z).1 j
  have unit (j : Slot) : sqNorm (p j.val)=1:=by rw [hand];exact U.winding.unit_length j
  have phase : centered w2 p=centered w2 U.points := by
    unfold centered
    apply Finset.sum_congr rfl
    intro j _
    let k : Slot := ⟨(j.val+w2.step)%17,Nat.mod_lt _ (by decide)⟩
    rw [hand j,show p ((j.val+w2.step)%17)=U.points ((j.val+w2.step)%17) from hand k]
  have base:=eval_no_cycles [] c.diagonal shape p unit
  have positive:=check_sound _ mat (coord p)
  simp only [certificate,eval_append,base,SparseSource.Box.Schur.Paired.eval_center,SparseSource.Box.Schur.Whole.eval_moment,phase,owner,energy,
    p,translate_value,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_weight,Rat.cast_ofNat] at positive
  have twist:=mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*(c.winding:ℝ)) (centered_from_physical_gaps U.winding).1
  have debit:=mul_le_mul_of_nonneg_left moment (Nat.cast_nonneg c.moment : (0:ℝ)≤c.moment)
  have receipt:=paid U Z P hr cap c.fees
  have limit:(bill c.id c.fees:ℝ)+(c.diagonal.sum:ℝ)+(extra:ℝ)-(c.moment:ℝ)*(SparseSource.OuterMoment.floor:ℝ)<0 := by
    simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_zero]
      using (Rat.cast_lt (K := ℝ)).mpr cash
  refine ⟨Z,?_⟩
  linarith only [positive,twist,debit,receipt,limit]

theorem impossible {i : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r)
    (P : Charges U) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (moment : (SparseSource.OuterMoment.floor:ℝ)≤∑ j : Slot,sqNorm (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U j))
    (c : Row) (same : c.id=i) (ok : valid c=true) : False := by
  obtain ⟨money,mat⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨shape,named,cash⟩:=of_decide_eq_true money
  obtain ⟨Z,negative⟩:=demands U P hr cap moment c same [] 0 shape (same ▸ named)
    (by simpa using cash) (by simpa [Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight] using mat)
  simp [Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value] at negative

end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet
