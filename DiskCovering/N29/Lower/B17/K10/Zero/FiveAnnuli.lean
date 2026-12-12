module

public import DiskCovering.N29.Lower.B17.K10.Zero.FiveAnnulusData
meta import DiskCovering.N29.Lower.B17.K10.Zero.FiveAnnulusData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot vsub)
open Geometry.Rod (orient)
open Geometry.Circle (mirror)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports (Port S V Rod co labelAt witnessId faceId bonds mass den)
open scoped Classical BigOperators
noncomputable section
def rr (p : Port) (i j : S) :=(re.get p).get (j-i)
def ii (p : Port) (i j : S) :=(im.get p).get (j-i)
def shellTerms (p : Port) : Terms 24 :=all fun i : S=>all fun j : S=>
  weight (rr p i j) (atom (.scalar (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.shellSite i) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.shellSite j)))++weight (-(ii p i j:ℚ)) (atom (.determinant (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.shellSite i) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.shellSite j)))
def form (s : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (p : Port) : Terms 24:=weight (den.get p) (bonds s p)++
  weight (-(mass s p:ℚ)) (shellTerms p)++atom (.scalar (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.shellSite 0) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.shellSite 0))
def checked (s : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (p : Port) :=B15.Classification.OriginalHermitian.check (form s p)
theorem sums : ∀ k : Port,(∀ i,∑ j,rr k i j=0) ∧ (∀ j,∑ i,rr k i j=0) ∧
    (∀ i,∑ j,ii k i j=0) ∧ (∀ j,∑ i,ii k i j=0) :=by native_decide
def raw (k : Port) (z : S→Point) : ℝ:=∑ i,∑ j,((rr k i j:ℝ)*dot (z i) (z j)-(ii k i j:ℝ)*cross (z i) (z j))

theorem shift (k : Port) (z : S→Point) (p : Point) : raw k (fun i=>vsub (z i) p)=raw k z := by
  obtain ⟨lr,rc,li,ic⟩:=sums k
  have R:=cancel (k:=fun i j=>(rr k i j:ℝ)) (fun i=>by exact_mod_cast lr i) (fun j=>by exact_mod_cast rc j)
    (fun i=> -dot (z i) p) (fun j=> -dot p (z j)) (dot p p)
  have I:=cancel (k:=fun i j=>(ii k i j:ℝ)) (fun i=>by exact_mod_cast li i) (fun j=>by exact_mod_cast ic j)
    (fun i=> -cross (z i) p) (fun j=> -cross p (z j)) (0:ℝ)
  have «local» (i j : S) :
      (rr k i j:ℝ)*dot (vsub (z i) p) (vsub (z j) p)-(ii k i j:ℝ)*cross (vsub (z i) p) (vsub (z j) p)=
      ((rr k i j:ℝ)*dot (z i) (z j)-(ii k i j:ℝ)*cross (z i) (z j))+
      (rr k i j:ℝ)*(-dot (z i) p + (-dot p (z j))+dot p p)-
      (ii k i j:ℝ)*(-cross (z i) p + (-cross p (z j))+0) := by dsimp [dot,cross,vsub];ring
  calc
    _=(raw k z+(∑ i,∑ j,(rr k i j:ℝ)*(-dot (z i) p + (-dot p (z j))+dot p p)))-
       (∑ i,∑ j,(ii k i j:ℝ)*(-cross (z i) p + (-cross p (z j))+0)) := by
          simp only [raw,«local»,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    _=_ := by rw [R,I];ring

theorem upper (s : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (k : Port) (ok : checked s k=true) (z : V→Point) {r : ℝ}
    (legs : ∀ e : Rod,sqDist (z (co (labelAt s e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2) :
    raw k (fun i=>z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.shellSite i))≤(den.get k:ℝ)*r^2 := by
  let z':=fun i=>vsub (z i) (z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.shellSite 0))
  obtain ⟨pin,star,_⟩:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.grounded s k z legs
  change z' (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.shellSite 0)=(0,0) at pin
  have term : value z' (shellTerms k)=raw k (fun i=>z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.shellSite i)):=by
    simp only [shellTerms,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_intCast,Rat.cast_neg,neg_mul,←sub_eq_add_neg]
    exact shift k (fun i=>z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.shellSite i)) (z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.shellSite 0))
  have non:=B15.Classification.OriginalHermitian.nonnegative (L:=form s k) ok z'
  simp only [form,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,pin,term,Rat.cast_neg,Rat.cast_natCast] at non
  have zero : dot (0,0) (0,0)=0 := by norm_num [dot]
  rw [zero,add_zero] at non
  have cash:=mul_le_mul_of_nonneg_left star (Nat.cast_nonneg (den.get k) : 0≤(den.get k:ℝ))
  have positive : 0<(mass s k:ℝ) := by exact_mod_cast (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.positive s k).1
  apply (mul_le_mul_iff_left₀ positive).mp
  nlinarith only [non,cash]
theorem symmetry : ∀ k a b i j,rr k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.old a b i) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.old a b j)=rr k i j ∧
    ii k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.old a b i) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.old a b j)=(if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.flip a b then -ii k i j else ii k i j) :=by
  native_decide

theorem dihedral (k : Port) (a b : Central.Classification.SeventeenCentral.Catalog.Pose) (x : S→Point) :
    raw k (x∘DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.old a b)=raw k (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.flip a b)∘x) :=by
  let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.old a b;let f:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.flip a b;let y:=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f∘x
  let E:=Equiv.ofBijective m ⟨DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.bij a b,Finite.surjective_of_injective (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.bij a b)⟩
  let term:=fun i j=>(rr k i j:ℝ)*dot (y i) (y j)-(ii k i j:ℝ)*cross (y i) (y j)
  have row (i j : S) : (rr k i j:ℝ)*dot (x (m i)) (x (m j))-(ii k i j:ℝ)*cross (x (m i)) (x (m j))=term (E i) (E j):=by
    change _=(rr k (m i) (m j):ℝ)*dot (y (m i)) (y (m j))-(ii k (m i) (m j):ℝ)*cross (y (m i)) (y (m j))
    obtain ⟨rr',ii'⟩:=symmetry k a b i j
    rw [rr',ii']
    cases h : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.flip a b
    · simp [y,f,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,h]
    · simp [y,f,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,h,Residual.Receiver.mirror,cross,dot]
      ring
  unfold raw;change (∑ i,∑ j,((rr k i j:ℝ)*dot (x (m i)) (x (m j))-(ii k i j:ℝ)*cross (x (m i)) (x (m j))))=∑ i,∑ j,term i j
  simp_rw [row];simp_rw [fun i=>(E.sum_comp (term (E i)))];exact E.sum_comp (fun i=>∑ j,term i j)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
theorem attained (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r) (loc : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U) (k : Port) (ok : checked C.key k=true) :
    raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(den.get k:ℝ)*r^2:=by
  exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.observed C p M cap U loc (raw k) ((den.get k:ℝ)*r^2) (dihedral k C.pose p) (fun z h=>upper C.key k ok z h)
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (inner)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (original «prefix»)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.OriginalArea Residual.Receiver Residual.Receiver00 Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse (R sq xy det own sh)
open DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows (Kind q)
open scoped Classical BigOperators
noncomputable section
variable {r : ℝ}
def portForm (k : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port) : R:=all fun i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.S=>all fun j : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.S=>
  weight (rr k i j) (xy (sh i) (sh j))++weight (-(ii k i j:ℚ)) (det (sh i) (sh j))
def row (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (m : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) (k : Kind) : R:=match k with
  | .port p=>weight (1/(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get p:ℚ)) (portForm p)
  | _=>DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.form i m k
def cost (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (m : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) (k : Kind) : ℚ:=match k with
  | .area j=>if j=0 then (39*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top-333/1000)*q^2 else if j=1 then (12*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top-27/100)*q^2
    else if j=2 then (39*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top-333/1000-DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.floorAt i)*q^2 else if j=4 then (22*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top-333/1000)*q^2
    else DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.cost i m k
  | _=>DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.cost i m k
theorem amounts {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} {U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r} {c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell} (geo : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.Costs U c) (small : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c≤5) :
    DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U)≤(39*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:ℝ)-333/1000)*r^2 ∧
    DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(12*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:ℝ)-27/100)*r^2 ∧
    DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.complement U≤(22*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:ℝ)-333/1000)*r^2:=by
  have audit : ∀ b : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low b≤5→333/1000≤DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.bandTax b ∧ 27/100≤DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.centerTax b:=by native_decide
  have e:(333/1000:ℝ)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.bandTax c:ℝ):=by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul] using
      (Rat.cast_le (K:=ℝ)).mpr ((audit c small).1)
  have f:(27/100:ℝ)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.centerTax c:ℝ):=by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul] using
      (Rat.cast_le (K:=ℝ)).mpr ((audit c small).2)
  have top:(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:ℝ)=(faceCap:ℝ):=by norm_num [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top,faceCap]
  refine ⟨geo.boundary.trans ?_,geo.central.trans ?_,geo.inside.trans ?_⟩ <;>
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg r) <;> linarith only [e,f,top]
private theorem area_of_costs {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r)
    (Z : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Placement _ U) (m : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) (hr : 0≤r) (cap : r≤(q:ℝ)) {c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell}
    (geo : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.Costs U c) (small : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c≤5) (last : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) 10=17)
    (old : ∀ j : Fin 6, value Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.form i m (.area j))≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.cost i m (.area j):ℝ))
    (j : Fin 6) : value Z.z (row i m (.area j))≤(cost i m (.area j):ℝ) := by
  obtain ⟨one,two,inner⟩:=amounts geo small
  have sq:=pow_le_pow_left₀ hr cap 2
  have audit:∀ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.floorAt i+333/1000≤12*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:=by native_decide
  have floor:(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.floorAt i:ℝ)+333/1000≤12*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:ℝ):=by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul] using
      (Rat.cast_le (K:=ℝ)).mpr (audit i)
  have pos:(0:ℝ)≤39*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:ℝ)-333/1000-(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.floorAt i:ℝ):=by linarith only [floor,(show 0≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:ℝ) by norm_num [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top])]
  have net:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.balance U last
  have revised:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U)-DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(39*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:ℝ)-333/1000-(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.floorAt i:ℝ))*r^2:=
    net.trans (mul_le_mul_of_nonneg_right (by linarith only [floor]) (sq_nonneg r))
  have owner:Z.z∘own=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U:=funext (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.names Z).1
  have shell:Z.z∘sh=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U:=funext (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.names Z).2
  have ownerVal : value Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly own)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U) := by
    rw [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly_eval,owner]
  have shellVal : value Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly sh)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U) := by
    rw [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly_eval,shell]
  fin_cases j
  · change value Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly own)≤(((39*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top-333/1000)*q^2:ℚ):ℝ)
    simp only [ownerVal,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
    exact one.trans (mul_le_mul_of_nonneg_left sq (by norm_num [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top]))
  · change value Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly sh)≤(((12*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top-27/100)*q^2:ℚ):ℝ)
    simp only [shellVal,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
    exact two.trans (mul_le_mul_of_nonneg_left sq (by norm_num [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top]))
  · change value Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly own++weight (-1) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly sh))≤
      (((39*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top-333/1000-DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.floorAt i)*q^2:ℚ):ℝ)
    simp only [value_append,value_weight,ownerVal,shellVal,Rat.cast_neg,Rat.cast_one,neg_one_mul,
      Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
    simpa only [sub_eq_add_neg] using revised.trans (mul_le_mul_of_nonneg_left sq pos)
  · change value Z.z (weight (-1) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly sh))≤
      (((-(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.target-10*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top))*q^2:ℚ):ℝ)
    have original : value Z.z (weight (-1) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly sh))≤
        (((-(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.target-10*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top))*q^2:ℚ):ℝ) := old (3 : Fin 6)
    exact original
  · change value Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.crossover (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i))≤(((22*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top-333/1000)*q^2:ℚ):ℝ)
    simp only [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.cross_eval (i:=i) Z,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
    exact inner.trans (mul_le_mul_of_nonneg_left sq (by norm_num [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top]))
  · change value Z.z (weight (-1) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.crossover (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)))≤
      (((-DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.target)*q^2:ℚ):ℝ)
    have original : value Z.z (weight (-1) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.crossover (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)))≤
        (((-DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.target)*q^2:ℚ):ℝ) := old (5 : Fin 6)
    exact original

theorem area {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (Z : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Placement _ U)
    (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Budget U) (hr : 0≤r) (cap : r≤(q:ℝ)) {c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell}
    (geo : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.Costs U c) (small : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c≤5) (last : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) 10=17)
    (aud : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.audit (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds)=true) (j : Fin 6) :
    let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
    value Z.z (row i m (.area j))≤(cost i m (.area j):ℝ):=by
  let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
  change value Z.z (row i m (.area j))≤(cost i m (.area j):ℝ)
  exact area_of_costs U Z m hr cap geo small last
    (fun t => DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.basis U Z P hr cap (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.complement_floor geo.whole_lower) aud (.area t)) j
theorem term {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (Z : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Placement _ U)
    (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Budget U) (hr : 0≤r) (cap : r≤(q:ℝ)) {c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell}
    (geo : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.Costs U c) (small : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c≤5) (last : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) 10=17)
    (fees : ∀ k,raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2)
    (aud : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.audit (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds)=true) (k : Kind) :
    let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
    value Z.z (row i m k)≤(cost i m k:ℝ):=by
  let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
  change value Z.z (row i m k)≤(cost i m k:ℝ)
  have old:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.basis U Z P hr cap (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.complement_floor geo.whole_lower) aud k
  cases k with
  | area j=>exact area U Z P hr cap geo small last aud j
  | port p=>
    have pos:0<(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get p:ℝ):=by exact_mod_cast (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.positive 0 p).2.1
    have shell (j : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.S) : Z.z (sh j)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U j := (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.names (i:=i) Z).2 j
    have eq:value Z.z (portForm p)=raw p (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U):=by
      simp only [portForm,raw,value_all,value_append,value_weight,value_one,det,xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,shell,
        Rat.cast_intCast,Rat.cast_neg,neg_mul,sub_eq_add_neg]
    change value Z.z (weight (1/(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get p:ℚ)) (portForm p))≤((q^2:ℚ):ℝ)
    rw [value_weight,eq,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,one_div_mul_eq_div]
    apply (div_le_iff₀ pos).mpr
    change _≤((q^2:ℚ):ℝ)*_;rw [Rat.cast_pow,mul_comm]
    exact (fees p).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr cap 2) pos.le)
  | _=>exact old
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (high «prefix»)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped Classical BigOperators Fin.NatCast
abbrev Row:=Fin 111
def wordAt (j : Row) : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id:=(sourceIds.getD j.val 0 : Nat)
def index (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id):=sourceIds.toList.idxOf i.val
def recorded (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id):=decide (index i<111)
def position (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) : Row:=(index i:Nat)
theorem directory : sourceIds.size=111 ∧ sourceCredits.size=111*332 ∧ sourceSigneds.size=111*88 ∧
    (∀ j : Row,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate (wordAt j)=4 ∧ recorded (wordAt j)=true ∧ position (wordAt j)=j ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.recorded (wordAt j)=false) ∧
    (∀ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,recorded i=true→wordAt (position i)=i) ∧
    ((List.finRange 6197).filter (fun i=>decide (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=4) && !DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.recorded i && !recorded i)).length=185:=by native_decide
def credit (j : Row) : Array Nat :=
  Array.ofFn fun k : Fin 420 =>
    if k.val < 332 then 2 * sourceCredits.getD (j.val * 332 + k.val) 0 + 1
    else
      let s := sourceSigneds.getD (j.val * 88 + (k.val - 332)) 0
      (if s ≥ 0 then 2 * s.toNat else 2 * (-s - 1).toNat + 1) + 1
def check (j : Row):=
  let i:=wordAt j;let g:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i;let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short g) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
  decide (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.named g ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.bill (credit j) (cost i m)<DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.scale*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.chargedFloor) &&
    (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.audit m && B15.Classification.OriginalHermitian.check (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.form g (credit j) (row i m)))
def rows:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.rangeTest check
def cell (j : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.PortRow) : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell:=(j.val/4:Nat)
def port (j : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.PortRow) : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port:=(j.val%4:Nat)
def gradePort (j : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.PortRow):=if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low (cell j)=5 ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high (cell j)≤8 then checked (cell j) (port j) else true
def ports:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.rangeTest gradePort
def complete:=(rows 0 111 && ports 0 1884) && DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.ports 0 1884
def ticket (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (j : Row):=((List.finRange 4).all (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked c) &&
  (List.finRange 4).all (checked c)) && check j
theorem classes : ((List.finRange 1884).filter (fun j=>decide (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low (cell j)=5 ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high (cell j)≤8))).length=580 ∧
    ∀ c k,cell (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.portIndex c k)=c ∧ port (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.portIndex c k)=k:=by native_decide
theorem paid (h : complete=true) (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (lo : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c=5) (hi : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high c≤8) (j : Row) : ticket c j=true:=by
  obtain ⟨both,universal⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨fixed,grad⟩:=Bool.and_eq_true_iff.mp both
  apply Bool.and_eq_true_iff.mpr;refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range fixed (j:=j) ⟨Nat.zero_le _,j.isLt⟩⟩
  · apply List.all_eq_true.mpr;intro k _;rw [←DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.port_eq c k]
    exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range universal ⟨Nat.zero_le _,(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.portIndex c k).isLt⟩
  · apply List.all_eq_true.mpr;intro k _
    have fact:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range grad (j:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.portIndex c k) ⟨Nat.zero_le _,(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.portIndex c k).isLt⟩
    simpa [gradePort,(classes.2 c k).1,(classes.2 c k).2,lo,hi] using fact
noncomputable section
variable {r : ℝ}
theorem fails (j : Row) (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g (wordAt j)) r) (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Budget U)
    (hr : 0≤r) (cap : r≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.q:ℝ)) (geo : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.Costs U c) (low : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c≤5)
    (last : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g (wordAt j)) 10=17) (fees : ∀ k,raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2) :
    check j=false:=by
  cases h:check j with
  | false=>rfl
  | true=>
    let i:=wordAt j;let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
    change (decide (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.named (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) ∧
      DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.bill (credit j) (cost i m)<DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.scale*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.chargedFloor) &&
      (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.audit m && B15.Classification.OriginalHermitian.check (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.form (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) (credit j) (row i m))))=true at h
    obtain ⟨basic,both⟩:=Bool.and_eq_true_iff.mp h
    have prices : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.named (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) ∧
      DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.bill (credit j) (cost i m)<DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.scale*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.chargedFloor := of_decide_eq_true basic
    obtain ⟨named,strict⟩:=prices
    obtain ⟨audit,test⟩:=Bool.and_eq_true_iff.mp both
    obtain ⟨Z⟩:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.place U named
    have bound:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.charge U Z (credit j) (row i m) (cost i m) P.sites P.directions (term U Z P hr cap geo low last fees audit)
    have cash:(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.SignedAnnulus.bill (credit j) (cost i m):ℝ)<(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.scale:ℝ)*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.chargedFloor:ℝ):=by exact_mod_cast strict
    have non:=B15.Classification.OriginalHermitian.nonnegative test Z.z
    linarith only [non,bound,cash]
theorem physical {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (id : g=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) (j : Row) (same : wordAt j=i) (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell)
    (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (hr : 0≤r) (cap : r≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.q:ℝ)) (sites : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.SiteCosts U) (crossed : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.Paid U)
    (a : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Costs U i) (mm : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.Charges U) (dir : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.Prices U)
    (lo : (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.target:ℝ)*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.q:ℝ)^2<DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.complement U) (geo : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.Costs U c) (small : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c≤5)
    (last : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g 10=17) (prior : ∀ k,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked c k=true→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2)
    (fees : ∀ k,checked c k=true→ raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2) : ticket c j=false:=by
  subst i;subst g;unfold ticket
  cases p:(List.finRange 4).all (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked c) with
  | false=>rfl
  | true=>
    cases f:(List.finRange 4).all (checked c) with
    | false=>rfl
    | true=>
      simp only [Bool.true_and]
      apply fails j c U _ hr cap geo small last (fun k=>fees k (List.all_eq_true.mp f k (List.mem_finRange k)))
      exact ⟨sites,crossed,a,mm,dir,lo,fun k=>prior k (List.all_eq_true.mp p k (List.mem_finRange k))⟩
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli
