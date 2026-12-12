module

public import DiskCovering.N29.Lower.B17.K10.Zero.JointPoints

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (check)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver Residual.Receiver00 Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse (R sq xy det poly pair own sh oa)
open scoped Classical BigOperators Fin.NatCast
noncomputable section
abbrev Pay:=Fin 332
abbrev EqCode:=Fin 88
inductive Kind where
  | hand (j : Slot) | triangle (j : Face) | area (j : Fin 6) | port (k : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port)
  | floor (j : Site) | mean | side (j : Slot) (k : Fin 5) | moment (j : Fin 2)
  | wall (j : Site) | angle (k : Fin 136)
def kind (t : Pay) : Kind:=
  let a:=t.val
  if a<17 then .hand (a:Nat) else if a<44 then .triangle (a-17:Nat) else if a<50 then .area (a-44:Nat)
  else if a<54 then .port (a-50:Nat) else if a<81 then .floor (a-54:Nat) else if a=81 then .mean
  else if a<167 then .side ((a-82)/5:Nat) ((a-82)%5:Nat) else if a<169 then .moment (a-167:Nat)
  else if a<196 then .wall (a-169:Nat) else .angle (a-196:Nat)
def funding (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (t : Pay) : Int:= coin i (Fin.castAdd 88 t)
def balance (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (s : EqCode) : Int:= coin i (Fin.natAdd 332 s)
def q : ℚ:=Root.cap
def target : ℚ:=253/10
def precision : ℚ:=8*10^12
def scale : ℚ:=10^8
def vertex (g : Shell→Nat) (j : Face) (h : Fin 3):=physical (tip (rows g j) h)
def triangle (a b c : Node) : R:=weight (1/2) (det a b++det b c++det c a)
def crossover (g : Shell→Nat) : R:=poly sh++all (fun t : Shell=>triangle (sh (t+1)) (sh t) (own (basis g t)))
def ringCharge : R:=poly oa++all (fun t : Slot=>weight (1/8) (sq (oa t) (oa (t+1))))
def hub (g : Shell→Nat) (j : Slot):=sh (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.support g j)
def sideBound (k : Fin 5) : ℚ:=![2/5,13/20,49/10,45/100,63/100] k
def sideRatio (k : Fin 5) : ℚ:=if k.val<2 then 1+1/(2*sideBound k) else if k.val=2 then 49/10 else 1/(4*sideBound k*q)
def arg (_g : Shell→Nat) (m : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) (i : Fin 136) :=
  let j:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pairs.getD i.val (0,0);DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.phaseAt (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.index m j.1 j.2)
def areaRows (g : Shell→Nat) (t : Fin 6) : R:=![poly own,poly sh,poly own++weight (-1) (poly sh),weight (-1) (poly sh),
  crossover g,weight (-1) (crossover g)] t
def form (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (m : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) : Kind→R
  | .hand t=>sq (oa t) (own t)++sq (oa t) (own (t+1))
  | .triangle j=>all fun k : Fin 3=>sq (witness j) (vertex (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) j k)
  | .area j=>areaRows (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) j
  | .port k=>weight (1/(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℚ)) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.port k)
  | .floor j=>weight (-1) (xy (physical j) (physical j))
  | .mean=>all fun t=>sq (oa t) (hub (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) t)
  | .side t k=>let s:=hub (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) t
    if k.val<2 then sq (oa t) s++weight (sideRatio k) (sq (own t) (own (t+1)))
    else if k.val=2 then DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.across i t
    else weight (-1) (xy (oa t) s)++weight (sideRatio k) (sq (own t) (own (t+1)))
  | .moment k=>weight (-1) (all fun j : Slot=>let s:=hub (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) j;if k.val=0 then xy (oa j) s else xy s s)
  | .wall j=>xy (physical j) (physical j)
  | .angle k=>let pair:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pairs.getD k.val (0,0);let p:=arg (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) m k
    weight (-p.cosine) (xy (oa pair.1) (oa pair.2))++weight (-p.sine) (det (oa pair.1) (oa pair.2))
def cost (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (m : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) : Kind→ℚ
  | .hand _=>2*q^2
  | .triangle _=>3*q^2
  | .area t=>![39*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top,12*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top,39*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top-DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.floorAt i,
        -(target-10*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top),22*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top,-target] t*q^2
  | .port _=>q^2
  | .floor j=> -((if j.val<17 then 1-q else 1-3*q)^2)
  | .mean=>17*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.mean*q^2
  | .side _ k=>let h:=sideBound k;if k.val<2 then (5+2*h+2/h)*q^2 else if k.val=2 then (59/10)*q^2 else -1+q*(1+h+1/h)
  | .moment k=>if k.val=0 then -(1789/50)/DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.q else -(1886/25)/DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.q^2
  | .wall _=>1-(10/49:ℚ)^2
  | .angle k=>(arg (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) m k).intercept
def tailForm (g : Shell→Nat) (v : EqCode) : R:=
  if v.val<54 then let j:Face:=((v.val/2:Nat):Face);let k:Fin 3:=((v.val%2+1:Nat):Fin 3)
                    sq (witness j) (vertex g j k)++weight (-1) (sq (witness j) (vertex g j 0))
  else if v.val<71 then let t:Slot:=((v.val-54:Nat):Slot)
                        sq (oa t) (own t)++weight (-1) (sq (oa t) (own (t+1)))
  else let t:Slot:=((v.val-71:Nat):Slot);xy (oa t) (oa t)
def tailCost (v : EqCode) : ℚ:=if v.val<71 then 0 else 1
def fraction (c : ℚ) :=c-(⌊c*precision⌋:ℚ)/precision
def discount (t : Kind) (w : ℚ) : R:=match t with
  | .side j k=>weight (fraction (w*sideRatio k)) (if k.val=2 then sq (oa j) (own j) else sq (own j) (own (j+1)))
  | _=>[]
def original (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (m : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) : R:=
  weight (-scale) ringCharge++
  all (fun t : Pay=>let w:ℚ:=funding i t;weight w (form i m (kind t))++weight (-1) (discount (kind t) w))++
  all (fun v : EqCode=>weight (balance i v) (tailForm (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) v))++xy DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.aux DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.aux
def bill (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (m : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) : ℚ:=
  (∑ t : Pay,(funding i t:ℚ)*cost i m (kind t))+(∑ v : EqCode,(balance i v:ℚ)*tailCost v)
def certificate (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) :=
  let g:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i;let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short g) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
  decide (named g ∧ bill i m<scale*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.chargedFloor) && (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.audit m && B15.Classification.OriginalHermitian.check (original i m))
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (inner outside)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (raw)
open Geometry.Basic (dot sqNorm vadd vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver Residual.Receiver00 Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse (R sq xy det poly pair own sh oa)
open scoped Classical BigOperators
noncomputable section
variable {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} {r : ℝ}
structure Budget (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) : Prop where
  sites : SiteCosts U
  crossed : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.Paid U
  areas : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Costs U i
  moments : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.Charges U
  directions : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.Prices U
  inner : (target:ℝ)*(q:ℝ)^2<complement U
  ports : ∀ k,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2

theorem names {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} {U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r} (Z : Placement (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) U) :
    (∀ j,Z.z (own j)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U j) ∧ (∀ j,Z.z (sh j)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U j) :=by
  have rows : (∀ j : Slot,physical (O j)=own j ∧ label (O j)=Central.Classification.SeventeenCentral.Annular.o j) ∧
      (∀ j : Shell,physical (S j)=sh j ∧ label (S j)=Central.Classification.SeventeenCentral.Annular.sh j):=by decide
  exact ⟨fun j=>by rw [←(rows.1 j).1,Z.sites,(rows.1 j).2];rfl,fun j=>by rw [←(rows.2 j).1,Z.sites,(rows.2 j).2];rfl⟩
theorem tri_eval (z : Node→Point) (a b c : Node) : value z (triangle a b c)=twice (z a) (z b) (z c)/2:=by
  simp only [triangle,value_weight,value_append,det,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,twice,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat];ring
theorem cross_eval {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} {U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r} (Z : Placement (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) U) :
    value Z.z (crossover (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i))=complement U:=by
  obtain ⟨a,b⟩:=names (i:=i) Z
  have same:Z.z∘sh=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U:=funext b
  simp only [crossover,value_append,value_all,tri_eval,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly_eval,same,b,a,complement,outside]

theorem area_bill_of_costs {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (Z : Placement (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) U)
    (price : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Costs U i) (inner : (target:ℝ)*(q:ℝ)^2<complement U)
    (hr : 0≤r) (cap : r≤(q:ℝ)) (j : Fin 6) (m : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) :
    value Z.z (form i m (.area j))≤(cost i m (.area j):ℝ):=by
  have sq_le := pow_le_pow_left₀ hr cap 2
  have ownVal : value Z.z (poly own)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U) := by
    have eq : Z.z∘own=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U := funext (names (i:=i) Z).1
    rw [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly_eval,eq]
  have shellVal : value Z.z (poly sh)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U) := by
    have eq : Z.z∘sh=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U := funext (names (i:=i) Z).2
    rw [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly_eval,eq]
  have target_eq : (target:ℝ)=253/10 := by norm_num [target]
  have strict := inner
  rw [target_eq] at strict
  have lo := shell_price U hr cap strict
  have hi := complement_upper U i price
  have floor : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.floorAt i≤12*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top := (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.table.2.2.2 i).2
  have top_nonneg : 0≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:ℝ) := by norm_num [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top]
  have floor' : (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.floorAt i:ℝ)≤12*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr floor
  have pos : 0≤39*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:ℝ)-(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.floorAt i:ℝ) := by linarith only [floor',top_nonneg]
  fin_cases j
  · change value Z.z (poly own)≤(((39*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top)*q^2:ℚ):ℝ)
    simp only [ownVal,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
    exact price.owner_bound.trans (mul_le_mul_of_nonneg_left sq_le (by positivity))
  · change value Z.z (poly sh)≤(((12*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top)*q^2:ℚ):ℝ)
    simp only [shellVal,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
    exact price.shell_bound.trans (mul_le_mul_of_nonneg_left sq_le (by positivity))
  · change value Z.z (poly own ++ weight (-1) (poly sh))≤
      (((39*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top-DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.floorAt i)*q^2:ℚ):ℝ)
    simp only [value_append,value_weight,ownVal,shellVal,Rat.cast_neg,Rat.cast_one,neg_one_mul,
      Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
    simpa only [sub_eq_add_neg] using price.net_bound.trans (mul_le_mul_of_nonneg_left sq_le pos)
  · change value Z.z (weight (-1) (poly sh))≤(((-(target-10*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top))*q^2:ℚ):ℝ)
    simp only [value_weight,shellVal,Rat.cast_neg,Rat.cast_one,neg_one_mul,
      Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,target_eq,q]
    linarith only [lo]
  · change value Z.z (crossover (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i))≤(((22*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top)*q^2:ℚ):ℝ)
    simp only [cross_eval (i:=i) Z,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
    exact hi.trans (mul_le_mul_of_nonneg_left sq_le (by positivity))
  · change value Z.z (weight (-1) (crossover (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)))≤(((-target)*q^2:ℚ):ℝ)
    simp only [value_weight,cross_eval (i:=i) Z,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    linarith only [inner]
theorem area_bill {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (Z : Placement (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) U) (P : Budget (i:=i) U)
    (hr : 0≤r) (cap : r≤(q:ℝ)) (j : Fin 6) (m : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) :
    value Z.z (form i m (.area j))≤(cost i m (.area j):ℝ) :=
  area_bill_of_costs U Z P.areas P.inner hr cap j m

theorem side_bill_of_costs {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (Z : Placement (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) U)
    (crossed : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.Paid U) (moments : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.Charges U)
    (hr : 0≤r) (cap : r≤(q:ℝ)) (j : Slot) (k : Fin 5) (m : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) :
    value Z.z (form i m (.side j k))≤(cost i m (.side j k):ℝ):=by
  obtain ⟨ownAt,shellAt⟩:=names (i:=i) Z
  have hands (j : Slot) : Z.z (oa j)=U.points j.val:=Z.hands j
  let g:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i;let A:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U;let S:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U;let w:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.support g j
  have leg:value Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq (oa j) (hub g j))=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.leg U j:=by simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq,hub,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,hands,shellAt,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.leg,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint,g]
  have pairSq:value Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq (own j) (own (j+1)))=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.sideSq U j:=by simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,ownAt,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.sideSq,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner]
  have product:value Z.z (xy (oa j) (hub g j))=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.product U j:=by simp [xy,hub,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,hands,shellAt,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.product,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint,g]
  have affine:value Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.across i j)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.charge U j:=by
    simp only [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.across,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq,pair,xy,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,hands,ownAt,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.apex,shellAt,
      Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_one]
    dsimp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.charge,DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint,sqNorm,sqDist,vadd,vsub,dot];ring
  have sqcap:=pow_le_pow_left₀ hr cap 2
  have straight (h : ℝ) (hp : 0<h) : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.leg U j+(1+1/(2*h))*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.sideSq U j≤(5+2*h+2/h)*(q:ℝ)^2 :=
    (crossed.side_cost j h hp).trans (mul_le_mul_of_nonneg_left sqcap (by positivity))
  have aff:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.charge U j≤59/10*(q:ℝ)^2:=(crossed.affine_cost j).trans (mul_le_mul_of_nonneg_left sqcap (by norm_num))
  have l:=moments.directional j (45/100) (by norm_num);have r:=moments.directional j (63/100) (by norm_num)
  have a:=straight (2/5) (by norm_num);have b:=straight (13/20) (by norm_num)
  fin_cases k <;> norm_num [form,cost,sideRatio,sideBound,value_append,value_weight,leg,pairSq,affine,product,g,q,Root.cap] at l r a b aff ⊢ <;> linarith only [a,b,aff,l,r]
theorem side_bill {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (Z : Placement (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) U) (P : Budget (i:=i) U)
    (hr : 0≤r) (cap : r≤(q:ℝ)) (j : Slot) (k : Fin 5) (m : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) :
    value Z.z (form i m (.side j k))≤(cost i m (.side j k):ℝ) :=
  side_bill_of_costs U Z P.crossed P.moments hr cap j k m

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (raw)
open Geometry.Basic (dot_self length_nonneg length_sq)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver Residual.Receiver00 Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse (R xy det poly pair own sh oa)
open scoped Classical BigOperators Fin.NatCast
noncomputable section
theorem basis_bill {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} {r : ℝ} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (Z : Placement _ U) (P : Budget U)
    (hr : 0≤r) (cap : r≤(q:ℝ)) (aud : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.audit (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds)=true) (k : Kind) :
    let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
    value Z.z (form i m k)≤(cost i m k:ℝ):=by
  let g:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i;let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short g) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
  change value Z.z (form i m k)≤(cost i m k:ℝ)
  have sqcap:=pow_le_pow_left₀ hr cap 2
  obtain ⟨ownAt,shAt⟩:=names Z;have hAt (j : Slot):Z.z (oa j)=U.points j.val:=Z.hands j
  cases k with
  | hand j=>
    have h:=U.tips j (Central.Classification.SeventeenCentral.Annular.o j) (Or.inl rfl);have k:=U.tips j (Central.Classification.SeventeenCentral.Annular.o (j+1)) (Or.inr rfl)
    have a:=pow_le_pow_left₀ (length_nonneg _) (h.trans cap) 2;have b:=pow_le_pow_left₀ (length_nonneg _) (k.trans cap) 2
    simp only [form,cost,value_append,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,ownAt,hAt,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow]
    rw [length_sq] at a b;change sqDist _ _≤_ at a b;linarith only [a,b]
  | triangle j=>
    have a:=Finset.sum_le_sum (s:=Finset.univ) (fun k : Fin 3=>fun _=>(Z.face_rods j k).trans sqcap)
    simpa [form,cost,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,vertex] using a
  | area j=>exact area_bill U Z P hr cap j m
  | side j k=>exact side_bill U Z P hr cap j k m
  | port k=>
    have pp:0<(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ):=by exact_mod_cast (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.positive 0 k).2.1
    have port:value Z.z (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.port k)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U):=by
      simp only [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.port,value_all,value_append,value_weight,value_one,det,xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,shAt,
        DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw,Rat.cast_intCast,Rat.cast_neg,neg_mul,sub_eq_add_neg]
    rw [form,value_weight,port,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,one_div_mul_eq_div]
    apply (div_le_iff₀ pp).mpr
    change DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤((q^2:ℚ):ℝ)*_
    rw [Rat.cast_pow,mul_comm];exact (P.ports k).trans (mul_le_mul_of_nonneg_left sqcap pp.le)
  | floor j=>
    simp only [form,cost,value_weight,value_one,xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Z.sites,dot_self,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    by_cases start:j.val<17
    · let h:Slot:=⟨j.val,start⟩
      have eq:label j=Central.Classification.SeventeenCentral.Annular.o h:=Fin.ext rfl
      simpa [start,eq,q] using neg_le_neg (P.sites.owner_radius h)
    · let t:Shell:=⟨j.val-17,by omega⟩
      have eq:label j=Central.Classification.SeventeenCentral.Annular.sh t:=by apply Fin.ext;change j.val=17+(j.val-17);omega
      simpa [start,eq,q] using neg_le_neg (P.sites.shell_radius t)
  | mean=>
    have a:=P.crossed.average.le.trans (mul_le_mul_of_nonneg_left sqcap (show 0≤17*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.mean:ℝ) by norm_num [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.mean]))
    simpa [form,cost,hub,value_all,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,shAt,hAt,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.leg,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint] using a
  | moment k=>
    fin_cases k
    · have bound := neg_le_neg P.moments.first.le
      simpa [form,cost,hub,xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,hAt,shAt,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.product,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint,neg_div] using bound
    · have bound := neg_le_neg P.moments.second.le
      simpa [form,cost,hub,xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,shAt,dot_self,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.radialNorm,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint,neg_div] using bound
  | wall j=>simpa [form,cost,xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Z.sites,dot_self] using P.sites.walls j
  | angle k=>
    let p:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pairs.getD k.val (0,0)
    have f:p.1<p.2:=(by decide : ∀ a : Fin 136,(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pairs.getD a.val (0,0)).1<(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pairs.getD a.val (0,0)).2) k
    have bound:=P.directions.source (Or.inr aud) p.1 p.2 f
    simpa only [p,form,cost,arg,xy,det,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,value_append,value_weight,hAt,Rat.cast_neg,neg_mul,sub_eq_add_neg] using bound

theorem tail_pay {i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} {r : ℝ} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (Z : Placement _ U) (P : SiteCosts U) (v : EqCode) :
    value Z.z (tailForm (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) v)=(tailCost v:ℝ):=by
  have hAt (j : Slot):Z.z (oa j)=U.points j.val:=Z.hands j
  have ownAt:∀ j,Z.z (own j)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U j:=(names Z).1
  by_cases face:v.val<54
  · let j:Face:=((v.val/2:Nat):Face);let k:Fin 3:=((v.val%2+1:Nat):Fin 3)
    have tie:=Z.equal_rods j k
    simp only [tailForm,tailCost,ite_eq_left face,ite_eq_left (by omega : v.val<71),DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq,value_one,value_append,value_weight,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,
      Rat.cast_zero,Rat.cast_neg,Rat.cast_one,neg_one_mul,vertex];linarith only [tie]
  · by_cases hand:v.val<71
    · let t:Slot:=((v.val-54:Nat):Slot)
      have tie:=P.balanced t
      simp only [tailForm,tailCost,ite_eq_right face,ite_eq_left hand,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq,value_one,value_append,value_weight,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,hAt,ownAt,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner,
        Rat.cast_zero,Rat.cast_neg,Rat.cast_one,neg_one_mul];linarith only [tie]
    · simpa only [tailForm,tailCost,ite_eq_right face,ite_eq_right hand,xy,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,hAt,dot_self,Rat.cast_one] using U.winding.unit_length ((v.val-71:Nat):Slot)
theorem discount_nonnegative (z : Node→Point) (t : Kind) (w : ℚ):0≤value z (discount t w):=by
  cases t <;> try {exact le_refl 0}
  rename_i j k
  have f:0≤fraction (w*sideRatio k):=by
    unfold fraction;apply sub_nonneg.mpr;apply (div_le_iff₀ (by norm_num [precision])).mpr;exact Int.floor_le _
  have pos:(0:ℝ)≤(fraction (w*sideRatio k):ℝ):=by exact_mod_cast f
  simp only [discount,value_weight];apply mul_nonneg pos;split <;> simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,sqDist] <;> positivity
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows
