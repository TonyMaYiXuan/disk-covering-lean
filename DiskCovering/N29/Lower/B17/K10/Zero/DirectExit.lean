module

public import DiskCovering.N29.Lower.B17.K10.Zero.GradedCore
meta import DiskCovering.N29.Lower.B17.K10.Zero.GradedCore

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner inner inside_count)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim onBlock positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B16.Classification.SixteenRingCore
open DiskCovering.N29.Lower.B17.B17Unit22
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
theorem amounts (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (deep : Inner D Q) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (z : origins D hb=∅)
    (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r) (loc : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U) :
    Costs U C.key ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(12*(faceCap:ℝ)-(sharpCentral C.key:ℝ))*r^2:=by
  obtain ⟨T,pos,scaled,border,inner⟩:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.original_areas C p z M A hn coarse cap U loc
  obtain ⟨st,band,all⟩:=reduced C M A deep
  have core:(onBlock D.labels.1 Q).card=12:=by
    rw [←Central.Classification.SeventeenCentral.Network.central_image C.labels C.key C.pose C.agrees,Finset.card_image_of_injective _ (Central.Classification.SeventeenCentral.Network.central_injective _ _ _)];decide
  have outer:D.labels.1.card=39:=by have cnt:=D.incidences.face_count;change D.labels.1.card+(positiveOwners d).card+2=2*n at cnt;omega
  have short:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ e=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le e
  have total:=inside_count A C.patch hb hn short
  have coreFee:=st T pos;have bandFee:=band T pos;have outerFee:=all T pos
  rw [core] at coreFee;rw [total,inner] at bandFee;rw [outer,border] at outerFee
  have paid:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(12*(faceCap:ℝ)-(sharpCentral C.key:ℝ))*r^2:=
    (shell_sum C p U loc T pos).trans (by exact_mod_cast coreFee)
  have weak:(centerTax C.key:ℝ)≤(sharpCentral C.key:ℝ):=by exact_mod_cast (by native_decide : ∀ c : Fin 471,centerTax c≤sharpCentral c) C.key
  have strict:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.DeepRim.area D M A C.patch hb hn coarse cap T pos z;rw [scaled] at strict
  norm_num [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.DeepRim.amount] at strict
  exact ⟨⟨by exact_mod_cast outerFee,paid.trans (mul_le_mul_of_nonneg_right (by linarith only [weak]) (sq_nonneg r)),
    by exact_mod_cast bandFee,strict⟩,paid⟩

structure Delivered (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17) (cover : covers n d r)
    extends DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea.Graded D Q hb cover where
  true_grade : (origins D hb).card=0 →
    let C:=toGraded.toCoordinates
    ∀ p : Central.Classification.SeventeenCentral.Catalog.Pose,∀ U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U →
      Costs U C.key ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(12*(faceCap:ℝ)-(sharpCentral C.key:ℝ))*r^2

theorem original_fees (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (deep : Inner D Q) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea.Graded D Q hb cover)) :
    Nonempty (Delivered D Q hb cover):=by
  obtain ⟨G⟩:=stock;refine ⟨⟨G,?_⟩⟩;intro z;dsimp only;intro p U h
  exact amounts _ p M A deep hn coarse cap (Finset.card_eq_zero.mp z) U h
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (checked)
open Central.Classification.SeventeenCentral
open scoped Fin.NatCast
abbrev Row := Fin 762
abbrev PortRow := Fin 1884
def wordAt (j : Row) : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id := (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.sourceOrdinals.getD j.val 0 : Nat)
def index (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) : Row := (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.address i-1 : Nat)
theorem source : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.sourceOrdinals.size=762 ∧
    (∀ j : Row,(wordAt j).val=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.sourceOrdinals.getD j.val 0 ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate (wordAt j)=3 ∧ index (wordAt j)=j) ∧
    ∀ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=3 → wordAt (index i)=i := by native_decide
def rowPass (j : Row) := DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.certificate (wordAt j)
def portIndex (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (k : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port) : PortRow := ⟨4*c.val+k.val,by omega⟩
def portPass (j : PortRow) := DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked (j.val/4 : Nat) (j.val%4 : Nat)
theorem port_eq (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (k : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port) : portPass (portIndex c k)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked c k := by
  have quotient : (((portIndex c k).val/4:Nat):DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell)=c := by
    apply Fin.ext
    change ((4*c.val+k.val)/4)%471=c.val
    have cb := c.isLt
    have kb := k.isLt
    change c.val<471 at cb
    change k.val<4 at kb
    omega
  have remainder : (((portIndex c k).val%4:Nat):DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port)=k := by
    apply Fin.ext
    change ((4*c.val+k.val)%4)%4=k.val
    have kb := k.isLt
    change k.val<4 at kb
    omega
  simp only [portPass,quotient,remainder]
def inRange (j start count : Nat) := start≤j ∧ j<start+count
instance (j a b : Nat) : Decidable (inRange j a b) := by unfold inRange; infer_instance
def rangeTest {n : Nat} (pred : Fin n→Bool) (start count : Nat) :=
  (List.finRange n).all fun j => if inRange j.val start count then pred j else true
def rows := rangeTest rowPass
def ports := rangeTest portPass
def complete := rows 0 762 && ports 0 1884
theorem one_of_range {n} {pred : Fin n→Bool} {a b} (ok : rangeTest pred a b=true) {j : Fin n}
    (hit : inRange j.val a b) : pred j=true := by
  simpa only [ite_eq_left hit] using List.all_eq_true.mp ok j (List.mem_finRange j)
theorem range_of_one {n} {pred : Fin n→Bool} {a b} (h : ∀ j : Fin n,inRange j.val a b → pred j=true) :
    rangeTest pred a b=true := by
  apply List.all_eq_true.mpr; intro j _
  by_cases mem : inRange j.val a b <;> simp [mem,h]
theorem joined {n} {pred : Fin n→Bool} {a b c} (left : rangeTest pred a b=true) (right : rangeTest pred (a+b) c=true) :
    rangeTest pred a (b+c)=true := by
  apply range_of_one;intro j hit;unfold inRange at hit
  by_cases split : j.val<a+b
  · exact one_of_range left ⟨hit.1,split⟩
  · exact one_of_range right ⟨by omega,by omega⟩
attribute [irreducible] rangeTest
theorem accepts_word (h : complete=true) (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (g : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=3) : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.ticket c i=true := by
  obtain ⟨w,p⟩:=Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr;constructor
  · apply List.all_eq_true.mpr; intro k _
    rw [←port_eq c k]
    exact one_of_range p ⟨Nat.zero_le _,(portIndex c k).isLt⟩
  · have test:=one_of_range w (j:=index i) ⟨Nat.zero_le _,(index i).isLt⟩
    simpa only [rowPass,source.2.2 i g] using test
theorem remainder (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (g : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=3) (bad : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.ticket c i=false) :
    wordAt (index i)=i ∧ (rowPass (index i)=false ∨ ∃ k : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port,portPass (portIndex c k)=false) := by
  refine ⟨source.2.2 i g,?_⟩
  by_cases a : rowPass (index i)=false
  · exact Or.inl a
  · right;by_contra! every
    have t : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.ticket c i=true:=by
      apply Bool.and_eq_true_iff.mpr;constructor
      · apply List.all_eq_true.mpr;intro k _;rw [←port_eq c k];simpa using every k
      · have e : rowPass (index i)=true:=by simpa using a
        simpa only [rowPass,source.2.2 i g] using e
    exact Bool.false_ne_true (bad.symm.trans t)
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (inner)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.OriginalArea Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
def band (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) :=if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c=4 then 1 else if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low c=5 then 2 else 3
def fromTariff (t : Array Nat) (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) : ℚ:=(t.getD (band c) 0:ℚ)/1000
theorem tariff : ∀ c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell,
    fromTariff DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.outerTariff c=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.bandTax c ∧
    fromTariff DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.centralTariff c=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.centerTax c:=by native_decide
structure SourceCosts {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) : Prop where
  outer : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U)≤(39*(faceCap:ℝ)-(fromTariff DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.outerTariff c:ℝ))*r^2
  shell : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(12*(faceCap:ℝ)-(fromTariff DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.centralTariff c:ℝ))*r^2
  inner : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.complement U≤(22*(faceCap:ℝ)-(fromTariff DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.outerTariff c:ℝ))*r^2
theorem source_cost {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} {U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r} {c} (h : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.Costs U c) : SourceCosts U c:=by
  obtain ⟨a,b⟩:=tariff c
  exact ⟨a.symm ▸ h.boundary,b.symm ▸ h.central,a.symm ▸ h.inside⟩
structure Received (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17) (cover : covers n d r)
    extends DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.Delivered D Q hb cover where
  same_word : (origins D hb).card=0 →
    let C:=toDelivered.toCoordinates
    ∃ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,∃ p : Central.Classification.SeventeenCentral.Catalog.Pose,∃ s b,
      width C.cumulative p=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i ∧ (∀ j,width C.cumulative C.pose j=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i (perm s b j)) ∧
      DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.dispatch C i ∧ (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i≤1→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.fixed i=false) ∧ (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=2→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.ticket C.key i=false) ∧
      (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=3→wordAt (index i)=i ∧ (rowPass (index i)=false ∨ ∃ k : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port,portPass (portIndex C.key k)=false)) ∧
      (complete=true→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i≠3) ∧
      ∃ U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U ∧ SourceCosts U C.key ∧
        DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(12*(faceCap:ℝ)-(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.sharpCentral C.key:ℝ))*r^2 ∧
        (51/2:ℝ)<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.complement U
theorem original (D : PhysicalDiagram d mark r) (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.Delivered D Q hb cover)) :
    Nonempty (Received D Q hb cover):=by
  obtain ⟨G⟩:=stock;refine ⟨⟨G,?_⟩⟩;intro none
  obtain ⟨i,p,s,b,e,w,src,prior,common,direct,U,_,loc,_⟩:=G.toGraded.toJointRows.original_direct none
  obtain ⟨fees,sharp⟩:=G.true_grade none p U loc
  refine ⟨i,p,s,b,e,w,src,prior,common,fun g=>remainder _ i g (direct g).2.2,?_,U,loc,source_cost fees,sharp,fees.whole_lower⟩
  intro tests g
  exact Bool.false_ne_true ((direct g).2.2.symm.trans (accepts_word tests _ i g))
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct
