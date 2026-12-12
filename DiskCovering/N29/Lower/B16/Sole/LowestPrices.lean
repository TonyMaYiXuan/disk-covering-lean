module

public import DiskCovering.N29.Lower.B16.Sole.LowestGeometry
meta import DiskCovering.N29.Lower.B16.Sole.LowestGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cover_radius_pos positiveOwners)
open Geometry.Basic (Rotation length vsub)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped Classical BigOperators Fin.NatCast
def height (p : Price) := ∑ i : Fin 16,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.transfer.get i)
def shellBill (p : Price) := max 0 (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price p.mass*(15411/20000)-DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price p.tag)
def portBill (p : Price) (i : Fin 4) := (i.val:ℚ)*height p+DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.proxy.get i)*(47757/50000)-DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.receiver.get i)

theorem lowest_table : ∀ (k : Fin 5) (g : Fin 4),let p:=prices.get k; p.steps.get g=true →
    2*(18/25)+shellBill p≤DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.positive.get g) ∧ ∀ i : Fin 4,p.arities.get i=true →
      2*(18/25)+shellBill p+portBill p i≤DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.positive.get g) := by native_decide

noncomputable section
theorem height_bound (k : Fin 5) (y : ℝ) : transfer (prices.get k) y≤(height (prices.get k):ℝ) := by
  unfold transfer height;push_cast
  apply Finset.sum_le_sum
  intro i _;split
  · rfl
  · have h:=weights k i;unfold DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.scale;push_cast;positivity

variable {m n : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

theorem first_port (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {x : Fin n} (C : Circle D Q x)
    (z : Fin 248) (address : «matches» (keys.get z).1 W x) (b : O)
    (inCell : Exact.Interval.Contains (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .provider 0) (length (unitCenter d r (provider W b)))) :
    let p:=prices.get (keys.get z).2
    receipt W x p b=0 ∨ ∃ i : Fin 4,p.arities.get i=true ∧ receipt W x p b≤(portBill p i:ℝ) := by
  let k:=(keys.get z).2;let p:=prices.get k
  by_cases live : used W.g b
  · right
    have cap:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.provider_counts W).1 b
    have nz : 0<DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g b:=live
    let i : Fin 4:=⟨DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g b-1,by omega⟩
    have cnt : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g b=i.val+1:=by dsimp [i];omega
    have zc : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount W.g b=i.val:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zero_fiber W.g W.sum b
    have applied : 0<(keys.get z).1.providers.get i:=by
      rw [←address.2.2];exact Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,cnt⟩⟩
    refine ⟨i,(aggregate z).1.1 i applied,?_⟩
    have fee : receiving p W b=(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.proxy.get i):ℝ):=by simp [receiving,proxyAt,cnt,i.isLt]
    have fee0 : (0:ℝ)≤DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.proxy.get i):=by have h:=((signs k).2 i).1;unfold DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.scale;push_cast;positivity
    have mass:=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.physical _ _ (by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.E] using C.inside) .provider 0 _ masses.2.1 inCell
    rw [knots.2.2.2] at mass
    simp only [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius,Nat.cast_ofNat] at mass
    have h:=mul_le_mul_of_nonneg_left (height_bound k (length (unitCenter d r (provider W b))-2)) (Nat.cast_nonneg (α:=ℝ) i.val)
    have f:=mul_le_mul_of_nonneg_left mass fee0
    change receipt W x p b≤(portBill p i:ℝ)
    unfold receipt carry portMass portBill;rw [zc,fee,cnt,read_eq];push_cast at f ⊢
    exact sub_le_sub_right (add_le_add h f) _
  · exact Or.inl (unused W x k b live)

theorem first_shell (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {x : Fin n} (C : Circle D Q x)
    (k : Fin 5) (j : Fin m) (live : 0<W.g j) (domain : Exact.Interval.Contains (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell 0) (length (shellPoint W j))) :
    shellMass W x (prices.get k) j-tag W x (prices.get k) j≤(shellBill (prices.get k):ℝ) := by
  let p:=prices.get k
  have paid:=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.physical (unitCenter d r x) (shellPoint W j) (by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.E] using C.inside) .shell 0 _ masses.1 domain
  rw [knots.2.2.1] at paid
  simp only [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius,Nat.cast_one] at paid
  have pos : (0:ℝ)≤DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price p.mass:=by have h:=(signs k).1;unfold DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.scale;push_cast;positivity
  have bill:=mul_le_mul_of_nonneg_left paid pos
  change shellMass W x p j-tag W x p j≤(shellBill p:ℝ)
  unfold shellMass tag share shellBill;push_cast at bill ⊢
  by_cases mark : label W j∈neighbors D.labels.1 x
  · simp only [ite_eq_left mark,ite_eq_right (Nat.ne_of_gt live)]
    exact (sub_le_sub_right bill _).trans (le_max_right _ _)
  · simp only [ite_eq_right mark,zero_mul,sub_zero];exact le_max_left _ _

theorem lowest (A : Full D Q v o) (M : CappedMinimum 29 n r d) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    {x : Fin n} (C : Circle D Q x) (z : Fin 248) (address : «matches» (keys.get z).1 W x)
    (adv : ∀ j,W.g j≤3) (j : Fin m) (hp : 0<W.g j) (domain : Exact.Interval.Contains (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell 0) (length (shellPoint W j))) :
    EndAt W x (prices.get (keys.get z).2) j := by
  let k:=(keys.get z).2;let p:=prices.get k
  let g : Fin 4:=⟨W.g j,by have:=adv j;omega⟩
  have nonzero : g≠0:=by intro e;have bad:=congrArg Fin.val e;change W.g j=0 at bad;omega
  have matchg : 0<(keys.get z).1.advances.get g:=by
    rw [←address.2.1];exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have active:=((aggregate z).1.2 g nonzero matchg)
  have sPay:=first_shell W C k j hp domain
  have bank:=lowest_table k g active
  intro rot aligned
  refine ⟨0,0,0,le_rfl,le_rfl,?_,?_⟩
  · intro t _ _;simp [angles]
  intro t ending
  have bound : t≤W.g j:=by rcases ending with h|h <;> omega
  let Y:=rot.apply (ownerPoint W j t);let s:=length (shellPoint W j)
  have same : length Y=length (ownerPoint W j t):=by simp only [Y,length,Geometry.Basic.Rotation.sqNorm_apply]
  have leg : length (vsub Y (s,0))≤2:=by
    have sub : vsub Y (s,0)=rot.apply (vsub (ownerPoint W j t) (shellPoint W j)):=by
      rw [←aligned];ext <;> dsimp [Y,Geometry.Basic.Rotation.apply,vsub] <;> ring
    rw [sub,show length (rot.apply (vsub (ownerPoint W j t) (shellPoint W j)))=length (vsub (ownerPoint W j t) (shellPoint W j)) by simp only [length,Geometry.Basic.Rotation.sqNorm_apply]]
    exact true_leg W (cover_radius_pos M.covering) j t bound
  obtain ⟨inside,priceY⟩:=lowest_geometry s Y domain (same.symm ▸ (radial W C A j t).2) leg
  let b:=atEnd W j t
  have id : unitCenter d r (provider W b)=ownerPoint W j t := by
    simp only [provider,b,atEnd,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start,ownerPoint,who,Nat.cast_add]
  have recv:=first_port W C z address b (by rw [id,←same];exact inside)
  have read : readFee p.positive 0 (W.g j)=(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.positive.get g):ℝ):=read_eq _ 0 g
  change 2*(|offset s 0 0 Y|+angles _ s 0 0 Y)+2*((W.g j-1:ℕ):ℝ)*(0:ℝ)+shellMass W x p j-tag W x p j+receipt W x p b≤_
  rw [read]
  simp only [angles,zero_mul,add_zero,mul_zero]
  rcases recv with h|⟨i,slot,rb⟩
  · have p0 : 2*(18/25:ℝ)+(shellBill p:ℝ)≤DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.positive.get g) := by
      have castBound : ((2*(18/25)+shellBill p : ℚ) : ℝ) ≤ (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.positive.get g) : ℝ) :=
        Rat.cast_le.mpr bank.1
      simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using castBound
    linarith only [priceY,sPay,h,p0]
  · have p1 : 2*(18/25:ℝ)+(shellBill p:ℝ)+(portBill p i:ℝ)≤DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.positive.get g) := by
      have castBound : ((2*(18/25)+shellBill p+portBill p i : ℚ) : ℝ) ≤ (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price (p.positive.get g) : ℝ) :=
        Rat.cast_le.mpr (bank.2 i slot)
      simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using castBound
    linarith only [priceY,sPay,rb,p1]

def Rest (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) (p : Price) : Prop :=
  ∀ j,0<W.g j → ¬Exact.Interval.Contains (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell 0) (length (shellPoint W j)) → EndAt W x p j
def RemainingMass (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) : Prop :=
  ∀ j,W.g j=0 → ∀ c : Fin 420,c≠0 → c≠29 → c≠DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.sample →
    Exact.Interval.Contains (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell c) (length (shellPoint W j)) →
    radialMass (unitCenter d r x) (shellPoint W j) 1≤(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.price .shell c:ℝ)

theorem endpoints (A : Full D Q v o) (M : CappedMinimum 29 n r d) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {x : Fin n}
    (C : Circle D Q x) (z : Fin 248) (address : «matches» (keys.get z).1 W x) (adv : ∀ j,W.g j≤3)
    (rest : Rest W x (prices.get (keys.get z).2)) : EndpointPrices W x (prices.get (keys.get z).2) := by
  intro j hp
  by_cases domain : Exact.Interval.Contains (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell 0) (length (shellPoint W j))
  · exact lowest A M W C z address adv j hp domain
  · exact rest j hp domain

theorem interior (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {x : Fin n} (C : Circle D Q x) (rest : RemainingMass W x) : Interior W x := by
  intro j zero c old h
  by_cases f : c=0
  · subst c
    simpa only [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius,Nat.cast_one] using
      DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.physical _ _ (by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.E] using C.inside) .shell 0 _ masses.1 h
  by_cases g : c=29
  · subst c
    simpa only [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius,Nat.cast_one] using
      DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.physical _ _ (by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.E] using C.inside) .shell 29 _ masses.2.2 h
  exact rest j zero c f g old h
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
