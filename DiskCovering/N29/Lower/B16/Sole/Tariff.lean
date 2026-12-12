module

public import DiskCovering.N29.Lower.B16.Sole.CentralNet
public import DiskCovering.N29.Lower.B16.Sole.FourSteps
public import DiskCovering.N29.Lower.B16.Sole.Keys
public import DiskCovering.N29.Lower.B16.RingStar
public import DiskCovering.N29.Lower.B16.Sole.Curve
meta import DiskCovering.N29.Lower.B16.Sole.CentralNet
meta import DiskCovering.N29.Lower.B16.Sole.FourSteps
meta import DiskCovering.N29.Lower.B16.Sole.Keys
meta import DiskCovering.N29.Lower.B16.RingStar
meta import DiskCovering.N29.Lower.B16.Sole.Curve

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators

def scale : ℚ := 100000
def price (x : ℤ) : ℚ := x/scale
def cap (k : ℕ) : ℚ := if k=5 then 2311/100 else if k=6 then 2340/100 else if k=7 then 2342/100 else 2314/100
def cost (k : Key) (p : Price) : ℚ :=
  price ((k.degree:ℤ)*p.tag+∑ j : Fin 4,((k.advances.get j : ℤ)*p.positive.get j+
    (k.providers.get j : ℤ)*(p.receiver.get j+(j.val : ℤ)*p.zero.get j)))
def factor (p : Price) : ℚ := 113/5+price p.mass
def margin (k : Key) (p : Price) : ℚ := factor p*(3141592/1000000)-cost k p-cap k.degree
def active (k : Key) (p : Price) : Prop :=
  (∀ j : Fin 4,0<k.providers.get j → p.arities.get j=true) ∧
  (∀ j : Fin 4,j≠0 → 0<k.advances.get j → p.steps.get j=true)
instance (k p) : Decidable (active k p) := by unfold active;infer_instance

theorem signs : ∀ i : Fin 5,0≤(prices.get i).mass ∧
    ∀ j : Fin 4,0≤(prices.get i).proxy.get j ∧ (prices.get i).proxy.get j≤(prices.get i).mass := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem aggregate : ∀ i : Fin 248,let k:=(keys.get i).1;let p:=prices.get (keys.get i).2
    active k p ∧ 1/1000<margin k p := by native_decide

noncomputable section
open scoped Classical
variable {n m : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=16} {v o : Fin m→Fin n}

def proxyAt (p : Price) (b : ℕ) : ℚ :=
  if h : b-1<4 then price (p.proxy.get ⟨b-1,h⟩) else 0

theorem proxy_range (i : Fin 5) (b : ℕ) : 0≤proxyAt (prices.get i) b ∧ proxyAt (prices.get i) b≤price (prices.get i).mass := by
  unfold proxyAt price scale
  split
  · rename_i h
    obtain ⟨nz,small⟩:=(signs i).2 ⟨b-1,h⟩
    exact ⟨div_nonneg (by exact_mod_cast nz) (by norm_num),
      div_le_div_of_nonneg_right (by exact_mod_cast small) (by norm_num)⟩
  · exact ⟨le_rfl,div_nonneg (by exact_mod_cast (signs i).1) (by norm_num)⟩

def receiving (p : Price) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (i : O) : ℝ := proxyAt p (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g i)

theorem receiving_zeroes (p : Price) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (i : O) :
    receiving p W i=(if h : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount W.g i<4 then (price (p.proxy.get ⟨DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount W.g i,h⟩):ℝ) else 0) := by
  unfold receiving proxyAt
  rw [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zero_fiber W.g W.sum i]
  split <;> simp_all

theorem strict_exit (i : Fin 248) (T : ℝ)
    (central : T≤(cap (keys.get i).1.degree:ℝ))
    (fans : (factor (prices.get (keys.get i).2):ℝ)*Real.pi-
      (cost (keys.get i).1 (prices.get (keys.get i).2):ℝ)≤T) : False := by
  let k:=(keys.get i).1
  let p:=prices.get (keys.get i).2
  have gap : (1/1000:ℝ)<(factor p:ℝ)*(3141592/1000000)-(cost k p:ℝ)-(cap k.degree:ℝ) := by
    have rational : (1/1000 : ℚ) < margin k p := (aggregate i).2
    have real : ((1/1000 : ℚ) : ℝ) < (margin k p : ℝ) := Rat.cast_lt.mpr rational
    simpa only [margin,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using real
  have nonneg : 0≤(factor p:ℝ) := by
    have sign : 0≤p.mass := (signs _).1
    dsimp [factor,price,scale];push_cast;positivity
  have pi:=mul_le_mul_of_nonneg_left Real.pi_gt_d6.le nonneg
  change T≤(cap k.degree:ℝ) at central
  change (factor p:ℝ)*Real.pi-(cost k p:ℝ)≤T at fans
  linarith only [gap,pi,central,fans]

def Measures (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) : Prop :=
  ∀ i : Fin 5,let p:=prices.get i;let X:=unitCenter d r x;let w:ℝ:=price p.mass
      (w*Real.pi≤(∑ j,share W x w (receiving p W) j*radialMass X (unitCenter d r (label W j)) 1)+
        ∑ b,receiving p W b*radialMass X (unitCenter d r (provider W b)) 3) ∧
      w*Real.pi≤(∑ j,share W x w (receiving p W) j*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.debit .shell X (unitCenter d r (label W j)))+
        ∑ b,receiving p W b*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.debit .provider X (unitCenter d r (provider W b))

def Bound (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=16)
    (m : ℕ) [NeZero m] : Prop :=
  ∃ x,Circle D Q x ∧
    (∀ P : ShellPatch (positiveOwners d) Q D.labels.1,P.size=12 → (DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 x).card=9 →
      DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts.Account P x) ∧
    ∀ v o : Fin m→Fin n,∀ A : Full D Q v o,Measured A → ∀ W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o,
    (DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 x).card≤8 ∧ (∃ z : Fin 248,«matches» (keys.get z).1 W x) ∧
    Measures W x ∧
    ∀ z : Fin 248,«matches» (keys.get z).1 W x → ∀ T : Orientation D.labels,
      (∀ f,0<tripleArea d (T.val f)) →
      (factor (prices.get (keys.get z).2):ℝ)*Real.pi-(cost (keys.get z).1 (prices.get (keys.get z).2):ℝ)≤
        DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central.net D Q (1/r) T → False

set_option maxHeartbeats 1000000 in
theorem source {P : ShellPatch (positiveOwners d) Q D.labels.1} [NeZero P.size]
    (M : CappedMinimum 29 n r d) (B : Autonomous d mark r D.labels Q) (win : CountWindow d r) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (hn : n=29) (size : P.size=12) (H : Accounts D Q hb P.size) : Bound D Q hb P.size := by
  obtain ⟨x,C,all⟩:=H
  have nc:=(Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d)))
  rw [←C.full,hb,Finset.card_univ,Fintype.card_fin] at nc
  have nq : Q.card=13:=by omega
  refine ⟨x,C,fun P s h=>DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts.account P B (by omega) C s nq h,?_⟩
  intro v o A Y W
  have deep : x∈Q\DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1 := C.sole.symm ▸ Finset.mem_singleton_self x
  have noAll : ∀ f∈D.labels.1,¬f⊆positiveOwners d:=by
    have outside (i : Fin P.size) : v i∉positiveOwners d:=by
      have m:=A.labels.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
      exact Finset.disjoint_left.mp B.nonowners (Finset.mem_filter.mp m).1
    intro f hf all
    have actual:=(D.incidences.faces f hf).1
    rw [A.fill] at hf
    rcases Finset.mem_union.mp hf with inner|rim
    · rcases Finset.mem_union.mp inner with central|edge
      · obtain ⟨z,m⟩:=Finset.card_pos.mp (show 0<f.card by omega)
        exact Finset.disjoint_left.mp B.nonowners ((Finset.mem_filter.mp central).2 m) (all m)
      · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp edge
        exact outside i (all (by simp [DiskCovering.N29.Lower.Classification.OwnerAnnulus.shellSide]))
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp rim
      obtain ⟨j,_,eq⟩:=Finset.mem_image.mp (A.onShell i)
      exact outside j (eq.symm ▸ all (Finset.mem_insert_self _ _))
  have nine:=DiskCovering.N29.Lower.B16.Classification.SixteenRingStar.degree A Y M B cap hb hn deep
  have smaller : (DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 x).card≤8:=by
    by_contra! high
    exact DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice.exclude P B M coarse cap size nq hn hb noAll C (by omega)
  refine ⟨smaller,address W x size C.star.1 smaller (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan.three A B M coarse cap P size nq hn W noAll),?_,?_⟩
  swap
  · intro z matchKey T pos invoice
    have h:=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central.actual A B M win cap hb hn size (P.size_eq.symm.trans size) nq C smaller T pos
    rw [matchKey.1] at h
    exact strict_exit z (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central.net D Q (1/r) T) h.le invoice
  intro i
  have nonneg : 0≤price (prices.get i).mass:=div_nonneg (by exact_mod_cast (signs i).1) (by norm_num [scale])
  obtain ⟨shellMass,ownerMass⟩:=physical_caps C A W
  have pos : (0:ℝ)≤price (prices.get i).mass := Rat.cast_nonneg.mpr nonneg
  have receiveRange (b : O) :
      0 ≤ receiving (prices.get i) W b ∧ receiving (prices.get i) W b ≤ (price (prices.get i).mass : ℝ) := by
    obtain ⟨l,h⟩ := proxy_range i (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g b)
    exact ⟨Rat.cast_nonneg.mpr l,Rat.cast_le.mpr h⟩
  have bound := all v o A W (price (prices.get i).mass:ℝ) pos (receiving (prices.get i) W) receiveRange
  have centerBound : length (unitCenter d r x) ≤ (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.E : ℝ) := by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.E] using C.inside
  simp only [shellMass,ownerMass] at bound
  refine ⟨bound,bound.trans (add_le_add (Finset.sum_le_sum ?_) (Finset.sum_le_sum ?_))⟩
  · intro j _
    have feeBound : radialMass (unitCenter d r x) (unitCenter d r (label W j)) 1 ≤
        DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.debit .shell (unitCenter d r x) (unitCenter d r (label W j)) := by
      simpa only [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius,Nat.cast_one] using
        DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.debit_upper _ (unitCenter d r (label W j)) centerBound .shell
    apply mul_le_mul_of_nonneg_left feeBound
    have small := (receiveRange (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j)).2
    unfold share
    split_ifs <;> first | exact sub_nonneg.mpr small | exact pos | rfl
  · intro b _
    have feeBound : radialMass (unitCenter d r x) (unitCenter d r (provider W b)) 3 ≤
        DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.debit .provider (unitCenter d r x) (unitCenter d r (provider W b)) := by
      simpa only [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius,Nat.cast_ofNat] using
        DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.debit_upper _ (unitCenter d r (provider W b)) centerBound .provider
    exact mul_le_mul_of_nonneg_left feeBound (receiveRange b).1
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff
