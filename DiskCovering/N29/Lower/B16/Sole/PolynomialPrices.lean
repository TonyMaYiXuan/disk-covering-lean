module

public import DiskCovering.N29.Lower.B16.Sole.PolynomialFan

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan
open Exact.Interval B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff

def markCost (p : Price) (S : Bounds) := max 0 (price p.mass*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.ceiling .shell S.lo-price p.tag)
def portCost (p : Price) (i : Fin 4) (U : Bounds) :=
  (i.val:ℚ)*rationalCredit p (U.lo-2)+price (p.proxy.get i)*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.ceiling .provider U.lo-price (p.receiver.get i)

theorem costs {s u : ℝ} {S U : Bounds} (hs : Contains S s) (hu : Contains U u) (k : Fin 5) (i : Fin 4) :
    markedBill (prices.get k) s≤(markCost (prices.get k) S:ℝ) ∧
      receiverBill (prices.get k) i u≤(portCost (prices.get k) i U:ℝ) := by
  let p:=prices.get k
  have w : (0:ℝ)≤price p.mass:=by have h:=(signs k).1;unfold price scale;push_cast;positivity
  have f : (0:ℝ)≤price (p.proxy.get i):=by have h:=((signs k).2 i).1;unfold price scale;push_cast;positivity
  have a:=mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.on_lower .shell hs.1) w
  have b:=mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.on_lower .provider hu.1) f
  have c:=mul_le_mul_of_nonneg_left (transfer_anti k (sub_le_sub_right hu.1 2)) (Nat.cast_nonneg (α:=ℝ) i.val)
  constructor
  · unfold markCost markedBill;push_cast
    exact max_le_max_left _ (sub_le_sub_right a _)
  · unfold receiverBill portCost;push_cast;rw [credit_cast];push_cast
    exact sub_le_sub_right (add_le_add c b) _

def priceOK (S U A : Bounds) (g : Fin 4) (lam : ℚ) : Bool :=
  decide (0≤S.lo ∧ 0≤U.lo ∧ 0≤A.lo) &&
  (decide (4<squareLower S U A) ||
    (decide (0≤rodLower S U A ∧ (rodLower S U A)^2≤squareLower S U A) &&
     decide (∀ (k : Fin 5),let p:=prices.get k; p.steps.get g=true → ∀ i : Fin 4,p.arities.get i=true →
       2*endpoint S U A lam+2*((g.val-1:ℕ):ℚ)*middle lam+markCost p S+portCost p i U≤price (p.positive.get g))))

theorem cell_price {S U A : Bounds} {g : Fin 4} {lam : ℚ} {s R u v a b : ℝ} (lp : 0≤lam)
    (pass : priceOK S U A g lam=true) (domain : allowedRadii s R u v) (sc : Scalar s u v a b)
    (hs : Contains S s) (hu : Contains U u) (ha : Contains A a) (k : Fin 5)
    (active : (prices.get k).steps.get g=true) (i : Fin 4) (arity : (prices.get k).arities.get i=true) :
    let p:=prices.get k
    2*(|endpointValue (lam:ℝ) (13/20) s u a b|+(lam:ℝ)*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice.beta R u+(13/20)*alpha v)+
      2*((g.val-1:ℕ):ℝ)*(middle lam:ℝ)+markedBill p s+receiverBill p i u≤(price (p.positive.get g):ℝ) := by
  obtain ⟨signs,ok⟩:=Bool.and_eq_true_iff.mp pass
  have lo:=of_decide_eq_true signs
  rcases Bool.or_eq_true_iff.mp ok with outside|good
  · have off : (4:ℝ)<(squareLower S U A:ℝ):=by exact_mod_cast of_decide_eq_true outside
    have c:=pow_le_pow_left₀ sc.chord.1 sc.chord.2 2
    linarith only [off,rod sc hs hu ha lo,c]
  obtain ⟨h,num⟩:=Bool.and_eq_true_iff.mp good
  have cap:=endpoint_cap lp domain sc hs hu ha lo (of_decide_eq_true h)
  let p:=prices.get k
  have sums : 2*(endpoint S U A lam:ℝ)+2*((g.val-1:ℕ):ℝ)*(middle lam:ℝ)+(markCost p S:ℝ)+(portCost p i U:ℝ)≤(price (p.positive.get g):ℝ):=by
    exact_mod_cast (of_decide_eq_true num) k active i arity
  have c:=costs hs hu k i
  change _≤(price (p.positive.get g):ℝ)
  linarith only [sums,cap,c.1,c.2]

def point (T : Bounds) (n i : ℕ) := T.lo+(T.hi-T.lo)*i/(n+1)
def piece (T : Bounds) {n : ℕ} (i : Fin (n+1)) : Bounds := ⟨point T n i.val,point T n (i.val+1)⟩

theorem contains_piece {T : Bounds} (n : ℕ) {x : ℝ} (mem : Contains T x) :
    ∃ i : Fin (n+1),Contains (piece T i) x:=by
  have top : point T n (n+1)=T.hi := by
    unfold point
    push_cast
    field_simp
    ring
  have low : ((point T n 0:ℚ):ℝ)≤x:=by simpa [point] using mem.1
  exact B17.Fan.B17Unit22.FanProduct.bin (fun i=>(point T n i:ℝ)) x low (by rw [top];exact mem.2)

def ownerRange : Bounds:=⟨q-1,49/10⟩
def angleRange : Bounds:=⟨0,61/100⟩

def gridOK (S : Bounds) (g : Fin 4) (lam : ℚ) (n h : ℕ) :=
  decide (0≤lam ∧ ∀ j : Fin (n+1),∀ t : Fin (h+1),priceOK S (piece ownerRange j) (piece angleRange t) g lam=true)

theorem strip {S : Bounds} {g : Fin 4} {lam : ℚ} {n h : ℕ} (done_ : gridOK S g lam n h=true)
    {s : ℝ} (hs : Contains S s) : StripPrice g s := by
  obtain ⟨lp,checked⟩:=of_decide_eq_true done_
  refine ⟨(lam:ℝ),13/20,(middle lam:ℝ),by exact_mod_cast lp,by norm_num,?_,?_⟩
  · intro R u v domain;exact mid_cap lam lp domain
  intro R u v a b domain sc k
  dsimp only
  intro active i arity
  have ur : Contains ownerRange u:=⟨by simpa [ownerRange] using domain.2.1,by simpa [ownerRange] using domain.2.2.1.trans domain.2.2.2.1⟩
  obtain ⟨j,uj⟩:=contains_piece n ur
  obtain ⟨t,at'⟩:=contains_piece h (show Contains angleRange a by simpa [angleRange,Contains] using sc.outer)
  exact cell_price lp (checked j t) domain sc hs uj at' k active i arity
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan
