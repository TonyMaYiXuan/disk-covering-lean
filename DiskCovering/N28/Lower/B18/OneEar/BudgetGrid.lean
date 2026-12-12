module

public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.N28.Lower.B18.FourFanGeometry
public import DiskCovering.N28.Lower.B18.OneEar.BudgetData
public import DiskCovering.N28.Lower.B18.K8.OuterCost
public import DiskCovering.N28.Lower.B17.FourCutPrice
meta import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.N28.Lower.B18.FourFanGeometry
meta import DiskCovering.N28.Lower.B18.OneEar.BudgetData
meta import DiskCovering.N28.Lower.B18.K8.OuterCost
meta import DiskCovering.N28.Lower.B17.FourCutPrice

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.Budget
open K8.EightShell.Price (Cell r edgeAt join)
open FourFan.Grid (read num upperA)
open B17.FourCut (Slab Angle sinLo halfLo atAngle above tax)
open Minimality.OwnerEdgeTax (A)
abbrev Group:=Fin 16
def p : ℚ:=37/5
def group (i : Cell) : Group:=⟨i.val/32,by have :=i.isLt; omega⟩
def heights:=read Data.paths
def radMin:=read Data.minRadius
def endMin:=read Data.minEnd
def taxes:=read Data.taxes
attribute [irreducible] heights radMin endMin taxes
def V (n : Nat) (i : Cell):=num heights (n*512+i.val)
def R (a : Group):=num radMin a.val
def W (a : Group):=num endMin a.val
def T (a : Slab):=num taxes a.val
def z (i j : Group) (a : Angle):=4*R i*R j*(halfLo a)^2
def slot (i j : Group) (a : Angle) : Slab:=⟨min 2400 (600*z i j a).floor.toNat,by omega⟩

-- A source cell's edge prices are independent of the path length.
@[noinline] private def checkTransitions
    (prices : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 8 512) (heights : Exact.Certificate.FiniteTable.FiniteMatrix ℚ 9 512)
    (a : Fin 64) : Bool :=
  (List.finRange 8).all fun n => (List.finRange 8).all fun b =>
    (List.finRange _).all fun j =>
      decide (heights.get n.succ (join a b) ≤ prices.get b j + heights.get n.castSucc j)

private def transitionsCheck (a : Fin 64) : Bool :=
  checkTransitions (Exact.Certificate.FiniteTable.materialize fun b j => edgeAt p (join a b) j)
    (Exact.Certificate.FiniteTable.materialize fun n i => V n.val i) a

private theorem transitions_spec (a : Fin 64) :
    transitionsCheck a = true ↔ ∀ (n : Fin 8) (b : Fin 8) (j : Cell),
      V (n.val+1) (join a b) ≤ edgeAt p (join a b) j + V n.val j := by
  simp only [transitionsCheck, checkTransitions, Exact.Certificate.FiniteTable.materialize_get,
    List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq, Fin.val_succ, Fin.val_castSucc]

private theorem allTransitions : ∀ a : Fin 64, transitionsCheck a = true := by native_decide

private theorem transChunk (n : Fin 8) (a : Fin 64) : ∀ (b : Fin 8) (j : Cell),
    V (n.val+1) (join a b) ≤ edgeAt p (join a b) j + V n.val j :=
  (transitions_spec a).mp (allTransitions a) n

theorem trans (n : Fin 8) (i j : Cell) : V (n.val+1) i≤edgeAt p i j+V n.val j :=by
  let a : Fin 64:=⟨i.val/8,by have:=i.isLt; omega⟩
  let b : Fin 8:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
  have eq:join a b=i:=Fin.ext (by dsimp [join,a,b]; omega)
  simpa only [eq] using transChunk n a b j

theorem bounds : ∀ i : Cell,V 0 i=0 ∧ 0≤R (group i) ∧ R (group i)≤r i ∧ W (group i)≤V 8 i :=by native_decide
private theorem taxSteps : ∀ i : Fin 2400,T i.castSucc≤T i.succ :=by native_decide
private theorem taxBelow : ∀ i : Slab,2*T i≤tax i :=by native_decide

private def check (i j : Group) (a : Angle) : Prop :=
  4<z i j a ∨ ((slot i j a).val/600:ℚ)≤z i j a ∧
    35*upperA-71/100 < W i+W j+R i*R j*sinLo a/2+T (slot i j a)+p*(2*(3141592/10^6)-above a)
private instance (i j : Group) (a : Angle) : Decidable (check i j a) :=by unfold check; infer_instance
private theorem endings (i : Group) : ∀ j a,check i j a :=by revert i; native_decide

theorem path {n : Nat} (hn : n≤8) (s : Nat→Cell) :
    V n (s 0) ≤ ∑ k∈Finset.range n,edgeAt p (s k) (s (k+1)) :=by
  induction n generalizing s with
  | zero=>simp [(bounds _).1]
  | succ n ih=>
    have h:=trans (⟨n,by omega⟩:Fin 8) (s 0) (s 1)
    have rest:=ih (by omega) (fun k=>s (k+1))
    rw [Finset.sum_range_succ'] 
    exact le_trans h (by linarith only [rest])

noncomputable section
theorem rebate (leg : B17.FourCut.Leg) (k : Slab) (lower : (k.val:ℝ)/600≤leg.squared) :
    (T k:ℝ)≤A-leg.area :=by
  obtain ⟨box,blo,bhi,lo,hi⟩:=B17.FourCut.box leg.nonneg leg.cap
  have t:=B17.FourCut.tax_le leg leg box (by linarith only [lo]) (by linarith only [hi])
  have le : k≤box :=by
    by_contra! too
    have big : (box.val:ℝ)+1≤(k).val:=by exact_mod_cast (show box.val+1≤(k).val from too)
    linarith only [lower,bhi,big]
  have mono : Monotone T:=Fin.monotone_iff_le_succ.mpr taxSteps
  have two : 2*(T k:ℝ)≤tax box :=by exact_mod_cast (mul_le_mul_of_nonneg_left (mono le) (by decide: (0:ℚ)≤2)).trans (taxBelow box)
  linarith only [t,two]

theorem scalar (i j : Cell) (leg : B17.FourCut.Leg) {x m : ℝ}
    (x0 : 0≤x) (x1 : x≤5/4) (mass : (r i:ℝ)*(r j:ℝ)≤m)
    (chord : 4*m*(Real.sin (x/2))^2≤leg.squared) :
    35*A-71/100 < (V 8 i:ℝ)+(V 8 j:ℝ)+m*Real.sin x/2+(A-leg.area)+(p:ℝ)*(2*Real.pi-x) :=by
  let u:=group i
  let v:=group j
  obtain ⟨_,ru,ri,vi⟩:=bounds i
  obtain ⟨_,rv,rj,vj⟩:=bounds j
  have pos : (0:ℝ)≤(R u:ℝ)*(R v:ℝ):=by exact_mod_cast mul_nonneg ru rv
  have mm : (R u:ℝ)*(R v:ℝ)≤m:=(by exact_mod_cast mul_le_mul ri rj rv (ru.trans ri) :
    (R u:ℝ)*(R v:ℝ)≤(r i:ℝ)*(r j:ℝ)).trans mass
  obtain ⟨a,al,ah⟩:=B17.FourCut.choose_angle x0 x1
  obtain ⟨s0,sn,h0,sh⟩:=B17.FourCut.angles a
  have a0:(0:ℝ)≤atAngle a:=by unfold atAngle; positivity
  have sine:=(show (sinLo a:ℝ)≤(Minimality.ThreeFan.L (atAngle a):ℝ) by exact_mod_cast sn).trans
    (Minimality.ThreeFan.sine_at a0 al x1)
  have half : (halfLo a : ℝ) ≤ Real.sin (x/2) := by
    apply ((Rat.cast_le (K := ℝ)).2 sh).trans
    apply Minimality.ThreeFan.sine_at (a := atAngle a / 2)
    · push_cast
      linarith only [a0]
    · push_cast
      linarith only [al]
    · linarith only [x1]
  have chordLo : (z u v a:ℝ)≤leg.squared :=by
    have h:=mul_le_mul mm (pow_le_pow_left₀ (by exact_mod_cast h0) half 2) (sq_nonneg _) (pos.trans mm)
    unfold z; push_cast; linarith only [chord,h]
  rcases endings u v a with impossible|⟨base,margin⟩
  · have t:(4:ℝ)<(z u v a:ℝ):=by exact_mod_cast impossible
    linarith only [leg.cap,chordLo,t]
  have baseReal := (Rat.cast_le (K := ℝ)).2 base
  push_cast at baseReal
  have leg_bound := rebate leg (slot u v a) (baseReal.trans chordLo)
  have snm:=mul_le_mul mm sine (by exact_mod_cast s0) (pos.trans mm)
  have cash := (Rat.cast_lt (K := ℝ)).2 margin
  push_cast at cash
  have up : A≤(upperA:ℝ):=B16.OwnerCaps.Radial.A_hi
  have v₁ : (W u:ℝ)≤V 8 i:=by exact_mod_cast vi
  have v₂ : (W v:ℝ)≤V 8 j:=by exact_mod_cast vj
  have angleSaving : (p : ℝ) * (2 * (3141592/10^6) - (above a : ℝ)) ≤
      (p : ℝ) * (2 * Real.pi - x) :=
    mul_le_mul_of_nonneg_left (by linarith only [Real.pi_gt_d6, ah])
      (by unfold p; norm_num)
  linarith only [cash,leg_bound,snm,v₁,v₂,up,angleSaving]
end
end DiskCovering.N28.Lower.B18.OneEar.Budget
