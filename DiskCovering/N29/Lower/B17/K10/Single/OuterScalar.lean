module

public import DiskCovering.N29.Lower.B17.K10.Twin.Budget
public import DiskCovering.N29.Lower.B17.K10.Twin.BudgetCache
meta import DiskCovering.N29.Lower.B17.K10.Twin.Budget

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Exact.Interval
open scoped Classical

def sharp : ℚ:=46611/20000
def cost : ℚ:=price false

set_option maxRecDepth 40000 in
theorem ordinary : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.chords cost sharp false ⟨0,1⟩ 17=true := by native_decide

abbrev Fine := Fin 512
abbrev Part := Fin 4
def rimEdge (i : Nat) := ownerRange.lo+(ownerRange.hi-ownerRange.lo)*(i:ℚ)^2/512^2
def rimCell (i : Fine) : Bounds := ⟨rimEdge i.val,rimEdge (i.val+1)⟩
def parent (i : Fine) : Radial:=⟨i.val/4,by have hi:=i.isLt;omega⟩
def child (i : Radial) (j : Part) : Fine:=⟨4*i.val+j.val,by have l:=i.isLt;have r:=j.isLt;omega⟩
def frac (i : Fine) : Part:=⟨i.val%4,Nat.mod_lt _ (by decide)⟩
theorem address : ∀ i : Fine, child (parent i) (frac i)=i := by
  intro i
  apply Fin.ext
  change 4*(i.val/4)+i.val%4=i.val
  omega

theorem cutGood : ∀ i : Fine,DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false (rimCell i)=true ∧ 0<(rimCell i).lo := by native_decide

abbrev Triple := ℚ×ℚ×ℚ
def tick (i : Nat) : ℚ:=(i:ℚ)/8192
def exactPoint (k : Nat) : Triple :=
  let t:=tick k
  (floorRat (Exact.Interval.RationalTrig.sinRadianBounds t).1,upperRat (Exact.Interval.RationalTrig.cosRadianBounds t).2,
    floorRat (Exact.Interval.RationalTrig.cosRadianBounds t).1)
@[noinline] def points : Vector Triple 8193 := Vector.ofFn (fun i=>exactPoint i.val)
def lookup (k : Nat) := points.get ⟨k%8193,Nat.mod_lt _ (by decide)⟩
def part (l h : Nat) : Band:=⟨tick l,tick h,(lookup h).1,(lookup l).2.1,(lookup h).2.2⟩

attribute [local irreducible] points in
set_option maxRecDepth 30000 in
theorem validPart {l h : Nat} (lh : l≤h) (hi : h≤8192) : valid (part l h)=true := by
  have get {k : Nat} (lim : k≤8192) : lookup k=exactPoint k := by
    simp only [lookup,points,Exact.Certificate.FiniteTable.vector_get_ofFn,Nat.mod_eq_of_lt (by omega : k<8193)]
  unfold valid
  apply decide_eq_true
  change 0≤tick l ∧ tick l≤tick h ∧ tick h≤1 ∧
    (lookup h).1≤(Exact.Interval.RationalTrig.sinRadianBounds (tick h)).1 ∧
    (Exact.Interval.RationalTrig.cosRadianBounds (tick l)).2≤(lookup l).2.1 ∧
    (lookup h).2.2≤(Exact.Interval.RationalTrig.cosRadianBounds (tick h)).1
  rw [get hi,get (lh.trans hi)]
  refine ⟨by unfold tick;positivity,by unfold tick;exact div_le_div_of_nonneg_right (by exact_mod_cast lh) (by norm_num),
    by unfold tick;apply (div_le_iff₀ (by norm_num)).mpr;simpa using (show (h:ℚ)≤8192 by exact_mod_cast hi),
    (rounded _).1,(rounded _).2,(rounded _).1⟩

def leaf (jump : Bool) (a b : Fine) (need : ℤ) (l h : Nat) : Prop :=
  (jump=false ∧ DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a)+DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b)<tick l) ∨
    4<(zz (rimCell a) (rimCell b) (part l h)).lo ∨
    (safe (rimCell a) (rimCell b) cost (part l h) ∧ trunc need≤net (rimCell a) (rimCell b) cost (part l h))
instance (j a b w l h) : Decidable (leaf j a b w l h) := by unfold leaf;infer_instance

def ranges (j : Bool) (a b : Fine) (w : ℤ) (l h : Nat) : Nat→Bool
  | 0=>decide (leaf j a b w l h)
  | k+1=>decide (leaf j a b w l h) || (ranges j a b w l ((l+h)/2) k && ranges j a b w ((l+h)/2) h k)

def priced (j : Bool) (a b : Fine) (w : ℤ) :=
  (!j && decide (trunc w ≤ -sharp)) || ranges j a b w 0 8192 13

noncomputable section

theorem fine_cover {x : ℝ} (hx : Contains ownerRange x) : ∃ i : Fine,Contains (rimCell i) x := by
  by_contra missing
  have start : rimEdge 0=ownerRange.lo := by unfold rimEdge;ring
  have below (k : Nat) : k<512 → (rimEdge (k+1):ℝ)<x := by
    induction k with
    | zero => intro hk;by_contra! above
              apply missing
              refine ⟨0,?_⟩
              change (rimEdge 0:ℝ)≤x ∧ x≤(rimEdge 1:ℝ)
              rw [start]
              exact ⟨hx.1,above⟩
    | succ k ih => intro hk;by_contra! above
                   exact missing ⟨⟨k+1,hk⟩,(ih (by omega)).le,above⟩
  have stop:=below 511 (by decide)
  have eq : rimEdge 512=ownerRange.hi:=by unfold rimEdge;ring
  rw [show 511+1=512 by decide,eq] at stop
  exact (not_lt_of_ge hx.2) stop

theorem enclosed {a b : Bounds} {x y t z : ℝ} {l h : Nat}
    (lx : Contains a x) (ly : Contains b y) (window : (tick l:ℝ)≤t ∧ t≤(tick h:ℝ))
    (lh : l≤h) (hi : h≤8192) (id : z=(x-y)^2+2*x*y*(1-Real.cos t)) :
    Contains (zz a b (part l h)) z := by
  let v:=part l h
  obtain ⟨ll,lv,hh,_,cL,cH⟩:=of_decide_eq_true (validPart lh hi)
  have l0 : (0:ℝ)≤(v.l:ℝ):=by exact_mod_cast ll
  have h1 : (v.h:ℝ)≤1:=by exact_mod_cast hh
  have pi : (v.h:ℝ)≤Real.pi:=by linarith only [h1,Real.pi_gt_three]
  have L:=Exact.Interval.RationalTrig.cosRadian_enclosed v.l (by rw [abs_of_nonneg ll];linarith only [lv,hh])
  have H:=Exact.Interval.RationalTrig.cosRadian_enclosed v.h (by rw [abs_of_nonneg (ll.trans lv)];linarith only [hh])
  have lo:=((show (v.cosH:ℝ)≤((Exact.Interval.RationalTrig.cosRadianBounds v.h).1:ℝ) by exact_mod_cast cH).trans H.1).trans
    (Real.cos_le_cos_of_nonneg_of_le_pi (l0.trans window.1) pi window.2)
  have up:=((Real.cos_le_cos_of_nonneg_of_le_pi l0 (window.2.trans pi) window.1).trans L.2).trans
    (show ((Exact.Interval.RationalTrig.cosRadianBounds v.l).2:ℝ)≤(v.cosL:ℝ) by exact_mod_cast cL)
  have radius : Contains ⟨1-v.cosL,1-v.cosH⟩ (1-Real.cos t) := by constructor <;> push_cast <;> linarith only [lo,up]
  have diff:=subBounds_contains lx ly
  rw [id]
  simpa [zz,gap,v,pow_two,mul_assoc,mul_left_comm,mul_comm] using addBounds_contains (mulBounds_contains diff diff)
    (mulBounds_contains (scaleBounds_contains (mulBounds_contains lx ly) 2) radius)

theorem ranges_sound {a b : Fine} {j : Bool} {w : ℤ} {x y t z : ℝ}
    (lx : Contains (rimCell a) x) (ly : Contains (rimCell b) y)
    (turn : j=false → t≤DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit false x+DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit false y)
    (id : z=(x-y)^2+2*x*y*(1-Real.cos t)) (low : 0≤z) (high : z≤4)
    {l h : Nat} (lh : l≤h) (hu : h≤8192) (rng : (tick l:ℝ)≤t ∧ t≤(tick h:ℝ))
    (k : Nat) (ok : ranges j a b w l h k=true) :
    (trunc w:ℝ)≤x*y/2*Real.sin t-(cost:ℝ)*t-capacity z := by
  have one {l h : Nat} (lh : l≤h) (hu : h≤8192) (rng : (tick l:ℝ)≤t ∧ t≤(tick h:ℝ))
      (cert : leaf j a b w l h) : (trunc w:ℝ)≤x*y/2*Real.sin t-(cost:ℝ)*t-capacity z := by
    rcases cert with ⟨plain,empty⟩|impossible|⟨safe,bill⟩
    · have angles:=add_le_add (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound (cutGood a).1 (cutGood a).2 lx) (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound (cutGood b).1 (cutGood b).2 ly)
      have bad : ((DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a):ℝ)+(DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b):ℝ))<(tick l:ℝ) := by exact_mod_cast empty
      exact (not_lt_of_ge ((rng.1.trans (turn plain)).trans angles) bad).elim
    · have bounds:=enclosed lx ly rng lh hu id
      have bad : (4:ℝ)<((zz (rimCell a) (rimCell b) (part l h)).lo:ℝ):=by exact_mod_cast impossible
      exact (not_lt_of_ge (bounds.1.trans high) bad).elim
    · exact (show (trunc w:ℝ)≤(net (rimCell a) (rimCell b) cost (part l h):ℝ) by exact_mod_cast bill).trans
        (net_sound (part l h) (validPart lh hu) safe lx ly rng id low high)
  induction k generalizing l h with
  | zero=>exact one lh hu rng (of_decide_eq_true ok)
  | succ k ih=>
    rcases Bool.or_eq_true_iff.mp ok with done|sub
    · exact one lh hu rng (of_decide_eq_true done)
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp sub
    rcases le_total t (tick ((l+h)/2):ℝ) with lft|rgt
    · exact ih (by omega) (by omega) ⟨rng.1,lft⟩ left
    · exact ih (by omega) hu ⟨rgt,rng.2⟩ right

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter
