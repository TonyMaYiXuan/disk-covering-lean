module

public import DiskCovering.N29.Lower.B17.K10.Single.WeightedWindows
public import DiskCovering.N29.Lower.B17.Fan.ChordBank
meta import DiskCovering.N29.Lower.B17.K10.Single.WeightedWindows
meta import DiskCovering.N29.Lower.B17.Fan.ChordBank

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine
open DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanChord Fan.B17Unit22.FanProduct Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim Exact.Interval Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted
open scoped Classical

abbrev Index:=Fin 8193
def level : Nat→Array Nat
  | 0=>Array.ofFn (fun i:Index=>top i.val)
  | k+1=>let previous:=level k;Array.ofFn (fun i:Index=>max (previous.getD i.val 0) (previous.getD (i.val+2^k) 0))
@[noinline] def frames : Vector (Array Nat) 14:=Vector.ofFn (fun k=>level k.val)
def depth (n:Nat) : Fin 14:=⟨min 13 n.log2,by omega⟩
def high (l h:Nat):Nat:=let k:=depth (h+1-l);let v:=frames.get k
  max (v.getD l 0) (v.getD (h+1-2^k.val) 0)
theorem widths : ∀ n:Fin 8194,0<n.val → 2^(depth n.val).val≤n.val ∧ n.val<2*2^(depth n.val).val:=by native_decide

private theorem peek (f:Index→Nat) (i:Nat) (hi:i<8193) : (Array.ofFn f).getD i 0=f ⟨i,hi⟩ := by
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,Option.getD_some]

theorem on_level (k i j:Nat) (first:i≤j) (last:j< i+2^k) (active:j<8193) : top j≤(level k).getD i 0 := by
  induction k generalizing i with
  | zero=>have eq : i=j:=by simp at last;omega
          subst i
          rw [level,peek _ _ active]
  | succ k ih=>
    have ii:i<8193:=by omega
    rw [level,peek _ _ ii]
    rw [pow_succ] at last
    by_cases inLeft : j< i+2^k
    · exact (ih i first inLeft).trans (le_max_left _ _)
    · exact (ih (i+2^k) (by omega) (by omega)).trans (le_max_right _ _)

theorem interval (l j h:Nat) (a:l≤j) (b:j≤h) (c:h≤8192) : top j≤high l h := by
  let n : Fin 8194:=⟨h+1-l,by omega⟩
  let k:=depth n.val
  have extent:=widths n (by dsimp [n];omega)
  change 2^k.val≤h+1-l ∧ h+1-l<2*2^k.val at extent
  simp only [high,frames,Exact.Certificate.FiniteTable.vector_get_ofFn];change _≤max ((level k.val).getD l 0) ((level k.val).getD (h+1-2^k.val) 0)
  by_cases u : j<l+2^k.val
  · exact (on_level k.val l j a u (by omega)).trans (le_max_left _ _)
  · exact (on_level k.val (h+1-2^k.val) j (by omega) (by omega) (by omega)).trans (le_max_right _ _)

def roof (l h:ℚ):ℚ:=(high (sqSlot l) (sqSlot h):ℚ)/unit
def rate : ℚ:=43/5
def sharp : ℚ:=10259/5000

noncomputable section
attribute [local irreducible] top in
theorem segment {β R z A:ℝ} (light:0≤β ∧ β≤Real.pi) (r0:0≤R) (r1:R≤1)
    (ss:z=4*R^2*(Real.sin β)^2) (price:A≤R^2*(Real.sin (2*β)/2+Real.sin β))
    {l h:ℚ} (sl:(l:ℝ)≤z) (sh:z≤(h:ℝ)) : A+(eta:ℝ)*β≤(roof l h:ℝ):=by
  let side:=2*R*Real.sin β
  have sq : side^2=z:=by dsimp [side];rw [ss];ring
  have sn:=Real.sin_nonneg_of_nonneg_of_le_pi light.1 light.2
  have value : (unit:ℝ)*(A+(eta:ℝ)*β)≤(top (physSlot z):ℝ) := by
    by_cases p : 0<side
    · have b0 : 0<β:=lt_of_le_of_ne light.1 (by rintro rfl;simp [side] at p)
      have bπ : β<Real.pi:=lt_of_le_of_ne light.2 (by rintro rfl;simp [side] at p)
      obtain ⟨u,mem,fee⟩:=Fan.B17Unit22.FanChord.transfer p ⟨r0,r1⟩ ⟨b0,bπ⟩ rfl
      have topBound : (numerator (normBand u):ℝ)≤(top (physSlot (side^2)):ℝ):=by exact_mod_cast (of_decide_eq_true (List.all_eq_true.mp (bank_checked.2.2 u) _ mem))
      rw [←sq];exact (mul_le_mul_of_nonneg_left (add_le_add price (le_refl ((eta:ℝ)*β))) (by norm_num [unit] : 0≤(unit:ℝ))).trans (fee.trans topBound)
    · have zero : side=0:=le_antisymm (le_of_not_gt p) (mul_nonneg (by positivity) sn)
      have root : R=0 ∨ Real.sin β=0:=by
        have x:2*R*Real.sin β=0:=zero
        rcases mul_eq_zero.mp x with a|b
        · left;linarith
        · exact Or.inr b
      have weak : A≤0:=by rcases root with h|h <;> simpa [h,Real.sin_two_mul] using price
      have pi : (eta:ℝ)*β≤(eta:ℝ)*Exact.Interval.ScalarTrigInterval.piBounds.hi:=mul_le_mul_of_nonneg_left (light.2.trans Exact.Interval.ScalarTrigInterval.pi_contains.2) (by norm_num [eta])
      have probe : (unit:ℚ)*eta*Exact.Interval.ScalarTrigInterval.piBounds.hi≤(top 0:ℚ):=by native_decide
      have cast : (unit:ℝ)*(eta:ℝ)*(Exact.Interval.ScalarTrigInterval.piBounds.hi:ℝ)≤(top 0:ℝ):=by exact_mod_cast probe
      rw [←sq,zero,zero_pow (by decide : 2≠0)]
      have atZero : physSlot (0:ℝ)=0:=by norm_num [physSlot]
      rw [atZero];norm_num [unit] at cast ⊢
      nlinarith only [pi,weak,cast]
  have inc : sqSlot l≤physSlot z:=by rw [←slot_cast];exact monotone_slot sl
  have dec : physSlot z≤sqSlot h:=by rw [←slot_cast];exact monotone_slot sh
  have roofOK:=interval (sqSlot l) (physSlot z) (sqSlot h) inc dec (min_le_left _ _)
  unfold roof;push_cast;apply (le_div_iff₀ (by norm_num [unit])).mpr
  exact (mul_comm _ _).trans_le (value.trans (by exact_mod_cast roofOK))
end

def delta (b : Bounds) := roof (4*b.lo^2) (4*b.hi^2)-b.lo*(1+DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.rootLo (1-b.hi^2))
def singleAt (rate sharp:ℚ) (b : Bounds) := decide (0≤b.lo ∧ 0≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.rootLo (1-b.hi^2) ∧
    (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.rootLo (1-b.hi^2))^2≤1-b.hi^2) && DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.test rate (sharp-delta b) false b
def uniformAt (rate sharp:ℚ) (b : Bounds) : Nat→Bool
  | 0=>singleAt rate sharp b
  | k+1=>singleAt rate sharp b || (uniformAt rate sharp (Geometry.Circle.HarmonicCapTree.leftHalf b) k && uniformAt rate sharp (Geometry.Circle.HarmonicCapTree.rightHalf b) k)
noncomputable section
theorem regularAt (rate sharp:ℚ) (certified:uniformAt rate sharp ⟨0,1⟩ 16=true) {β R A h m x:ℝ} (E:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.Edge false h m x A) (light:0≤β ∧ β≤Real.pi) (r0:0≤R) (r1:R≤1)
    (side : 4*h^2=4*R^2*(Real.sin β)^2) (ar : A≤R^2*(Real.sin (2*β)/2+Real.sin β)) :
    (rate:ℝ)*Real.arctan x-(m^2-h^2)*x/2+A+(eta:ℝ)*β<(sharp:ℝ) := by
  let volume:=h*(1+Real.sqrt (1-h^2))
  have packet : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.Edge false h m x volume:={E with area:=le_refl _}
  have leaf {b:Bounds} (hit:Contains b h) (cert:singleAt rate sharp b=true) :
      (rate:ℝ)*Real.arctan x-(m^2-h^2)*x/2+A+(eta:ℝ)*β<(sharp:ℝ) := by
    obtain ⟨base,checked⟩:=Bool.and_eq_true_iff.mp cert
    obtain ⟨lo,rp,rs⟩:=of_decide_eq_true base
    have cost:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.test_sound packet hit checked
    have l0 : (0:ℝ)≤b.lo:=by exact_mod_cast lo
    have left:=pow_le_pow_left₀ l0 hit.1 2;have right:=pow_le_pow_left₀ E.h0 hit.2 2
    have rpos : 0≤(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.rootLo (1-b.hi^2):ℝ):=by exact_mod_cast rp
    have lowRoot : (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.rootLo (1-b.hi^2):ℝ)≤Real.sqrt (1-h^2):=by
      apply (sq_le_sq₀ rpos (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by linarith only [pow_le_pow_left₀ E.h0 E.h1 2] : 0≤1-h^2)]
      have own : (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.rootLo (1-b.hi^2):ℝ)^2≤1-(b.hi:ℝ)^2:=by exact_mod_cast rs
      linarith only [own,right]
    have charge:=segment light r0 r1 side ar (l:=4*b.lo^2) (h:=4*b.hi^2)
      (by push_cast;linarith only [left]) (by push_cast;linarith only [right])
    have keep : (b.lo:ℝ)*(1+(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.rootLo (1-b.hi^2):ℝ))≤volume:=
      mul_le_mul hit.1 (add_le_add (le_refl 1) lowRoot) (by linarith only [rpos]) E.h0
    simp only [delta,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_one] at cost
    linarith only [charge,cost,keep]
  have cover {b:Bounds} (tree:Nat) (ok:uniformAt rate sharp b tree=true) (hit:Contains b h) :
      (rate:ℝ)*Real.arctan x-(m^2-h^2)*x/2+A+(eta:ℝ)*β<(sharp:ℝ) := by
    induction tree generalizing b with
    | zero=>exact leaf hit ok
    | succ k ih=>
      rcases Bool.or_eq_true_iff.mp ok with yes|both
      · exact leaf hit yes
      · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
        rcases Geometry.Circle.HarmonicCapTree.midpoint_cases hit with left|right
        · exact ih l left
        · exact ih r right
  have domain : Contains (⟨0,1⟩ : Bounds) h := by
    change ((0:ℚ):ℝ)≤h ∧ h≤((1:ℚ):ℝ)
    norm_num only [Rat.cast_zero,Rat.cast_one]
    exact ⟨E.h0,E.h1⟩
  exact cover 16 certified domain
end
abbrev single := singleAt rate sharp
abbrev uniform := uniformAt rate sharp
theorem all_regular : uniform ⟨0,1⟩ 16=true:=by native_decide

theorem regular {β R A h m x:ℝ} (E:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.Edge false h m x A)
    (light:0≤β ∧ β≤Real.pi) (r0:0≤R) (r1:R≤1)
    (side:4*h^2=4*R^2*(Real.sin β)^2) (ar:A≤R^2*(Real.sin (2*β)/2+Real.sin β)):
    (rate:ℝ)*Real.arctan x-(m^2-h^2)*x/2+A+(eta:ℝ)*β<(sharp:ℝ):=
  regularAt rate sharp all_regular E light r0 r1 side ar

def scheme : Scheme:=⟨rate,eta,sharp,232568/10000,roof,by norm_num [rate,eta],segment,regular⟩
abbrev priced:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.priced scheme
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine
