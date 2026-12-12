module

public import DiskCovering.N29.Lower.B16.Sole.Invoice
meta import DiskCovering.N29.Lower.B16.Sole.Invoice

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim diskEdges ownerShell positiveOwners)
open Geometry.Basic (length vsub)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped BigOperators Classical
def rationalCredit (p : Price) (y : ℚ) : ℚ :=
  ∑ i : Fin 16,if y≤(cuts.get i:ℚ)/100 then price (p.transfer.get i) else 0

theorem credit_cast (p : Price) (y : ℚ) : (rationalCredit p y:ℝ)=transfer p (y:ℝ) := by
  unfold rationalCredit transfer
  push_cast;apply Finset.sum_congr rfl
  intro i _
  have castCompare : (y : ℝ) ≤ (cuts.get i : ℝ)/100 ↔ y ≤ (cuts.get i : ℚ)/100 := by
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ) (p := y) (q := (cuts.get i : ℚ)/100))
  by_cases h : y≤(cuts.get i:ℚ)/100 <;> simp [h,castCompare]

/-- The smallest radial credit throughout each closed interval is its right-end credit. -/
theorem zero_table : ∀ (t : Fin 5) (c : Fin 420) (i : Fin 4),let p:=prices.get t
    i≠0 → p.arities.get i=true →
    max 0 ((price p.mass-price (p.proxy.get i))*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.price .shell c-price p.tag)-
      rationalCredit p (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell c).hi≤price (p.zero.get i) := by native_decide

theorem nonnegative : ∀ t : Fin 5,0≤(prices.get t).tag ∧ ∀ i : Fin 4,0≤(prices.get t).zero.get i := by decide +kernel

noncomputable section
variable {m n : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

theorem locate {y : ℝ} (lo : (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left .shell:ℝ)≤y) (hi : y≤(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.right .shell:ℝ)) :
    ∃ c : Fin 420,Exact.Interval.Contains (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell c) y := by
  have first : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot .shell 0=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left .shell:=by simp [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot]
  have last : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot .shell 420=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.right .shell:=by norm_num [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot]
  have ex : ∃ i : ℕ,i≤420 ∧ y≤(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot .shell i:ℝ):=⟨420,le_rfl,last.symm ▸ hi⟩
  let j:=Nat.find ex
  have h : j≤420 ∧ y≤(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot .shell j:ℝ):=Nat.find_spec ex
  by_cases z : j=0
  · refine ⟨0,?_,?_⟩
    · simpa only [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell,Fin.val_zero,first] using lo
    · have step : (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot .shell 0:ℝ)≤(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot .shell 1:ℝ):=by norm_num [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.right,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.E,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius,q]
      exact (z ▸ h.2).trans step
  · let i : Fin 420:=⟨j-1,by omega⟩
    have back : i.val+1=j:=by dsimp [i];omega
    have below : (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot .shell i.val:ℝ)≤y:=by
      by_contra! above
      have bad : j≤ i.val:=Nat.find_min' ex ⟨i.isLt.le,above.le⟩
      omega
    refine ⟨i,below,?_⟩
    change y ≤ (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.knot .shell (i.val+1) : ℝ)
    rw [back]
    exact h.2

theorem one_zero (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {x : Fin n} (C : Circle D Q x) (z : Fin 248)
    (address : «matches» (keys.get z).1 W x) (j : Fin m) (zero : W.g j=0)
    (geom : let X:=unitCenter d r x;let Y:=unitCenter d r (label W j)
      ∀ c : Fin 420,Exact.Interval.Contains (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell c) (length Y) →
        radialMass X Y 1≤(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.price .shell c:ℝ))
    (shell : label W j∈shell Q (positiveOwners d) D.labels.1) :
    let p:=prices.get (keys.get z).2
    shellMass W x p j-tag W x p j-shellCredit W p j≤allowance W p (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j) := by
  let t:=(keys.get z).2;let p:=prices.get t
  let b:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j
  let X:=unitCenter d r x;let Y:=unitCenter d r (label W j)
  have member : j∈Finset.univ.filter (fun a=>DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g a=b ∧ W.g a=0):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,zero⟩
  have someZero : 0<DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount W.g b:=Finset.card_pos.mpr ⟨j,member⟩
  have nr:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zero_fiber W.g W.sum b
  have lim:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.provider_counts W).1 b
  let i : Fin 4:=⟨DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount W.g b,by omega⟩
  have count : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g b=i.val+1:=by dsimp [i];omega
  have live : p.arities.get i=true:=(aggregate z).1.1 i (by
    rw [←address.2.2];exact Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,count⟩⟩)
  have fee : receiving p W b=(price (p.proxy.get i):ℝ):=by
    simp [receiving,proxyAt,count,i.isLt]
  have budget : allowance W p b=(price (p.zero.get i):ℝ):=by
    unfold allowance;rw [count,read_eq]
  have w : (0:ℝ)≤(price p.mass:ℝ)-(price (p.proxy.get i):ℝ):=by
    have h : 0≤p.mass-p.proxy.get i:=sub_nonneg.mpr ((signs t).2 i).2
    unfold DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.scale;push_cast;linarith [show (0:ℝ)≤p.mass-p.proxy.get i by exact_mod_cast h]
  let cs:=transfer p (length Y)
  have credit0 : 0≤cs:=Finset.sum_nonneg (fun a _=>by
    have h:=weights t a
    split_ifs <;> first | rfl | (unfold DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.scale;push_cast;positivity))
  have val0 : (0:ℝ)≤price (p.zero.get i):=by have:= (nonnegative t).2 i;unfold DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.scale;push_cast;positivity
  have tag0 : (0:ℝ)≤price p.tag:=by have:=(nonnegative t).1;unfold DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.scale;push_cast;positivity
  have «local» : max 0 (((price p.mass:ℝ)-(price (p.proxy.get i):ℝ))*radialMass X Y 1-price p.tag)-cs≤price (p.zero.get i):=by
    by_cases near : length Y≤(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.right .shell:ℝ)
    · have lo : (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left .shell:ℝ)≤length Y:=by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius,Y] using C.shellFar _ shell
      obtain ⟨c,inside⟩:=locate lo near
      have roof:=geom c inside
      have tab:=zero_table t c i (fun h=>by have e:=congrArg Fin.val h;dsimp [i] at e;omega) live
      have real : max 0 (((price p.mass:ℝ)-(price (p.proxy.get i):ℝ))*(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.price .shell c:ℝ)-price p.tag)-
          (rationalCredit p (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell c).hi:ℝ)≤price (p.zero.get i):=by exact_mod_cast tab
      rw [credit_cast] at real
      exact (sub_le_sub (max_le_max_left _ (sub_le_sub_right (mul_le_mul_of_nonneg_left roof w) _))
        (transfer_anti t inside.2)).trans real
    · have hd:=abs_le.mp (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.metric X Y (by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.E,X] using C.inside)).1
      have far : 1+1≤length (vsub Y X):=by
        have h : (1:ℝ)+1+DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.E<length Y := by
          simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.right,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius] using lt_of_not_ge near
        linarith only [hd.2,h]
      have empty : radialMass X Y 1=0:=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.no_arc le_rfl far _ _
      rw [empty,mul_zero,zero_sub,max_eq_left (neg_nonpos.mpr tag0)]
      linarith
  change shellMass W x p j-tag W x p j-shellCredit W p j ≤ allowance W p b
  rw [budget];unfold shellMass tag share shellCredit
  by_cases mark : label W j∈neighbors D.labels.1 x
  · simp only [mark,zero,ite_true,show DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j=b from rfl,fee]
    exact (sub_le_sub_right (le_max_right _ _) cs).trans «local»
  · simp only [ite_eq_right mark,zero_mul,sub_zero];linarith only [credit0,val0]

/-- Outside the already checked tangent cell only actual zero sites and cells
containing their true radius are requested. All other radii are covered directly. -/
def Interior (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) : Prop :=
  ∀ j,W.g j=0 → ∀ c : Fin 420,c≠DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.sample →
    Exact.Interval.Contains (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell c) (length (unitCenter d r (label W j))) →
    radialMass (unitCenter d r x) (unitCenter d r (label W j)) 1≤(DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.price .shell c:ℝ)

theorem zeroes (A : Full D Q v o) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {x : Fin n} (C : Circle D Q x)
    (z : Fin 248) (address : «matches» (keys.get z).1 W x) (interior : Interior W x) :
    Zero W x (prices.get (keys.get z).2) := by
  intro j hj
  apply one_zero W C z address j hj
  · dsimp only
    intro c h
    by_cases eq : c=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.sample
    · subst c
      have bound := DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.physical _ _ (by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.E] using C.inside) .shell DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.sample _
        DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.samples.1 h
      simpa only [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius,Nat.cast_one] using bound
    · exact interior j hj c eq h
  · change label W j ∈ ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
    rw [←A.labels.2.1]
    exact Finset.mem_image_of_mem v (Finset.mem_univ (W.perm j))
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
