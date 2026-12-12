module

public import DiskCovering.N29.Lower.B16.Sole.MovingCaps

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cover_radius_pos positiveOwners)
open Geometry.Basic (length length_nonneg length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff
open scoped BigOperators Classical Fin.NatCast
noncomputable section

def markedBill (p : Price) (s : ℝ) :=
  max 0 ((price p.mass:ℝ)*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.bound .shell s-(price p.tag:ℝ))
def receiverBill (p : Price) (i : Fin 4) (u : ℝ) :=
  (i.val:ℝ)*transfer p (u-2)+(price (p.proxy.get i):ℝ)*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.bound .provider u-(price (p.receiver.get i):ℝ)
def allowedRadii (s R u v : ℝ) : Prop := (q:ℝ)≤R ∧ (q:ℝ)-1≤u ∧ u≤R ∧ R≤49/10 ∧ |u-s|≤v ∧ v∈Set.Icc (0:ℝ) 2

/-- A scalar problem with precisely the five published prices, both
curves, true target radius and source endpoint arities. -/
def StripPrice (g : Fin 4) (s : ℝ) : Prop :=
  ∃ lam nu M : ℝ,0≤lam ∧ 0≤nu ∧
    (∀ R u v : ℝ,allowedRadii s R u v → lam*beta R u+nu*alpha v≤M) ∧
    ∀ (R u v a b : ℝ),allowedRadii s R u v → Scalar s u v a b →
    ∀ k : Fin 5,let p:=prices.get k; p.steps.get g=true → ∀ i : Fin 4,p.arities.get i=true →
      2*(|endpointValue lam nu s u a b|+lam*beta R u+nu*alpha v)+2*((g.val-1:ℕ):ℝ)*M+
        markedBill p s+receiverBill p i u≤(price (p.positive.get g):ℝ)

def Uniform : Prop :=
  ∀ (g : Fin 4),g≠0 → ∀ s : ℝ,(q:ℝ)-3≤s → s≤49/10 → ¬Exact.Interval.Contains (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.cell .shell 0) s → StripPrice g s

variable {m : ℕ} [NeZero m]

theorem end_used (g : Fin m→ℕ) (j : Fin m) : used g (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j) :=
  Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

theorem start_used (g : Fin m→ℕ) (sum : (∑ j,g j)=16) (j : Fin m) : used g (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j) := by
  let k : Fin m:=⟨if j.val=0 then m-1 else j.val-1,by have mp:=NeZero.pos m;have jp:=j.isLt;split <;> omega⟩
  have eq : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g k=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j:=by
    rw [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.end_prefix,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start]
    by_cases z : j.val=0
    · have last : k.val+1=m:=by dsimp [k];rw [ite_eq_left z];have mp:=NeZero.pos m;omega
      have endp : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g m=16:=by
        rw [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt,←Fin.sum_univ_eq_sum_range (fun n : ℕ=>g (n:Fin m)) m]
        have index (i : Fin m) : (i.val:Fin m)=i:=Fin.ext (by simp)
        simpa only [index] using sum
      rw [last,endp,z,show DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g 0=0 by simp [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt]];decide
    · have last : k.val+1=j.val:=by dsimp [k];rw [ite_eq_right z];omega
      rw [last]
  exact eq ▸ end_used g k

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

theorem all_radii (A : Full D Q v o) (M : CappedMinimum 29 n r d) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    {x : Fin n} (C : Circle D Q x) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (j : Fin m) (t : ℕ) (live : t≤W.g j) :
    allowedRadii (length (shellPoint W j)) (1/r) (length (ownerPoint W j t)) (length (vsub (ownerPoint W j t) (shellPoint W j))) := by
  let Y:=ownerPoint W j t;let S:=shellPoint W j
  have hr:=cover_radius_pos M.covering
  have upper:=unit_bound M (ownerAt D hb (who W j t)) coarse
  have tr : length Y≤length (vsub Y S)+length S:=by simpa only [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] using length_vsub_triangle Y S (0,0)
  have ts : length S≤length (vsub Y S)+length Y:=by
    simpa only [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,length_vsub_swap S Y] using length_vsub_triangle S Y (0,0)
  exact ⟨(scaled_target hr cap).le,(radial W C A j t).2,upper.1,upper.2,abs_le.mpr ⟨by linarith,by linarith⟩,
    length_nonneg _,true_leg W hr j t live⟩

theorem marked_price (bank : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.Remaining) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (A : Full D Q v o) {x : Fin n}
    (C : Circle D Q x) (k : Fin 5) (j : Fin m) (hp : 0<W.g j) :
    shellMass W x (prices.get k) j-tag W x (prices.get k) j≤markedBill (prices.get k) (length (shellPoint W j)) := by
  let p:=prices.get k
  have lo : (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left .shell:ℝ)≤length (shellPoint W j):=by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius] using (radial W C A j 0).1
  have bound:=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.physical bank (unitCenter d r x) (shellPoint W j) (by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.E] using C.inside) .shell lo
  have pos : (0:ℝ)≤price p.mass:=by have h:=(signs k).1;unfold DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.scale;push_cast;positivity
  change shellMass W x p j-tag W x p j≤_
  unfold shellMass tag markedBill share
  by_cases m : label W j∈neighbors D.labels.1 x
  · simp only [ite_eq_left m,ite_eq_right (Nat.ne_of_gt hp)]
    simp only [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius,Nat.cast_one] at bound
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left bound pos) _).trans (le_max_right _ _)
  · simp only [ite_eq_right m,zero_mul,sub_zero];exact le_max_left _ _

theorem receiver_price (bank : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.Remaining) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {x : Fin n} (C : Circle D Q x)
    (z : Fin 248) (h : «matches» (keys.get z).1 W x) (b : O) (use : used W.g b) :
    let p:=prices.get (keys.get z).2;let Y:=unitCenter d r (provider W b)
    ∃ i : Fin 4,p.arities.get i=true ∧ receipt W x p b≤receiverBill p i (length Y) := by
  let k:=(keys.get z).2;let p:=prices.get k
  have H := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.provider_counts W).1 b
  have use' : 0<DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g b:=use
  let i : Fin 4:=⟨DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g b-1,by omega⟩
  have cnt : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g b=i.val+1:=by dsimp [i];omega
  have zc : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount W.g b=i.val:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zero_fiber W.g W.sum b
  have active:=(aggregate z).1.1 i (by rw [←h.2.2];exact Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,cnt⟩⟩)
  have own : provider W b∈positiveOwners d:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let Y:=unitCenter d r (provider W b)
  have lo : (DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left .provider:ℝ)≤length Y:=by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.left,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius,Y] using C.ownerFar _ own
  have bound:=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Moving.physical bank (unitCenter d r x) Y (by simpa [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.E] using C.inside) .provider lo
  have fee : receiving p W b=(price (p.proxy.get i):ℝ):=by simp [receiving,proxyAt,cnt,i.isLt]
  have pos : (0:ℝ)≤price (p.proxy.get i):=by have h:=((signs k).2 i).1;unfold DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.scale;push_cast;positivity
  refine ⟨i,active,?_⟩
  change receipt W x p b≤receiverBill p i (length Y)
  unfold receipt receiverBill carry portMass;rw [zc,fee,cnt,read_eq]
  simp only [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve.kindRadius,Nat.cast_ofNat] at bound
  exact sub_le_sub_right (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left bound pos)) _
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
