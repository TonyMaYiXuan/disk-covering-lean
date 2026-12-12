module

public import DiskCovering.N25.Lower.B15.PhaseArea.Model

@[expose] public section

/-! Every cyclic interval bound below comes from the fifteen original
nonnegative responsibility gaps, their cap and their sum. -/

namespace DiskCovering.N25.Lower.B15.PhaseArea
open DiskCovering.Geometry.Basic (cross dot sqNorm)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N25.Lower.Classification
open scoped BigOperators

abbrev A : ℚ := 768676/10^7

def ArcValid (k : Fin 7) (a : DiskCovering.Geometry.Circle.RationalArcSupport.Certificate) : Bool :=
  DiskCovering.Geometry.Circle.RationalArcSupport.check a && decide (
    a.midpoint-a.halfwidth≤max 0 (1-(14-(k.val:ℚ))*A) ∧
    min 1 (((k.val:ℚ)+1)*A)≤a.midpoint+a.halfwidth)

noncomputable section

def first (k : Nat) : Finset I := Finset.univ.filter (fun i => i.val<k)

private theorem first_succ (k : Nat) (hk : k<15) :
    first (k+1)=insert (⟨k,hk⟩:I) (first k) := by
  ext j
  simp only [first,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · intro hj
    by_cases h : j.val=k
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (by omega)
  · rintro (rfl|h)
    · exact Nat.lt_succ_self k
    · omega

private theorem outside_first (k : Nat) (hk : k<15) : (⟨k,hk⟩:I)∉first k := by simp [first]

private theorem first_card (k : Nat) (hk : k≤15) : (first k).card=k := by
  induction k with
  | zero => simp [first]
  | succ k ih => rw [first_succ k (by omega),Finset.card_insert_of_notMem (outside_first k (by omega)),ih (by omega)]

def delta (g : I→ℝ) (i : I) (k : Nat) : ℝ := ∑ j∈first k,g (i+j)

private theorem rotate_add (a b : ℝ) (p : Point) :
    rotatePoint a (rotatePoint b p)=rotatePoint (a+b) p := by
  apply Prod.ext <;> simp only [rotatePoint,mul_add,Real.cos_add,Real.sin_add] <;> ring

theorem moved {z : I→Point} {g : I→ℝ} (hm : ∀ i,z (i+1)=rotatePoint (g i) (z i))
    (i : I) (k : Nat) (hk : k≤15) : z (i+Fin.ofNat 15 k)=rotatePoint (delta g i k) (z i) := by
  induction k with
  | zero =>
    simp [Fin.ofNat,delta,first,rotatePoint]
  | succ k ih =>
    have hh : delta g i (k+1)=g (i+Fin.ofNat 15 k)+delta g i k := by
      rw [delta,first_succ k (by omega),Finset.sum_insert (outside_first k (by omega))]
      have eqn : (⟨k,by omega⟩:I)=Fin.ofNat 15 k := Fin.ext (by simp [Fin.ofNat]; omega)
      rw [eqn]
      rfl
    have hs : Fin.ofNat 15 (k+1)=Fin.ofNat 15 k+1 :=
      Fin.ext (by simp [Fin.ofNat,Fin.val_add])
    rw [hs,←add_assoc,hm,ih (by omega),rotate_add,hh]

theorem arc_support {z : I→Point} {g : I→ℝ} (unit : ∀i,sqNorm (z i)=1)
    (move : ∀i,z (i+1)=rotatePoint (g i) (z i))
    (gap : ∀i,0≤g i ∧ g i≤(A:ℝ)) (total : ∑ i,g i=1)
    (k : Fin 7) (a : DiskCovering.Geometry.Circle.RationalArcSupport.Certificate) (check : ArcValid k a=true) (i : I) :
    (a.offset:ℝ)≤(a.normalX:ℝ)*dot (z i) (z (i+step k))+(a.normalY:ℝ)*cross (z i) (z (i+step k)) := by
  have ck := Bool.and_eq_true_iff.mp check
  have sides := of_decide_eq_true ck.2
  let n := k.val+1
  have small : n≤15 := by have := k.isLt; dsimp only [n]; omega
  have exactStep : step k=Fin.ofNat 15 n :=
    Fin.ext (by simp [step,Fin.ofNat,n]; have := k.isLt; omega)
  let p := fun j : I=>g (i+j)
  let s := first n
  let d := delta g i n
  have full : ∑ j,p j=1 := by
    have inj : Function.Injective (fun j : I => i+j) := fun _ _ h=>add_left_cancel h
    exact (Equiv.sum_comp (Equiv.ofBijective (fun j : I => i+j) ⟨inj,Finite.surjective_of_injective inj⟩) g).trans total
  have nonneg (t : Finset I) : 0≤∑ j∈t,p j := Finset.sum_nonneg (fun j _=>(gap (i+j)).1)
  have bound (t : Finset I) : ∑ j∈t,p j≤(t.card:ℝ)*(A:ℝ) := by
    calc
      _ ≤ ∑ _j∈t,(A:ℝ) := Finset.sum_le_sum (fun j _=>(gap (i+j)).2)
      _ = _ := by simp
  have count : s.card=n := first_card n small
  have other : (Finset.univ \ s).card=15-n := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,count]
  have split : (∑ j∈Finset.univ \ s,p j)=(∑ j,p j)-∑ j∈s,p j :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ s)
  have upper := bound s
  have outer := bound (Finset.univ \ s)
  have low := nonneg s
  have high := nonneg (Finset.univ \ s)
  rw [full] at split
  rw [other] at outer
  rw [count] at upper
  rw [Nat.cast_sub small] at outer
  change 0≤d at low
  change d≤_ at upper
  change (∑ j∈Finset.univ \ s,p j)=1-d at split
  have gl : (max 0 (1-(14-(k.val:ℚ))*A):ℝ)≤d := by
    push_cast
    apply max_le low
    dsimp only [n] at outer
    push_cast at outer
    nlinarith only [outer,split]
  have gu : d≤(min 1 (((k.val:ℚ)+1)*A):ℝ) := by
    push_cast
    apply le_min (by linarith only [high,split])
    dsimp only [n] at upper
    push_cast at upper
    exact upper
  have spectrum : |d-(a.midpoint:ℝ)|≤(a.halfwidth:ℝ) := by
    have l : (a.midpoint:ℝ)-a.halfwidth≤(max 0 (1-(14-(k.val:ℚ))*A):ℝ) := by exact_mod_cast sides.1
    have u : (min 1 (((k.val:ℚ)+1)*A):ℝ)≤(a.midpoint:ℝ)+a.halfwidth := by exact_mod_cast sides.2
    exact abs_le.mpr ⟨by linarith only [l,gl],by linarith only [gu,u]⟩
  have pos : z (i+step k)=rotatePoint d (z i) := by rw [exactStep]; exact moved move i n small
  have dx : dot (z i) (z (i+step k))=Real.cos (2*Real.pi*d) := by
    rw [pos]
    calc
      _=Real.cos (2*Real.pi*d)*sqNorm (z i) := by dsimp [dot,rotatePoint,sqNorm]; ring
      _=_ := by rw [unit,mul_one]
  have dy : cross (z i) (z (i+step k))=Real.sin (2*Real.pi*d) := by
    rw [pos]
    calc
      _=Real.sin (2*Real.pi*d)*sqNorm (z i) := by dsimp [cross,rotatePoint,sqNorm]; ring
      _=_ := by rw [unit,mul_one]
  rw [dx,dy]
  exact DiskCovering.Geometry.Circle.RationalArcSupport.sound a ck.1 d spectrum

theorem floor_true {z : I→Point} {g : I→ℝ} (unit : ∀i,sqNorm (z i)=1)
    (move : ∀i,z (i+1)=rotatePoint (g i) (z i))
    (gap : ∀i,0≤g i ∧ g i≤(A:ℝ)) (total : ∑ i,g i=1) :
    (3567/1000:ℝ)<∑ i, (cross (z i) (z (i+1))/2+sqDist (z i) (z (i+1))/5) := by
  let a := fun i=>2*Real.pi*g i
  have ht : ∑ i,a i=2*Real.pi := by simp only [a,←Finset.mul_sum,total,mul_one]
  have b (i : I) : 0≤a i ∧ a i≤121/250 := by
    have cap := mul_le_mul_of_nonneg_left (gap i).2 (show 0≤2*Real.pi by positivity)
    dsimp only [a]
    constructor
    · exact mul_nonneg (by positivity) (gap i).1
    · norm_num [A] at cap
      linarith [Real.pi_lt_d20]
  have each (i : I) : cross (z i) (z (i+1))/2+sqDist (z i) (z (i+1))/5=
    Real.sin (a i)/2+4/5*(Real.sin ((a i)/2))^2 := by rw [move]; exact DiskCovering.N25.Lower.B15.OwnerChord.step_energy _ (unit i) _
  simp_rw [each]
  exact Classification.B14Budget.ring_energy_lower_fifteen rfl a b ht

end
end DiskCovering.N25.Lower.B15.PhaseArea
