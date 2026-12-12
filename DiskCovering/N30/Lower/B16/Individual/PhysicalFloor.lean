module

public import DiskCovering.N30.Lower.B16.Individual.Catalog
public import DiskCovering.N30.Lower.Classification.OwnerRealizations
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
meta import DiskCovering.N30.Lower.B16.Individual.Catalog
meta import DiskCovering.N30.Lower.Classification.OwnerRealizations

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
open Root (radius radius_lt_upperRadius)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (cross length sqNorm)

open DiskCovering.N30.Lower.Classification Classification.OwnerRealizations DiskCovering.N30.Lower.B16.Individual.Hermitian Geometry.UnitDiskVoronoi
open B18.Terminal
open scoped BigOperators
noncomputable section

def summand (x : ℝ) := Real.sin x / 2 + (1-Real.cos x)/4

private theorem summand_deriv : deriv summand = fun x => Real.cos x/2 + Real.sin x/4 := by
  funext x
  have h := ((Real.hasDerivAt_sin x).div_const 2).add (((Real.hasDerivAt_cos x).const_sub 1).div_const 4)
  change HasDerivAt summand (Real.cos x/2 + - -Real.sin x/4) x at h
  simpa only [neg_neg] using h.deriv

theorem convex : ConvexOn ℝ (Set.Icc 0 (11/25)) summand := by
  apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
  · unfold summand
    fun_prop
  · rw [summand_deriv]
    fun_prop
  · intro x hx
    change 0 ≤ deriv (deriv summand) x
    rw [summand_deriv]
    have h := ((Real.hasDerivAt_cos x).div_const 2).add ((Real.hasDerivAt_sin x).div_const 4)
    change HasDerivAt (fun y => Real.cos y/2 + Real.sin y/4)
      (-Real.sin x/2 + Real.cos x/4) x at h
    rw [h.deriv]
    have hs := Real.sin_le hx.1
    have hc := Real.one_sub_sq_div_two_le_cos (x:=x)
    nlinarith only [hs,hc,mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 (by norm_num : (0:ℝ)≤11/25)),hx.2]

private theorem at_mean : (jointFloor : ℝ) ≤ 16 * summand (Real.pi/8) := by
  have hs : Exact.Interval.RationalTrig50.checkSinPi (1/8) ⟨38268343/10^8,38268344/10^8⟩ = true := by native_decide
  have hc : Exact.Interval.RationalTrig50.checkCosPi (1/8) ⟨92387953/10^8,92387954/10^8⟩ = true := by native_decide
  have h₁ := (Exact.Interval.RationalTrig50.checkSinPi_sound hs).1
  have h₂ := (Exact.Interval.RationalTrig50.checkCosPi_sound hc).2
  have e : Real.pi * ((1/8 : ℚ) : ℝ) = Real.pi/8 := by push_cast; ring
  rw [e] at h₁ h₂
  norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] at h₁ h₂
  unfold summand jointFloor
  push_cast
  linarith only [h₁,h₂]

theorem jensen_floor (g : Fin 16 → ℝ) (hg : ∀ i, g i ∈ Set.Icc 0 (11/25 : ℝ))
    (hs : ∑ i, g i = 2*Real.pi) : (jointFloor : ℝ) ≤ ∑ i, summand (g i) := by
  have h := convex.map_sum_le (t:=Finset.univ) (w:=fun _ : Fin 16 => (1/16 : ℝ))
    (p:=g) (by intros; norm_num) (by norm_num) (fun j _ => hg j)
  simp only [smul_eq_mul,←Finset.mul_sum,hs] at h
  rw [show (1/16 : ℝ)*(2*Real.pi) = Real.pi/8 by ring] at h
  linarith only [at_mean,h]

theorem range_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j.val := by
  rw [Fin.sum_univ_eq_sum_range f n]
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem independent_sites (i : Fin 16) : site i.val ≠ site ((i.val+1)%16) := by
  intro he
  have hv := congrArg Fin.val he
  change i.val%56 = ((i.val+1)%16)%56 at hv
  have := i.isLt
  omega

/-- This identity evaluates the actual imaginary Hermitian atoms and chord-price
rows, including the seam from switch fifteen back to switch zero. -/
theorem joint_eq (z : Site → Point) : jointEnergy z = ∑ j : Fin 16,
    (cross (z (site j.val)) (z (site (j+1).val)) / 2 +
    sqDist (z (site j.val)) (z (site (j+1).val)) / 8) := by
  let A := fun j : Fin 16 => cross (z (site j.val)) (z (site (j+1).val))
  let B := fun j : Fin 16 => sqDist (z (site j.val)) (z (site (j+1).val))
  have nextVal (j : Fin 16) : (j + 1).val = (j.val + 1) % 16 := rfl
  have ha : atomEnergy (cycleAtoms 16 site (-den)) z = ∑ j, (-4*(den : ℝ))*A j := by
    unfold cycleAtoms atomEnergy
    rw [List.map_map,range_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hn := independent_sites j
    change (Hermitian.Atom.energy ⟨site j.val, site ((j.val+1)%16), 0, -2 * -den⟩ z) = _
    simp only [Hermitian.Atom.energy, hn, ite_false, A, nextVal, Int.cast_zero, Int.cast_mul,
      Int.cast_neg, Int.cast_ofNat]
    ring
  have hb : lengthEnergy chordLengths z = ∑ j, (-(den : ℝ))*B j := by
    unfold chordLengths lengthEnergy
    rw [List.map_map,range_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ((-den : ℤ) : ℝ)*Hermitian.Incidence.cost ⟨j.val,diff (site j.val) (site ((j.val+1)%16)),-den⟩ z = _
    simp [Hermitian.Incidence.cost, diff, Energy.Graph.IntegerGram.linear, B, sqDist, sub_eq_add_neg, nextVal]
  unfold jointEnergy
  rw [ha,hb,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib]
  change _ = (∑ j, A j/2) + ∑ j, B j/8
  simp only [div_eq_mul_inv,←Finset.sum_mul]
  norm_num [den]; ring

theorem periodic (u : Fin 16 → ℝ) (j : Fin 16) :
    let d := 2*Real.pi*u (j+1)-2*Real.pi*u j
    let g := 2*Real.pi*gap u j
    Real.sin d = Real.sin g ∧ Real.cos d = Real.cos g := by
  by_cases h : j+1<j
  · simp [gap,h,show 2*Real.pi*(u (j+1)-u j+1) =
      (2*Real.pi*u (j+1)-2*Real.pi*u j)+2*Real.pi by ring,Real.sin_add_two_pi,Real.cos_add_two_pi]
  · simp [gap,h,mul_sub]

theorem circle_term (a b : ℝ) :
    let p : Point := (Real.cos a,Real.sin a)
    let q : Point := (Real.cos b,Real.sin b)
    cross p q/2 + sqDist p q/8 = summand (b-a) := by
  dsimp [cross,sqDist,summand]
  rw [Real.sin_sub,Real.cos_sub]
  nlinarith only [Real.cos_sq_add_sin_sq a, Real.cos_sq_add_sin_sq b]

variable {n : Nat} (D : RadialStrictVoronoiCover n radius) (hB : D.B = 16)

/-- All coordinates outside the anchored range can be any physical realization.
The first sixteen are the original labelled switches of this one clipped disk. -/
def placement (free : Site → Point) (v : Site) : Point :=
  if h : v.val < 16 then D.boundary.switch ((⟨v.val,h⟩ : Fin 16).cast hB.symm) else free v

theorem placement_pin (free : Site → Point) (j : Fin 16) :
    placement D hB free (site j.val) = D.boundary.switch (j.cast hB.symm) := by
  have h : j.val<56 := by omega
  simp [placement,site,Nat.mod_eq_of_lt h,j.isLt]

theorem physical_joint (free : Site → Point) :
    (jointFloor : ℝ) ≤ jointEnergy (placement D hB free) := by
  let u : Fin 16 → ℝ := turn D hB
  let g := fun j => 2*Real.pi*gap u j
  have hg (j : Fin 16) : g j ∈ Set.Icc 0 (11/25 : ℝ) := by
    obtain ⟨hl,hh⟩ := gap_bounds D hB (by decide) (D.rho_lt.trans radius_lt_upperRadius) j
    change 0 ≤ 2*Real.pi*gap (turn D hB) j ∧ 2*Real.pi*gap (turn D hB) j ≤ 11/25
    refine ⟨mul_nonneg (by positivity) hl,?_⟩
    have upper := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*Real.pi by positivity)
    norm_num [Classification.OwnerWindows.maxTurn] at upper
    linarith only [upper,Real.pi_lt_d4]
  have sum : ∑ j, g j = 2*Real.pi := by
    dsimp [g,u]
    rw [←Finset.mul_sum,gap_sum D hB (by decide),mul_one]
  have pin (j : Fin 16) : placement D hB free (site j.val) =
      (Real.cos (2*Real.pi*u j),Real.sin (2*Real.pi*u j)) := placement_pin D hB free j
  rw [joint_eq]
  apply (jensen_floor g hg sum).trans_eq
  apply Finset.sum_congr rfl
  intro j _
  rw [pin,pin,circle_term]
  obtain ⟨hs,hc⟩ := periodic u j
  unfold summand
  rw [hs,hc]

private theorem diagonal_sum (d : List Int) (k : ℕ) :
    (d.map (fun a : Int => (8 : ℝ)*((a : ℝ)+(k : ℝ)))).sum = 8*((d.sum : ℝ)+d.length*k) := by
  induction d with
  | nil => simp
  | cons a d ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.cast_add,Nat.cast_add,Nat.cast_one,ih]
    ring

theorem unit_anchor_of_length (r : Row) (hlen : r.diagonals.length=16) (z : Site → Point)
    (unit : ∀ j : Fin 16, sqNorm (z (site j.val)) = 1) :
    anchorBill r z = 8*(r.diagBudget : ℝ) := by
  have each (v : Int × ℕ) (hv : v∈r.diagonals.zipIdx) :
      (⟨site v.2,site v.2,8*(v.1+r.repair),0⟩ : Atom 56).energy z =
        (8 : ℝ)*((v.1 : ℝ)+(r.repair : ℝ)) := by
    have hi : v.2<16 := by simpa [hlen] using List.snd_lt_of_mem_zipIdx hv
    let i : Fin 16 := ⟨v.2,hi⟩
    have hz : sqNorm (z (site v.2)) = 1 := unit i
    simp [Hermitian.Atom.energy,hz]
  let a := fun x : Int => (8 : ℝ)*((x : ℝ)+(r.repair : ℝ))
  unfold anchorBill atomEnergy DiskCovering.N30.Lower.B16.Individual.Row.anchorAtoms
  rw [List.map_map]
  change (r.diagonals.zipIdx.map (fun v =>
    (⟨site v.2, site v.2, 8 * (v.1 + r.repair), 0⟩ : Atom 56).energy z)).sum = _
  have he : (r.diagonals.zipIdx.map (fun v => (⟨site v.2,site v.2,8*(v.1+r.repair),0⟩ : Atom 56).energy z)) =
      r.diagonals.zipIdx.map (a ∘ Prod.fst) := List.map_congr_left each
  rw [he,←List.map_map,List.zipIdx_map_fst]
  change (r.diagonals.map (fun x : Int => (8 : ℝ)*((x : ℝ)+(r.repair : ℝ)))).sum = _
  rw [diagonal_sum,hlen]
  norm_num [DiskCovering.N30.Lower.B16.Individual.Row.diagBudget]
  apply congrArg (List.sum : List ℝ → ℝ)
  apply List.map_congr_left
  intro x _
  change (x : ℝ) = ((x : ℚ) : ℝ)
  exact (Rat.cast_intCast x).symm

theorem unit_anchor (r : Row) (h : checkRow r = true) (z : Site → Point)
    (unit : ∀ j : Fin 16, sqNorm (z (site j.val)) = 1) :
    anchorBill r z = 8*(r.diagBudget : ℝ) := by
  have hlen := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.2.2.2.2.2.1
  exact unit_anchor_of_length r hlen z unit

theorem physical_anchor (r : Row) (h : checkRow r = true) (free : Site → Point) :
    anchorBill r (placement D hB free) = 8*(r.diagBudget : ℝ) := by
  apply unit_anchor r h
  intro j
  rw [placement_pin]
  exact boundaryPoint_sqNorm _

def edgeValue (p q : Point) := cross p q / 2 + sqDist p q / 8

private theorem reflected_edge (p q : Point) :
    edgeValue (Energy.Schur.SharedSchurKernel.reflectPoint p) (Energy.Schur.SharedSchurKernel.reflectPoint q) = edgeValue q p := by
  dsimp [edgeValue, Energy.Schur.SharedSchurKernel.reflectPoint, cross, sqDist]
  ring

/-- A reversed cycle also reflects every point; the two changes preserve the
signed area of the original cycle. Both directions have the same chord bill. -/
def movedPin (q : Fin 16 → Point) (s : Fin 16) (reverse : Bool) (j : Fin 16) : Point :=
  if reverse then Energy.Schur.SharedSchurKernel.reflectPoint (q (s-j)) else q (s+j)

private theorem moved_edges (q : Fin 16 → Point) (s : Fin 16) (reverse : Bool) :
    (∑ j, edgeValue (movedPin q s reverse j) (movedPin q s reverse (j+1))) =
      ∑ j, edgeValue (q j) (q (j+1)) := by
  let f := fun j : Fin 16 => edgeValue (q j) (q (j+1))
  cases reverse with
  | false =>
    have shift := Equiv.sum_comp (Equiv.addLeft s) f
    change (∑ j : Fin 16, edgeValue (q (s+j)) (q ((s+j)+1))) =
      ∑ j : Fin 16, edgeValue (q j) (q (j+1)) at shift
    simpa only [movedPin, Bool.false_eq_true, ite_false, add_assoc] using shift
  | true =>
    let e : Fin 16 ≃ Fin 16 :=
      { toFun := fun j => s-(j+1)
        invFun := fun j => s-j-1
        left_inv := fun j => by
          change s - (s - (j + 1)) - 1 = j
          rw [sub_sub_cancel, add_sub_cancel_right]
        right_inv := fun j => by
          change s - ((s - j - 1) + 1) = j
          rw [sub_add_cancel, sub_sub_cancel] }
    calc
      _ = ∑ j, f (e j) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [movedPin, ite_true, reflected_edge]
        change edgeValue (q (s-(j+1))) (q (s-j)) = edgeValue (q (s-(j+1))) (q ((s-(j+1))+1))
        rw [show s-(j+1)+1 = s-j by abel]
      _ = _ := Equiv.sum_comp e f

theorem joint_of_mounted {z y : Site→Point} (s : Fin 16) (reverse : Bool)
    (pins : ∀ j : Fin 16,y (site j.val)=movedPin (fun t : Fin 16=>z (site t.val)) s reverse j) :
    jointEnergy y=jointEnergy z := by
  rw [joint_eq,joint_eq]
  simp only [pins]
  exact moved_edges _ s reverse

/-- The switch placement may use any physical start and either cyclic
orientation. The positional Schur check is shared by every mounted copy. -/
theorem mounted_exclude_entry (i : Fin 6513) (z : Site → Point) (s : Fin 16) (reverse : Bool)
    (pins : ∀ j : Fin 16, z (site j.val) = movedPin
      (fun t : Fin 16 => D.boundary.switch (t.cast hB.symm)) s reverse j)
    (hshape : shapeEnergy (entry i) z ≤ 8*((radiusCap : ℝ)^2 * max 0 ((entry i).budget : ℝ))) : False := by
  let q := fun t : Fin 16 => D.boundary.switch (t.cast hB.symm)
  have joint : jointEnergy z = jointEnergy (placement D hB z) := by
    rw [joint_eq, joint_eq]
    simp only [pins, placement_pin]
    exact moved_edges q s reverse
  have unit (j : Fin 16) : sqNorm (z (site j.val)) = 1 := by
    rw [pins]
    cases reverse with
    | false =>
      change sqNorm (q (s + j)) = 1
      exact D.boundary.switch_unit _
    | true =>
      change sqNorm (Energy.Schur.SharedSchurKernel.reflectPoint (q (s-j))) = 1
      have keep : sqNorm (Energy.Schur.SharedSchurKernel.reflectPoint (q (s-j))) = sqNorm (q (s-j)) := by
        dsimp [sqNorm, Energy.Schur.SharedSchurKernel.reflectPoint]; ring
      exact keep.trans (boundaryPoint_sqNorm _)
  exact (entry_sound i).excludes z hshape
    (unit_anchor _ (table.property (i.cast table_size.symm)) z unit).le
    ((physical_joint D hB z).trans_eq joint.symm)

/-- On all 6,513 rows, the only remaining inequality concerns the shape prices. -/
theorem exclude_entry (i : Fin 6513) (free : Site → Point)
    (hshape : shapeEnergy (entry i) (placement D hB free) ≤
      8*((radiusCap : ℝ)^2 * max 0 ((entry i).budget : ℝ))) : False := by
  refine mounted_exclude_entry D hB i (placement D hB free) 0 false ?_ hshape
  intro j
  simp only [placement_pin, movedPin, Bool.false_eq_true, ite_false, zero_add]

end
end DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
