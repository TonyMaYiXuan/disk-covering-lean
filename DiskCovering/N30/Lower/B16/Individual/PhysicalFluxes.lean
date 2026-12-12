module

public import DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
public import DiskCovering.N30.Lower.Classification.FaceArea

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
open Root (radius radius_lt_upperRadius)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (cross length sqNorm)
open DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.N30.Lower.Classification Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Geometry.Radial.BoundaryFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open B18.Terminal
open scoped BigOperators Classical
noncomputable section

abbrev V := Energy.Graph.IntegerGram.Vector 56

def normCost (z : Site → Point) (v : V) := (Hermitian.Incidence.mk 0 v 1).cost z

def tightRows : List V :=
  (List.range 16).flatMap fun j => [diff (site j) (owner j),diff (site j) (owner (j+1))]

def faceRows (k code : Nat) : List V :=
  (List.range k).flatMap fun i => [diff (witness k i) (shell k i),
    diff (witness k i) (shell k (i+1)),diff (witness k i) (owner (prefixSum (digits k code) (i+1)))]

def inwardRow (k code j : Nat) : V :=
  [(shell k (receiver (digits k code) j),1),(site j,1),(owner j,-1),(owner (j+1),-1)]

def restRows (k code : Nat) : List V := faceRows k code ++ (List.range 16).map (inwardRow k code)

private theorem row_split (k code : Nat) : sourceVectors k code = tightRows ++ restRows k code := by
  simp [sourceVectors,tightRows,restRows,faceRows,inwardRow,List.append_assoc]

private theorem tight_length : tightRows.length = 32 := by decide

private theorem rest_length (k code : Nat) : (restRows k code).length = 3*k+16 := by
  have h (l : List Nat) (a b c : Nat → V) : (l.flatMap fun i => [a i,b i,c i]).length = 3*l.length := by
    induction l with
    | nil => simp
    | cons v l ih => simp [ih]; omega
  simp only [restRows,faceRows,List.length_append,List.length_map,h,List.length_range]

theorem diff_cost (z : Site → Point) (i j : Site) :
    normCost z (diff i j) = sqDist (z i) (z j) := by
  simp [normCost,Hermitian.Incidence.cost,diff,Energy.Graph.IntegerGram.linear,sqDist,sub_eq_add_neg]

def fourPoint (p q a b : Point) : Point := (p.1+q.1-a.1-b.1,p.2+q.2-a.2-b.2)

theorem inward_cost (z : Site → Point) (k code j : Nat) :
    normCost z (inwardRow k code j) =
      sqNorm (fourPoint (z (shell k (receiver (digits k code) j))) (z (site j))
        (z (owner j)) (z (owner (j+1)))) := by
  simp [normCost,Hermitian.Incidence.cost,inwardRow,Energy.Graph.IntegerGram.linear,sqNorm,fourPoint]; ring

/-- The inner face and parallelogram rows are inequalities. Only the first
32 original switch-owner contacts can carry signed rod prices. -/
structure Contacts (z : Site → Point) (s : ℝ) (k code : Nat) : Prop where
  tight : ∀ j : Fin 16, sqDist (z (site j.val)) (z (owner j.val)) = s^2 ∧
    sqDist (z (site j.val)) (z (owner (j.val+1))) = s^2
  face : ∀ i : Fin k, sqDist (z (witness k i.val)) (z (shell k i.val)) ≤ s^2 ∧
    sqDist (z (witness k i.val)) (z (shell k (i.val+1))) ≤ s^2 ∧
    sqDist (z (witness k i.val)) (z (owner (prefixSum (digits k code) (i.val+1)))) ≤ s^2
  inward : ∀ j : Fin 16, sqNorm (fourPoint (z (shell k (receiver (digits k code) j.val))) (z (site j.val))
    (z (owner j.val)) (z (owner (j.val+1)))) ≤ s^2

private theorem tight_cost {s : ℝ} {z : Site → Point} {k c : Nat} (h : Contacts z s k c) :
    ∀ v ∈ tightRows, normCost z v = s^2 := by
  intro v hv
  obtain ⟨j,hj,hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨h0,h1⟩ := h.tight ⟨j,List.mem_range.mp hj⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl <;> rw [diff_cost] <;> assumption

private theorem rest_cost {s : ℝ} {z : Site → Point} {k c : Nat} (h : Contacts z s k c) :
    ∀ v ∈ restRows k c, normCost z v ≤ s^2 := by
  intro v hv
  rcases List.mem_append.mp hv with hf|hi
  · obtain ⟨j,hj,hv⟩ := List.mem_flatMap.mp hf
    obtain ⟨h0,h1,h2⟩ := h.face ⟨j,List.mem_range.mp hj⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl <;> rw [diff_cost] <;> assumption
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact (inward_cost z k c j).trans_le (h.inward ⟨j,List.mem_range.mp hj⟩)

def priced (z : Site → Point) (v : List V) (p : List Int) :=
  ((v.zip p).map fun e => 8*(e.2 : ℝ)*normCost z e.1).sum

private theorem positive_tail (z : Site → Point) (q : ℝ) (v : List V) (p : List Int)
    (hlen : v.length=p.length) (hp : ∀ a∈p,0≤a) (hv : ∀ x∈v,normCost z x≤q) :
    priced z v p ≤ 8*(p.sum : ℝ)*q := by
  induction v generalizing p with
  | nil =>
    have p0 : p=[] := List.length_eq_zero_iff.mp hlen.symm
    simp [p0,priced]
  | cons x xs ih =>
    cases p with
    | nil => simp at hlen
    | cons a ps =>
      have hh := ih ps (by simpa using hlen) (fun b hb => hp b (by simp [hb])) (fun y hy => hv y (by simp [hy]))
      have ha : (0:ℝ) ≤ a := by exact_mod_cast hp a (by simp)
      have hb := mul_le_mul_of_nonneg_left (hv x (by simp)) (show 0≤8*(a:ℝ) by positivity)
      change 8*(a:ℝ)*normCost z x + priced z xs ps ≤ 8*((a+ps.sum : Int) : ℝ)*q
      rw [Int.cast_add]
      linarith only [hh,hb]

private theorem signed_head (z : Site → Point) (q : ℝ) (v u : List V) (p : List Int)
    (hlen : (v++u).length=p.length) (hp : ∀ a∈p.drop v.length,0≤a)
    (ht : ∀ x∈v,normCost z x=q) (hv : ∀ x∈u,normCost z x≤q) :
    priced z (v++u) p ≤ 8*(p.sum : ℝ)*q := by
  induction v generalizing p with
  | nil => exact positive_tail z q u p (by simpa using hlen) (by simpa using hp) hv
  | cons x xs ih =>
    cases p with
    | nil => simp at hlen
    | cons a ps =>
      have hh := ih ps (by simpa using hlen) (by simpa using hp) (fun y hy => ht y (by simp [hy]))
      change 8*(a:ℝ)*normCost z x + priced z (xs++u) ps ≤ 8*((a+ps.sum : Int) : ℝ)*q
      rw [ht x (by simp)]
      rw [Int.cast_add]
      linarith only [hh]

theorem rod_energy (r : Row) (z : Site → Point) :
    lengthEnergy r.rods z=priced z (sourceVectors r.k r.code) r.rodPrices := by
  let v := sourceVectors r.k r.code
  let f := fun p : V×Int => 8*(p.2:ℝ)*normCost z p.1
  let l := v.zip r.rodPrices
  change ((l.zipIdx.map (fun e => (⟨e.2,e.1.1,8*e.1.2⟩ : Incidence 56))).map
    (fun e => (e.weight:ℝ)*e.cost z)).sum = (l.map f).sum
  have hmap : l.zipIdx.map ((fun e : Incidence 56 => (e.weight : ℝ) * e.cost z) ∘
      (fun e => ⟨e.2, e.1.1, 8 * e.1.2⟩)) = l.zipIdx.map (f ∘ Prod.fst) := by
    apply List.map_congr_left
    intro a _
    simp [f, normCost, Hermitian.Incidence.cost]
  rw [List.map_map, hmap, ←List.map_map, List.zipIdx_map_fst]

theorem rod_bill_of_prices (r : Row) (hlen : r.rodPrices.length=48+3*r.k)
    (hs : (r.rodPrices.drop 32).all (fun p => decide (0≤p)) = true) (z : Site → Point) {s : ℝ}
    (hc : Contacts z s r.k r.code) : lengthEnergy r.rods z ≤ 8*(r.rodPrices.sum : ℝ)*s^2 := by
  rw [rod_energy]
  rw [row_split]
  apply signed_head _ _ _ _ _
  · rw [List.length_append,tight_length,rest_length,hlen]; omega
  · rw [tight_length]
    intro a ha
    exact of_decide_eq_true ((List.all_eq_true.mp hs) a ha)
  · exact tight_cost hc
  · exact rest_cost hc

theorem rod_bill (r : Row) (h : checkRow r=true) (z : Site → Point) {s : ℝ}
    (hc : Contacts z s r.k r.code) : lengthEnergy r.rods z ≤ 8*(r.rodPrices.sum : ℝ)*s^2 := by
  obtain ⟨dec,_⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,_,_,_,hlen,hs,_,_⟩ := of_decide_eq_true dec
  exact rod_bill_of_prices r hlen hs z hc

def cycleFlux (k : Nat) (j : Nat → Site) (z : Site → Point) : ℝ :=
  ∑ i : Fin k, cross (z (j i.val)) (z (j ((i.val+1)%k)))

private theorem atom_bill (k : Nat) (j : Nat → Site) (z : Site → Point) (p : Int) :
    atomEnergy (cycleAtoms k j p) z = 4*(p:ℝ)*cycleFlux k j z := by
  unfold atomEnergy cycleAtoms cycleFlux
  rw [List.map_map,range_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change Hermitian.Atom.energy ⟨j i.val,j ((i.val+1)%k),0,-2*p⟩ z = _
  by_cases h : j i.val=j ((i.val+1)%k)
  · simp [Hermitian.Atom.energy, h, cross, mul_comm]
  · simp only [Hermitian.Atom.energy, h, ite_false, Int.cast_zero, Int.cast_mul, Int.cast_neg,
      Int.cast_ofNat]
    ring

private theorem signed_budget {a b s : ℝ} (hs : s^2≤(radiusCap:ℝ)^2) (h : a≤8*s^2*b) :
    a≤8*((radiusCap:ℝ)^2*max 0 b) := by
  have h₁ := mul_le_mul_of_nonneg_left (le_max_right 0 b) (sq_nonneg s)
  have h₂ := mul_le_mul_of_nonneg_right hs (le_max_left 0 b)
  linarith only [h,h₁,h₂]

theorem shape_bound_of_bill (r : Row) (z : Site → Point) (s : ℝ)
    (hs : s^2≤(radiusCap:ℝ)^2) (h0 : lengthEnergy r.rods z≤8*(r.rodPrices.sum:ℝ)*s^2)
    (hown : cycleFlux 16 owner z ≤ 2*s^2*42*(triangleCap:ℝ))
    (hcore : cycleFlux r.k (shell r.k) z ≤ 2*s^2*((26-(r.k:ℝ))*(triangleCap:ℝ)-(r.debit:ℝ)/1000)) :
    shapeEnergy r z ≤ 8*((radiusCap:ℝ)^2*max 0 (r.budget:ℝ)) := by
  have h1 := mul_le_mul_of_nonneg_left hown (show 0≤4*(r.ownerPrice:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hcore (show 0≤4*(r.corePrice:ℝ) by positivity)
  apply signed_budget hs
  unfold shapeEnergy DiskCovering.N30.Lower.B16.Individual.Row.budget
  rw [atom_bill,atom_bill]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast, Rat.cast_ofNat, Int.cast_natCast]
  linarith only [h0,h1,h2]

/-- A debit on central faces can be priced simultaneously on the enclosing owner cycle
and on the central cycle, with each coefficient coming from the same tested matrix. -/
theorem joint_shape (r : Row) (z : Site → Point) (s : ℝ) (d:ℕ)
    (rate:r.debit*r.corePrice≤d*(r.ownerPrice+r.corePrice))
    (hs:s^2≤(radiusCap:ℝ)^2) (h0:lengthEnergy r.rods z≤8*(r.rodPrices.sum:ℝ)*s^2)
    (own:cycleFlux 16 owner z≤2*s^2*(42*(triangleCap:ℝ)-(d:ℝ)/1000))
    (core:cycleFlux r.k (shell r.k) z≤2*s^2*((26-(r.k:ℝ))*(triangleCap:ℝ)-(d:ℝ)/1000)) :
    shapeEnergy r z≤8*((radiusCap:ℝ)^2*max 0 (r.budget:ℝ)) := by
  have h1:=mul_le_mul_of_nonneg_left own (show 0≤4*(r.ownerPrice:ℝ) by positivity)
  have h2:=mul_le_mul_of_nonneg_left core (show 0≤4*(r.corePrice:ℝ) by positivity)
  have bill:(r.debit:ℝ)*r.corePrice≤(d:ℝ)*(r.ownerPrice+r.corePrice):=by exact_mod_cast rate
  have h3:=mul_le_mul_of_nonneg_left bill (show 0≤8*s^2/1000 by positivity)
  apply signed_budget hs
  unfold shapeEnergy DiskCovering.N30.Lower.B16.Individual.Row.budget
  rw [atom_bill,atom_bill]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast, Rat.cast_ofNat, Int.cast_natCast]
  linarith only [h0,h1,h2,h3]

theorem split_shape (r : Row) (z : Site → Point) (s : ℝ) (o d:ℕ)
    (rate:r.debit*r.corePrice≤o*r.ownerPrice+d*r.corePrice)
    (hs:s^2≤(radiusCap:ℝ)^2) (h0:lengthEnergy r.rods z≤8*(r.rodPrices.sum:ℝ)*s^2)
    (own:cycleFlux 16 owner z≤2*s^2*(42*(triangleCap:ℝ)-(o:ℝ)/1000))
    (core:cycleFlux r.k (shell r.k) z≤2*s^2*((26-(r.k:ℝ))*(triangleCap:ℝ)-(d:ℝ)/1000)) :
    shapeEnergy r z≤8*((radiusCap:ℝ)^2*max 0 (r.budget:ℝ)) := by
  have h1:=mul_le_mul_of_nonneg_left own (show 0≤4*(r.ownerPrice:ℝ) by positivity)
  have h2:=mul_le_mul_of_nonneg_left core (show 0≤4*(r.corePrice:ℝ) by positivity)
  have bill:(r.debit:ℝ)*r.corePrice≤(o:ℝ)*r.ownerPrice+(d:ℝ)*r.corePrice:=by exact_mod_cast rate
  have h3:=mul_le_mul_of_nonneg_left bill (show 0≤8*s^2/1000 by positivity)
  apply signed_budget hs
  unfold shapeEnergy DiskCovering.N30.Lower.B16.Individual.Row.budget
  rw [atom_bill,atom_bill]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast, Rat.cast_ofNat, Int.cast_natCast]
  linarith only [h0,h1,h2,h3]

/-- Paired subtraction of actual oriented face fluxes and the area cap for
the same number of triangles. The remaining debit belongs to the residual core. -/
theorem shape_bound_after_cut (r : Row) (z : Site → Point) (s flux : ℝ) (cut : ℕ)
    (hs : s^2≤(radiusCap:ℝ)^2) (h0 : lengthEnergy r.rods z≤8*(r.rodPrices.sum:ℝ)*s^2)
    (hown : cycleFlux 16 owner z ≤ 2*s^2*42*(triangleCap:ℝ))
    (hcore : cycleFlux r.k (shell r.k) z - flux ≤
        2*s^2*((26-(r.k:ℝ)-(cut:ℝ))*(triangleCap:ℝ)-(r.debit:ℝ)/1000)) :
    shapeEnergy r z - 4*(r.corePrice:ℝ)*flux ≤
      8*((radiusCap:ℝ)^2*max 0 ((r.budget:ℝ)-(cut:ℝ)*(triangleCap:ℝ)*(r.corePrice:ℝ))) := by
  have h1 := mul_le_mul_of_nonneg_left hown (by positivity : 0≤4*(r.ownerPrice:ℝ))
  have h2 := mul_le_mul_of_nonneg_left hcore (by positivity : 0≤4*(r.corePrice:ℝ))
  apply signed_budget hs
  unfold shapeEnergy DiskCovering.N30.Lower.B16.Individual.Row.budget
  rw [atom_bill,atom_bill]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast, Rat.cast_ofNat, Int.cast_natCast]
  linarith only [h0,h1,h2]

theorem shape_bound (r : Row) (hr : checkRow r=true) (z : Site → Point) (s : ℝ)
    (hs : s^2≤(radiusCap:ℝ)^2) (hc : Contacts z s r.k r.code)
    (hown : cycleFlux 16 owner z ≤ 2*s^2*42*(triangleCap:ℝ))
    (hcore : cycleFlux r.k (shell r.k) z ≤ 2*s^2*((26-(r.k:ℝ))*(triangleCap:ℝ)-(r.debit:ℝ)/1000)) :
    shapeEnergy r z ≤ 8*((radiusCap:ℝ)^2*max 0 (r.budget:ℝ)) := by
  exact shape_bound_of_bill r z s hs (rod_bill r hr z hc) hown hcore

variable {n : Nat} (D : RadialStrictVoronoiCover n radius) (hB : D.B = 16)

def originalOwners (free : Site → Point) (v : Site) : Point :=
  if v.val<32 then D.center (D.boundary.owner
    ((⟨(v.val-16)%16,Nat.mod_lt _ (by decide)⟩ : Fin 16).cast hB.symm)) else free v

def realization (free : Site → Point) := placement D hB (originalOwners D hB free)

theorem realization_pin (free : Site → Point) (j : Fin 16) :
    realization D hB free (site j.val) = D.boundary.switch (j.cast hB.symm) :=
  placement_pin D hB _ j

theorem realization_owner (free : Site → Point) (j : Fin 16) :
    realization D hB free (owner j.val) = D.center (D.boundary.owner (j.cast hB.symm)) := by
  have h₁ : (owner j.val).val = 16+j.val := by
    change (16+j.val%16)%56 = _
    rw [Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt (by omega)]
  simp [realization,placement,originalOwners,h₁,show ¬16+j.val<16 by omega,
    show 16+j.val<32 by omega,Nat.mod_eq_of_lt j.isLt]

theorem physical_outer (hm : D.m≤30) (free : Site → Point) :
    cycleFlux 16 owner (realization D hB free) ≤ 2*D.rho^2*42*(triangleCap:ℝ) := by
  have e (j : Fin 16) : (j+1).cast hB.symm = D.boundary.next (j.cast hB.symm) := by
    apply Fin.ext
    change (j.val+1)%16=(j.val+1)%D.B
    rw [hB]
  have hterm (j : Fin 16) :
      cross (realization D hB free (owner j.val)) (realization D hB free (owner ((j.val+1)%16))) =
      cross (D.center (D.boundary.owner (j.cast hB.symm)))
        (D.center (D.boundary.owner (D.boundary.next (j.cast hB.symm)))) := by
    change cross (realization _ _ _ (owner j.val)) (realization _ _ _ (owner (j+1).val)) = _
    rw [realization_owner,realization_owner,e]
  unfold cycleFlux
  simp_rw [hterm]
  have reindex := Equiv.sum_comp (finCongr hB.symm) (fun i =>
    cross (D.center (D.boundary.owner i)) (D.center (D.boundary.owner (D.boundary.next i))))
  rw [show (∑ j : Fin 16, cross (D.center (D.boundary.owner (j.cast hB.symm)))
        (D.center (D.boundary.owner (D.boundary.next (j.cast hB.symm))))) = _ from reindex]
  have hcard : D.faces.card ≤ 42 := by have := (diagram_faces D).2; omega
  have hcap : 0≤(triangleCap:ℝ) := by norm_num [triangleCap]
  have hle := mul_le_mul_of_nonneg_right (show (D.faces.card:ℝ)≤42 by exact_mod_cast hcard)
    (show 0 ≤ 2*(triangleCap:ℝ)*D.rho^2 by positivity)
  linarith only [outer_area D,hle]

/-- The input now consists of named rods, the signed four-point receiver legs,
and the local shell-area debit. The complete owner-area cap and the joint
anchor floor are consequences of this same diagram. -/
theorem exclude_fluxes (hm : D.m≤30) (i : Fin 6513) (free : Site → Point)
    (hc : Contacts (realization D hB free) D.rho (entry i).k (entry i).code)
    (hcore : cycleFlux (entry i).k (shell (entry i).k) (realization D hB free) ≤
      2*D.rho^2*((26-((entry i).k:ℝ))*(triangleCap:ℝ)-((entry i).debit:ℝ)/1000)) : False := by
  apply exclude_entry D hB i (originalOwners D hB free)
  have hs : D.rho^2≤(radiusCap:ℝ)^2 :=
    pow_le_pow_left₀ D.radius_nonneg (D.rho_lt.trans radius_lt_upperRadius).le 2
  exact shape_bound (entry i) (table.property (i.cast table_size.symm)) (realization D hB free)
    D.rho hs hc (physical_outer D hB hm free) hcore

end
end DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
