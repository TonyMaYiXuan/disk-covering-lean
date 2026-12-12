module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
public import DiskCovering.Combinatorics.RootBlockPaths

@[expose] public section

/-!
Actual graph walks as chains of original Voronoi edges.  The closed-walk
integral theorem uses the proved same-patch filling theorem; a cochain
which vanishes on every actual patch face therefore has zero integral on
every original closed walk supported in that patch.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients CentralPatch.CentralBarrier Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

@[simp] theorem zmodTwo_add_self (x : ZMod 2) : x + x = 0 := by
  calc
    x + x = x + -x := congrArg (x + ·) (ZMod.neg_eq_self_mod_two x).symm
    _ = 0 := add_neg_cancel x

def atom {n : ℕ} {c : Fin n → Point} (e : Edge c) : Edge c → ZMod 2 :=
  fun d => if d = e then 1 else 0

def walkChain {n : ℕ} {c : Fin n → Point} :
    {x y : Fin n} → (siteGraph c).Walk x y → Edge c → ZMod 2
  | _, _, .nil => 0
  | _, _, .cons h p => atom (edgeOfAdjacent h) + walkChain p

@[simp] theorem walkChain_nil {n : ℕ} {c : Fin n → Point} (x : Fin n) :
    walkChain ((SimpleGraph.Walk.nil : (siteGraph c).Walk x x)) = 0 := rfl

@[simp] theorem walkChain_cons {n : ℕ} {c : Fin n → Point} {x z y : Fin n}
    (h : VoronoiAdjacent c x z) (p : (siteGraph c).Walk z y) :
    walkChain (.cons h p) = atom (edgeOfAdjacent h) + walkChain p := rfl

def endpoint {n : ℕ} (x : Fin n) : Fin n → ZMod 2 :=
  fun v => if v = x then 1 else 0

theorem incidence_atom {n : ℕ} {c : Fin n → Point} {x y : Fin n}
    (hxy : VoronoiAdjacent c x y) :
    (FiniteComplex.FiniteCycleFilling.incidence VoronoiCycleFilling.Edge.src VoronoiCycleFilling.Edge.dst).mulVecLin
      (atom (edgeOfAdjacent hxy)) = endpoint x + endpoint y := by
  funext v
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  have he : (∑ e : Edge c,
      FiniteComplex.FiniteCycleFilling.incidence VoronoiCycleFilling.Edge.src VoronoiCycleFilling.Edge.dst v e * atom (edgeOfAdjacent hxy) e) =
      FiniteComplex.FiniteCycleFilling.incidence VoronoiCycleFilling.Edge.src VoronoiCycleFilling.Edge.dst v (edgeOfAdjacent hxy) := by
    simp [atom]
  rw [he, incidence_entry]
  by_cases hvx : v = x
  · subst v
    simp [endpoint, edgeOfAdjacent, hxy.1]
  · by_cases hvy : v = y
    · subst v
      simp [endpoint, edgeOfAdjacent, hxy.1.symm]
    · simp [endpoint, edgeOfAdjacent, hvx, hvy]

theorem walkChain_boundary {n : ℕ} {c : Fin n → Point} {x y : Fin n}
    (p : (siteGraph c).Walk x y) :
    (FiniteComplex.FiniteCycleFilling.incidence VoronoiCycleFilling.Edge.src VoronoiCycleFilling.Edge.dst).mulVecLin (walkChain p) =
      endpoint x + endpoint y := by
  induction p with
  | nil =>
    funext v
    simp
  | @cons x z y hxz p ih =>
    change (FiniteComplex.FiniteCycleFilling.incidence VoronoiCycleFilling.Edge.src VoronoiCycleFilling.Edge.dst).mulVecLin
      (atom (edgeOfAdjacent hxz) + walkChain p) = endpoint x + endpoint y
    rw [map_add, incidence_atom hxz, ih]
    funext v
    change (endpoint x v + endpoint z v) + (endpoint z v + endpoint y v) = _
    calc
      _ = (endpoint x v + endpoint y v) + (endpoint z v + endpoint z v) := by ring
      _ = _ := by simp

theorem closedWalk_cycle {n : ℕ} {c : Fin n → Point} {x : Fin n}
    (p : (siteGraph c).Walk x x) :
    (FiniteComplex.FiniteCycleFilling.incidence VoronoiCycleFilling.Edge.src VoronoiCycleFilling.Edge.dst).mulVecLin (walkChain p) = 0 := by
  rw [walkChain_boundary]
  funext v
  simp

theorem support_append_all {n : ℕ} {c : Fin n → Point} {x y z : Fin n}
    (p : (siteGraph c).Walk x y) (q : (siteGraph c).Walk y z)
    (P : Fin n → Prop) (hp : ∀ w ∈ p.support, P w) (hq : ∀ w ∈ q.support, P w) :
    ∀ w ∈ (p.append q).support, P w := by
  intro w hw
  rcases (SimpleGraph.Walk.mem_support_append_iff p q).mp hw with hp' | hq'
  · exact hp w hp'
  · exact hq w hq'

theorem walkChain_support {n : ℕ} {c : Fin n → Point} (Q : Finset (Fin n))
    {x y : Fin n} (p : (siteGraph c).Walk x y)
    (hQ : ∀ z ∈ p.support, z ∈ Q) :
    ∀ e : Edge c, ¬ e.val ⊆ Q → walkChain p e = 0 := by
  revert hQ
  induction p with
  | nil => intro hQ e he; rfl
  | @cons x z y hxz p ih =>
    intro hQ e he
    have hxQ : x ∈ Q := hQ x (by simp)
    have hzQ : z ∈ Q := hQ z (by simp)
    have hpQ : ∀ w ∈ p.support, w ∈ Q := fun w hw => hQ w (by simp [hw])
    have hne : e ≠ edgeOfAdjacent hxz := by
      intro hh
      apply he
      rw [hh]
      simpa [edgeOfAdjacent, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        using And.intro hxQ hzQ
    change atom (edgeOfAdjacent hxz) e + walkChain p e = 0
    simp [atom, hne, ih hpQ e he]

def integral {n : ℕ} {c : Fin n → Point} (w : Edge c → ZMod 2)
    {x y : Fin n} (p : (siteGraph c).Walk x y) : ZMod 2 :=
  ∑ e, w e * walkChain p e

@[simp] theorem integral_nil {n : ℕ} {c : Fin n → Point}
    (w : Edge c → ZMod 2) (x : Fin n) : integral w (.nil : (siteGraph c).Walk x x) = 0 := by
  simp [integral]

@[simp] theorem integral_cons {n : ℕ} {c : Fin n → Point}
    (w : Edge c → ZMod 2) {x z y : Fin n} (hxz : VoronoiAdjacent c x z)
    (p : (siteGraph c).Walk z y) :
    integral w (.cons hxz p) = w (edgeOfAdjacent hxz) + integral w p := by
  simp [integral, walkChain_cons, mul_add, Finset.sum_add_distrib, atom]

theorem integral_append {n : ℕ} {c : Fin n → Point} (w : Edge c → ZMod 2)
    {x y z : Fin n} (p : (siteGraph c).Walk x y) (q : (siteGraph c).Walk y z) :
    integral w (p.append q) = integral w p + integral w q := by
  induction p with
  | nil => simp
  | @cons x t y hxz p ih =>
    change integral w (.cons hxz (p.append q)) = integral w (.cons hxz p) + integral w q
    calc
      _ = w (edgeOfAdjacent hxz) + integral w (p.append q) := integral_cons w hxz _
      _ = w (edgeOfAdjacent hxz) + (integral w p + integral w q) := by rw [ih q]
      _ = (w (edgeOfAdjacent hxz) + integral w p) + integral w q := (add_assoc _ _ _).symm
      _ = _ := congrArg (fun t => t + integral w q) (integral_cons w hxz p).symm

theorem integral_zero_of_avoid {n : ℕ} {c : Fin n → Point}
    (w : Edge c → ZMod 2) (v : Fin n)
    (hw : ∀ e : Edge c, v ∉ e.val → w e = 0)
    {x y : Fin n} (p : (siteGraph c).Walk x y) (hv : v ∉ p.support) :
    integral w p = 0 := by
  revert hv
  induction p with
  | nil => intro hv; simp
  | @cons x z y hxz p ih =>
    intro hv
    have hx : v ≠ x := fun he => hv (by simp [he])
    have hz : v ≠ z := fun he => hv (by simp [he])
    have hp : v ∉ p.support := fun hh => hv (by simp [hh])
    calc
      integral w (.cons hxz p) = w (edgeOfAdjacent hxz) + integral w p := integral_cons w hxz p
      _ = 0 := by rw [hw _ (by simp [edgeOfAdjacent, hx, hz]), ih hp, add_zero]

theorem closed_integral_zero {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n))
    (hQI : Q ⊆ interiorSites c) (hdeep : deepSites c ⊆ Q)
    (w : Edge c → ZMod 2)
    (hface : ∀ f : VoronoiFace c, f.val ⊆ Q → ∑ e, w e * faceBoundary f e = 0)
    {x : Fin n} (p : (siteGraph c).Walk x x)
    (hpQ : ∀ z ∈ p.support, z ∈ Q) : integral w p = 0 := by
  obtain ⟨a, hfill, ha⟩ := exists_patch_filling h Q hQI hdeep (walkChain p)
    (closedWalk_cycle p) (walkChain_support Q p hpQ)
  unfold integral
  have hpoint (e : Edge c) : walkChain p e = ∑ f, a f * faceBoundary f e := by
    have hh := congrFun hfill e
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hh.symm
  simp_rw [hpoint, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f hf
  by_cases hfQ : f.val ⊆ Q
  · have he : (∑ e : Edge c, w e * (a f * faceBoundary f e)) =
        a f * ∑ e : Edge c, w e * faceBoundary f e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      ring
    rw [he, hface f hfQ, mul_zero]
  · simp [ha f hfQ]


end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
