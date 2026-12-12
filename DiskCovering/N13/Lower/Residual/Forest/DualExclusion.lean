module

public import DiskCovering.N13.Lower.Residual.Forest.ForceBounds

@[expose] public section

namespace DiskCovering.N13.Lower.Residual.Forest
open Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le length_nonneg sqNorm vsmul vsub)

open DiskCovering
open scoped BigOperators

noncomputable abbrev upperRadius : ℝ := 346645456927389644 / 10^18

noncomputable def RodRow.force (r : RodRow) : Point := (r.fx,r.fy)

noncomputable def RodRow.edgeWork (z : Nat → Point) (r : RodRow) : ℝ :=
  dot r.force (vsub (z r.src) (z r.dst))

private theorem list_sum_le {α : Type*} (xs : List α) (a b : α → ℝ)
    (h : ∀ x ∈ xs, a x ≤ b x) : (xs.map a).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem scale_sum {α : Type*} (xs : List α) (k : ℝ) (f : α → Int) :
    (xs.map (fun x => k * (f x : ℝ))).sum = k * ((xs.map f).sum : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Int.cast_add,mul_add,ih]

private theorem scalar_work (rs : List RodRow) (d : Bool) (x : Nat → ℝ)
    (h : ∀ e ∈ rs, e.src < 37 ∧ e.dst < 37) :
    (∑ v ∈ Finset.range 37, (((rs.map fun e => e.net d v).sum : Int) : ℝ)*x v) =
      (rs.map (fun e => ((if d then e.fy else e.fx : Int) : ℝ)*(x e.src-x e.dst))).sum := by
  induction rs with
  | nil => simp
  | cons e rs ih =>
    obtain ⟨hs,ht⟩ := h e (by simp)
    have alone : (∑ v ∈ Finset.range 37, ((e.net d v : Int) : ℝ)*x v) =
        ((if d then e.fy else e.fx : Int) : ℝ)*(x e.src-x e.dst) := by
      simp [RodRow.net, sub_mul, Finset.sum_sub_distrib, ite_mul, hs, ht, mul_sub]
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_mul,Finset.sum_add_distrib]
    rw [alone,ih (fun a ha => h a (by simp [ha]))]

private theorem edge_work_decomposes (rs : List RodRow) (z : Nat → Point) :
    (rs.map (RodRow.edgeWork z)).sum =
      (rs.map (fun e => (e.fx : ℝ)*((z e.src).1-(z e.dst).1))).sum +
      (rs.map (fun e => (e.fy : ℝ)*((z e.src).2-(z e.dst).2))).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    dsimp [RodRow.edgeWork,RodRow.force,dot,vsub]
    ring

theorem equilibrium_work {caps : List CapRow} {rods : List RodRow} (z : Nat → Point)
    (hr : ∀ r ∈ rods, r.src < 37 ∧ r.dst < 37)
    (hs : ∀ r ∈ starRods caps, r.src < 37 ∧ r.dst < 37)
    (h : checkEquilibrium caps rods = true) :
    (rods.map (RodRow.edgeWork z)).sum = ((starRods caps).map (RodRow.edgeWork z)).sum := by
  unfold checkEquilibrium at h
  have balance (v : Nat) (hv : v < 37) (d : Bool) :
      (rods.map (fun e => e.net d v)).sum = ((starRods caps).map (fun e => e.net d v)).sum := by
    have row := List.all_eq_true.mp h v (List.mem_range.mpr hv)
    have bit : d ∈ [false,true] := by cases d <;> simp
    exact of_decide_eq_true (List.all_eq_true.mp row d bit)
  have coord (d : Bool) (x : Nat → ℝ) :
      (rods.map (fun e => ((if d then e.fy else e.fx : Int) : ℝ)*(x e.src-x e.dst))).sum =
      ((starRods caps).map
        (fun e => ((if d then e.fy else e.fx : Int) : ℝ)*(x e.src-x e.dst))).sum := by
    rw [← scalar_work _ _ _ hr, ← scalar_work _ _ _ hs]
    exact Finset.sum_congr rfl fun v hv => by rw [balance v (Finset.mem_range.mp hv) d]
  rw [edge_work_decomposes,edge_work_decomposes]
  exact congrArg₂ (· + ·) (coord false fun v => (z v).1) (coord true fun v => (z v).2)

theorem cap_anchor_lower {a : CapRow} {i : Nat} {z : Nat → Point}
    (hb : z 0 = (1,0)) (hc : checkCap a = true) {u : ℝ}
    (hl : (a.arc.lo : ℝ) ≤ u) (hh : u ≤ (a.arc.hi : ℝ))
    (hz : z (i+1) = (Real.cos (2*Real.pi*u/160000),Real.sin (2*Real.pi*u/160000))) :
    1000*(a.work : ℝ) ≤ RodRow.edgeWork z (starRod (a,i)) := by
  have hhcap := checkCap_support hc hl hh
  unfold checkCap at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hlam,heta,hnorm,hsq⟩ := of_decide_eq_true hc.1.1.1.2
  let s : Point := (a.sx,a.sy)
  let n : Point := (a.nx,a.ny)
  have hsqR : sqNorm s ≤ (a.supportLength : ℝ)^2 := by
    dsimp [s,sqNorm]
    exact_mod_cast hsq
  have hlen := length_le_of_sq_le (by exact_mod_cast hnorm : (0 : ℝ) ≤ a.supportLength) hsqR
  have hq : length (z (i+1)) = 1 := by
    rw [hz]
    dsimp [length,sqNorm]
    rw [Real.cos_sq_add_sin_sq,Real.sqrt_one]
  have ha : (a.offset : ℝ)/1000 ≤ dot n (z (i+1)) := by
    rw [hz]
    dsimp [dot,n]
    linarith only [hhcap]
  have hw := relative_anchor_work (by exact_mod_cast hlam : (0 : ℝ) ≤ a.lam)
    (by exact_mod_cast heta : (0 : ℝ) ≤ a.eta) hq ha hlen
  dsimp [starRod,RodRow.edgeWork,RodRow.force] at ⊢
  rw [hb]
  dsimp [CapRow.work,CapRow.anchorForce,dot,vsub,vsmul,s,n] at hw ⊢
  push_cast
  linarith only [hw]

/-- The accepted integer separator excludes every realization of its listed
rods at the common rational upper radius and every anchor in its listed arc. -/
theorem checkDual_excludes {caps : List CapRow} {rods : List RodRow}
    (hp : checkDual caps rods = true) (z : Nat → Point)
    (hbase : z 0 = (1,0))
    (hrods : ∀ r ∈ rods, length (vsub (z r.src) (z r.dst)) ≤ upperRadius)
    (hanchors : ∀ a ∈ caps.zipIdx, ∃ u : ℝ, (a.1.arc.lo : ℝ) ≤ u ∧ u ≤ (a.1.arc.hi : ℝ) ∧
      z (a.2+1) = (Real.cos (2*Real.pi*u/160000),Real.sin (2*Real.pi*u/160000))) : False := by
  unfold checkDual at hp
  simp only [Bool.and_eq_true] at hp
  have hs := checkSeparation_sound hp.2
  have hR (r : RodRow) (hr : r ∈ rods) :
      r.src < 37 ∧ r.dst < 37 ∧ 0 ≤ r.bound ∧ r.fx^2+r.fy^2 ≤ r.bound^2 := by
    have h := List.all_eq_true.mp hp.1.1.1.2 r hr
    unfold checkRod at h
    exact of_decide_eq_true h
  have hwork := equilibrium_work z (fun r hr => ⟨(hR r hr).1,(hR r hr).2.1⟩)
    (fun r hr => of_decide_eq_true (List.all_eq_true.mp hp.1.1.2 r hr)) hp.1.2
  have upper := list_sum_le rods (RodRow.edgeWork z) (fun r => upperRadius*(r.bound : ℝ)) (by
    intro r hr
    have hn := hR r hr
    have hsquare : sqNorm r.force ≤ (r.bound : ℝ)^2 := by
      dsimp [sqNorm,RodRow.force]
      exact_mod_cast hn.2.2.2
    have hnorm := length_le_of_sq_le (by exact_mod_cast hn.2.2.1 : (0 : ℝ) ≤ r.bound) hsquare
    calc
      _ ≤ length r.force*length (vsub (z r.src) (z r.dst)) := dot_le_length_mul _ _
      _ ≤ (r.bound : ℝ)*upperRadius := mul_le_mul hnorm (hrods r hr)
        (length_nonneg _) (by exact_mod_cast hn.2.2.1)
      _ = _ := mul_comm _ _)
  have lower := list_sum_le caps.zipIdx (fun p => 1000*(p.1.work : ℝ))
    (fun p => RodRow.edgeWork z (starRod p)) (by
      intro p hp'
      have hm : p.1 ∈ caps := mem_of_row (List.mk_mem_zipIdx_iff_getElem?.mp hp')
      obtain ⟨u,hl,hu,hz⟩ := hanchors p hp'
      exact cap_anchor_lower hbase (List.all_eq_true.mp hp.1.1.1.1.2 p.1 hm) hl hu hz)
  rw [scale_sum] at upper lower
  have hzip' (as : List CapRow) (i : Nat) (f : CapRow → Int) :
      ((as.zipIdx i).map (fun p => f p.1)) = as.map f := by
    induction as generalizing i with
    | nil => rfl
    | cons a as ih => simp [List.zipIdx_cons,ih]
  have hzip (f : CapRow → Int) := hzip' caps 0 f
  rw [hzip] at lower
  simp only [starRods,List.map_map,Function.comp_def] at hwork
  have hgap : 346645456927389644 * (((rods.map RodRow.bound).sum : Int) : ℝ) <
      10^21 * (((caps.map CapRow.work).sum : Int) : ℝ) := by exact_mod_cast hs.2
  dsimp [upperRadius] at upper
  linarith only [hgap,lower,hwork,upper]

end DiskCovering.N13.Lower.Residual.Forest
