module

public import DiskCovering.N30.Lower.B15.Phases.Check

@[expose] public section

namespace DiskCovering.N30.Lower.B15.Phases
open Geometry.Basic (cross sqNorm)

open B16.Individual.Hermitian
open DiskCovering.N30.Lower.B15.Annulus (Site)
noncomputable section

def phaseVector (c : Certificate) (θ : Fin 15 → ℝ) (i : Fin 15) : ℝ :=
  if i=0 then 1 else θ i-θ 0-((c.anchor i : ℝ)-c.anchor 0)

def difference (θ : Fin 15 → ℝ) (p : Pair) : ℝ := θ p.j-θ p.i

private theorem value_pair (c : Certificate) (p : Pair) (θ : Fin 15 → ℝ) (hij : p.i<p.j) :
    Energy.Graph.IntegerGram.value p.form (phaseVector c θ) =
      p.quad (difference θ p-(c.anchorAngle p : ℝ)) := by
  have hj : p.j≠0 := by intro h; rw [h] at hij; exact (Fin.not_lt_zero _) hij
  have h₁ : Energy.Graph.IntegerGram.linear constantVector (phaseVector c θ)=1 := by
    simp [constantVector,Energy.Graph.IntegerGram.linear,phaseVector]
  have hd : Energy.Graph.IntegerGram.linear p.diffVector (phaseVector c θ) = difference θ p-(c.anchorAngle p : ℝ) := by
    by_cases hi : p.i=0
    · simp [Pair.diffVector,hi,hj,phaseVector,Energy.Graph.IntegerGram.linear,difference,Certificate.anchorAngle]
    · simp [Pair.diffVector,hi,hj,phaseVector,Energy.Graph.IntegerGram.linear,difference,Certificate.anchorAngle]
      ring
  simp only [Pair.form,Energy.Graph.IntegerGram.value_append,Energy.Graph.IntegerGram.value_scale,Energy.Graph.IntegerGram.value_outer,h₁,hd]
  simp [Energy.Graph.IntegerGram.value,phaseVector,Pair.quad]
  ring

private theorem sum_value {n : Nat} {α : Type} (l : List α) (f : α → Energy.Graph.IntegerGram.Form n)
    (v : Fin n → ℝ) : Energy.Graph.IntegerGram.value (l.flatMap f) v =
    (l.map fun t => Energy.Graph.IntegerGram.value (f t) v).sum := by
  induction l with
  | nil => simp [Energy.Graph.IntegerGram.value]
  | cons a l ih => simp only [List.flatMap_cons,Energy.Graph.IntegerGram.value_append,List.map_cons,List.sum_cons,ih]

private theorem sum_congr {α : Type} (l : List α) (f g : α→ℝ) (h : ∀ x∈l,f x=g x) :
    (l.map f).sum=(l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact congrArg₂ (·+·) (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem sum_bound {α : Type} (l : List α) (f g : α → ℝ) (h : ∀ x∈l,f x≤g x) :
    (l.map f).sum≤(l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem sum_scale {α : Type} (l : List α) (f : α→ℝ) (a : ℝ) :
    (l.map (fun x => a*f x)).sum=a*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,mul_add]

private theorem angles_pay (c : Certificate) (θ : Fin 15 → ℝ)
    (hp : ∀ p ∈ c.pairs, p.check (c.anchorAngle p)=true)
    (hg : Energy.Graph.IntegerGram.check (2^(2*c.phaseBits)) c.angleForm (c.angleCols.getD [])=true)
    (hw : ∀ p ∈ c.pairs, Exact.Interval.Contains p.window (difference θ p)) :
    (c.cost : ℝ) ≤ (c.trace : ℝ) + (c.pairs.map fun p => p.trig (difference θ p)).sum := by
  have hx := Energy.Graph.IntegerGram.check_sound _ _ _ hg (phaseVector c θ)
  rw [Certificate.angleForm,Energy.Graph.IntegerGram.value_append,sum_value] at hx
  have he := sum_congr c.pairs (fun p => Energy.Graph.IntegerGram.value p.form (phaseVector c θ))
    (fun p => p.quad (difference θ p-(c.anchorAngle p : ℝ))) (fun p h => by
      have hh := (Bool.and_eq_true_iff.mp (hp p h)).1
      exact value_pair c p θ (of_decide_eq_true hh).1)
  rw [he] at hx
  have hq := sum_bound c.pairs _ _ (fun p h => p.tangent (c.anchorAngle p) (hp p h) _ (hw p h))
  simp [Energy.Graph.IntegerGram.value,phaseVector] at hx
  linarith

private theorem diag_energy (c : Certificate) (z : Site→Point) (θ : Fin 15→ℝ)
    (hq : ∀ i, z (toSite i)=(Real.cos (θ i),Real.sin (θ i))) (i : Fin 15) :
    (diagAtom c i).energy z = -4*(c.diag i : ℝ) := by
  simp [diagAtom,B16.Individual.Hermitian.Atom.energy,sqNorm,hq]

private theorem raw_energy (z : Site→Point) (θ : Fin 15→ℝ)
    (hq : ∀ i, z (toSite i)=(Real.cos (θ i),Real.sin (θ i))) (p : Pair) (hij : p.i<p.j) :
    (rawAtom p).energy z = -4*p.trig (difference θ p) := by
  have hne : toSite p.i≠toSite p.j := by
    intro he
    exact hij.ne (Fin.ext (congrArg (fun i : Site => i.val) he))
  simp [rawAtom,B16.Individual.Hermitian.Atom.energy,hne,hq,Pair.trig,difference,Real.cos_sub,Real.sin_sub,cross]
  ring

/-- The rod norms, same-core area, unit switches and ordered lifts all belong
to a single realization of the selected eleven-shell residual ring. -/
def Excludes (c : Certificate) : Prop :=
  ∀ (z : Site→Point) (θ : Fin 15→ℝ),
    (∀ e ∈ c.rods, e.cost z ≤ (DiskCovering.N30.Lower.B15.Annulus.radiusCap : ℝ)^2) →
    (∀ i, z (toSite i) = (Real.cos (θ i),Real.sin (θ i))) →
    DiskCovering.N30.Lower.B15.Annulus.area (DiskCovering.N30.Lower.B15.Annulus.cutCycle c.word) z ≤
        (17*(DiskCovering.N30.Lower.B15.Annulus.tri : ℝ)-(c.tax : ℝ))*(DiskCovering.N30.Lower.B15.Annulus.radiusCap : ℝ)^2 →
    (∀ p ∈ c.pairs, Exact.Interval.Contains p.window (difference θ p)) → False

theorem check_sound (c : Certificate) (h : check c=true) : Excludes c := by
  obtain ⟨hb,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hs,hg⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,_,_,hpos,hbudget⟩ := of_decide_eq_true hb
  have hh := List.all_eq_true.mp hp
  intro z θ hr hq ha hw
  have hang := angles_pay c θ hh hg hw
  have hsp := physical_nonneg c.spatial (2^(2*c.physicalBits)) (c.physicalCols.getD []) hs z
  change 0 ≤ _+_ at hsp
  simp only [Certificate.spatial,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    DiskCovering.N30.Lower.B15.Annulus.area_sum] at hsp
  have hdiag := sum_congr (List.finRange 15) (fun i => (diagAtom c i).energy z)
    (fun i => -4*(c.diag i : ℝ)) (fun i _ => diag_energy c z θ hq i)
  have hraw := sum_congr c.pairs (fun p => (rawAtom p).energy z)
    (fun p => -4*p.trig (difference θ p)) (fun p hi => by
      exact raw_energy z θ hq p (of_decide_eq_true (Bool.and_eq_true_iff.mp (hh p hi)).1).1)
  rw [hdiag,hraw,sum_scale,sum_scale] at hsp
  have htr : ((List.finRange 15).map fun i => (c.diag i : ℝ)).sum=(c.trace : ℝ) := by
    simp [Certificate.trace, Function.comp_def]
  rw [htr] at hsp
  have hrod := DiskCovering.N30.Lower.B15.Annulus.weighted_le c.rods z ((DiskCovering.N30.Lower.B15.Annulus.radiusCap : ℝ)^2) (fun e he =>
    ⟨of_decide_eq_true (List.all_eq_true.mp hpos e he),hr e he⟩)
  have hcap := mul_le_mul_of_nonneg_left ha (by positivity : 0≤(c.core : ℝ))
  have hbu : (DiskCovering.N30.Lower.B15.Annulus.radiusCap : ℝ)^2*
      ((c.rods.map (fun e => (e.weight : ℝ))).sum/4+(c.core : ℝ)*(17*(DiskCovering.N30.Lower.B15.Annulus.tri : ℝ)-c.tax)) <
      (c.cost : ℝ) := by
    have lifted : (c.budget : ℝ) < ((c.cost : ℚ) : ℝ) := Rat.cast_lt.mpr hbudget
    push_cast [Certificate.budget, List.map_map, Function.comp_def] at lifted
    exact lifted
  push_cast at hsp
  nlinarith only [hsp,hang,hcap,hrod,hbu]

end
end DiskCovering.N30.Lower.B15.Phases
