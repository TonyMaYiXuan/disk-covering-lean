module

public import DiskCovering.N25.Lower.B15.K9.Exterior.SectorWord

@[expose] public section

/-! Transport a vector of fifteen cyclic differences through any one
rotation or reflection, including the seam correction of switch labels. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowFrame
open DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay

def image (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (i : Fin 15) : Fin 15 := ⟨m.index i.val,m.index_lt _⟩

def start (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (i j : Fin 15) : Fin 15 :=
  if m.reversed then image m j else image m i

def stop (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (i j : Fin 15) : Fin 15 :=
  if m.reversed then image m i else image m j

def wrap (i j : Fin 15) : Int := if i.val≤j.val then 0 else 1

def offset (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (i : Fin 15) : Int :=
  if m.reversed then (if m.shift.val < i.val then 1 else 0)
  else (if 15 ≤ m.shift.val+i.val then 1 else 0)

theorem wrap_change (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (a b : Fin 15) :
    offset m b-offset m a+wrap a b=wrap (start m a b) (stop m a b) := by
  have := m.shift.isLt
  have := a.isLt
  have := b.isLt
  cases rev : m.reversed <;>
    simp only [offset,start,stop,Bool.false_eq_true,ite_true,ite_false,wrap,image,
      DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,Fin.val_mk,rev] <;> split_ifs <;> omega

theorem width_change (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (a b : Fin 15) :
    width (start m a b) (stop m a b)=width a b := by
  have := m.shift.isLt
  have := a.isLt
  have := b.isLt
  cases rev : m.reversed <;>
    simp only [start,stop,Bool.false_eq_true,ite_true,ite_false,width,image,
      DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,Fin.val_mk,rev] <;> split_ifs <;> omega

noncomputable section

def gap (x : Fin 15 → ℝ) (a b : Fin 15) : ℝ :=
  x b-x a+(wrap a b : ℝ)*(scale : ℝ)

def transport (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (x : Fin 15 → ℝ) (i : Fin 15) : ℝ :=
  (if m.reversed then -(x (image m i)) else x (image m i))+(offset m i : ℝ)*(scale : ℝ)

theorem gap_transport (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (x : Fin 15 → ℝ) (a b : Fin 15) :
    gap (transport m x) a b=gap x (start m a b) (stop m a b) := by
  have w : (offset m b : ℝ)-(offset m a : ℝ)+(wrap a b : ℝ)=
      (wrap (start m a b) (stop m a b) : ℝ) := by exact_mod_cast wrap_change m a b
  have hw := congrArg (fun t : ℝ => t*(scale : ℝ)) w
  cases h : m.reversed <;>
    simp only [gap,transport,start,stop,h,Bool.false_eq_true,ite_false,ite_true] at hw ⊢ <;>
    nlinarith only [hw]

theorem seam_eq (i j : Fin 15) : (seam i j : ℝ)=(wrap i j : ℝ)*(scale : ℝ) := by
  by_cases h : i.val≤j.val <;> simp [seam,wrap,h]

theorem real_gap {ρ : ℝ} (C : DiskCovering.N25.Lower.Classification.Prepared25 ρ) (hB : C.boundary.count=15) (a b : Fin 15) :
    gap (angle C hB) a b=(scale : ℝ)*DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths.turn C (original C hB a) (original C hB b) := by
  by_cases h : a.val ≤ b.val <;>
    simp only [gap,angle,original,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths.turn,Fin.val_cast,wrap,h,ite_true,ite_false] <;>
    push_cast <;> ring

theorem base_of_nonneg (x : Fin 15→ℝ) (nonneg : ∀a b,0≤gap x a b) :
    Exact.Root.IntegerDifferenceBounds.Matrix.Contains base x := by
  intro i j
  by_cases eqn : i=j
  · simp [base,eqn]
  · rw [base,ite_eq_right eqn]
    have back := nonneg j i
    by_cases eh : j.val ≤ i.val <;> dsimp only [gap,wrap] at back
    · simp only [ite_eq_left eh,Int.cast_zero,zero_mul,add_zero] at back
      have pos : (0 : ℝ)≤(scale : ℝ) := by norm_num [scale]
      linarith
    · simp only [ite_eq_right eh,Int.cast_one,one_mul] at back
      linarith

theorem original_nonnegative {ρ : ℝ} (C : DiskCovering.N25.Lower.Classification.Prepared25 ρ) (hB : C.boundary.count=15) :
    ∀a b, 0≤gap (angle C hB) a b := fun a b => by
      rw [real_gap]
      exact mul_nonneg (by norm_num [scale]) (turn_nonneg C _ _)

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowFrame
