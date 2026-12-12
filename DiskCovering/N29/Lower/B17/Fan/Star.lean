module

public import DiskCovering.N29.Lower.B17.Fan.Ledger
public import DiskCovering.N29.Lower.Classification.AnnularTriangle
public import DiskCovering.Geometry.Rod.PositiveCycle

@[expose] public section

/-! An actual closed face star of the original minimum. Adjacent original
Voronoi triangles put their opposite vertices strictly on opposite sides.
All consecutive determinants therefore have the same sign. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanStar
open DiskCovering.N29.Lower.B17.B17Unit22 (faces)
open Geometry.Basic (cross dot length sqNorm vsub)
open Geometry.Circle (mirror)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Basic.VectorAngle

private def reflect (p : Point) : Point := (p.1,-p.2)
private theorem reflect_cross (p q : Point) : cross (reflect p) (reflect q)= -cross p q := by
  dsimp [reflect,cross];ring
private theorem reflect_angle (p q : Point) : angle (reflect p) (reflect q)=angle p q := by
  simp [angle,reflect,dot,length,sqNorm]

theorem uniform_lower {k : Nat} (hk : 0<k) (u : Nat→Point) (closed : u k=u 0)
    (beginning : cross (u 0) (u 1)≠0)
    (glued : ∀ i, i+1<k → 0<cross (u i) (u (i+1))*cross (u (i+1)) (u (i+2))) :
    2*Real.pi≤Geometry.Rod.PositiveCycle.total u k := by
  let v (i : Nat) := cross (u i) (u (i+1))
  have positive (i : Nat) (h : i<k) : 0<v 0*v i := by
    induction i with
    | zero => dsimp [v]; nlinarith only [sq_pos_of_ne_zero beginning]
    | succ j ih =>
      have pre := ih (by omega)
      have next : 0<v j*v (j+1) := glued j h
      rcases (mul_pos_iff.mp pre) with ps | ns
      · exact mul_pos ps.1 ((mul_pos_iff.mp next).resolve_right (fun z => (lt_asymm ps.2 z.1))).2
      · exact mul_pos_of_neg_of_neg ns.1 ((mul_pos_iff.mp next).resolve_left (fun z => lt_asymm ns.2 z.1)).2
  by_cases sign : 0<v 0
  · exact Geometry.Rod.PositiveCycle.angle_sum_ge_two_pi hk u closed (fun i h =>
      ((mul_pos_iff.mp (positive i h)).resolve_right (fun z => lt_asymm sign z.1)).2)
  · have neg : v 0<0 := lt_of_le_of_ne (le_of_not_gt sign) beginning
    let mirror (i : Nat) := reflect (u i)
    have pos (i : Nat) (h : i<k) : 0<cross (mirror i) (mirror (i+1)) := by
      change 0<cross (reflect _) (reflect _)
      rw [reflect_cross]
      exact neg_pos.mpr ((mul_pos_iff.mp (positive i h)).resolve_left (fun z => lt_asymm neg z.1)).2
    have result := Geometry.Rod.PositiveCycle.angle_sum_ge_two_pi hk mirror (congrArg reflect closed) pos
    simpa only [Geometry.Rod.PositiveCycle.total,mirror,reflect_angle] using result

theorem actual {M n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    (L : CappedMinimum M n r d) (freq : Recurs d mark r K) (z : Fin n) (v : Nat→Fin n)
    {k : Nat} (hk : 0<k) (closed : v k=v 0)
    (faces : ∀ i, i<k → ({z,v i,v (i+1)}:Finset (Fin n))∈K.1)
    (distinct : ∀ i, i<k → z≠v i ∧ z≠v (i+1) ∧ v i≠v (i+1))
    (separate : ∀ i, i+1<k → v i≠v (i+2)) :
    2*Real.pi≤Geometry.Rod.PositiveCycle.total (fun i => vsub (d (v i)) (d z)) k := by
  let F (i : Nat) : Finset (Fin n) := {z,v i,v (i+1)}
  have dis := distinct 0 hk
  have init := freq.physical_triangle L (faces 0 hk)
    (i:=z) (j:=v 0) (k:=v 1) (by simp) (by simp) (by simp) dis.1 dis.2.1 dis.2.2
  obtain ⟨_,_,_,_,_,_,az⟩ := init
  apply uniform_lower hk _ (congrArg (fun i => vsub (d i) (d z)) closed) az
  intro i h
  have h' : i<k := by omega
  obtain ⟨a,b,c⟩ := distinct i h'
  obtain ⟨_,e,f⟩ := distinct (i+1) h
  have notsame : F i≠F (i+1) := by
    intro eq
    have x : v i∈F (i+1) := eq ▸ (show v i∈F i by simp [F])
    simp [F,Ne.symm a,c,separate i h] at x
  have t := freq.original_opposite L (faces i h') (faces (i+1) h) notsame
    (i:=z) (j:=v (i+1)) (k:=v i) (l:=v (i+2)) b a c.symm e f
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have flip (p q : Point) : cross p q= -cross q p := by dsimp [cross];ring
  rw [flip (vsub (d (v (i+1))) (d z)) (vsub (d (v i)) (d z)),neg_mul] at t
  linarith only [t]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanStar
