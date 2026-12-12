module

public import DiskCovering.N28.Lower.Candidate.Symmetry
public import DiskCovering.N28.Lower.Candidate.VirtualWork

@[expose] public section

/-! The 28 projected force equations kill the symmetric component of the
physical force. Reflection of each of the 113 individual stresses proves
that the entire center force belongs to that component. -/
namespace DiskCovering.N28.Lower.Candidate.CenterEquilibrium
open Geometry.Basic (dot sqNorm sqNorm_eq_zero_iff sqNorm_nonneg vsmul)
open Geometry.Circle (mirror)
open Root Root.Expr Upper DiskCovering.N28.Lower.Candidate.Reaction DiskCovering.N28.Lower.Candidate.VirtualWork
open scoped BigOperators
noncomputable section

def centerForce (i : Fin 28) := force (i.castLE (by decide))

theorem center_work (j : Fin 28) :
    (∑ i : Fin 28, dot (centerForce i) (velocity j (i.castLE (by decide)))) = 0 := by
  have hh := total_work j
  rw [Fin.sum_univ_add (a:=28) (b:=43) (fun v => dot (force v) (velocity j v))] at hh
  have hzero (i : Fin 43) : dot (force (Fin.natAdd 28 i)) (velocity j (Fin.natAdd 28 i)) = 0 := by
    let v := Fin.natAdd 28 i
    change dot (force v) (velocity j v) = 0
    rw [witness_radial v (by simp [v])]
    by_cases hv : v ∈ boundaryNodes
    · have h := anchor_velocity j v hv
      dsimp [dot,vsmul] at h ⊢
      linear_combination reaction v * h
    · simp [reaction,hv,dot,vsmul]
  have cast_eq (i : Fin 28) :
      Fin.castAdd 43 i = i.castLE (by decide : 28 ≤ 71) := Fin.ext rfl
  simpa only [hzero,Finset.sum_const_zero,add_zero,cast_eq,centerForce] using hh

def coord (a : Coordinate) (q : Fin 28 → ℝ) : ℝ :=
  match a with
  | none => 0
  | some (k,s) => if s then -(q k) else q k

def row (i : Fin 28) (q : Fin 28 → ℝ) : Point := (coord (centerMap i).1 q,coord (centerMap i).2 q)
def basis (j k : Fin 28) : ℝ := if k=j then 1 else 0

private theorem derivative_coord (j : Fin 28) (a : Coordinate) :
    eval exactRoot (partialE (qIndex j) (coordinateExpr a)) = coord a (basis j) := by
  cases a with
  | none => simp [coord,coordinateExpr,partialE,eval]
  | some a =>
    rcases a with ⟨k,s⟩
    have he : qIndex k = qIndex j ↔ k = j :=
      ⟨fun h => Fin.ext (congrArg (fun i : Fin 52 => i.val) h),congrArg _⟩
    cases s <;> by_cases hk : k = j <;> simp [coord,basis,coordinateExpr,partialE,eval,he,hk]

private theorem velocity_center (j i : Fin 28) :
    velocity j (i.castLE (by decide)) = row i (basis j) := by
  simp [velocity,movingE,i.isLt,centerExpr,derivative_coord,row]

/-- Read one positive representative for each of the 28 source coordinates. -/
def probe : Fin 28 → Fin 28 × Bool :=
  (#v[(0,false),(8,false),(12,false),(17,false),(1,false),(1,true),(2,false),(2,true),
    (3,false),(3,true),(4,false),(4,true),(5,false),(5,true),(6,false),(6,true),(7,false),
    (7,true),(13,false),(13,true),(15,false),(15,true),(18,false),(18,true),(20,false),
    (20,true),(21,false),(21,true)].get)

def readForce (F : Fin 28 → Point) (j : Fin 28) : ℝ :=
  if (probe j).2 then (F (probe j).1).2 else (F (probe j).1).1

private theorem recovers (F : Fin 28 → Point) (hF : ∀ i, F (reflection i) = mirror (F i)) :
    ∀ i, row i (readForce F) = F i := by
  intro i
  fin_cases i
  · have hy := congrArg Prod.snd (hF 0)
    change (F 0).2 = -(F 0).2 at hy
    exact Prod.ext rfl (by change 0 = (F 0).2; linarith)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · have hy := congrArg Prod.snd (hF 8)
    change (F 8).2 = -(F 8).2 at hy
    exact Prod.ext rfl (by change 0 = (F 8).2; linarith)
  · exact (hF 7).symm
  · exact (hF 6).symm
  · exact (hF 5).symm
  · have hy := congrArg Prod.snd (hF 12)
    change (F 12).2 = -(F 12).2 at hy
    exact Prod.ext rfl (by change 0 = (F 12).2; linarith)
  · rfl
  · exact (hF 13).symm
  · rfl
  · exact (hF 15).symm
  · have hy := congrArg Prod.snd (hF 17)
    change (F 17).2 = -(F 17).2 at hy
    exact Prod.ext rfl (by change 0 = (F 17).2; linarith)
  · rfl
  · exact (hF 18).symm
  · rfl
  · rfl
  · exact (hF 21).symm
  · exact (hF 20).symm
  · exact (hF 3).symm
  · exact (hF 4).symm
  · exact (hF 1).symm
  · exact (hF 2).symm

private theorem coord_span (a : Coordinate) (q : Fin 28 → ℝ) :
    coord a q = ∑ j, q j * coord a (basis j) := by
  cases a with
  | none => simp [coord]
  | some a =>
    rcases a with ⟨k,s⟩
    cases s <;> simp [coord,basis,mul_ite]

private theorem work_expansion (F : Fin 28 → Point) (q : Fin 28 → ℝ) :
    (∑ i, dot (F i) (row i q)) =
      ∑ j, q j * ∑ i, dot (F i) (row i (basis j)) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [dot,row]
  rw [coord_span (centerMap i).1 q,coord_span (centerMap i).2 q,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem balanced : CenterBalance := by
  let q := readForce centerForce
  have hrec : ∀ i, row i q = centerForce i := recovers centerForce DiskCovering.N28.Lower.Candidate.Symmetry.center_force
  have work (j : Fin 28) : ∑ i, dot (centerForce i) (row i (basis j)) = 0 := by
    simpa only [velocity_center] using center_work j
  have hh := work_expansion centerForce q
  simp_rw [hrec,work,mul_zero,Finset.sum_const_zero] at hh
  have hd (i : Fin 28) : dot (centerForce i) (centerForce i) = sqNorm (centerForce i) := by
    dsimp [dot,sqNorm]; ring
  simp_rw [hd] at hh
  intro i
  have hp := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 28))) =>
    sqNorm_nonneg (centerForce j)) (Finset.mem_univ i)
  rw [hh] at hp
  exact (sqNorm_eq_zero_iff _).mp (le_antisymm hp (sqNorm_nonneg _))

end
end DiskCovering.N28.Lower.Candidate.CenterEquilibrium
