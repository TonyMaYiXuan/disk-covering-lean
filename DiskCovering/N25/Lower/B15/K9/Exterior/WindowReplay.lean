module

public import DiskCovering.N25.Lower.B15.K9.Exterior.FaceWindow
public import DiskCovering.Exact.Root.IntegerDifferenceBoundsSound

@[expose] public section

/-! Negative circuits on fifteen ordered, real switch phases. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths Exact.Root.IntegerDifferenceBounds
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

def original (j : Fin 15) : Fin C.boundary.count := Fin.cast hB.symm j
def angle (j : Fin 15) : ℝ := (scale : ℝ)*C.boundary.turns (original C hB j).succ

inductive Kind where
  | rise | monotone | same (i : Fin 9) | linked (i j : Fin 9)
  deriving DecidableEq, Inhabited

structure Row where
  a : Fin 15
  b : Fin 15
  kind : Kind
  deriving Inhabited

def seam (a b : Fin 15) : Int := if a.val≤b.val then 0 else scale
def Row.cap (row : Row) : Fin 4 := match row.kind with
  | .same _ => 2
  | .linked _ _ => 3
  | _ => 0

def Row.budget (row : Row) : Bool :=
  decide ((width row.a row.b : Int)*ticks 0+ticks row.cap≤scale)

def Row.edge (row : Row) : Edge 15 :=
  match row.kind with
  | .monotone => ⟨row.b,row.a,seam row.a row.b⟩
  | _ => ⟨row.a,row.b,ticks row.cap-seam row.a row.b⟩

def Role (s : ∀i : Fin D.size, Sector C D i) (row : Row) : Prop :=
  let a := original C hB row.a
  let b := original C hB row.b
  let v := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P
  match row.kind with
  | .rise => width row.a row.b ≤ 1
  | .monotone => True
  | .same i => row.budget=true ∧
      SwitchPaths.Sector.sees C D (s (v i)) a ∧ SwitchPaths.Sector.sees C D (s (v i)) b
  | .linked i j => row.budget=true ∧ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent C.center (D.vertex (v i)) (D.vertex (v j)) ∧
      SwitchPaths.Sector.sees C D (s (v i)) a ∧ SwitchPaths.Sector.sees C D (s (v j)) b

private theorem unwrap (a b : Fin 15) :
    angle C hB b-angle C hB a=(scale : ℝ)*turn C (original C hB a) (original C hB b)-(seam a b : ℝ) := by
  dsimp only [turn,original,angle,seam,Fin.val_cast]
  split_ifs <;> push_cast <;> ring

private theorem width_original (a b : Fin 15) :
    width (original C hB a) (original C hB b)=width a b := by
  simp [original,width,hB]

private theorem minor {row : Row} (h : row.budget=true)
    (short : ShortTurn C row.cap (original C hB row.a) (original C hB row.b)) :
    turn C (original C hB row.a) (original C hB row.b)≤(Classification.AngularCaps.cap row.cap : ℝ) := by
  have cost : (width row.a row.b : ℝ)*(ticks 0 : ℝ)+(ticks row.cap : ℝ)≤(scale : ℝ) := by
    exact_mod_cast (of_decide_eq_true h :
        (width row.a row.b : Int)*ticks 0+ticks row.cap≤scale)
  rw [ticks_eq,ticks_eq] at cost
  have bound := turn_le C (original C hB row.a) (original C hB row.b)
  rw [width_original] at bound
  rcases short with succ|large
  · exact succ.le
  · norm_num [scale] at cost
    nlinarith only [cost,bound,large]

theorem edge_bound (steps : TwoSteps C) (s : ∀i : Fin D.size,Sector C D i) (row : Row)
    (valid : Role C D P hB s row) :
    angle C hB row.edge.target-angle C hB row.edge.source≤(row.edge.weight : ℝ) := by
  have full := (C.full_central_of_budget (by rw [hB,P.shell,P.deep])).2
  let a := original C hB row.a
  let b := original C hB row.b
  have rewriteUp (h : turn C a b≤(Classification.AngularCaps.cap row.cap : ℝ)) :
      angle C hB row.b-angle C hB row.a≤((ticks row.cap-seam row.a row.b : Int) : ℝ) := by
    rw [unwrap,Int.cast_sub,ticks_eq]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left h (by norm_num [scale])) _
  cases eqn : row.kind with
  | monotone =>
    have n := turn_nonneg C a b
    have shift := unwrap C hB row.a row.b
    simp only [Row.edge,eqn]
    change 0≤turn C (original C hB row.a) (original C hB row.b) at n
    norm_num [scale] at shift
    linarith
  | rise =>
    simp only [Role,eqn] at valid
    simp only [Row.edge,eqn]
    apply rewriteUp
    have bnd := turn_le C a b
    have wid : width a b≤1 := by simpa only [a,b,width_original] using valid
    have wid' : (width a b : ℝ)≤1 := by exact_mod_cast wid
    simp only [Row.cap,eqn]
    have pos : 0≤(Classification.AngularCaps.cap 0 : ℝ) := by norm_num [Classification.AngularCaps.cap]
    exact bnd.trans (by simpa using mul_le_mul_of_nonneg_right wid' pos)
  | same i =>
    simp only [Role,eqn] at valid
    obtain ⟨cost,ha,hb⟩ := valid
    simp only [Row.edge,eqn]
    apply rewriteUp
    apply minor C hB cost
    apply angular_gap C _ _ _ (turn_cos C _ _)
    norm_num [Row.cap,eqn]
    exact six_rods C D hB full steps _ ha hb
  | linked i j =>
    simp only [Role,eqn] at valid
    obtain ⟨cost,adj,ha,hb⟩ := valid
    simp only [Row.edge,eqn]
    apply rewriteUp
    apply minor C hB cost
    apply angular_gap C _ _ _ (turn_cos C _ _)
    norm_num [Row.cap,eqn]
    exact eight_rods C D hB full steps _ _ adj ha hb

def base : Matrix 15 := fun i j => if i=j then 0 else scale

def fails (rows : List Row) : Bool :=
  ((close (rows.map Row.edge) base).isNone)

theorem base_contains : base.Contains (angle C hB) := by
  have hp : C.boundary.turns (Fin.last C.boundary.count)=C.boundary.turns 0+1 := C.boundary.period
  intro i j
  by_cases eqn : i=j
  · simp [base,eqn]
  · rw [base,ite_eq_right eqn]
    have low := C.boundary.turns_strict.monotone
      (show (0 : Fin (C.boundary.count+1))≤(original C hB i).succ from Fin.zero_le _)
    have high := C.boundary.turns_strict.monotone
      (show (original C hB j).succ≤Fin.last C.boundary.count by
        apply Fin.le_def.mpr
        simp only [Fin.val_succ,Fin.val_last]
        exact (original C hB j).isLt)
    dsimp only [angle,scale]
    push_cast
    linarith

theorem impossible (steps : TwoSteps C) (s : ∀i : Fin D.size,Sector C D i) (rows : List Row)
    (checked : fails rows=true) (physical : ∀r∈rows,Role C D P hB s r) : False := by
  have hedges (e : Edge 15) (he : e∈rows.map Row.edge) :
      angle C hB e.target-angle C hB e.source≤(e.weight : ℝ) := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact edge_bound C D P hB steps s r (physical r hr)
  obtain ⟨m,eqn,_⟩ := close_preserves (rows.map Row.edge) base (base_contains C hB) hedges
  simp [fails,eqn] at checked

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay
