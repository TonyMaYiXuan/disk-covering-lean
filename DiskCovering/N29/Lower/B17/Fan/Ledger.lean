module

public import DiskCovering.N29.Lower.B17.Fan.Radii

@[expose] public section

/-! Original area transport for gate 5. Each signed SOO is subtracted exactly
once on the clipped owner boundary. Its apex angle is evaluated on that
face's actual shell site and two actual owner centers. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger
open Geometry.Basic (cross vsub)
open DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Geometry.Wheel.WheelTriangleGeometry DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct

def owner (i : Nat) : Fin 17 := ⟨i%17,Nat.mod_lt _ (by decide)⟩
def eta : ℚ := 9/20
def price : ℚ := 971/100

structure Step where
  shell : Nat
  first : Nat
  last : Nat
  table : Nat
deriving DecidableEq, Inhabited

def slots (v : Step) := ((List.range ((v.last+17-v.first)%17)).map (fun k => (v.first+k)%17)).filterMap fun i =>
  if i=1 then none else some (if i=0 then 1 else i)

def physical (w : List Int) (v : Step) := decide (v.shell<10 ∧ v.first=cut w v.shell ∧
    v.last=cut w ((v.shell+1)%10) ∧ ∀ j∈slots v, fs w j=[17+v.shell,(chord j).1,(chord j).2])

noncomputable def shellAngle (w : List Int) (p : Nat→Point) (j : Nat) :=
  let z := p ((fs w j).getD 0 0)
  Geometry.Basic.VectorAngle.angle (vsub (p (chord j).1) z) (vsub (p (chord j).2) z)

noncomputable def sector (p : Nat→Point) (j : Nat) := edgeArea p j
noncomputable def face (w : List Int) (p : Nat→Point) (j : Nat) := flux p (triangleEdges (fs w j))

noncomputable def net (w : List Int) (p : Nat→Point) (j : Nat) := sector p j-face w p j-
    ((price:ℝ)-(eta:ℝ))*angle p j-(eta:ℝ)*shellAngle w p j

noncomputable def charge (w : List Int) (p : Nat→Point) (v : Step) := ((slots v).map (net w p)).sum
noncomputable def interior (w : List Int) (p : Nat→Point) := flux p rim-((1::ordinary).map (face w p)).sum-
    (eta:ℝ)*(((1::ordinary).map (shellAngle w p)).sum-2*Real.pi)

/-- Shoelace cancellation on a single true face holds for either orientation
and through coincident centers. -/
theorem sector_minus_face {w : List Int} (p : Nat→Point) {v : Step} {j : Nat}
    (valid : physical w v=true) (mem : j∈slots v) :
    sector p j-face w p j=(cross (p (17+v.shell)) (p (chord j).2)-cross (p (17+v.shell)) (p (chord j).1))/2 := by
  unfold physical at valid
  obtain ⟨_,_,_,sh⟩ := of_decide_eq_true valid
  simp only [sector,edgeArea,face,sh j mem,triangleEdges,trig_flux]
  dsimp [signedTriangleArea,cross,vsub]
  ring

private theorem sum_net (w : List Int) (p : Nat→Point) (js : List Nat) :
    (js.map (net w p)).sum=flux p (js.map chord)-(js.map (face w p)).sum-
      ((price:ℝ)-(eta:ℝ))*(js.map (angle p)).sum-(eta:ℝ)*(js.map (shellAngle w p)).sum := by
  induction js with
  | nil => simp [flux]
  | cons a l ih =>
    have add : flux p ((a::l).map chord)=sector p a+flux p (l.map chord) := rfl
    rw [add]
    simp only [List.map_cons,List.sum_cons,ih,net]
    ring

theorem exact_ledger {w : List Int} {p : Nat→Point} (D : Ring w p) (xs : List Step)
    (perm : (xs.flatMap slots).Perm (1::ordinary)) :
    interior w p=2*(price:ℝ)*Real.pi+(xs.map (charge w p)).sum := by
  have flat (ys : List Step) : ((ys.flatMap slots).map (net w p)).sum=(ys.map (charge w p)).sum := by
    induction ys with
    | nil => rfl
    | cons a ys ih => simp [charge,List.map_append,List.sum_append,ih]
  have same := (perm.map (net w p)).sum_eq
  rw [flat,sum_net,closed_angles D] at same
  change (xs.map (charge w p)).sum=flux p rim-_-_-_ at same
  rw [same]
  dsimp only [interior]
  ring

def joined (start : Nat) : List Step→Nat→Prop
  | [],dst => start=dst
  | s::ss,dst => s.first=start ∧ joined s.last ss dst
instance (a b : Nat) (xs : List Step) : Decidable (joined a xs b) := by
  induction xs generalizing a with
  | nil => exact inferInstanceAs (Decidable (a=b))
  | cons h xs ih =>
    letI : Decidable (joined h.last xs b) := ih h.last
    exact inferInstanceAs (Decidable (h.first=a ∧ joined h.last xs b))

def matrix (n : Nat) (ts : Array (Array Int)) (k : Nat) : Matrix n :=
  let m := ts[k]?.getD #[]
  Vector.ofFn (fun i => Vector.ofFn (fun j => m[i.val*(n+1)+j.val]?.getD 0))

noncomputable def edge (n : Nat) (w : List Int) (p : Nat→Point) (ts : Array (Array Int))
    (idx : Fin 17→Fin (n+1)) (s : Step) : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.Edge n :=
  ⟨idx (owner s.first),idx (owner s.last),matrix n ts s.table,(unit:ℝ)*charge w p s⟩

private theorem join_map {n : Nat} (w : List Int) (p : Nat→Point) (ts : Array (Array Int))
    (idx : Fin 17→Fin (n+1)) (ss : List Step) (a b : Nat) (h : joined a ss b) :
    linked (idx (owner a)) (ss.map (edge n w p ts idx)) (idx (owner b)) := by
  induction ss generalizing a with
  | nil => exact congrArg (fun i => idx (owner i)) h
  | cons s ss ih =>
    obtain ⟨start,rest⟩ := h
    exact ⟨congrArg (fun i => idx (owner i)) start,ih _ rest⟩

theorem funded (n : Nat) {w : List Int} {p : Nat→Point} (D : Ring w p) (ts : Array (Array Int))
    (idx : Fin 17→Fin (n+1)) (first : Step) (ss : List Step)
    (perm : ((first::ss).flatMap slots).Perm (1::ordinary)) (cycle : joined first.last ss first.first)
    (leg : ∀ s∈first::ss, (value (matrix n ts s.table) (idx (owner s.first)) (idx (owner s.last)):ℝ)≤
      (unit:ℝ)*charge w p s) :
    2*(price:ℝ)*Real.pi+(lower (matrix n ts first.table) (ss.map (fun s => matrix n ts s.table)):ℝ) / (unit : ℝ) ≤ interior w p := by
  let f := edge n w p ts idx
  have paid : ∀ e∈f first::ss.map f,(value e.price e.left e.right:ℝ)≤e.charge := by
    intro e he
    rcases List.mem_cons.mp he with rfl | rest
    · exact leg first (by simp)
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp rest
      exact leg _ (by simp [hs])
  have min := closed_lower (f first) (ss.map f) paid (join_map w p ts idx ss _ _ cycle)
  have sum_scale (xs : List Step) : ((xs.map f).map FanProduct.Edge.charge).sum=(unit:ℝ)*(xs.map (charge w p)).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add];rfl
  change (lower (matrix n ts first.table) ((ss.map f).map FanProduct.Edge.price):ℝ)≤(((first::ss).map f).map FanProduct.Edge.charge).sum at min
  rw [sum_scale] at min
  simp only [List.map_map,Function.comp_def,f,edge] at min
  rw [exact_ledger D _ perm]
  apply add_le_add_right
  exact (div_le_iff₀ (by norm_num [unit] : (0:ℝ)<unit)).mpr (by simpa [mul_comm] using min)

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger
