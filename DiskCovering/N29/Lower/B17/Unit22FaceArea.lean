module

public import DiskCovering.N29.Lower.B17.SwitchMatrixWinding
meta import DiskCovering.N29.Lower.B17.SwitchMatrixWinding

@[expose] public section

/-! Shoelace cancellation on the physical 39-face owner polygon of both
switch packets. A triangle whose three vertices have a common radius-r
witness has area at most 3 sqrt(3) r² / 4. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix
open Geometry.Basic (cross length length_nonneg length_sq sqNorm sqNorm_nonneg vsub)
open scoped BigOperators

abbrev Edge := Nat × Nat
abbrev Tri := Nat × Nat × Nat

/-- Twice the signed area; translation is eliminated in the polynomial identity below. -/
noncomputable def twice (a b c : Point) : ℝ := cross a b + cross b c + cross c a

theorem triangle_budget {r : ℝ} (f a b c : Point)
    (ha : length (vsub f a) ≤ r) (hb : length (vsub f b) ≤ r)
    (hc : length (vsub f c) ≤ r) :
    twice a b c ≤ 2*(ownerFaceArea : ℝ)*r^2 := by
  let e := sqNorm (vsub a b)
  let g := sqNorm (vsub b c)
  let h := sqNorm (vsub c a)
  let s := e+g+h
  have norms (z : Point) (hz : length (vsub f z) ≤ r) : sqNorm (vsub f z) ≤ r^2 := by
    rw [← length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) hz 2
  have centroid : s + (a.1+b.1+c.1-3*f.1)^2+(a.2+b.2+c.2-3*f.2)^2 =
      3*(sqNorm (vsub f a)+sqNorm (vsub f b)+sqNorm (vsub f c)) := by
    dsimp [s,e,g,h,sqNorm,vsub]
    ring
  have hs : s ≤ 9*r^2 := by
    linarith only [centroid,norms a ha,norms b hb,norms c hc,
      sq_nonneg (a.1+b.1+c.1-3*f.1), sq_nonneg (a.2+b.2+c.2-3*f.2)]
  have hs0 : 0 ≤ s := add_nonneg (add_nonneg (sqNorm_nonneg _) (sqNorm_nonneg _)) (sqNorm_nonneg _)
  have hsq := pow_le_pow_left₀ hs0 hs 2
  have discriminant : s^2 - 12*(twice a b c)^2 =
      2*((e-g)^2+(g-h)^2+(h-e)^2) := by
    dsimp [s,e,g,h,twice,cross,sqNorm,vsub]
    ring
  have herm : 12*(twice a b c)^2 ≤ s^2 := by
    linarith only [discriminant,sq_nonneg (e-g),sq_nonneg (g-h),sq_nonneg (h-e)]
  have exactBudget : (81 : ℝ) ≤ 12*(2*(ownerFaceArea : ℝ))^2 := by norm_num [ownerFaceArea]
  have price := mul_le_mul_of_nonneg_right exactBudget (sq_nonneg (r^2))
  have hprice0 : 0 ≤ 2*(ownerFaceArea : ℝ)*r^2 := by norm_num [ownerFaceArea]; positivity
  by_contra hn
  have strict := mul_self_lt_mul_self hprice0 (lt_of_not_ge hn)
  nlinarith only [hsq, herm, price, strict]

def orientedFace (fs : List (List Nat)) (i : Fin 39) : Tri :=
  let v := fs.getD i.val []
  let a := 17+v.getD 0 85
  let b := 17+v.getD 1 85
  let c := 17+v.getD 2 85
  if (17 ≤ i.val ∧ i.val < 27) ∨ i.val = 29 ∨ i.val = 33 then (a,c,b) else (a,b,c)

def edges (t : Tri) : List Edge := [(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]

private abbrev oriented (cuts : List Int) := orientedFace (faceSites faces cuts)

def surface (t : Fin 39 → Tri) : List Edge :=
  (List.ofFn fun i => edges (t i)).flatten

def boundaryEdges : List Edge :=
  List.ofFn fun i : Fin 17 => (17+i.val,17+(i.val+1)%17)

def swapEdge (e : Edge) : Edge := (e.2,e.1)

def closedChain (t : Fin 39 → Tri) := surface t ++ boundaryEdges.map swapEdge

def checkSurface (cuts : List Int) : Bool :=
  let fs := faceSites faces cuts
  let t := orientedFace fs
  let graph := rods faces cuts
  let chain := closedChain t
  decide (chain.Perm (chain.map swapEdge)) &&
  decide (∀ i : Fin 39,
    let tri := t i
    let f := 46+i.val
    (f,tri.1) ∈ graph ∧ (f,tri.2.1) ∈ graph ∧ (f,tri.2.2) ∈ graph)

/-- On each of the 2+8 actual source words every interior edge cancels and all
three center labels of every face are among the same witness's original rods. -/
theorem switch_surfaces_checked :
    switchPackets.toList.all (fun pack => pack.cases.all fun c => checkSurface c.word) = true := by
  native_decide

private noncomputable def flux (p : Nat → Point) (es : List Edge) : ℝ :=
  (es.map fun e => cross (p e.1) (p e.2)).sum

private theorem flux_append (p : Nat → Point) (es fs : List Edge) :
    flux p (es++fs) = flux p es+flux p fs := by simp [flux]

private theorem flux_swap (p : Nat → Point) (es : List Edge) :
    flux p (es.map swapEdge) = -(flux p es) := by
  induction es with
  | nil => simp [flux]
  | cons e es ih =>
    have hx : cross (p e.2) (p e.1) = -cross (p e.1) (p e.2) := by dsimp [cross]; ring
    simp only [List.map_cons,flux,List.sum_cons] at ih ⊢
    change cross (p e.2) (p e.1) + _ = -(_ + _)
    rw [hx,ih]
    ring

private theorem flux_flatten (p : Nat → Point) (ts : List (List Edge)) :
    flux p ts.flatten = (ts.map (flux p)).sum := by
  induction ts with
  | nil => simp [flux]
  | cons t ts ih => simp [flux_append,ih]

private theorem flux_triangle (p : Nat → Point) (t : Tri) :
    flux p (edges t) = twice (p t.1) (p t.2.1) (p t.2.2) := by
  simp [edges,flux,twice,add_assoc]

private theorem boundary_flux (p : Nat → Point) :
    cycleArea p 17 = (1/2)*flux p boundaryEdges := by
  simp only [cycleArea, Energy.Analytic.CircleAnchorArea.area, flux, boundaryEdges, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply]

/-- The common face witnesses give the owner-area budget used by the matrices
directly from their original rods. No independent area or cyclic ordering
assumption on the 17 owner centers is required. -/
theorem owner_from_surface {p : Nat → Point} {r : ℝ} {w : List Int}
    (check : checkSurface w = true)
    (actual : ∀ e ∈ rods faces w, length (vsub (p e.1) (p e.2)) ≤ r) :
    cycleArea p 17 ≤ 39*(ownerFaceArea : ℝ)*r^2 := by
  unfold checkSurface at check
  obtain ⟨perm,each⟩ := Bool.and_eq_true_iff.mp check
  have hperm := of_decide_eq_true perm
  have leg := of_decide_eq_true each
  have same : flux p (closedChain (oriented w)) = flux p ((closedChain (oriented w)).map swapEdge) :=
    (hperm.map (fun e : Edge => cross (p e.1) (p e.2))).sum_eq
  rw [flux_swap] at same
  unfold closedChain at same
  rw [flux_append,flux_swap] at same
  have surface_flux : flux p (surface (oriented w)) =
      ∑ i : Fin 39, twice (p (oriented w i).1) (p (oriented w i).2.1) (p (oriented w i).2.2) := by
    simp only [surface, flux_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply, flux_triangle]
  have each_face (i : Fin 39) :
      twice (p (oriented w i).1) (p (oriented w i).2.1) (p (oriented w i).2.2) ≤
        2*(ownerFaceArea : ℝ)*r^2 := by
    apply triangle_budget (p (46+i.val))
    · exact actual _ (leg i).1
    · exact actual _ (leg i).2.1
    · exact actual _ (leg i).2.2
  have total := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => each_face i)
  rw [← surface_flux] at total
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  rw [boundary_flux]
  norm_num only [Nat.cast_ofNat] at total
  linarith only [same,total]

theorem owner_from_original_rods {p : Nat → Point} {r : ℝ} {pack : Packet} {c : PaidWord}
    (hp : pack ∈ switchPackets.toList) (hc : c ∈ pack.cases)
    (actual : ∀ e ∈ rods faces c.word, length (vsub (p e.1) (p e.2)) ≤ r) :
    cycleArea p 17 ≤ 39*(ownerFaceArea : ℝ)*r^2 :=
  owner_from_surface (List.all_eq_true.mp (List.all_eq_true.mp switch_surfaces_checked pack hp) c hc) actual

/-- Both switch groups from the 151 physical rods, the 17 actual ordered
unit-circle gaps and the two-deep norm bound on the same 85-point assignment. -/
theorem physical_switch_contradiction {p : Nat → Point} {g : Fin 17 → ℝ}
    {r : ℝ} {pack : Packet} {c : PaidWord}
    (hp : pack ∈ switchPackets.toList) (hc : c ∈ pack.cases) (hr : 0 ≤ r)
    (hu : r ≤ (upperBound : ℝ))
    (actual : ∀ e ∈ rods faces c.word, length (vsub (p e.1) (p e.2)) ≤ r)
    (gaps : PhysicalGaps p g) (deep : sqNorm (p 44)+sqNorm (p 45) ≤ (deepUnitBudget : ℝ)) : False := by
  have howner := owner_from_original_rods hp hc actual
  have hsq := pow_le_pow_left₀ hr hu 2
  have hconst : (0 : ℝ) ≤ 39*(ownerFaceArea : ℝ) := by norm_num [ownerFaceArea]
  exact ordered_switch_contradiction hp hc hr hu actual gaps (howner.trans (mul_le_mul_of_nonneg_left hsq hconst)) deep

/-- Return to the source's comparison disk of radius 3609/800. The two
radial inequalities refer to the same deep nodes 44 and 45, with either
ordering allowed. -/
theorem physical_switch_of_deep_radii {p : Nat → Point} {g : Fin 17 → ℝ}
    {r : ℝ} {pack : Packet} {c : PaidWord}
    (hp : pack ∈ switchPackets.toList) (hc : c ∈ pack.cases) (hr : 0 ≤ r)
    (hu : r ≤ (upperBound : ℝ))
    (actual : ∀ e ∈ rods faces c.word, length (vsub (p e.1) (p e.2)) ≤ r)
    (gaps : PhysicalGaps p g)
    (far : (3609/800 : ℝ)*max (length (p 44)) (length (p 45)) ≤ 3609/800-3)
    (total : (3609/800 : ℝ)*(length (p 44)+length (p 45)) ≤ 2) : False := by
  apply physical_switch_contradiction hp hc hr hu actual gaps
  have on_pair (x y : Point) (order : length x ≤ length y)
      (hfar : (3609/800 : ℝ)*length y ≤ 3609/800-3)
      (htotal : (3609/800 : ℝ)*(length x+length y) ≤ 2) :
      sqNorm x+sqNorm y ≤ (deepUnitBudget : ℝ) := by
    have h := deep_square_budget
      (show (0 : ℝ) ≤ 3609/800*length x by exact mul_nonneg (by norm_num) (length_nonneg x))
      (mul_le_mul_of_nonneg_left order (show (0 : ℝ) ≤ 3609/800 by norm_num)) hfar
      (by linarith only [htotal])
    rw [← length_sq,← length_sq]
    norm_num [deepUnitBudget] at h ⊢; nlinarith only [h]
  rcases le_total (length (p 44)) (length (p 45)) with h | h
  · rw [max_eq_right h] at far
    exact on_pair _ _ h far total
  · rw [max_eq_left h] at far
    rw [add_comm (length (p 44))] at total
    rw [add_comm]
    exact on_pair _ _ h far total

end DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix
