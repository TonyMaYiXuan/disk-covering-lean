module

public import DiskCovering.N29.Lower.B17.SparseSound
public import DiskCovering.N29.Lower.B17.SparseMatrixRows

@[expose] public section

/-! Reuse a retained original positive form at the same 34 anchor and owner
points. The remaining form variables are freely evaluated at specified
points of the actual graph. Every new cost is checked against that graph. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.Reprice
open DiskCovering.N29.Lower.B17.B17Unit22.SparseFull DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix DiskCovering.N29.Lower.B17.B17Unit22.SparsePaths DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi

structure Record where
  index : Nat
  provider : Nat
  moves : List (Nat × Nat)
  costs : List (Nat × Nat)
  deriving Inhabited, Repr

def target (r : Record) (i : Nat) : Nat :=
  if i<34 then i else (r.moves.lookup i).getD i

def changed (record : Record) (e : Price) : Price :=
  {e with cost := (record.costs.lookup (85*e.start+e.stop)).getD e.cost}

def repriced (r : Record) (row : SparseRow) : List Price := (sparsePrices row).map (changed r)

def strictBudget (r : Record) (row : SparseRow) : Prop :=
  ((pathCharge (repriced r row) : ℚ)+(row.ownerPrice : ℚ)*39*ownerFaceArea) * upperBound^2 +
    (row.diagonal.sum : ℚ) < (row.scale : ℚ)*areaFloor

instance (r : Record) (row : SparseRow) : Decidable (strictBudget r row) := inferInstanceAs (Decidable (_ < _))

def check (w : List Int) (r : Record) : Bool :=
  let row := sourceRows[r.provider]!
  let graph := adjacency (rods faces w)
  decide (r.provider < sourceRows.size ∧ row.key ∉ retired ∧ strictBudget r row) &&
  validFaces w && checkSurface w &&
    (repriced r row).all fun e => walk graph (target r e.stop) e.cost (target r e.start)

private theorem fixed_area (r : Record) (p : Nat → Point) (start : Nat) (hs : start ≤ 17) :
    cycleArea (fun j => p (target r j)) start = cycleArea p start := by
  unfold cycleArea
  have eq : (fun i : Fin 17 => p (target r (start+i.val))) = fun i : Fin 17 => p (start+i.val) := by
    funext i
    have lo : start+i.val<34 := by omega
    simp [target,lo]
  rw [eq]

private theorem same_weights (r : Record) (row : SparseRow) :
    weighted (repriced r row) = weighted (sparsePrices row) := by
  simp [weighted,repriced,changed,List.map_map,Function.comp_def]

theorem no_original_realization {n : Nat} {d : Fin n → Point} {rho : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {q : Record}
    (freq : Recurs d mark rho K) (cover : covers n d rho) (cap : rho ≤ (Root.cap : ℝ))
    (cert : check w q = true) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) : False := by
  let row := sourceRows[q.provider]!
  obtain ⟨part₁,paths⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨part₂,vSurf⟩ := Bool.and_eq_true_iff.mp part₁
  obtain ⟨pricing,vFaces⟩ := Bool.and_eq_true_iff.mp part₂
  obtain ⟨valid,keep,budget⟩ := of_decide_eq_true pricing
  have mem : row ∈ sourceRows.toList := by
    dsimp [row]
    rw [getElem!_pos sourceRows q.provider valid]
    exact Array.getElem_mem_toList valid
  have ok : DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix.check row = true := by
    have atRow := List.all_eq_true.mp matrix_rows row mem
    rcases Bool.or_eq_true_iff.mp atRow with removed | accepted
    · exact (keep (List.contains_iff_mem.mp removed)).elim
    · exact accepted
  obtain ⟨p,g,hg,es,_,_⟩ := realize_original_word freq cover vFaces H actualFaces
  let f := fun i => p (target q i)
  have form := physical_lower ok f (fun i => by
    have little : i.val < 34 := by omega
    simpa [f,target,little] using hg.unit_length i)
  change (row.scale : ℝ)*cycleArea (fun i => p (target q i)) 0 ≤
    energy f (sparsePrices row)+(row.ownerPrice:ℝ)*cycleArea (fun i => p (target q i)) 17
      +(row.diagonal.sum:ℝ) at form
  rw [fixed_area q p 0 (by decide),fixed_area q p 17 (by decide),
    ← energy_eq_of_weighted f (same_weights q row)] at form
  have charged : energy f (repriced q row) ≤ (pathCharge (repriced q row):ℝ)*rho^2 := by
    apply priced_energy_bound cover.1
    intro e he
    exact walk_sound cover.1 (adjacency_sound es) (List.all_eq_true.mp paths e he)
  have owner := owner_from_surface vSurf es
  have floor := area_from_physical_gaps hg
  have strict : ((pathCharge (repriced q row) : ℝ)+(row.ownerPrice:ℝ)*39*(ownerFaceArea:ℝ)) *
      (upperBound:ℝ)^2+(row.diagonal.sum:ℝ) < (row.scale:ℝ)*(areaFloor:ℝ) := by
    change strictBudget q row at budget
    unfold strictBudget at budget
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
      Rat.cast_intCast,Rat.cast_natCast] using (Rat.cast_lt (K := ℝ)).mpr budget
  have order := pow_le_pow_left₀ cover.1 (show rho ≤ (upperBound : ℝ) from cap) 2
  have oc : 0 ≤ (ownerFaceArea : ℝ) := by norm_num [ownerFaceArea]
  have pbound := mul_le_mul_of_nonneg_left order (show (0:ℝ) ≤
    (pathCharge (repriced q row):ℝ)+(row.ownerPrice:ℝ)*39*(ownerFaceArea:ℝ) from
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) oc))
  have o := mul_le_mul_of_nonneg_left owner (show (0:ℝ) ≤ row.ownerPrice by positivity)
  have a := mul_le_mul_of_nonneg_left floor (show (0:ℝ) ≤ row.scale by positivity)
  nlinarith only [form,charged,strict,pbound,o,a]

end DiskCovering.N29.Lower.B17.B17Unit22.Reprice
