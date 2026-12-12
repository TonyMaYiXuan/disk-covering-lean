module

public import DiskCovering.N29.Lower.B17.OutlierExit
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive

@[expose] public section

/-! Reprice an existing retained form at midpoints of actual paired sites.
Each difference is half a sum of two actual path displacements. The first
34 test coordinates remain exactly the original anchors and owner centers. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.MidpointTransport
open Geometry.Radial (length_vsmul_nonneg)
open Geometry.Basic (length length_vsub_triangle vsmul vsub)
open DiskCovering.N29.Lower.B17.B17Unit22.SparseFull DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix DiskCovering.N29.Lower.B17.B17Unit22.SparsePaths DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi

structure Match where
  swap : Bool
  first : Nat
  last : Nat
deriving Inhabited

structure Record where
  index : Nat
  key : Nat
  moves : List (Nat × (Nat × Nat))
  costs : List (Nat × Match)
deriving Inhabited

def points (q : Record) (i : Nat) := if i<34 then (i,i) else (q.moves.lookup i).getD (i,i)
def pairFor (q : Record) (e : Price) := (q.costs.lookup (85*e.start+e.stop)).getD ⟨false,e.cost,e.cost⟩
def billed (q : Record) (e : Price) : Price := {e with cost := (pairFor q e).first+(pairFor q e).last}

def walks (G : Adjacency) (q : Record) (e : Price) := let s := points q e.start
  let v := points q e.stop
  let paid := pairFor q e
  let t := if paid.swap then v.swap else v
  walk G t.1 paid.first s.1 && walk G t.2 paid.last s.2

def check (w : List Int) (q : Record) : Bool :=
  let row := sourceRows[q.key]!
  let es := sparsePrices row
  let G := adjacency (rods faces w)
  decide (q.key<sourceRows.size ∧ row.key∉retired ∧ validFaces w=true ∧ checkSurface w=true ∧
    ((pathCharge (es.map (billed q)):ℚ)/4+(row.ownerPrice:ℚ)*39*ownerFaceArea)*upperBound^2+
    (row.diagonal.sum:ℚ)<(row.scale:ℚ)*areaFloor ∧ (∀ e∈es,walks G q e=true))

private noncomputable def middle (x y : Point) : Point := ((x.1+y.1)/2,(x.2+y.2)/2)
private theorem refl_middle (v : Point) : middle v v=v := by ext <;> simp [middle]
private theorem swap_middle (v z : Point) : middle z v=middle v z := by ext <;> simp [middle,add_comm]

private theorem lipschitz (a b c d : Point) :
    length (vsub (middle a b) (middle c d)) ≤ (length (vsub a c)+length (vsub b d))/2 := by
  have h := length_vsub_triangle (middle a b) (middle c b) (middle c d)
  have left : vsub (middle a b) (middle c b)=vsmul (1/2) (vsub a c) := by ext <;> dsimp [middle,vsub,vsmul] <;> ring
  have right : vsub (middle c b) (middle c d)=vsmul (1/2) (vsub b d) := by ext <;> dsimp [middle,vsub,vsmul] <;> ring
  rw [left,right,length_vsmul_nonneg _ _ (by norm_num),length_vsmul_nonneg _ _ (by norm_num)] at h
  linarith only [h]

private noncomputable def test (q : Record) (p : Nat→Point) (i : Nat) := middle (p (points q i).1) (p (points q i).2)

private theorem same (q : Record) (p : Nat→Point) {i : Nat} (lt : i<34) : test q p i=p i := by
  simp [test,points,lt,refl_middle]

private theorem area (q : Record) (p : Nat→Point) (s : Nat) (low : s≤17) :
    cycleArea (test q p) s=cycleArea p s := by
  unfold cycleArea
  have eq : (fun i : Fin 17 => test q p (s+i.val))=fun i : Fin 17 => p (s+i.val) := by
    funext i; apply same; omega
  rw [eq]

theorem exclude {n : Nat} {d : Fin n → Point} {rho : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {q : Record}
    (freq : Recurs d mark rho K) (cover : covers n d rho) (cap : rho ≤ (Root.cap : ℝ))
    (cert : check w q=true) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) : False := by
  let row := sourceRows[q.key]!
  obtain ⟨ix,keep,vf,vs,budget,path⟩ := of_decide_eq_true cert
  have mem : row∈sourceRows.toList := by
    dsimp [row];rw [getElem!_pos sourceRows q.key ix];exact Array.getElem_mem_toList ix
  have accepted : DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix.check row=true := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp matrix_rows row mem) with removed | yes
    · exact (keep (List.contains_iff_mem.mp removed)).elim
    · exact yes
  obtain ⟨p,g,h,actual,_,_⟩ := realize_original_word freq cover vf H real
  have form := physical_lower accepted (test q p) (fun i => by rw [same q p (by omega)];exact h.unit_length i)
  have weightedSame : weighted ((sparsePrices row).map (billed q))=weighted (sparsePrices row) := by
    simp [weighted,billed,List.map_map,Function.comp_def]
  rw [area q p 0 (by decide),area q p 17 (by decide),←energy_eq_of_weighted _ weightedSame] at form
  have charged : energy (test q p) ((sparsePrices row).map (billed q))≤
      (pathCharge ((sparsePrices row).map (billed q)):ℝ)*(rho/2)^2 := by
    apply priced_energy_bound (by linarith [cover.1])
    intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    let a := points q v.start
    let b := points q v.stop
    let m := pairFor q v
    let z := if m.swap then b.swap else b
    obtain ⟨w₁,w₂⟩ := Bool.and_eq_true_iff.mp (path v hv)
    have n₁ := walk_sound cover.1 (adjacency_sound actual) w₁
    have n₂ := walk_sound cover.1 (adjacency_sound actual) w₂
    change length (vsub (p a.1) (p z.1)) ≤ (m.first:ℝ)*rho at n₁
    change length (vsub (p a.2) (p z.2)) ≤ (m.last:ℝ)*rho at n₂
    have eq : middle (p z.1) (p z.2)=middle (p b.1) (p b.2) := by
      cases e : m.swap <;> simp [z,e,swap_middle]
    have lift := lipschitz (p a.1) (p a.2) (p z.1) (p z.2)
    rw [eq] at lift
    change length (vsub (middle (p a.1) (p a.2)) (middle (p b.1) (p b.2)))≤((m.first+m.last:Nat):ℝ)*(rho/2)
    push_cast
    linarith only [lift,n₁,n₂]
  have strict : ((pathCharge ((sparsePrices row).map (billed q)):ℝ)/4+(row.ownerPrice:ℝ)*39*(ownerFaceArea:ℝ))*
      (upperBound:ℝ)^2+(row.diagonal.sum:ℝ)<(row.scale:ℝ)*(areaFloor:ℝ) := by
    have castBudget := Rat.cast_lt (K:=ℝ).mpr budget
    push_cast at castBudget
    norm_num at castBudget
    simpa only [Function.comp_def,Rat.cast_intCast,←Int.cast_list_sum] using castBudget
  have non : (0:ℝ)≤(pathCharge ((sparsePrices row).map (billed q)):ℝ)/4+(row.ownerPrice:ℝ)*39*(ownerFaceArea:ℝ) := by
    have : (0:ℝ)≤(ownerFaceArea:ℝ) := by norm_num [ownerFaceArea]
    positivity
  have scale := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cover.1 cap 2) non
  have own := mul_le_mul_of_nonneg_left (owner_from_surface vs actual) (show (0:ℝ)≤row.ownerPrice by positivity)
  have lower := mul_le_mul_of_nonneg_left (area_from_physical_gaps h) (show (0:ℝ)≤row.scale by positivity)
  norm_num [Root.cap,upperBound] at strict scale
  simp only [←Int.cast_list_sum] at strict
  nlinarith only [form,charged,strict,scale,own,lower]

end DiskCovering.N29.Lower.B17.B17Unit22.MidpointTransport
