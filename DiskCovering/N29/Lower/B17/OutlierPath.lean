module

public import DiskCovering.N29.Lower.B17.PentagonExit

@[expose] public section

/-! Price the two original switch matrices on an individual marked word.
The raw DD rod pair gives a uniform bound once either real deep site has
the exceptional small radius. All 85 coordinates keep their original label. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.OutlierPath
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul vsub)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.SparsePaths DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi

structure Receipt where
  index : Nat
  group : Nat
  costs : List (Nat × Nat)
deriving Inhabited

def repriced (r : Receipt) (pack : DiskCovering.N29.Lower.B17.B17Unit22.Packet) : List Price := pack.priced.map fun e =>
  {e with cost := (r.costs.lookup (85*e.start+e.stop)).getD e.cost}

def nearCap : ℚ := (5-3609/800)/(3609/800)
def deepCap : ℚ := nearCap^2+(nearCap+2*upperBound)^2

def fits (w : List Int) (q : Receipt) : Bool :=
  let pack := switchPackets[q.group]!
  let es := repriced q pack
  let G := adjacency (rods faces w)
  decide (q.group<switchPackets.size ∧ validFaces w=true ∧ checkSurface w=true ∧
    ((pathCharge es:ℚ)+(pack.multipliers.getD 1 0:ℚ)*39*ownerFaceArea)*upperBound^2+
    (pack.multipliers.getD 5 0:ℚ)*deepCap+(pack.multipliers.getD 0 0:ℚ)*(lowerArea-areaFloor)+
    (pack.diagonal.sum:ℚ)<0 ∧ walk G 45 2 44=true ∧
    ∀ e ∈ es, walk G e.stop e.cost e.start=true)

private theorem deep_bound {p : Nat→Point} {rho : ℝ} (cap : rho≤(upperBound:ℝ))
    (walk : length (vsub (p 44) (p 45))≤2*rho)
    (small : min (length (p 44)) (length (p 45))≤(nearCap:ℝ)) :
    sqNorm (p 44)+sqNorm (p 45)≤(deepCap:ℝ) := by
  let a := length (p 44)
  let b := length (p 45)
  have ab : a≤b+2*(upperBound:ℝ) := by
    have h := length_vsub_triangle (p 44) (p 45) (0,0)
    simp only [vsub,sub_zero] at h
    change length _≤length (vsub (p 44) (p 45))+length _ at h
    dsimp only [a,b]; linarith only [h,walk,cap]
  have ba : b≤a+2*(upperBound:ℝ) := by
    have h := length_vsub_triangle (p 45) (p 44) (0,0)
    have l : length (p 45)≤length (vsub (p 45) (p 44))+length (p 44) := by simpa [vsub] using h
    rw [length_vsub_swap] at l
    dsimp only [a,b]; linarith only [l,walk,cap]
  have sq (x y : ℝ) (hx : 0≤x) (h : x≤y) := (sq_le_sq₀ hx (hx.trans h)).mpr h
  change min a b≤_ at small
  rw [←length_sq,←length_sq]
  change a^2+b^2≤(deepCap:ℝ)
  simp only [deepCap,Rat.cast_add,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat]
  rcases le_total a b with le | le
  · rw [min_eq_left le] at small
    have hi := ba.trans (add_le_add_left small (2*(upperBound:ℝ)))
    exact add_le_add (sq a _ (length_nonneg _) small) (sq b _ (length_nonneg _) hi)
  · rw [min_eq_right le] at small
    have hi := ab.trans (add_le_add_left small (2*(upperBound:ℝ)))
    linarith only [sq b _ (length_nonneg _) small,sq a _ (length_nonneg _) hi]

theorem exclusion {n : Nat} {d : Fin n → Point} {rho : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {q : Receipt}
    (freq : Recurs d mark rho K) (cover : covers n d rho) (cap : rho ≤ (Root.cap : ℝ))
    (cert : fits w q=true) (out : DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.outlier d label) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) : False := by
  let pack := switchPackets[q.group]!
  obtain ⟨ix,vf,vs,strict,dd,walks⟩ := of_decide_eq_true cert
  have mem : pack∈switchPackets.toList := by
    dsimp [pack];rw [getElem!_pos switchPackets q.group ix];exact Array.getElem_mem_toList ix
  obtain ⟨p,g,h,rodsOK,left,right,_,_⟩ := realize_original_word_sites freq cover vf H real
  have mat := switch_nonneg pack mem p h.unit_length
  obtain ⟨c₂,c₁,c₃,c₄⟩ := centered_from_physical_gaps h
  have center := out.1
  change min (length (vsmul DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.Q (d (label (site 27))))) (length (vsmul DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.Q (d (label (site 28)))))≤DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.E at center
  rw [DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.similarity_length,DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.similarity_length,←mul_min_of_nonneg _ _ (by norm_num),←left,←right] at center
  have small : min (length (p 44)) (length (p 45))≤(nearCap:ℝ) := by
    have positive : (0:ℝ) < 3609/800 := by norm_num
    calc
      _ ≤ (391/800)/(3609/800:ℝ) := (le_div_iff₀ positive).2 (by
        rw [mul_comm]
        exact center)
      _ = (nearCap:ℝ) := by norm_num [nearCap]
  have dist := walk_sound cover.1 (adjacency_sound rodsOK) dd
  have deep := deep_bound cap (by simpa using dist) small
  have eqa : weighted (repriced q pack)=weighted pack.priced := by simp [weighted,repriced,List.map_map,Function.comp_def]
  have energyBound : energy p (repriced q pack)≤(pathCharge (repriced q pack):ℝ)*rho^2 := by
    apply priced_energy_bound cover.1
    intro e he
    exact walk_sound cover.1 (adjacency_sound rodsOK) (walks e he)
  rw [energy_eq_of_weighted p eqa] at energyBound
  have non (i : Nat) : (0:ℝ)≤pack.multipliers.getD i 0 := by positivity
  have owner := mul_le_mul_of_nonneg_left (owner_from_surface vs rodsOK) (non 1)
  have anchor := mul_le_mul_of_nonneg_left (sub_le_sub_left (area_from_physical_gaps h) (lowerArea:ℝ)) (non 0)
  have m2 := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ)≤pack.priceScale by positivity) c₂
  have m1 := mul_nonpos_of_nonneg_of_nonpos (non 2) c₁
  have m3 := mul_nonpos_of_nonneg_of_nonpos (non 3) c₃
  have m4 := mul_nonpos_of_nonneg_of_nonpos (non 4) c₄
  have m5 := mul_le_mul_of_nonneg_left deep (non 5)
  have positive : (0:ℝ)≤(pathCharge (repriced q pack):ℝ)+(pack.multipliers.getD 1 0:ℝ)*39*(ownerFaceArea:ℝ) := by
    have : (0:ℝ)≤(ownerFaceArea:ℝ) := by norm_num [ownerFaceArea]
    positivity
  have compare := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cover.1 cap 2) positive
  have bound : ((pathCharge (repriced q pack):ℝ)+(pack.multipliers.getD 1 0:ℝ)*39*(ownerFaceArea:ℝ))*(upperBound:ℝ)^2+
      (pack.multipliers.getD 5 0:ℝ)*(deepCap:ℝ)+(pack.multipliers.getD 0 0:ℝ)*((lowerArea:ℝ)-(areaFloor:ℝ))+
      (pack.diagonal.sum:ℝ)<0 := by
    have cast := (Rat.cast_lt.mpr strict : (↑(_ : ℚ) : ℝ) < ↑(_ : ℚ))
    simpa only [pack,Rat.cast_pow,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_zero,Rat.cast_ofNat] using cast
  change _ ≤ ((pathCharge (repriced q pack):ℝ)+(pack.multipliers.getD 1 0:ℝ)*39*(ownerFaceArea:ℝ))*(upperBound:ℝ)^2 at compare
  dsimp only [jointEnergy] at mat
  nlinarith only [mat,energyBound,owner,anchor,m1,m2,m3,m4,m5,bound,compare]

end DiskCovering.N29.Lower.B17.B17Unit22.OutlierPath
