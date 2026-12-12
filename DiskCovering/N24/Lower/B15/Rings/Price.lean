module

public import DiskCovering.N24.Lower.B14.LeafRounding
public import DiskCovering.N24.Lower.B15.Circle.CoreCatalogue
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14
open scoped BigOperators

/-- The first eight price digits belong to the shell; the ninth to the unique
deep center. Owner angles have price zero (slot 4 in the frozen grid). -/
def slot (code j : ℕ) := if j < 9 then code/16^j%16 else 4
def rateId (code : ℕ) := code/16^9
def tDigit (profile j : ℕ) := profile/6561/5^j%5
def earDigit (profile j : ℕ) := profile%6561/3^j%3
def ringSide (a b : ℕ) := decide (a<8 ∧ b<8 ∧ ((a+1)%8=b ∨ (b+1)%8=a))

structure Charge where
  paired : Bool
  a : ℕ
  b : ℕ
  c : ℕ

def charge (a b c : ℕ) : Charge :=
  if ringSide a b then ⟨true,a,b,c⟩
  else if ringSide a c then ⟨true,a,c,b⟩
  else if ringSide b c then ⟨true,b,c,a⟩
  else ⟨false,a,b,c⟩

def centralCharge (core : Fin 39) (j : Fin 8) : Charge :=
  let mask := (Circle.CoreCatalogue.masks.getD (8*core.val+j.val) 0).toNat
  match (List.range 9).filter (fun n => mask.testBit n) with
  | [a,b,c] => charge a b c
  | _ => ⟨false,9,9,9⟩

def charges (core : Fin 39) : List Charge :=
  let ts := (List.finRange 8).map (centralCharge core)
  ts ++ (List.range 8).filterMap fun j =>
    let a:=min j ((j+1)%8)
    let b:=max j ((j+1)%8)
    if ts.any (fun q=>q.paired && q.a==a && q.b==b) then none else some ⟨false,a,b,9⟩

def faceValue (code : ℕ) (q : Charge) : ℤ :=
  let f:=if q.paired then B14.Leaf.actual.shared else B14.Leaf.actual.triangle
  f (slot code q.a) (slot code q.b) (slot code q.c)

def facePrice (core : Fin 39) (code : ℕ) := ((charges core).map (faceValue code)).sum
def starPrice (code : ℕ) := ∑ i : Fin 9, B14.Leaf.actual.unary (slot code i.val)

def wedgePrice (code profile : ℕ) : ℤ :=
  ((List.range 8).map fun j =>
    let o:=B14.Leaf.actual.intercept (rateId code) (slot code j)
    let e:=B14.Leaf.actual.cut (rateId code) (slot code j)
    (tDigit profile j : ℤ)*o+(earDigit profile j : ℤ)*(e-o)).sum

def validCode (code : ℕ) :=
  decide (rateId code<6) && (List.range 9).all (fun j=>decide (slot code j < if j=8 then 14 else 11))

def strict (core : Fin 39) (profile code : ℕ) : Prop :=
  facePrice core code + B14.Leaf.actual.circle (rateId code) + starPrice code < wedgePrice code profile

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

def slope (code : ℕ) : ℝ := (10+(rateId code:ℝ))/2
def weight (code j : ℕ) : ℝ := B14.SharedPacket.price (slot code j)

/-- The same nine physical interior stars occur wherever the fixed cut is
used. Their total contributes exactly nine full turns with their own prices. -/
theorem price_excludes {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (core : Fin 39) (profile code : ℕ) (valid : validCode code=true)
    (negative : strict core profile code) (site : Fin 9 → Fin D.m)
    (inside : ∀ i,site i∈interiorSites D.center) (inner outer : ℝ)
    (faces : inner*scale ≤ (facePrice core code:ℝ))
    (wedges : (wedgePrice code profile:ℝ)+slope code*((2*Real.pi)*scale)≤outer*scale)
    (balance : outer + ∑ i : Fin 9,weight code i.val *
      ∑ f : IncidentFace D.center (site i),faceAngle f ≤ inner) : False := by
  obtain ⟨rid,slots⟩ := Bool.and_eq_true_iff.mp valid
  have rid' : rateId code<6 := of_decide_eq_true rid
  have un (i : Fin 9) :
      -(weight code i.val*(2*Real.pi))*scale ≤ (B14.Leaf.actual.unary (slot code i.val):ℝ) := by
    have s := of_decide_eq_true (List.all_eq_true.mp slots i.val (List.mem_range.mpr i.isLt))
    have small : slot code i.val<14 := by split at s <;> omega
    let j : Fin 14 := ⟨_,small⟩
    have lattice := B14.LeafRounding.rounding.2 j
    change B14.LeafRounding.negTurnUpper (B14.SharedPacket.price (slot code i.val)) ≤
      (B14.Leaf.actual.unary (slot code i.val):ℚ)/10^12 at lattice
    have a := (B14.LeafRounding.negTurn_le (B14.SharedPacket.price (slot code i.val))).trans
      (show (B14.LeafRounding.negTurnUpper (B14.SharedPacket.price (slot code i.val)):ℝ) ≤
          (B14.Leaf.actual.unary (slot code i.val):ℝ)/10^12 by exact_mod_cast lattice)
    unfold weight scale
    linarith only [a]
  have circle : -(slope code*(2*Real.pi))*scale ≤ (B14.Leaf.actual.circle (rateId code):ℝ) := by
    let c : Fin 6 := ⟨_,rid'⟩
    have a := (B14.LeafRounding.negTurn_le (B14.LeafRounding.rate c)).trans
      (show (B14.LeafRounding.negTurnUpper (B14.LeafRounding.rate c):ℝ)≤
        (B14.Leaf.actual.circle (rateId code):ℝ)/10^12 by exact_mod_cast B14.LeafRounding.rounding.1 c)
    have eq : (B14.LeafRounding.rate c:ℝ)=slope code := by simp [B14.LeafRounding.rate,slope,c]
    rw [eq] at a
    unfold scale
    linarith only [a]
  have full (i : Fin 9) := angle_sum_eq_two_pi D.normalizedCover
    (mem_interiorSites.mp (inside i))
  simp only [full] at balance
  have u := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => un i)
  have bill : ∑ i : Fin 9,(B14.Leaf.actual.unary (slot code i.val):ℝ)=(starPrice code:ℝ) := by
    simp [starPrice]
  rw [bill,←Finset.sum_mul,Finset.sum_neg_distrib] at u
  have b := mul_le_mul_of_nonneg_right balance (show 0≤scale by norm_num [scale])
  have cost : (facePrice core code:ℝ)+(B14.Leaf.actual.circle (rateId code):ℝ)+(starPrice code:ℝ)<
      (wedgePrice code profile:ℝ) := by exact_mod_cast negative
  nlinarith only [b,u,circle,faces,wedges,cost]

end
end DiskCovering.N24.Lower.B15.Rings
