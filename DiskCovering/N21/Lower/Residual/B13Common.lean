module

public import DiskCovering.N21.Lower.Residual.Certificate
meta import DiskCovering.N21.Lower.Residual.Certificate

@[expose] public section

/-! One Taylor certificate for the complete closed thirteen-owner deficit
simplex, shared by all B13 separators and true ears. Original public names
stay in B13SeparatorData; importing this file does not import either family
of network payloads. -/
namespace DiskCovering.N21.Lower.Residual.B13SeparatorData
open scoped BigOperators
def U : ℚ := 131423 / 500000
def cap : ℚ := 84661117 / 1000000000
def slack : ℚ := 13 * cap - 1
def pairTable : Array (Fin 13 × Fin 13) := #[(⟨0,by decide⟩,⟨1,by decide⟩), (⟨0,by decide⟩,⟨2,by decide⟩), (⟨0,by decide⟩,⟨3,by decide⟩), (⟨0,by decide⟩,⟨4,by decide⟩), (⟨0,by decide⟩,⟨5,by decide⟩), (⟨0,by decide⟩,⟨6,by decide⟩), (⟨0,by decide⟩,⟨7,by decide⟩), (⟨0,by decide⟩,⟨8,by decide⟩), (⟨0,by decide⟩,⟨9,by decide⟩), (⟨0,by decide⟩,⟨10,by decide⟩), (⟨0,by decide⟩,⟨11,by decide⟩), (⟨0,by decide⟩,⟨12,by decide⟩), (⟨1,by decide⟩,⟨2,by decide⟩), (⟨1,by decide⟩,⟨3,by decide⟩), (⟨1,by decide⟩,⟨4,by decide⟩), (⟨1,by decide⟩,⟨5,by decide⟩), (⟨1,by decide⟩,⟨6,by decide⟩), (⟨1,by decide⟩,⟨7,by decide⟩), (⟨1,by decide⟩,⟨8,by decide⟩), (⟨1,by decide⟩,⟨9,by decide⟩), (⟨1,by decide⟩,⟨10,by decide⟩), (⟨1,by decide⟩,⟨11,by decide⟩), (⟨1,by decide⟩,⟨12,by decide⟩), (⟨2,by decide⟩,⟨3,by decide⟩), (⟨2,by decide⟩,⟨4,by decide⟩), (⟨2,by decide⟩,⟨5,by decide⟩), (⟨2,by decide⟩,⟨6,by decide⟩), (⟨2,by decide⟩,⟨7,by decide⟩), (⟨2,by decide⟩,⟨8,by decide⟩), (⟨2,by decide⟩,⟨9,by decide⟩), (⟨2,by decide⟩,⟨10,by decide⟩), (⟨2,by decide⟩,⟨11,by decide⟩), (⟨2,by decide⟩,⟨12,by decide⟩), (⟨3,by decide⟩,⟨4,by decide⟩), (⟨3,by decide⟩,⟨5,by decide⟩), (⟨3,by decide⟩,⟨6,by decide⟩), (⟨3,by decide⟩,⟨7,by decide⟩), (⟨3,by decide⟩,⟨8,by decide⟩), (⟨3,by decide⟩,⟨9,by decide⟩), (⟨3,by decide⟩,⟨10,by decide⟩), (⟨3,by decide⟩,⟨11,by decide⟩), (⟨3,by decide⟩,⟨12,by decide⟩), (⟨4,by decide⟩,⟨5,by decide⟩), (⟨4,by decide⟩,⟨6,by decide⟩), (⟨4,by decide⟩,⟨7,by decide⟩), (⟨4,by decide⟩,⟨8,by decide⟩), (⟨4,by decide⟩,⟨9,by decide⟩), (⟨4,by decide⟩,⟨10,by decide⟩), (⟨4,by decide⟩,⟨11,by decide⟩), (⟨4,by decide⟩,⟨12,by decide⟩), (⟨5,by decide⟩,⟨6,by decide⟩), (⟨5,by decide⟩,⟨7,by decide⟩), (⟨5,by decide⟩,⟨8,by decide⟩), (⟨5,by decide⟩,⟨9,by decide⟩), (⟨5,by decide⟩,⟨10,by decide⟩), (⟨5,by decide⟩,⟨11,by decide⟩), (⟨5,by decide⟩,⟨12,by decide⟩), (⟨6,by decide⟩,⟨7,by decide⟩), (⟨6,by decide⟩,⟨8,by decide⟩), (⟨6,by decide⟩,⟨9,by decide⟩), (⟨6,by decide⟩,⟨10,by decide⟩), (⟨6,by decide⟩,⟨11,by decide⟩), (⟨6,by decide⟩,⟨12,by decide⟩), (⟨7,by decide⟩,⟨8,by decide⟩), (⟨7,by decide⟩,⟨9,by decide⟩), (⟨7,by decide⟩,⟨10,by decide⟩), (⟨7,by decide⟩,⟨11,by decide⟩), (⟨7,by decide⟩,⟨12,by decide⟩), (⟨8,by decide⟩,⟨9,by decide⟩), (⟨8,by decide⟩,⟨10,by decide⟩), (⟨8,by decide⟩,⟨11,by decide⟩), (⟨8,by decide⟩,⟨12,by decide⟩), (⟨9,by decide⟩,⟨10,by decide⟩), (⟨9,by decide⟩,⟨11,by decide⟩), (⟨9,by decide⟩,⟨12,by decide⟩), (⟨10,by decide⟩,⟨11,by decide⟩), (⟨10,by decide⟩,⟨12,by decide⟩), (⟨11,by decide⟩,⟨12,by decide⟩)]
def sinTable : Array Exact.Interval.Bounds := #[⟨(92944634408753709 / 200000000000000000), (232361586021884273 / 500000000000000000)⟩, ⟨(411491932946828197 / 500000000000000000), (164596773178731279 / 200000000000000000)⟩, ⟨(124088609262256749 / 125000000000000000), (992708874098053993 / 1000000000000000000)⟩, ⟨(935016242685414823 / 1000000000000000000), (116877030335676853 / 125000000000000000)⟩, ⟨(331561329120397601 / 500000000000000000), (663122658240795203 / 1000000000000000000)⟩, ⟨(239315664287557767 / 1000000000000000000), (29914458035944721 / 125000000000000000)⟩, ⟨(-29914458035944721 / 125000000000000000), (-239315664287557767 / 1000000000000000000)⟩, ⟨(-663122658240795203 / 1000000000000000000), (-331561329120397601 / 500000000000000000)⟩, ⟨(-116877030335676853 / 125000000000000000), (-935016242685414823 / 1000000000000000000)⟩, ⟨(-992708874098053993 / 1000000000000000000), (-124088609262256749 / 125000000000000000)⟩, ⟨(-164596773178731279 / 200000000000000000), (-411491932946828197 / 500000000000000000)⟩, ⟨(-232361586021884273 / 500000000000000000), (-92944634408753709 / 200000000000000000)⟩]
def cosTable : Array Exact.Interval.Bounds := #[⟨(177091205130641979 / 200000000000000000), (110682003206651237 / 125000000000000000)⟩, ⟨(284032373365577901 / 500000000000000000), (568064746731155803 / 1000000000000000000)⟩, ⟨(120536680255323053 / 1000000000000000000), (60268340127661527 / 500000000000000000)⟩, ⟨(-177302443521267813 / 500000000000000000), (-567367819268057 / 1600000000000000)⟩, ⟨(-748510748171101099 / 1000000000000000000), (-374255374085550549 / 500000000000000000)⟩, ⟨(-242735454356513007 / 250000000000000000), (-970941817426052027 / 1000000000000000000)⟩, ⟨(-242735454356513007 / 250000000000000000), (-970941817426052027 / 1000000000000000000)⟩, ⟨(-748510748171101099 / 1000000000000000000), (-374255374085550549 / 500000000000000000)⟩, ⟨(-177302443521267813 / 500000000000000000), (-567367819268057 / 1600000000000000)⟩, ⟨(120536680255323053 / 1000000000000000000), (60268340127661527 / 500000000000000000)⟩, ⟨(284032373365577901 / 500000000000000000), (568064746731155803 / 1000000000000000000)⟩, ⟨(177091205130641979 / 200000000000000000), (110682003206651237 / 125000000000000000)⟩]
def loCosTable : Array Exact.Interval.Bounds := #[⟨(248748231183296031 / 250000000000000000), (7959943397865473 / 8000000000000000)⟩, ⟨(908201791246797353 / 1000000000000000000), (454100895623398677 / 500000000000000000)⟩, ⟨(570427201680313833 / 1000000000000000000), (285213600840156917 / 500000000000000000)⟩, ⟨(18753466794718717 / 250000000000000000), (75013867178874869 / 1000000000000000000)⟩, ⟨(-11028242642806291 / 25000000000000000), (-441129705712251639 / 1000000000000000000)⟩, ⟨(-835366165904047917 / 1000000000000000000), (-208841541476011979 / 250000000000000000)⟩, ⟨(-499373723369229767 / 500000000000000000), (-998747446738459533 / 1000000000000000000)⟩, ⟨(-221530697765591411 / 250000000000000000), (-886122791062365643 / 1000000000000000000)⟩, ⟨(-528616256980310983 / 1000000000000000000), (-264308128490155491 / 500000000000000000)⟩, ⟨(-25025519590414769 / 1000000000000000000), (-1564094974400923 / 62500000000000000)⟩, ⟨(15171283507710629 / 31250000000000000), (485481072246740129 / 1000000000000000000)⟩, ⟨(861823958893792917 / 1000000000000000000), (430911979446896459 / 500000000000000000)⟩]
def hiCosTable : Array Exact.Interval.Bounds := #[⟨(861823958893792917 / 1000000000000000000), (430911979446896459 / 500000000000000000)⟩, ⟨(15171283507710629 / 31250000000000000), (485481072246740129 / 1000000000000000000)⟩, ⟨(-25025519590414769 / 1000000000000000000), (-1564094974400923 / 62500000000000000)⟩, ⟨(-528616256980310983 / 1000000000000000000), (-264308128490155491 / 500000000000000000)⟩, ⟨(-221530697765591411 / 250000000000000000), (-886122791062365643 / 1000000000000000000)⟩, ⟨(-499373723369229767 / 500000000000000000), (-998747446738459533 / 1000000000000000000)⟩, ⟨(-835366165904047917 / 1000000000000000000), (-208841541476011979 / 250000000000000000)⟩, ⟨(-11028242642806291 / 25000000000000000), (-441129705712251639 / 1000000000000000000)⟩, ⟨(18753466794718717 / 250000000000000000), (75013867178874869 / 1000000000000000000)⟩, ⟨(570427201680313833 / 1000000000000000000), (285213600840156917 / 500000000000000000)⟩, ⟨(908201791246797353 / 1000000000000000000), (454100895623398677 / 500000000000000000)⟩, ⟨(248748231183296031 / 250000000000000000), (7959943397865473 / 8000000000000000)⟩]
def curvatureTable : Array ℚ := #[(861823958893792917 / 1000000000000000000), (15171283507710629 / 31250000000000000), (-25025519590414769 / 1000000000000000000), (-528616256980310983 / 1000000000000000000), (-221530697765591411 / 250000000000000000), -1, -1, (-221530697765591411 / 250000000000000000), (-528616256980310983 / 1000000000000000000), (-25025519590414769 / 1000000000000000000), (15171283507710629 / 31250000000000000), (861823958893792917 / 1000000000000000000)]
def coefficientTable : Array (Array ℤ) := #[#[276314433010653847, -43899715739436683, -19821846572618487], #[1028513330012281688, 478505235240274864, 122443080702790047], #[2047984519341135243, 1422846004236825310, 787709987264196076], #[3052897054689761939, 2526894164247590041, 1789713160292490072], #[3767061932943392774, 3484086137240796870, 2847111127767651355], #[3996409697065874232, 4029530322386330775, 3663158668147943404], #[3663158668147943404, 4029530322386330775, 3996409697065874232], #[2847111127767651355, 3484086137240796870, 3767061932943392774], #[1789713160292490072, 2526894164247590041, 3052897054689761939], #[787709987264196076, 1422846004236825310, 2047984519341135243], #[122443080702790047, 478505235240274864, 1028513330012281688], #[-19821846572618487, -43899715739436683, 276314433010653847]]

def pairs (k : Fin 78) : Fin 13 × Fin 13 := pairTable.getD k.val (0,0)
def distance (k : Fin 78) : ℕ := (pairs k).2.val - (pairs k).1.val
def flag (k : Fin 78) (i : Fin 13) : ℕ :=
  if (pairs k).1.val ≤ i.val ∧ i.val < (pairs k).2.val then 1 else 0
def term (k : Fin 78) : DiskCovering.N21.Lower.Residual.AngleTaylor.Term 13 where
  lowerTurn := (distance k : ℚ) * cap - slack
  upperTurn := (distance k : ℚ) * cap
  reference := (distance k : ℚ) / 13
  sine := sinTable.getD (distance k - 1) ⟨0,0⟩
  cosine := cosTable.getD (distance k - 1) ⟨0,0⟩
  endpointLower := loCosTable.getD (distance k - 1) ⟨0,0⟩
  endpointUpper := hiCosTable.getD (distance k - 1) ⟨0,0⟩
  curvature := curvatureTable.getD (distance k - 1) 0
  phase := fun i => slack * ((distance k : ℚ) / 13 - (flag k i : ℚ))
  lower := fun i h =>
    ((coefficientTable.getD (distance k - 1) #[]).getD (flag k i + flag k h) 0 : ℚ)
      / 1000000000000000000
def anglesOf (conductance : Fin 78 → ℚ) : DiskCovering.N21.Lower.Residual.AngleEnergy.Data 13 13 78 where
  pairs := pairs
  weights := conductance
  terms := term
  base := fun i => (i.val : ℚ) / 13
  displacement := fun i h => slack *
    ((i.val : ℚ) / 13 - if h.val < i.val then 1 else 0)
  target := U ^ 2
  margin := 1 / 1000000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem common_shape_check : DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape (anglesOf (fun _ => 0)) = true := by
  native_decide

private theorem checkShape_with_weights {n a e : ℕ} (d : DiskCovering.N21.Lower.Residual.AngleEnergy.Data n a e)
    (w : Fin e → ℚ) :
    DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape { d with weights := w } = DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape d := by
  cases d
  rfl

theorem shape_check (conductance : Fin 78 → ℚ) :
    DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape (anglesOf conductance) = true := by
  have hdata : anglesOf conductance = { anglesOf (fun _ => 0) with weights := conductance } := rfl
  exact (congrArg DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape hdata).trans
    ((checkShape_with_weights (anglesOf (fun _ => 0)) _).trans common_shape_check)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairs_strict : ∀ k, (pairs k).1 < (pairs k).2 := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairs_complete : ∀ i j : Fin 13, i < j → ∃! k : Fin 78, pairs k = (i,j) := by
  change ∀ i j : Fin 13, i < j →
    ∃ k : Fin 78, pairs k = (i,j) ∧ ∀ l : Fin 78, pairs l = (i,j) → l = k
  native_decide

end DiskCovering.N21.Lower.Residual.B13SeparatorData
