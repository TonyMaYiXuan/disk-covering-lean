module

public import DiskCovering.N28.Lower.B17.OneEar.PathCertificate
public import DiskCovering.N28.Lower.B17.Sectors.PriceData
public import DiskCovering.N28.Lower.B17.Several.Physical
meta import DiskCovering.N28.Lower.B17.OneEar.PathCertificate
meta import DiskCovering.N28.Lower.B17.Sectors.PriceData
meta import DiskCovering.N28.Lower.B17.Several.Physical
import DiskCovering.N28.Lower.NativeKernel
meta import DiskCovering.N28.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Sectors.Price
open B16.OwnerCaps.Radial.Grid (read num Tangent upperA)
open B18.K8.EightShell.Price (edgeBox rounded cosine)
open DiskCovering.N28.Lower.B17.FourCut (Angle atAngle above sag halfLo sinLo)
open DiskCovering.N28.Lower.B17.OneEar (idx rise)
abbrev Span:=Fin 4
instance : NeZero DiskCovering.N28.Lower.B17.Sectors.PriceData.bins:=⟨by decide⟩
abbrev Bin:=Fin DiskCovering.N28.Lower.B17.Sectors.PriceData.bins
abbrev Band:=Fin 8192
def span (s : Span):Nat:=s.val+2
def slope (s : Span):ℚ:= ![39/5,43/5,23/2,18] s
def cap : ℚ:=456/1000
def classes:=read DiskCovering.N28.Lower.B17.Sectors.PriceData.coarsen
def radii:=read DiskCovering.N28.Lower.B17.Sectors.PriceData.radii
def positions:=read DiskCovering.N28.Lower.B17.Sectors.PriceData.positions
def widths:=read DiskCovering.N28.Lower.B17.Sectors.PriceData.ends
def masses:=read DiskCovering.N28.Lower.B17.Sectors.PriceData.masses
def jumpData:=read DiskCovering.N28.Lower.B17.Sectors.PriceData.jumps
def rootData:=read DiskCovering.N28.Lower.B17.Sectors.PriceData.roots
def paths:=read DiskCovering.N28.Lower.B17.Sectors.PriceData.paths
attribute [irreducible] classes radii positions widths masses jumpData rootData paths
def toBin (i : DiskCovering.N28.Lower.B17.OneEar.Cell):Bin:=Fin.ofNat _ ((classes[i.val]?.getD 0).toNat)
def low (i : Bin):=num radii (3*i.val)
def high (i : Bin):=num radii (3*i.val+1)
def foot (i : Bin):=num radii (3*i.val+2)
def width (i j : Bin):=foot i+foot j
def pos (i : Bin):=(positions[i.val]?.getD 0).toNat
def band (i j : Bin):Band:=Fin.ofNat _ (((pos i+pos j)/2)*8+(min (pos i) (pos j))*8/1024)
def window (k : Band):=num widths k.val
def mass (k : Band):=num masses k.val
def atBand (d : Array Int) (s : Span) (k : Band):=num d (s.val*8192+k.val)
def jump:=atBand jumpData
def root:=atBand rootData
def V (s : Span) (n e : Nat) (i : Bin):=num paths (((9*s.val+n)*3+e)*DiskCovering.N28.Lower.B17.Sectors.PriceData.bins+i.val)
def chord (k : Band) (a : Angle):=mass k*(halfLo a)^2
def diff (i j : Bin):=max (high i-low j) (high j-low i)
def gap (i j : Bin):=(diff i j)^2+2*high i*high j*(1-rounded (cosine (width i j)))
def tangent (i j : Bin):Tangent:=⟨min 149 ((50*gap i j+1/2).floor.toNat-1),by omega⟩

def direct (s : Span) (i j : Bin) : ℚ :=
  edgeBox (slope s) (low i) (low j) (high i) (high j) (width i j) (tangent i j)

def ordinaryValues : Array (Array (Array ℚ)) := Array.ofFn fun s : Span =>
  Array.ofFn fun i : Bin => Array.ofFn fun j : Bin => direct s i j

def ordinary (s : Span) (i j : Bin) : ℚ :=
  ((ordinaryValues[s.val]?.getD #[])[i.val]?.getD #[])[j.val]?.getD 0

theorem bins : ∀i:DiskCovering.N28.Lower.B17.OneEar.Cell,let b:=toBin i
    0<low b ∧ low b≤DiskCovering.N28.Lower.B17.OneEar.r i ∧ DiskCovering.N28.Lower.B17.OneEar.R i≤high b ∧
      DiskCovering.N28.Lower.B17.OneEar.S i≤foot b ∧ foot b≤228/1000:=by native_decide

theorem endpoints : ∀i j:Bin,0≤mass (band i j) ∧ mass (band i j)≤low i*low j ∧
    0<window (band i j) ∧ width i j≤window (band i j):=by native_decide
theorem slope_pos : ∀s:Span,0<slope s:=by decide +kernel
private theorem ordinary_eq (s : Span) (i j : Bin) :
    ordinary s i j = direct s i j := by
  simp [ordinary, ordinaryValues, s.isLt, i.isLt, j.isLt]

theorem symmetric (s : Span) : ∀i j:Bin, ordinary s i j=ordinary s j i := by
  intro i j
  rw [ordinary_eq, ordinary_eq]
  have w : width i j=width j i := add_comm _ _
  have d : diff i j=diff j i := max_comm _ _
  have g : gap i j=gap j i := by unfold gap; rw [w,d]; ring
  have tg : tangent i j=tangent j i := Fin.ext (by simp only [tangent,g])
  unfold direct edgeBox
  rw [w,tg,max_comm (high i-low j),mul_comm (low i) (low j)]
  ring_nf

theorem band_comm (i j : Bin):band i j=band j i:=by simp only [band,add_comm (pos i),min_comm (pos i)]
theorem ordinary_bound (s : Span) : ∀i j:Bin,ordinary s i j≤edgeBox (slope s) (low i) (low j)
    (high i) (high j) (width i j) (tangent i j):=by
  intro i j
  exact le_of_eq (ordinary_eq s i j)

def Fees (s : Span) (k : Band) (a : Angle) : Prop :=
  window k=0 ∨
   ((window k+(span s-1:Nat)*cap<atAngle a ∨ 4<chord k a ∨
      root s k≤mass k*sinLo a/2-slope s*above a-sag (idx (chord k a))) ∧
    (window k+cap<atAngle a ∨ 1<chord k a ∨
      jump s k≤mass k*sinLo a/2-slope s*above a+rise (idx (4*chord k a))))
instance (s : Span) (k : Band) (a : Angle) : Decidable (Fees s k a):=by unfold Fees;infer_instance
private def feeAt (f k m u v p : ℚ) (a : Angle) : Bool :=
  let q := m*(halfLo a)^2
  let angle := atAngle a
  let price := m*sinLo a/2-p*above a
  (if f<angle then true else if 4<q then true else decide (u≤price-sag (idx q))) &&
  (if k<angle then true else if 1<q then true else decide (v≤price+rise (idx (4*q))))

private theorem fee_at_eq (s : Span) (k : Band) (a : Angle) (ne : window k ≠ 0) :
    feeAt (window k+(span s-1:Nat)*cap) (window k+cap) (mass k) (root s k) (jump s k)
      (slope s) a = true ↔ Fees s k a := by
  simp only [Fees, ne, false_or, feeAt, Bool.and_eq_true_iff, chord]
  apply and_congr
  · by_cases h : window k+(span s-1:Nat)*cap<atAngle a
    · simp [h]
    · by_cases d : 4<mass k*(halfLo a)^2 <;> simp [h,d]
  · by_cases h : window k+cap<atAngle a
    · simp [h]
    · by_cases d : 1<mass k*(halfLo a)^2 <;> simp [h,d]

private def feesBand (s : Span) (k : Band) : Bool :=
  if window k=0 then true else
    (List.finRange _).all (feeAt (window k+(span s-1:Nat)*cap) (window k+cap)
      (mass k) (root s k) (jump s k) (slope s))

private theorem allFeeBands : ∀ (s : Span) (k : Band), feesBand s k = true := by native_decide

theorem fees (s : Span) (k : Band) (a : Angle) : Fees s k a := by
  by_cases z : window k=0
  · exact Or.inl z
  · have good := allFeeBands s k
    rw [feesBand, ite_eq_right z] at good
    exact (fee_at_eq s k a z).mp (List.all_eq_true.mp good a (List.mem_finRange a))

theorem base : ∀(s : Span) (i : Bin),V s 0 0 i=0:=by native_decide
private theorem allLtGo_iff (n : Nat) (p : Nat → Bool) (i : Nat) :
    Lower.NativeKernel.allLtGo n p i = true ↔ ∀ k, i ≤ k → k < n → p k = true := by
  unfold Lower.NativeKernel.allLtGo
  split
  · rename_i hlt
    by_cases hp : p i = true
    · rw [ite_eq_left hp, allLtGo_iff n p (i + 1)]
      constructor
      · intro h k hle hkl
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt'
        · exact hp
        · exact h k hlt' hkl
      · intro h k hle hkl
        exact h k (Nat.le_of_lt hle) hkl
    · rw [ite_eq_right hp]
      constructor
      · intro h; cases h
      · intro h; exact False.elim (hp (h i (Nat.le_refl i) hlt))
  · rename_i hge
    constructor
    · intro _ k hle hkl; omega
    · intro _; rfl
termination_by n - i

private theorem allLt_eq (n : Nat) (p : Nat → Bool) :
    Lower.NativeKernel.allLt n p = (List.finRange n).all (fun i : Fin n => p i.val) := by
  rw [Bool.eq_iff_iff, Lower.NativeKernel.allLt, allLtGo_iff, List.all_eq_true]
  constructor
  · intro h i _; exact h i.val (Nat.zero_le _) i.isLt
  · intro h k _ hk; exact h ⟨k, hk⟩ (List.mem_finRange _)

private theorem all_congr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem x ha))]

private def Vnum (table : Array Int) (s : Span) (n e : Nat) (i : Bin) : ℤ :=
  (table[(((9*s.val+n)*3+e)*DiskCovering.N28.Lower.B17.Sectors.PriceData.bins+i.val)]?).getD 0

private def ordNums (prices : Array (Array (Array ℚ))) : Array Int :=
  Array.ofFn fun idx : Fin (4 * DiskCovering.N28.Lower.B17.Sectors.PriceData.bins * DiskCovering.N28.Lower.B17.Sectors.PriceData.bins) =>
    let b := DiskCovering.N28.Lower.B17.Sectors.PriceData.bins
    let s := idx.val / (b * b)
    let rem := idx.val % (b * b)
    let i := rem / b
    let j := rem % b
    (((prices[s]?.getD #[])[i]?.getD #[])[j]?.getD 0).num

private def ordDens (prices : Array (Array (Array ℚ))) : Array Nat :=
  Array.ofFn fun idx : Fin (4 * DiskCovering.N28.Lower.B17.Sectors.PriceData.bins * DiskCovering.N28.Lower.B17.Sectors.PriceData.bins) =>
    let b := DiskCovering.N28.Lower.B17.Sectors.PriceData.bins
    let s := idx.val / (b * b)
    let rem := idx.val % (b * b)
    let i := rem / b
    let j := rem % b
    (((prices[s]?.getD #[])[i]?.getD #[])[j]?.getD 0).den

private theorem ordIndex_parts (s : Span) (i j : Bin) :
    let b := DiskCovering.N28.Lower.B17.Sectors.PriceData.bins
    let idx := (s.val * b + i.val) * b + j.val
    idx < 4 * b * b ∧ idx / (b * b) = s.val ∧ (idx % (b * b)) / b = i.val ∧ (idx % (b * b)) % b = j.val := by
  intro b idx
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hrem : i.val * b + j.val < b * b :=
    calc i.val * b + j.val < i.val * b + b := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * b := by ring
      _ ≤ b * b := Nat.mul_le_mul_right b i.isLt
  have hlt : idx < 4 * b * b :=
    calc idx = s.val * (b * b) + (i.val * b + j.val) := by dsimp [idx]; ring
      _ < s.val * (b * b) + b * b := Nat.add_lt_add_left hrem _
      _ = (s.val + 1) * (b * b) := by ring
      _ ≤ 4 * (b * b) := Nat.mul_le_mul_right (b * b) s.isLt
      _ = 4 * b * b := by ring
  have hdec : idx = (i.val * b + j.val) + (b * b) * s.val := by dsimp [idx]; ring
  have hrem_div : (i.val * b + j.val) / b = i.val := by
    rw [show i.val * b + j.val = j.val + b * i.val by ring,
      Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hrem_mod : (i.val * b + j.val) % b = j.val := by
    rw [show i.val * b + j.val = j.val + b * i.val by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  refine ⟨hlt, ?_, ?_, ?_⟩
  · rw [hdec, Nat.add_mul_div_left _ _ (Nat.mul_pos hb hb), Nat.div_eq_of_lt hrem, Nat.zero_add]
  · rw [hdec, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem, hrem_div]
  · rw [hdec, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem, hrem_mod]

private theorem ordNums_getD (prices : Array (Array (Array ℚ))) (s : Span) (i j : Bin) :
    (ordNums prices).getD ((s.val * DiskCovering.N28.Lower.B17.Sectors.PriceData.bins + i.val) * DiskCovering.N28.Lower.B17.Sectors.PriceData.bins + j.val) 0 =
      (((prices[s.val]?.getD #[])[i.val]?.getD #[])[j.val]?.getD 0).num := by
  obtain ⟨hlt, hs, hi, hj⟩ := ordIndex_parts s i j
  rw [ordNums, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hlt, Option.getD_some]
  dsimp only
  rw [hs, hi, hj]

private theorem ordDens_getD (prices : Array (Array (Array ℚ))) (s : Span) (i j : Bin) :
    (ordDens prices).getD ((s.val * DiskCovering.N28.Lower.B17.Sectors.PriceData.bins + i.val) * DiskCovering.N28.Lower.B17.Sectors.PriceData.bins + j.val) 1 =
      (((prices[s.val]?.getD #[])[i.val]?.getD #[])[j.val]?.getD 0).den := by
  obtain ⟨hlt, hs, hi, hj⟩ := ordIndex_parts s i j
  rw [ordDens, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hlt, Option.getD_some]
  dsimp only
  rw [hs, hi, hj]

@[noinline] private def checkOrdinary (prices : Array (Array (Array ℚ))) (table : Array Int) : Bool :=
  (List.finRange 4).all fun s => (List.finRange DiskCovering.N28.Lower.B17.Sectors.PriceData.bins).all fun i =>
    (List.finRange DiskCovering.N28.Lower.B17.Sectors.PriceData.bins).all fun j =>
      let w := ((prices[s.val]?.getD #[])[i.val]?.getD #[])[j.val]?.getD 0
      (List.finRange 8).all fun n => (List.finRange 3).all fun e =>
        if e.val≤n.val then
          OneEar.PathCertificate.stepCheck (Vnum table s (n.val+1) e.val i) (Vnum table s n.val e.val j) w
        else true

private theorem checkPriceGridOrdinary_eq (prices : Array (Array (Array ℚ))) (table : Array Int) :
    Lower.NativeKernel.checkPriceGridOrdinary DiskCovering.N28.Lower.B17.Sectors.PriceData.bins (ordNums prices) (ordDens prices) table =
      checkOrdinary prices table := by
  unfold Lower.NativeKernel.checkPriceGridOrdinary checkOrdinary
  simp only [allLt_eq]
  apply all_congr; intro s _
  apply all_congr; intro i _
  apply all_congr; intro j _
  rw [ordNums_getD, ordDens_getD]
  apply all_congr; intro n _
  apply all_congr; intro e _
  by_cases h : e.val ≤ n.val
  · rw [ite_eq_left h, ite_eq_left h]
    unfold Vnum OneEar.PathCertificate.stepCheck
    simp only [Array.getD_eq_getD_getElem?]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

private theorem ordinaryFastPassed :
    Lower.NativeKernel.checkPriceGridOrdinary DiskCovering.N28.Lower.B17.Sectors.PriceData.bins (ordNums ordinaryValues)
      (ordDens ordinaryValues) paths = true := by native_decide

private theorem ordinaryPassed : checkOrdinary ordinaryValues paths = true :=
  (checkPriceGridOrdinary_eq ordinaryValues paths).symm.trans ordinaryFastPassed

theorem step (s : Span) (n : Fin 8) (e : Fin 3) : e.val≤n.val → ∀ i j : Bin,
    V s (n.val+1) e.val i≤ordinary s i j+V s n.val e.val j:=by
  intro h i j
  have a := List.all_eq_true.mp ordinaryPassed s (List.mem_finRange s)
  have b := List.all_eq_true.mp a i (List.mem_finRange i)
  have c := List.all_eq_true.mp b j (List.mem_finRange j)
  have d := List.all_eq_true.mp c n (List.mem_finRange n)
  have pass := List.all_eq_true.mp d e (List.mem_finRange e)
  change (if e.val≤n.val then OneEar.PathCertificate.stepCheck
    (Vnum paths s (n.val+1) e.val i) (Vnum paths s n.val e.val j) (ordinary s i j)
    else true)=true at pass
  rw [ite_eq_left h,OneEar.PathCertificate.step_iff] at pass
  simpa only [V, Vnum, num] using pass

@[noinline] private def checkJump (table : Array Int) : Bool :=
  (List.finRange 4).all fun s => (List.finRange DiskCovering.N28.Lower.B17.Sectors.PriceData.bins).all fun i =>
    (List.finRange DiskCovering.N28.Lower.B17.Sectors.PriceData.bins).all fun j =>
      let w := jump s (band i j)
      (List.finRange 8).all fun n => (List.finRange 2).all fun e =>
        if e.val≤n.val then
          OneEar.PathCertificate.stepCheck (Vnum table s (n.val+1) (e.val+1) i) (Vnum table s n.val e.val j) w
        else true

private theorem stepCheck_div_1e6_iff (u v w : ℤ) :
    OneEar.PathCertificate.stepCheck u v ((w : ℚ) / 10 ^ 6) = decide (u ≤ w + v) := by
  rw [Bool.eq_iff_iff, OneEar.PathCertificate.step_iff, decide_eq_true_eq]
  have h10 : (0 : ℚ) < 10 ^ 6 := by norm_num
  constructor
  · intro h
    have hq : (u : ℚ) ≤ (w : ℚ) + (v : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right h h10.le
      have h' : (u : ℚ) ≤ (w : ℚ) + (v : ℚ) := by
        calc (u : ℚ) = ((u : ℚ) / 10 ^ 6) * 10 ^ 6 := by field_simp
          _ ≤ ((w : ℚ) / 10 ^ 6 + (v : ℚ) / 10 ^ 6) * 10 ^ 6 := hm
          _ = (w : ℚ) + (v : ℚ) := by ring
      exact h'
    exact_mod_cast hq
  · intro h
    have hq : (u : ℚ) ≤ (w : ℚ) + (v : ℚ) := by exact_mod_cast h
    have hm := div_le_div_of_nonneg_right hq h10.le
    simpa only [add_div] using hm

private theorem checkPriceGridJump_eq (table : Array Int) :
    Lower.NativeKernel.checkPriceGridJump DiskCovering.N28.Lower.B17.Sectors.PriceData.bins positions jumpData table =
      checkJump table := by
  unfold Lower.NativeKernel.checkPriceGridJump checkJump
  simp only [allLt_eq]
  apply all_congr; intro s _
  apply all_congr; intro i _
  apply all_congr; intro j _
  have hpos_i : (positions.getD i.val 0).toNat = pos i := by
    simp only [pos, Array.getD_eq_getD_getElem?]
  have hpos_j : (positions.getD j.val 0).toNat = pos j := by
    simp only [pos, Array.getD_eq_getD_getElem?]
  have hband : (band i j).val =
      (((positions.getD i.val 0).toNat + (positions.getD j.val 0).toNat) / 2 * 8 +
        min (positions.getD i.val 0).toNat (positions.getD j.val 0).toNat * 8 / 1024) % 8192 := by
    simp only [band, Fin.val_ofNat, hpos_i, hpos_j]
  apply all_congr; intro n _
  apply all_congr; intro e _
  by_cases h : e.val ≤ n.val
  · rw [ite_eq_left h, ite_eq_left h]
    have hw : jump s (band i j) =
        (jumpData.getD (s.val * 8192 +
          (((positions.getD i.val 0).toNat + (positions.getD j.val 0).toNat) / 2 * 8 +
            min (positions.getD i.val 0).toNat (positions.getD j.val 0).toNat * 8 / 1024) % 8192) 0 : ℚ) / 10 ^ 6 := by
      simp only [jump, atBand, num, hband, Array.getD_eq_getD_getElem?]
    rw [hw, stepCheck_div_1e6_iff]
    simp only [Vnum, Array.getD_eq_getD_getElem?]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem jumpFastPassed :
    Lower.NativeKernel.checkPriceGridJump DiskCovering.N28.Lower.B17.Sectors.PriceData.bins positions jumpData paths = true := by native_decide

private theorem jumpPassed : checkJump paths = true :=
  (checkPriceGridJump_eq paths).symm.trans jumpFastPassed

theorem skip (s : Span) (n : Fin 8) (e : Fin 2) : e.val≤n.val → ∀ i j : Bin,
    V s (n.val+1) (e.val+1) i≤jump s (band i j)+V s n.val e.val j:=by
  intro h i j
  have a := List.all_eq_true.mp jumpPassed s (List.mem_finRange s)
  have b := List.all_eq_true.mp a i (List.mem_finRange i)
  have c := List.all_eq_true.mp b j (List.mem_finRange j)
  have d := List.all_eq_true.mp c n (List.mem_finRange n)
  have pass := List.all_eq_true.mp d e (List.mem_finRange e)
  change (if e.val≤n.val then OneEar.PathCertificate.stepCheck
    (Vnum paths s (n.val+1) (e.val+1) i) (Vnum paths s n.val e.val j) (jump s (band i j))
    else true)=true at pass
  rw [ite_eq_left h,OneEar.PathCertificate.step_iff] at pass
  simpa only [V, Vnum, num] using pass

def length (s : Span) (e : Nat):=17-span s-e
def faces (s : Span) (e : Nat):=37-span s-e-(if span s≤3 then 2 else 0)

private theorem finishFastPassed :
    Lower.NativeKernel.checkPriceGridFinish DiskCovering.N28.Lower.B17.Sectors.PriceData.bins positions rootData paths = true := by native_decide

private def slopeNum (s : Span) : Int :=
  if s.val == 0 then 39 else if s.val == 1 then 43 else if s.val == 2 then 23 else 18

private def slopeDen (s : Span) : Int :=
  if s.val == 0 || s.val == 1 then 5 else if s.val == 2 then 2 else 1

private theorem slope_eq (s : Span) :
    slope s = (slopeNum s : ℚ) / (slopeDen s : ℚ) ∧ 0 < slopeDen s := by
  fin_cases s <;> norm_num [slope, slopeNum, slopeDen]

theorem finish (s : Span) (e f : Fin 3) : e.val+f.val≤2 →∀ i j:Bin,
    (faces s (e.val+f.val):ℚ)*upperA<root s (band i j)+
    V s (length s (e.val+f.val)/2) e.val i+V s ((length s (e.val+f.val)+1)/2) f.val j+
    2*(3141592/10^6)*slope s:=by
  intro hef i j
  have hfin := finishFastPassed
  unfold Lower.NativeKernel.checkPriceGridFinish at hfin
  simp only [allLt_eq, List.all_eq_true] at hfin
  have hs := hfin s (List.mem_finRange s)
  have he := hs e (List.mem_finRange e)
  have hf := he f (List.mem_finRange f)
  rw [ite_eq_left hef, List.all_eq_true] at hf
  have hi := hf i (List.mem_finRange i)
  rw [List.all_eq_true] at hi
  have hj := hi j (List.mem_finRange j)
  have hint : ((faces s (e.val + f.val) : Int) * 129904 * 10 * slopeDen s) <
      (rootData.getD (s.val * 8192 + (band i j).val) 0 +
        paths.getD (((9 * s.val + length s (e.val + f.val) / 2) * 3 + e.val) * DiskCovering.N28.Lower.B17.Sectors.PriceData.bins + i.val) 0 +
        paths.getD (((9 * s.val + (length s (e.val + f.val) + 1) / 2) * 3 + f.val) * DiskCovering.N28.Lower.B17.Sectors.PriceData.bins + j.val) 0) *
          slopeDen s + 6283184 * slopeNum s := by
    have hpos_i : (positions.getD i.val 0).toNat = pos i := by
      simp only [pos, Array.getD_eq_getD_getElem?]
    have hpos_j : (positions.getD j.val 0).toNat = pos j := by
      simp only [pos, Array.getD_eq_getD_getElem?]
    have hband : (band i j).val =
        (((positions.getD i.val 0).toNat + (positions.getD j.val 0).toNat) / 2 * 8 +
          min (positions.getD i.val 0).toNat (positions.getD j.val 0).toNat * 8 / 1024) % 8192 := by
      simp only [band, Fin.val_ofNat, hpos_i, hpos_j]
    have hdec := of_decide_eq_true hj
    unfold faces length span slopeNum slopeDen
    simpa only [← hband] using hdec
  obtain ⟨hsl, hden_pos⟩ := slope_eq s
  have hq : ((faces s (e.val + f.val) : ℚ) * 129904 * 10 * (slopeDen s : ℚ)) <
      (((rootData.getD (s.val * 8192 + (band i j).val) 0 : ℚ) +
        (paths.getD (((9 * s.val + length s (e.val + f.val) / 2) * 3 + e.val) * DiskCovering.N28.Lower.B17.Sectors.PriceData.bins + i.val) 0 : ℚ) +
        (paths.getD (((9 * s.val + (length s (e.val + f.val) + 1) / 2) * 3 + f.val) * DiskCovering.N28.Lower.B17.Sectors.PriceData.bins + j.val) 0 : ℚ)) *
          (slopeDen s : ℚ) + 6283184 * (slopeNum s : ℚ)) := by
    exact_mod_cast hint
  have hscale : (0 : ℚ) < (10 ^ 6 : ℚ) * (slopeDen s : ℚ) := by
    have hdq : (0 : ℚ) < slopeDen s := by exact_mod_cast hden_pos
    positivity
  have hdiv := div_lt_div_of_pos_right hq hscale
  have hdne : (slopeDen s : ℚ) ≠ 0 := by
    have hdq : (0 : ℚ) < slopeDen s := by exact_mod_cast hden_pos
    exact hdq.ne'
  have hlhs : ((faces s (e.val + f.val) : ℚ) * 129904 * 10 * (slopeDen s : ℚ)) / ((10 ^ 6 : ℚ) * (slopeDen s : ℚ)) =
      (faces s (e.val + f.val) : ℚ) * upperA := by
    rw [upperA]; field_simp; norm_num
  have hrhs : (((rootData.getD (s.val * 8192 + (band i j).val) 0 : ℚ) +
        (paths.getD (((9 * s.val + length s (e.val + f.val) / 2) * 3 + e.val) * DiskCovering.N28.Lower.B17.Sectors.PriceData.bins + i.val) 0 : ℚ) +
        (paths.getD (((9 * s.val + (length s (e.val + f.val) + 1) / 2) * 3 + f.val) * DiskCovering.N28.Lower.B17.Sectors.PriceData.bins + j.val) 0 : ℚ)) *
          (slopeDen s : ℚ) + 6283184 * (slopeNum s : ℚ)) / ((10 ^ 6 : ℚ) * (slopeDen s : ℚ)) =
      root s (band i j) + V s (length s (e.val + f.val) / 2) e.val i +
        V s ((length s (e.val + f.val) + 1) / 2) f.val j + 2 * (3141592 / 10 ^ 6) * slope s := by
    rw [hsl]
    simp only [root, V, atBand, num, Array.getD_eq_getD_getElem?]
    field_simp
    ring
  rw [hlhs, hrhs] at hdiv
  exact hdiv

end DiskCovering.N28.Lower.B17.Sectors.Price
