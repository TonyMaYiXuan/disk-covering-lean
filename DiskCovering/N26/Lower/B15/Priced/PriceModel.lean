module

public import DiskCovering.N26.Lower.B15.Priced.Oriented
public import DiskCovering.N26.Lower.Minimality.CapLedger
public import DiskCovering.N26.Lower.B15.Physical.BoundaryFloor

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
open DiskCovering.Geometry.Basic (Rotation length)
open Macro.Residual.B15Macro DiskCovering.N26.Lower.Candidate Exact.Certificate.CompactStream Energy.Schur.Exact.HermitianSchur
open scoped BigOperators

abbrev V := Fin 58
def addr (i : Nat) : V := ⟨i%58,by omega⟩
def support (i : Fin 16) : V := if i.val=0 then 0 else addr (42+i.val)
def pin (i : Pin) : V := addr (43+i.val)
def site (v : Center) : V := addr (17+v.val)
def witness (i : Macro.Residual.B15Macro.Slot) : V := addr (1+i.val)
def forwardEdges (vs : List V) : List (V × V) := vs.zip (vs.rotate 1)
def formArea (vs : List V) : Terms 58 := DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.cycle (forwardEdges vs)
def pinList := (List.finRange 15).map pin
def owners := (List.finRange 15).map (fun i => site (centerOf i.val))
def shellList (w : List Nat) := (List.range w.length).map (fun i => site (centerOf (15+i)))

def exterior (w : List Nat) : Terms 58 := (List.range w.length).flatMap fun i =>
  formArea [site (centerOf ((advanceBefore w i)%15)),site (centerOf (15+i)),
    site (centerOf (15+(i+w.length-1)%w.length))]

def goal : Terms 58 := formArea pinList ++ DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chordTerms (forwardEdges pinList)
def maxArea : ℚ := 129903811/10^8
def capBase : ℚ := 2*(3141592653589793/10^15)*(49/5)-15*(2578/1000)
def required (m : Nat) : ℚ := if m=2 then 241215945/10^7 else capBase
def priceFloor : ℚ := (15/2)*(406736643075/10^12+1-913545457643/10^12)

/-- Mode zero treats the whole macro, one records its single outside site,
and two includes a true outer ear. -/
structure RowSpec where
  chart : Chart
  mode : Nat

def RowSpec.k (r : RowSpec) := r.chart.word.length
def RowSpec.minFaces (r : RowSpec) := r.k
def RowSpec.maxFaces (r : RowSpec) := if r.mode=1 then r.k else 20-r.k
def RowSpec.outside (r : RowSpec) := 10-r.k

structure AtomRow where
  terms : Terms 58
  fixed : ℚ
  radiusSq : ℚ

inductive PriceAtom where
  | edge (i : Pin) (right : Bool)
  | corner (j : Macro.Residual.B15Macro.Slot) (v : Center)
  | norm (i : Fin 16) (negative : Bool)
  | turn (a : AnchorAngle) (r : Rotation)
  | radial (v : Center)
  | area (i : Fin 6)

def RowSpec.row (s : RowSpec) : PriceAtom → AtomRow
  | .edge i right => ⟨[(1,.rod (pin i) (site (rightSite i right)))],0,1⟩
  | .corner j v => ⟨[(1,.rod (witness j) (site v))],0,1⟩
  | .norm i neg =>
    let q : ℚ := if neg then -1 else 1
    ⟨[(q,.norm (support i))],q,0⟩
  | .turn a r => ⟨r.terms (support a.ends.1) (support a.ends.2),r.upper,0⟩
  | .radial v => ⟨[(-1,.norm (site v))],-(1-(if v.val<15 then 1 else 3)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u)^2,0⟩
  | .area i =>
    let rim := formArea (shellList s.chart.word)
    let out := exterior s.chart.word
    if i.val=4 then ⟨rim,0,s.maxFaces*maxArea⟩
    else if i.val=5 then
      ⟨DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-1) (rim++out),0,-(required s.mode-2*s.outside*maxArea)⟩
    else
      let useCore := 2 ≤ i.val
      let useOut := i.val%2=1
      ⟨formArea owners ++ DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-1) ((if useCore then rim else [])++(if useOut then out else [])),0,
        ((35-(if useCore then s.minFaces else 0)-(if useOut then s.k else 0)):Nat)*maxArea⟩

def RowSpec.allowed (s : RowSpec) : PriceAtom → Bool
  | .corner j v => possible s.chart.pattern (.corner j v)
  | .radial v => decide (v.val<15+s.k)
  | .turn a r => r.valid && decide (r.left≤a.low s.chart ∧ a.high s.chart≤r.right)
  | _ => true

structure Packet where
  spec : RowSpec
  prices : List (Nat × PriceAtom)

def packedForm (s : RowSpec) : List (Nat × PriceAtom) → Terms 58
  | [] => []
  | (w,a)::xs => DiskCovering.N26.Lower.Exact.Kernels.Schur.scale w (s.row a).terms ++ packedForm s xs
def bill (s : RowSpec) (f : AtomRow → ℚ) : List (Nat × PriceAtom) → ℚ
  | [] => 0
  | (w,a)::xs => w*f (s.row a)+bill s f xs

def Packet.checked (p : Packet) : Bool :=
  let base := bill p.spec AtomRow.fixed p.prices
  let radial := bill p.spec AtomRow.radiusSq p.prices
  let upper := base+radial*(if 0≤radial then DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u^2 else 1/26)
  p.prices.all (fun entry => p.spec.allowed entry.2) &&
  decide (upper < 10^8*priceFloor) &&
  Energy.Schur.Exact.HermitianSchur.check (packedForm p.spec p.prices ++ DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-(10^8:ℚ)) goal)

def Packet.checkedFast (p : Packet) : Bool :=
  let base := bill p.spec AtomRow.fixed p.prices
  let radial := bill p.spec AtomRow.radiusSq p.prices
  let upper := base+radial*(if 0≤radial then DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u^2 else 1/26)
  p.prices.all (fun entry => p.spec.allowed entry.2) &&
  decide (upper < 10^8*priceFloor) &&
  DiskCovering.N26.Lower.Exact.Kernels.Schur.nativeCheck (packedForm p.spec p.prices ++ DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-(10^8:ℚ)) goal)

@[csimp] theorem Packet.checked_eq_fast : Packet.checked = Packet.checkedFast := by
  funext p
  simp only [Packet.checked, Packet.checkedFast, DiskCovering.N26.Lower.Exact.Kernels.Schur.nativeCheck_eq]

noncomputable section
/-- Original rows share the same radius variable until after all multipliers are summed. -/
theorem collapse (s : RowSpec) (w : List (Nat × PriceAtom)) (z : V → Point) (t : ℝ)
    (valid : ∀ a∈w, eval z (s.row a.2).terms≤((s.row a.2).fixed:ℝ)+(s.row a.2).radiusSq*t) :
    eval z (packedForm s w)≤(bill s AtomRow.fixed w:ℝ)+(bill s AtomRow.radiusSq w:ℝ)*t := by
  induction w with
  | nil => simp [packedForm,bill,eval]
  | cons a tail ih =>
    obtain ⟨v,a⟩ := a
    have main := mul_le_mul_of_nonneg_left (valid (v,a) (.head _)) (Nat.cast_nonneg v : (0:ℝ)≤v)
    have rest := ih (fun y hy => valid y (.tail _ hy))
    rw [packedForm,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,bill,bill]
    push_cast
    linarith only [main,rest]

theorem Packet.sound (p : Packet) (ok : p.checked=true) (z : V → Point) (t : ℝ)
    (lo : 1/26≤t) (hi : t≤(DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u^2:ℚ))
    (minimum : (priceFloor:ℝ)≤eval z goal)
    (actual : ∀ a∈p.prices, p.spec.allowed a.2=true →
      eval z (p.spec.row a.2).terms≤((p.spec.row a.2).fixed:ℝ)+(p.spec.row a.2).radiusSq*t) : False := by
  let f := bill p.spec AtomRow.fixed p.prices
  let r := bill p.spec AtomRow.radiusSq p.prices
  have parts : p.prices.all (fun e => p.spec.allowed e.2)=true ∧
      f+r*(if 0≤r then DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u^2 else 1/26)<10^8*priceFloor ∧
      Energy.Schur.Exact.HermitianSchur.check (packedForm p.spec p.prices ++ DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-(10^8:ℚ)) goal)=true := by
    simpa only [Packet.checked,f,r,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok
  have positive := Energy.Schur.Exact.HermitianSchur.check_sound _ parts.2.2 z
  rw [DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale] at positive
  have h := collapse p.spec p.prices z t (fun a ha => actual a ha (List.all_eq_true.mp parts.1 a ha))
  change _≤(f:ℝ)+(r:ℝ)*t at h
  have limit := parts.2.1
  by_cases hr : 0≤r
  · rw [ite_eq_left hr] at limit
    have bound : (f:ℝ)+(r:ℝ)*((DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u^2:ℚ):ℝ)<10^8*(priceFloor:ℝ) := by exact_mod_cast limit
    norm_num at positive
    linarith only [mul_le_mul_of_nonneg_left hi (by exact_mod_cast hr : (0:ℝ)≤r),bound,h,minimum,positive]
  · rw [ite_eq_right hr] at limit
    have bound := (Rat.cast_lt (K:=ℝ)).mpr limit
    push_cast at bound
    norm_num at positive
    linarith only [mul_le_mul_of_nonpos_left lo (by exact_mod_cast (le_of_not_ge hr) : (r:ℝ)≤0),bound,h,minimum,positive]

end
end DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
