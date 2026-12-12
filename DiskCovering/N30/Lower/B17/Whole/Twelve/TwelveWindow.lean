module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSource
public import DiskCovering.Exact.Interval.InverseTrigUpper
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveWindow
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open Exact.Interval Exact.Interval.IntervalPolynomial DiskCovering.N30.Lower.B17.OneDeep

def square (x : Bounds) := mulBounds x x
def K (s : Bounds) := scaleBounds (subBounds s (scaleBounds (positiveInverse s) 8)) (1/2)
def projection (upper : Bool) (t s : Bounds) : Bounds :=
  if upper then
    scaleBounds (subBounds (mulBounds (subBounds (square t) (pointBounds (Classification.UnifiedKernels.StarPackets.E^2)))
      (positiveInverse s)) s) (1/2)
  else subBounds t s
def amplitude (upper : Bool) (t s : Bounds) : Bounds :=
  let w:=projection upper t s
  let m:=if upper then subBounds (scaleBounds (square w) 2) (pointBounds (Classification.UnifiedKernels.StarPackets.E^2))
    else square w
  addBounds (scaleBounds w DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSource.b) (scaleBounds (mulBounds (K s) m) DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSource.c)

theorem cosine_mem {s : Bounds} {r : ℝ} (h : Contains s r) (pos : 0<s.lo) :
    Contains (K s) (OneDeep.DiskMass.cosine 3 r) := by
  have rp : 0<r := lt_of_lt_of_le (by exact_mod_cast pos) h.1
  have b:=scaleBounds_contains (subBounds_contains h (scaleBounds_contains (positiveInverse_sound pos h) 8)) (1/2)
  dsimp only [K]
  convert b using 1
  unfold OneDeep.DiskMass.cosine
  push_cast
  field_simp [rp.ne']; ring

def y (high : Bool) (o r : ℝ) : ℝ := if high then (Classification.UnifiedKernels.StarPackets.E:ℝ)^2 else (o-r)^2

private theorem amplitude_mem {t s : Bounds} {o r : ℝ} (ht : Contains t o) (hs : Contains s r)
    (pos : 0<s.lo) (high : Bool) :
    let p:=(o^2-r^2-y high o r)/(2*r)
    Contains (amplitude high t s)
      ((DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSource.b:ℝ)*p+(DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSource.c:ℝ)*OneDeep.DiskMass.cosine 3 r*(2*p^2-y high o r)) := by
  have rp : 0<r := lt_of_lt_of_le (by exact_mod_cast pos) hs.1
  have ecc : Contains (pointBounds (Classification.UnifiedKernels.StarPackets.E^2)) ((Classification.UnifiedKernels.StarPackets.E:ℝ)^2) := by
    convert pointBounds_contains (Classification.UnifiedKernels.StarPackets.E^2)
    rw [Rat.cast_pow]
  have o2 : Contains (square t) (o^2) := by simpa only [square,pow_two] using mulBounds_contains ht ht
  let p:=(o^2-r^2-y high o r)/(2*r)
  have fl : Contains (projection high t s) p := by
    cases high with
    | false =>
      have eq : (o^2-r^2-(o-r)^2)/(2*r)=o-r := by field_simp [rp.ne']; ring
      simpa [projection,p,y,eq] using subBounds_contains ht hs
    | true =>
      have val:=scaleBounds_contains (subBounds_contains (mulBounds_contains (subBounds_contains o2 ecc)
        (positiveInverse_sound pos hs)) hs) (1/2)
      change Contains _ ((o^2-r^2-(Classification.UnifiedKernels.StarPackets.E:ℝ)^2)/(2*r))
      dsimp only [projection]
      simp only [ite_true]
      convert val using 1
      simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
      field_simp [rp.ne']
      ring
  have p2 : Contains (square (projection high t s)) (p^2) := by
    simpa only [square,pow_two] using mulBounds_contains fl fl
  let box:=if high then subBounds (scaleBounds (square (projection high t s)) 2)
    (pointBounds (Classification.UnifiedKernels.StarPackets.E^2)) else square (projection high t s)
  have mm : Contains box (2*p^2-y high o r) := by
    cases high with
    | false =>
      have equation : p=o-r := by dsimp [p,y];field_simp [rp.ne']; ring
      have eq : 2*p^2-y false o r=p^2 := by rw [equation];simp only [y,Bool.false_eq_true,ite_false];ring
      rw [eq];exact p2
    | true =>
      simpa [box,y,mul_comm] using subBounds_contains (scaleBounds_contains p2 2) ecc
  have price:=addBounds_contains (scaleBounds_contains fl DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSource.b)
    (scaleBounds_contains (mulBounds_contains (cosine_mem hs pos) mm) DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSource.c)
  dsimp only [amplitude,box]
  convert price using 1
  dsimp only [p]
  ring

structure Leaf where
  angle : ℚ
  root : Bounds
  deriving Repr,DecidableEq

def sineBox (s : Bounds) : Bounds := ⟨1-(K s).hi^2,1-(K s).lo^2⟩
def Leaf.accept (j : Leaf) (t s : Bounds) (limit : ℚ) : Bool :=
  decide (0<s.lo ∧ 0≤(K s).lo ∧ CheckSqrt (sineBox s) j.root ∧
    j.angle+(mulBounds j.root (amplitude false t s)).hi≤limit ∧
    j.angle+(mulBounds j.root (amplitude true t s)).hi≤limit) &&
  Exact.Interval.InverseTrigUpper.acosCheck (K s).lo j.angle

theorem Leaf.sound (j : Leaf) {t s : Bounds} {o r : ℝ} {limit : ℚ}
    (ht : Contains t o) (hs : Contains s r) (ok : j.accept t s limit=true) :
    OneDeep.DiskMass.envelope DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.b DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.c 3 o r OneDeep.Eleven.E≤(limit:ℝ) := by
  obtain ⟨nums,acos⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨positive,low,root,first,second⟩:=of_decide_eq_true nums
  let k:=OneDeep.DiskMass.cosine 3 r
  have arg:=cosine_mem hs positive
  have pos : 0≤((K s).lo:ℝ) := by exact_mod_cast low
  have kr : 0≤k := pos.trans arg.1
  have input : Contains (sineBox s) (1-k^2) := by
    constructor <;> dsimp only [sineBox] <;> push_cast
    · linarith only [pow_le_pow_left₀ kr arg.2 2]
    · linarith only [pow_le_pow_left₀ pos arg.1 2]
  have rt:=Exact.Interval.sqrt root input
  have a:=Exact.Interval.InverseTrigUpper.acos_sound acos arg.1
  have one (mode : Bool) :
      OneDeep.DiskMass.response DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.b DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.c 3 o r (y mode o r)≤(limit:ℝ) := by
    have tariff:=mulBounds_contains rt (amplitude_mem ht hs positive mode)
    have bound : j.angle+(mulBounds j.root (amplitude mode t s)).hi≤limit := by
      cases mode <;> assumption
    have finish : (j.angle:ℝ)+((mulBounds j.root (amplitude mode t s)).hi:ℝ)≤(limit:ℝ) := by exact_mod_cast bound
    have sum:=(add_le_add a tariff.2).trans finish
    simpa [OneDeep.DiskMass.response,k,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSource.b,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSource.c,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.b,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.c] using sum
  apply max_le
  · exact one false
  · simpa [y,OneDeep.Eleven.E,Classification.UnifiedKernels.StarPackets.E] using one true

inductive Tree where
  | empty
  | leaf (v : Leaf)
  | owner (l r : Tree)
  | distance (l r : Tree)
  deriving Repr

/-- A preorder stream stores one bisection direction or one angle/square-root witness. -/
def readTree : ℕ → List ℕ → Option (Tree × List ℕ)
  | 0,_ => none
  | _+1,0::rest => some (.empty,rest)
  | _+1,1::a::l::h::rest => some (.leaf ⟨(a:ℚ)/1073741824,⟨(l:ℚ)/1073741824,(h:ℚ)/1073741824⟩⟩,rest)
  | n+1,tag::rest => do
    let (left,rest) ← readTree n rest
    let (right,rest) ← readTree n rest
    match tag with
    | 2 => return (.owner left right,rest)
    | 3 => return (.distance left right,rest)
    | _ => none
  | _+1,[] => none

def decode (data : String) : Option Tree := do
  let cells ← (data.splitOn " ").mapM String.toNat?
  let (tr,left) ← readTree cells.length cells
  if left.isEmpty then some tr else none


def readTreeCS : ℕ → StateT Exact.Certificate.CompactStream.Cursor Option Tree
  | 0 => fun _ => none
  | n + 1 => fun c => do
    let (tag, c) ← Exact.Certificate.CompactStream.readNat c
    match tag with
    | 0 => some (.empty, c)
    | 1 =>
      let (a, c) ← Exact.Certificate.CompactStream.readNat c
      let (l, c) ← Exact.Certificate.CompactStream.readNat c
      let (h, c) ← Exact.Certificate.CompactStream.readNat c
      some (.leaf ⟨(a:ℚ)/1073741824,⟨(l:ℚ)/1073741824,(h:ℚ)/1073741824⟩⟩, c)
    | 2 =>
      let (left, c) ← readTreeCS n c
      let (right, c) ← readTreeCS n c
      some (.owner left right, c)
    | 3 =>
      let (left, c) ← readTreeCS n c
      let (right, c) ← readTreeCS n c
      some (.distance left right, c)
    | _ => none

def decodeCS (p : Exact.Certificate.CompactStream.Payload) : Option Tree := do
  let arr ← p.decode
  let (tr, c) ← readTreeCS arr.size ⟨arr, 0⟩
  if c.offset == arr.size then some tr else none

def Tree.check (t s : Bounds) (limit : ℚ) : Tree → Bool
  | .empty => decide (t.hi+Classification.UnifiedKernels.StarPackets.E<s.lo ∨ s.hi+Classification.UnifiedKernels.StarPackets.E<t.lo)
  | .leaf v => v.accept t s limit
  | .owner l r => l.check (DiskCovering.Geometry.Circle.HarmonicCapTree.leftHalf t) s limit && r.check (DiskCovering.Geometry.Circle.HarmonicCapTree.rightHalf t) s limit
  | .distance l r => l.check t (DiskCovering.Geometry.Circle.HarmonicCapTree.leftHalf s) limit && r.check t (DiskCovering.Geometry.Circle.HarmonicCapTree.rightHalf s) limit

theorem Tree.sound (v : Tree) {t s : Bounds} {o r : ℝ} {limit : ℚ} (ht : Contains t o)
    (hs : Contains s r) (left : o≤r+(Classification.UnifiedKernels.StarPackets.E:ℝ))
    (right : r≤o+(Classification.UnifiedKernels.StarPackets.E:ℝ)) (ok : v.check t s limit=true) :
    OneDeep.DiskMass.envelope DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.b DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.c 3 o r OneDeep.Eleven.E≤(limit:ℝ) := by
  induction v generalizing t s with
  | empty =>
    rcases of_decide_eq_true ok with lo|hi
    · have bad : (t.hi:ℝ)+(Classification.UnifiedKernels.StarPackets.E:ℝ)<s.lo := by exact_mod_cast lo
      linarith only [bad,ht.2,hs.1,right]
    · have bad : (s.hi:ℝ)+(Classification.UnifiedKernels.StarPackets.E:ℝ)<t.lo := by exact_mod_cast hi
      linarith only [bad,ht.1,hs.2,left]
  | leaf v => exact v.sound ht hs ok
  | owner l r ih jh =>
    rcases DiskCovering.Geometry.Circle.HarmonicCapTree.midpoint_cases ht with lo|hi
    · exact ih lo hs (Bool.and_eq_true_iff.mp ok).1
    · exact jh hi hs (Bool.and_eq_true_iff.mp ok).2
  | distance l r ih jh =>
    rcases DiskCovering.Geometry.Circle.HarmonicCapTree.midpoint_cases hs with lo|hi
    · exact ih ht lo (Bool.and_eq_true_iff.mp ok).1
    · exact jh ht hi (Bool.and_eq_true_iff.mp ok).2

def domain (box : Bounds) : Bounds :=
  ⟨box.lo-Classification.UnifiedKernels.StarPackets.E,min 4 (box.hi+Classification.UnifiedKernels.StarPackets.E)⟩

/-- Past the tangency point the original radius-three response has zero angular mass. -/
theorem tangent {t s : ℝ} (far : 4≤s) : OneDeep.DiskMass.envelope DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.b DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.c 3 t s OneDeep.Eleven.E=0 := by
  have sp : 0<s := by linarith only [far]
  have lower : 1≤OneDeep.DiskMass.cosine 3 s := by
    unfold OneDeep.DiskMass.cosine
    apply (le_div_iff₀ (show 0<2*s by positivity)).mpr
    nlinarith only [mul_nonneg (by linarith only [far] : 0≤s-4) (by linarith only [sp] : 0≤s+2)]
  have sq : 1-(OneDeep.DiskMass.cosine 3 s)^2≤0 := by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) lower 2]
  simp [OneDeep.DiskMass.envelope,OneDeep.DiskMass.response,Real.arccos_of_one_le lower,Real.sqrt_eq_zero_of_nonpos sq]

noncomputable section
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

theorem physical {ρ : ℝ} (M : StrictModel ρ) {z : Fin M.diagram.m}
    (single : deepSites M.diagram.center={z}) (o : Fin M.diagram.B)
    {box : Bounds} (owner : Contains box (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation.ownerRadius M o)) {limit : ℚ}
    (positive : 0≤limit) (tr : Tree) (ok : tr.check box (domain box) limit=true) :
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation.window M z o≤(limit:ℝ) := by
  let X:=scaledSite M.diagram z
  let S:=scaledSite M.diagram (M.diagram.boundary.owner o)
  let d:=length (vsub S X)
  change OneDeep.DiskMass.envelope DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.b DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.c 3 (length S) d OneDeep.Eleven.E≤(limit:ℝ)
  by_cases far : 4≤d
  · rw [tangent far]
    exact_mod_cast positive
  have left:=length_vsub_triangle S X (0,0)
  rw [length_vsub_zero,length_vsub_zero] at left
  have right:=length_vsub_triangle S (0,0) X
  rw [length_vsub_zero,length_vsub_swap (0,0) X,length_vsub_zero] at right
  have ecc : length X≤(Classification.UnifiedKernels.StarPackets.E:ℝ) := by
    simpa [X,OneDeep.Eleven.E,Classification.UnifiedKernels.StarPackets.E] using OneDeep.Eleven.z_bound M single
  have lower : ((box.lo:ℚ):ℝ)-(Classification.UnifiedKernels.StarPackets.E:ℝ)≤d := by
    change length S≤d+length X at left
    have lo : (box.lo:ℝ)≤length S := owner.1
    linarith only [lo,left,ecc]
  have upper : d≤(box.hi:ℝ)+(Classification.UnifiedKernels.StarPackets.E:ℝ) := by
    change d≤length S+length X at right
    have hi : length S≤(box.hi:ℝ) := owner.2
    linarith only [hi,right,ecc]
  have triL : length S≤d+(Classification.UnifiedKernels.StarPackets.E:ℝ) := by
    change length S≤d+length X at left
    linarith only [left,ecc]
  have triR : d≤length S+(Classification.UnifiedKernels.StarPackets.E:ℝ) := by
    change d≤length S+length X at right
    linarith only [right,ecc]
  refine tr.sound owner ?_ triL triR ok
  constructor
  · exact_mod_cast lower
  · change d≤((min 4 (box.hi+Classification.UnifiedKernels.StarPackets.E):ℚ):ℝ)
    push_cast
    exact le_min (le_of_not_ge far) upper

end

end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveWindow
