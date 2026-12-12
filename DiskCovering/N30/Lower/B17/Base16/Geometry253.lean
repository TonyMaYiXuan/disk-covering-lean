module

public import DiskCovering.N30.Lower.B17.Base16.Geometry036
public import DiskCovering.N30.Lower.B17.Base16.Geometry248
public import DiskCovering.N30.Lower.B17.Base16.Geometry252
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.OwnerWindows Classification.PinRodWindow
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure (Pin)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows (left right)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage (turn inverse)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Fin.NatCast

def permitAt {k:ℕ} (p:Pin) (w:List ℕ) (q:Matrix) (i j:Fin k):Bool:=
  let a:=left p w i
  let z:=right p w j
  if steps a z≤9 then decide (0≤(337280000-(if z<a then 1000000000 else 0):ℤ)+bound q z a) else true

def permit {k:ℕ} [NeZero k] (p:Pin) (w:List ℕ) (i j:Fin k):Bool:=
  permitAt p w (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k:=k) p w) i j

def Allowed {k:ℕ} [NeZero k] (w:Fin k→ℕ) (i j:Fin k):Prop:=
  ∃(g:Fin k)(b:Bool),
    let xs:=List.ofFn (fun t:Fin k=>w (inverse g b t))
    let y:=turn g b
    permit 0 xs (y i) (y j)=true ∧ permit 0 xs (y j) (y i)=true

def Rule {k:ℕ} [NeZero k] (fs:Finset (Finset (Fin 14))) (sh:Fin k→Fin 14) (w:Fin k→ℕ):Prop:=
  ∀(a:Fin k)(rev:Bool)(i j:Fin k)(f:Finset (Fin 14)),f∈fs → sh (turn a rev i)∈f → sh (turn a rev j)∈f →
    Allowed (fun t:Fin k=>w (turn a rev t)) i j

theorem combine {k:ℕ} [NeZero k] (g a:Fin k) (b rev:Bool) (i:Fin k):
    turn g b (turn a rev i)=turn (turn g b a) (Bool.xor b rev) i:=by
  cases b <;> cases rev <;> simp [turn] <;> abel

theorem cast_permit {n k:ℕ} [NeZero n] [NeZero k] (h:n=k) (p:Pin) (w:List ℕ) (i j:Fin k):
    permit p w (i.cast h.symm) (j.cast h.symm)=permit p w i j:=by subst n;rfl

theorem left_shift {k:ℕ} (b:Pin) (w:List ℕ) (i:Fin k) : left b w i = b + left 0 w i := by
  unfold left; abel

theorem right_shift {k:ℕ} (b:Pin) (w:List ℕ) (j:Fin k) : right b w j = b + right 0 w j := by
  unfold right left; abel

theorem steps_shift (b a z : Pin) : steps (b + a) (b + z) = steps a z := by
  revert b a z; decide

theorem seam_shift (b a c : Pin) :
    ((c.val + b.val : ℤ) / 16 - (a.val + b.val : ℤ) / 16) + (if c < a then (1 : ℤ) else 0) =
      if b + c < b + a then 1 else 0 := by
  have ha : a.val < 16 := a.isLt
  have hb : b.val < 16 := b.isLt
  have hc : c.val < 16 := c.isLt
  change _ + (if c.val < a.val then (1 : ℤ) else 0) =
    if (b.val + c.val) % 16 < (b.val + a.val) % 16 then 1 else 0
  split_ifs <;> omega

noncomputable section

def rotPoint (θ : ℝ) (p : Point) : Point :=
  (Real.cos (2*Real.pi*θ)*p.1 + Real.sin (2*Real.pi*θ)*p.2,
   -Real.sin (2*Real.pi*θ)*p.1 + Real.cos (2*Real.pi*θ)*p.2)

theorem rotPoint_boundaryPoint (θ u : ℝ) :
    rotPoint θ (boundaryPoint u) = boundaryPoint (u - θ) := by
  unfold rotPoint boundaryPoint
  have harg : 2*Real.pi*(u - θ) = 2*Real.pi*u - 2*Real.pi*θ := by ring
  rw [harg, Real.cos_sub, Real.sin_sub]
  ext <;> dsimp only <;> ring

theorem rotPoint_sqDist (θ : ℝ) (p q : Point) :
    sqDist (rotPoint θ p) (rotPoint θ q) = sqDist p q := by
  unfold sqDist rotPoint
  have hc := Real.cos_sq_add_sin_sq (2*Real.pi*θ)
  nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]

theorem residue_add_pin (i : ℤ) (b : Pin) :
    residue (i + (b.val : ℤ)) = b + residue i := by
  apply Fin.ext
  have hb : b.val < 16 := b.isLt
  change ((i + (b.val : ℤ)) % 16).toNat = (b.val + (i % 16).toNat) % 16
  omega

/-- Re-index a `Collar` to origin `0 : Pin` by rotating the unit circle by `-F.x b`. -/
def rotateCollar {k : ℕ} [NeZero k] {b : Pin} {w : List ℕ} (F : Collar (k:=k) b w) :
    Collar (k:=k) 0 w where
  z := fun
    | .pin a => rotPoint (F.x b) (F.z (.pin (b + a)))
    | .owner a => rotPoint (F.x b) (F.z (.owner (b + a)))
    | .shell j => rotPoint (F.x b) (F.z (.shell j))
    | .outer a => rotPoint (F.x b) (F.z (.outer a))
    | .junction j => rotPoint (F.x b) (F.z (.junction j))
  x := fun a => turnAt F.x ((a.val : ℤ) + (b.val : ℤ)) - F.x b
  gaps := by
    intro i
    have hturn (m : ℤ) : turnAt (fun a => turnAt F.x ((a.val : ℤ) + (b.val : ℤ)) - F.x b) m =
        turnAt F.x (m + (b.val : ℤ)) - F.x b := by
      unfold turnAt
      have hres : residue (m + (b.val : ℤ)) = residue (((residue m).val : ℤ) + (b.val : ℤ)) := by
        apply Fin.ext
        have hb : b.val < 16 := b.isLt
        change ((m + (b.val : ℤ)) % 16).toNat = ((((m % 16).toNat : ℤ) + (b.val : ℤ)) % 16).toNat
        omega
      have hdiv : (m + (b.val : ℤ)) / 16 = m / 16 + (((residue m).val : ℤ) + (b.val : ℤ)) / 16 := by
        have hb : b.val < 16 := b.isLt
        change (m + (b.val : ℤ)) / 16 = m / 16 + (((m % 16).toNat : ℤ) + (b.val : ℤ)) / 16
        omega
      rw [hres, hdiv, Int.cast_add]; ring
    rw [hturn (i + 1), hturn i]
    have hg := F.gaps (i + (b.val : ℤ))
    have hadd : i + 1 + (b.val : ℤ) = (i + (b.val : ℤ)) + 1 := by ring
    rw [hadd]
    exact ⟨by linarith [hg.1], by linarith [hg.2]⟩
  pins := by
    intro i
    have hturn : turnAt (fun a => turnAt F.x ((a.val : ℤ) + (b.val : ℤ)) - F.x b) i =
        turnAt F.x (i + (b.val : ℤ)) - F.x b := by
      unfold turnAt
      have hres : residue (i + (b.val : ℤ)) = residue (((residue i).val : ℤ) + (b.val : ℤ)) := by
        apply Fin.ext
        have hb : b.val < 16 := b.isLt
        change ((i + (b.val : ℤ)) % 16).toNat = ((((i % 16).toNat : ℤ) + (b.val : ℤ)) % 16).toNat
        omega
      have hdiv : (i + (b.val : ℤ)) / 16 = i / 16 + (((residue i).val : ℤ) + (b.val : ℤ)) / 16 := by
        have hb : b.val < 16 := b.isLt
        change (i + (b.val : ℤ)) / 16 = i / 16 + (((i % 16).toNat : ℤ) + (b.val : ℤ)) / 16
        omega
      rw [hres, hdiv, Int.cast_add]; ring
    dsimp only
    rw [hturn, ← residue_add_pin i b, F.pins (i + (b.val : ℤ)), rotPoint_boundaryPoint]
  rods := by
    intro a u hu
    cases a with
    | pin c =>
      simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simpa only [rotPoint_sqDist] using F.rods (.pin (b + c)) (.owner (b + c)) (by simp [ends])
      · simpa only [rotPoint_sqDist, add_assoc] using F.rods (.pin (b + c)) (.owner (b + c + 1)) (by simp [ends])
    | owner _ => simp [ends] at hu
    | shell _ => simp [ends] at hu
    | outer c =>
      simp only [ends, zero_add, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · simpa only [rotPoint_sqDist] using F.rods (.outer c) (.owner (b + c)) (by simp [ends])
      · simpa only [rotPoint_sqDist] using F.rods (.outer c) (.owner (b + (c + 1))) (by simp [ends])
      · simpa only [rotPoint_sqDist] using F.rods (.outer c) (.shell (DiskCovering.N30.Lower.B16.Individual.receiver w c.val : Fin k)) (by simp [ends])
    | junction j =>
      simp only [ends, zero_add, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · simpa only [rotPoint_sqDist] using F.rods (.junction j) (.shell j) (by simp [ends])
      · simpa only [rotPoint_sqDist] using F.rods (.junction j) (.shell (finRotate k j)) (by simp [ends])
      · simpa only [rotPoint_sqDist] using F.rods (.junction j) (.owner (b + (DiskCovering.N30.Lower.B16.Individual.prefixSum w (j.val + 1) : Pin))) (by simp [ends])
  ties := by
    intro a u hu v hv
    cases a with
    | pin c =>
      simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · dsimp only; rw [rotPoint_sqDist, rotPoint_sqDist, ← add_assoc]
        exact F.ties (.pin (b + c)) (.owner (b + c)) (by simp [ends]) (.owner (b + c + 1)) (by simp [ends])
      · dsimp only; rw [rotPoint_sqDist, rotPoint_sqDist, ← add_assoc]
        exact F.ties (.pin (b + c)) (.owner (b + c + 1)) (by simp [ends]) (.owner (b + c)) (by simp [ends])
      · rfl
    | owner _ => simp [ends] at hu
    | shell _ => simp [ends] at hu
    | outer c =>
      simp only [ends, zero_add, List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | rfl | (dsimp only; rw [rotPoint_sqDist, rotPoint_sqDist]; exact F.ties (.outer c) _ (by simp [ends]) _ (by simp [ends]))
    | junction j =>
      simp only [ends, zero_add, List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | rfl | (dsimp only; rw [rotPoint_sqDist, rotPoint_sqDist]; exact F.ties (.junction j) _ (by simp [ends]) _ (by simp [ends]))

theorem rotateCollar_delta {k : ℕ} [NeZero k] {b : Pin} {w : List ℕ} (F : Collar (k:=k) b w) (a c : Pin) :
    (rotateCollar F).x c - (rotateCollar F).x a + (if c < a then (1 : ℝ) else 0) =
      F.x (b + c) - F.x (b + a) + (if b + c < b + a then (1 : ℝ) else 0) := by
  change (turnAt F.x ((c.val : ℤ) + (b.val : ℤ)) - F.x b) -
      (turnAt F.x ((a.val : ℤ) + (b.val : ℤ)) - F.x b) + (if c < a then (1 : ℝ) else 0) = _
  unfold turnAt
  have hrc : residue ((c.val : ℤ) + (b.val : ℤ)) = b + c := by
    apply Fin.ext; have hb := b.isLt; have hc := c.isLt
    change (((c.val : ℤ) + (b.val : ℤ)) % 16).toNat = (b.val + c.val) % 16; omega
  have hra : residue ((a.val : ℤ) + (b.val : ℤ)) = b + a := by
    apply Fin.ext; have hb := b.isLt; have ha := a.isLt
    change (((a.val : ℤ) + (b.val : ℤ)) % 16).toNat = (b.val + a.val) % 16; omega
  rw [hrc, hra]
  have hs : ((((c.val : ℤ) + (b.val : ℤ)) / 16 : ℤ) : ℝ) - ((((a.val : ℤ) + (b.val : ℤ)) / 16 : ℤ) : ℝ) +
      (if c < a then (1 : ℝ) else 0) = if b + c < b + a then (1 : ℝ) else 0 := by
    have hz := seam_shift b a c
    have hR : (((((c.val : ℤ) + (b.val : ℤ)) / 16 - ((a.val : ℤ) + (b.val : ℤ)) / 16) +
        (if c < a then (1 : ℤ) else 0) : ℤ) : ℝ) = ((if b + c < b + a then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      exact_mod_cast hz
    split_ifs at hR ⊢ <;> push_cast at hR <;> linarith
  linarith

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hb:M.diagram.B=16)
local notation "W" => DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full

theorem rotate_initial_valid [NeZero P.size] (hm:M.diagram.m≤30)
    {F : Collar (k:=P.size) ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) W}
    (profile : ∀ i : Pin, F.x i = (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn M.diagram.boundary) i.val) :
    Valid (rotateCollar F) (initial P.size 0 W) := by
  let b : Pin := (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb
  let x' := (rotateCollar F).x
  have hdelta (a c : Pin) : x' c - x' a + (if c < a then (1 : ℝ) else 0) = delta D (b + a) (b + c) := by
    have h := rotateCollar_delta F a c
    rw [profile (b + c), profile (b + a)] at h
    simpa only [x', delta, add_sub_assoc] using h
  let sc (j : ℕ) : ℝ := 1000000 * x' (Fin.ofNat 16 j)
  have hsc (a : Pin) : sc a.val = 1000000 * x' a := by
    simp only [sc, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  have rowBound' (a c : Pin) (cap : ℤ) (h : delta D (b + a) (b + c) ≤ (cap : ℝ) / 1000000) :
      sc (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit a c cap).target -
      sc (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit a c cap).source ≤
      ((DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit a c cap).weight : ℝ) := by
    have hd := hdelta a c
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit, hsc,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap]
    by_cases e : c < a <;> simp only [e, ite_true, ite_false, Int.cast_sub, Int.cast_ofNat, Int.cast_zero] at hd ⊢ <;>
      linarith only [hd, h]
  have edges (e : Exact.Root.IntegerDifferenceClosure.Edge)
      (he : e ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k:=P.size) (0 - 1) W) :
      sc e.target - sc e.source ≤ (e.weight : ℝ) := by
    rcases List.mem_append.mp he with g | p
    · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp g
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      have gb := Classification.OwnerRealizations.gap_bounds D hb (by decide) (M.diagram.rho_lt.trans Root.radius_lt_upperRadius) (b + a)
      rw [← DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.unit M hb (b + a)] at gb
      have hba1 : b + a + 1 = b + (a + 1) := by abel
      rw [hba1] at gb
      rcases ha with rfl | rfl
      · apply rowBound'
        norm_num [maxTurn] at gb ⊢
        linarith only [gb.2]
      · have hd := hdelta a (a + 1)
        simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.backward, hsc,
          DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap]
        by_cases hlt : a + 1 < a <;> simp only [hlt, ite_true, ite_false, Int.cast_ofNat, Int.cast_zero] at hd ⊢ <;>
          linarith only [hd, gb.1]
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp p
      let a0 : Pin := (0 - 1 : Pin) + (DiskCovering.N30.Lower.B16.Individual.prefixSum W i.val : Pin)
      let k := finRotate P.size i
      let xx := DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full i
      let yy := DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full k
      have v := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.physical M P T hb hm i
      have hba0 : b + a0 = DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.start M P hb i := by
        rw [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.first M P T hb i]
        dsimp only [a0, b, DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.origin]
        abel
      have hone : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.support M P hb i = b + (a0 + (1 + xx : ℕ)) := by
        rw [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.endpoint M P T hb i]
        have hst : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.support M P hb (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i) =
            b + a0 + 1 := by
          rw [hba0]; dsimp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.start]; abel
        rw [hst]; dsimp only [xx]; push_cast; abel
      have htwo : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.support M P hb k = b + (a0 + (1 + xx + yy : ℕ)) := by
        have prev : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P k = i := (finRotate P.size).symm_apply_apply i
        rw [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.endpoint M P T hb k, prev, hone]
        dsimp only [yy]; push_cast; abel
      simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.rows,
        DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.digit M P T, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · apply rowBound'
        change delta D (b + a0) (b + (a0 + (1 + xx : ℕ))) ≤ (226961 : ℝ) / 1000000
        rw [hba0, ← hone]
        simpa only [Classification.OwnerWindows.LengthBand.cap, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow, Int.cast_ofNat,
          show (10:ℝ)^6=1000000 by norm_num] using v.single
      · apply rowBound'
        change delta D (b + a0) (b + (a0 + (1 + xx + yy : ℕ))) ≤ (337280 : ℝ) / 1000000
        rw [hba0, ← htwo]
        simpa only [Classification.OwnerWindows.LengthBand.cap, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow, Int.cast_ofNat,
          show (10:ℝ)^6=1000000 by norm_num] using v.double
  have hbound (i j : Pin) : sc j.val - sc i.val ≤ ((2000000 : ℤ) : ℝ) := by
    have q := actual_window_upper D hb (b + i) (b + j)
    have n : steps (b + i) (b + j) ≤ 15 := (by decide : ∀ u v : Pin, steps u v ≤ 15) (b + i) (b + j)
    have nn : (steps (b + i) (b + j) : ℝ) ≤ 15 := by exact_mod_cast n
    have hd := hdelta i j
    rw [hsc, hsc]
    by_cases e : j < i <;> norm_num [maxTurn, e] at q hd ⊢ <;> linarith only [q, nn, hd]
  apply initial_valid (rotateCollar F)
  intro i j
  have hs := Exact.Root.IntegerDifferenceClosure.sound (B:=16) 2000000
    (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k:=P.size) (0 - 1) W) sc hbound edges i j
  simpa only [hsc, mul_sub] using hs

include hb in
theorem physical [NeZero P.size] (hm:M.diagram.m≤30) (zero:ears D=0) (i j:Fin P.size) (f:M.diagram.Face)
    (one:P.vertex i∈f.val) (two:P.vertex j∈f.val):permit 0 W i j=true:=by
  let b : Pin := (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb
  let a:=left 0 W i
  let z:=right 0 W j
  let q:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k:=P.size) 0 W
  let top:ℤ:=337280000-(if z<a then 1000000000 else 0)
  unfold permit permitAt
  dsimp only
  split
  · rename_i short
    apply decide_eq_true
    change 0≤top+bound q z a
    obtain ⟨F,profile⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.physical M P T hb hm zero
    let F0 := rotateCollar F
    have initialF := rotate_initial_valid M P T hb hm profile
    have reverse := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.extended F0
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.all_from F0 initialF) z a
    change 1000000000*(F0.x a - F0.x z) ≤ (bound q z a : ℝ) at reverse
    have hshort : steps (left b W i) (right b W j) ≤ 9 := by
      rw [left_shift, right_shift, steps_shift]; exact short
    have cap := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.chordBound M P T hb (i, j) f one two hshort
    rw [left_shift, right_shift] at cap
    have hdelta := rotateCollar_delta F a z
    rw [profile (b + z), profile (b + a)] at hdelta
    have forward : 1000000000 * (F0.x z - F0.x a) ≤ (top : ℝ) := by
      change delta D (b + a) (b + z) ≤ 337280000 / 1000000000 at cap
      by_cases seam : z < a <;> norm_num [F0, top, delta, seam] at cap hdelta ⊢ <;> linarith only [cap, hdelta]
    have nonneg : (0 : ℝ) ≤ (top : ℝ) + (bound q z a : ℝ) := by linarith only [forward, reverse]
    exact_mod_cast nonneg
  · rfl

include hb in
theorem eleven (hm:M.diagram.m=30) (hk:P.size=11) (m:Fin 2297) (V:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original m)):
    Rule (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode m) DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk V.start V.action) := by
  let : NeZero P.size:=⟨by omega⟩
  intro a rev i j f member one two
  let g₀ : Fin 11:=V.start+⟨(V.action/12)%11, Nat.mod_lt _ (by decide)⟩
  let b₀:=decide ((V.action/6)%2=1)
  let g:=turn g₀ b₀ a
  let b:=Bool.xor b₀ rev
  have order:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.slot V.start V.action=turn g₀ b₀:=by
    funext j
    by_cases flipped:(V.action/6)%2=1 <;> simp [DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.slot,turn,g₀,b₀,flipped]
  have sync (t:Fin 11):DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.slot V.start V.action (turn a rev t)=turn g b t:=
    (congrFun order _).trans (combine g₀ a b₀ rev t)
  have atSite (t:Fin 11):V.point (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (turn a rev t))=P.vertex ((turn g b t).cast hk.symm):=
    (V.rim_order _).trans (congrArg (fun l:Fin 11=>P.vertex (l.cast hk.symm)) (sync t))
  have real:f.image V.point∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q:=V.originalFaces ▸ Finset.mem_image_of_mem _ member
  let actual:M.diagram.Face:=⟨f.image V.point,(Finset.mem_filter.mp real).1⟩
  have atFirst:P.vertex ((turn g b i).cast hk.symm)∈actual.val:=by
    rw [←atSite i];exact Finset.mem_image_of_mem _ one
  have atLast:P.vertex ((turn g b j).cast hk.symm)∈actual.val:=by
    rw [←atSite j];exact Finset.mem_image_of_mem _ two
  have trace:W=List.ofFn (fun t:Fin 11=>DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk V.start V.action (turn a rev (inverse g b t))):=by
    rw [DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.original_digits M P T hk]
    apply congrArg List.ofFn
    funext t
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word,sync,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage.turn_inverse]
  refine ⟨g,b,?_⟩
  have first:=physical M P T hb hm.le (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) _ _ actual atFirst atLast
  have last:=physical M P T hb hm.le (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) _ _ actual atLast atFirst
  rw [trace,cast_permit hk] at first last
  exact ⟨first,last⟩

include hb in
theorem twelve (hm:M.diagram.m=30) (hk:P.size=12) (spine:Classification.TwoFanJunctions.Spine D Q)
    (m:Fin 814) (s:Fin 12) (n:ℕ)
    (actualFaces:(DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk spine (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move s n j)))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q):
    Rule (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m) DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) := by
  let : NeZero P.size:=⟨by omega⟩
  intro a rev i j f member one two
  let g₀ : Fin 12:=s+⟨(n/4)%12, Nat.mod_lt _ (by decide)⟩
  let b₀:=decide ((n/2)%2=1)
  let g:=turn g₀ b₀ a
  let b:=Bool.xor b₀ rev
  let v:=fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk spine (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move s n j)
  have order:DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.slot s n=turn g₀ b₀:=rfl
  have rim (j:Fin 12):v (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell j)=P.vertex ((DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.slot s n j).cast hk.symm):=by
    unfold v
    rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move_shell]
    exact dite_eq_left (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.slot s n j).isLt
  have sync (t:Fin 12):DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.slot s n (turn a rev t)=turn g b t:=
    (congrFun order _).trans (combine g₀ a b₀ rev t)
  have atSite (t:Fin 12):v (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (turn a rev t))=P.vertex ((turn g b t).cast hk.symm):=
    (rim _).trans (congrArg (fun l:Fin 12=>P.vertex (l.cast hk.symm)) (sync t))
  have real:f.image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q:=actualFaces ▸ Finset.mem_image_of_mem _ member
  let actual:M.diagram.Face:=⟨f.image v,(Finset.mem_filter.mp real).1⟩
  have atFirst:P.vertex ((turn g b i).cast hk.symm)∈actual.val:=by
    rw [←atSite i];exact Finset.mem_image_of_mem _ one
  have atLast:P.vertex ((turn g b j).cast hk.symm)∈actual.val:=by
    rw [←atSite j];exact Finset.mem_image_of_mem _ two
  have trace:W=List.ofFn (fun t:Fin 12=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n (turn a rev (inverse g b t))):=by
    rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.original_digits M P T hk]
    apply congrArg List.ofFn
    funext t
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word,sync,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage.turn_inverse]
  refine ⟨g,b,?_⟩
  have first:=physical M P T hb hm.le (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) _ _ actual atFirst atLast
  have last:=physical M P T hb hm.le (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) _ _ actual atLast atFirst
  rw [trace,cast_permit hk] at first last
  exact ⟨first,last⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareTransfer
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.LimitDiagram Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareLedger
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue (Z)
open DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement
open scoped BigOperators Classical Topology
noncomputable section

variable {n:ℕ} {ρ:ℝ} (G E:Diagram n ρ) (eq:shape E=shape G)

def site (z:Fin G.val.m):Fin E.val.m:=Fin.cast E.property.symm (Fin.cast G.property z)

include eq in
theorem copy (f:G.val.Face):∃g:E.val.Face,labels E g=labels G f:=by
  have mem:labels G f∈(shape G).1:=Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [←eq] at mem
  obtain ⟨g,_,yes⟩:=Finset.mem_image.mp mem
  exact ⟨g,yes⟩

def face (f:G.val.Face):E.val.Face:=Classical.choose (copy G E eq f)

theorem synced (f:G.val.Face):labels E (face G E eq f)=labels G f:=Classical.choose_spec (copy G E eq f)

theorem hit (f:G.val.Face) (z:Fin G.val.m):site G E z∈(face G E eq f).val ↔ z∈f.val:=by
  rw [←B15.PositiveCells.StarSamples.at_vertex E,←B15.PositiveCells.StarSamples.at_vertex G,synced]
  simp only [site,Fin.cast_cast]

include eq in
theorem freeze (k:K) (H:DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareBill.Frame G.val k):∃A:DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareBill.Frame E.val k,
    ∀i:Face,labels E (A.F i)=labels G (H.F i):=by
  let w:=fun z:Z=>site G E (H.v z)
  let f:=fun i:Face=>face G E eq (H.F i)
  have inject:Function.Injective f:=by
    intro i j same
    have e:=congrArg (labels E) same
    simp only [f,synced] at e
    exact H.F.injective (B15.PositiveCells.StarSamples.injective G e)
  have onto:Function.Surjective (site G E):=by
    intro x;exact ⟨site E G x,Fin.ext rfl⟩
  have tags (i:Face):(f i).val=(tri k i).image w:=by
    ext x
    obtain ⟨z,rfl⟩:=onto x
    rw [show site G E z∈(f i).val ↔ z∈(H.F i).val from hit G E eq _ _,H.tags]
    simp only [Finset.mem_image]
    exact ⟨fun ⟨u,iu,e⟩=>⟨u,iu,congrArg (site G E) e⟩,fun ⟨u,iu,e⟩=>⟨u,iu,Fin.ext (by simpa [w,site] using congrArg Fin.val e)⟩⟩
  have free (j:Fin 2):w (deep j)∉unitBoundaryCells E.val.center:=by
    let x:=Fin.cast G.property (H.v (deep j))
    intro member
    have e:Fin.cast E.property.symm x∈unitBoundaryCells E.val.center:=member
    obtain ⟨i,b,own⟩:=(B15.PositiveCells.StarSamples.owner_code E x).mpr e
    rw [eq] at own
    exact H.interior j (by simpa [x] using (B15.PositiveCells.StarSamples.owner_code G x).mp ⟨i,b,own⟩)
  have stars (j:Fin 2):(inc k j).image f=DiskCovering.N30.Lower.B16.StarFaceGeometry.star E.val.center (w (deep j)):=by
    ext v
    obtain ⟨g,tagsG⟩:=copy E G eq.symm v
    have rebind:face G E eq g=v:=B15.PositiveCells.StarSamples.injective E ((synced G E eq g).trans tagsG)
    rw [←rebind,DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star]
    change _ ↔ site G E (H.v (deep j))∈(face G E eq g).val
    rw [hit,←DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star,←H.links]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a,ha,e⟩
      have v':=congrArg (labels E) e
      simp only [f,synced] at v'
      exact ⟨a,ha,B15.PositiveCells.StarSamples.injective G v'⟩
    · rintro ⟨a,ha,e⟩
      exact ⟨a,ha,congrArg (face G E eq) e⟩
  exact ⟨⟨w,⟨f,inject⟩,tags,free,stars⟩,fun i=>synced G E eq (H.F i)⟩

variable {α:ℝ} (M:StrictModel α)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=12)
structure Mount (k:K) where
  point : Z ↪ Fin M.diagram.m
  inside : ∀i:J,point (deep i)∈deepSites M.diagram.center
  originalFaces : (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original k).image (Finset.image point)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)

theorem place (spine:Classification.TwoFanJunctions.Spine D (originalBlock M.root)) (k:K) (s:DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.I) (n:ℕ)
    (actual:(DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original k).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk spine (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move s n j)))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)) : Nonempty (Mount M k) := by
  let v:=fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk spine (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move s n j)
  have injection:Function.Injective v:=(DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex_inj M P hk spine).comp (DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.move_bij s n)
  refine ⟨⟨⟨v,injection⟩,?_,actual⟩⟩
  intro i
  rw [spine.deep]
  fin_cases i <;> by_cases swap:n%2=1 <;> simp [v,deep,DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move,DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex,swap]

variable (k:K) (S:Mount M k)

include T S in
theorem physical (live:0<debit k):∃A:DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareBill.Frame D k,
    Finset.univ.image A.F=DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (interiorSites M.diagram.center):=by
  have report:=verified k live
  have ids:(Finset.univ.image (tri k)).image (Finset.image S.point)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root):=by rw [report.1,S.originalFaces]
  have present (i:Face):(tri k i).image S.point∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root):=
    ids ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let F:=fun i:Face=>(⟨(tri k i).image S.point,(Finset.mem_filter.mp (present i)).1⟩:M.diagram.Face)
  have all:Finset.univ.image F=DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (interiorSites M.diagram.center):=by
    ext g
    rw [←T.full]
    have on : g∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (originalBlock M.root) ↔ g.val∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root):=by
      simp [DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces,DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets,g.prop]
    rw [on,←ids,Finset.image_image]
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨i,e⟩=>⟨i,congrArg Subtype.val e⟩,fun ⟨i,e⟩=>⟨i,Subtype.ext e⟩⟩
  have count:(Finset.univ.image F).card=(Finset.univ:Finset Face).card:=by
    have sz:=T.marked.shape.faces
    rw [←DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq D] at sz
    rw [all,←T.full]
    have cnt:=T.marked.shape.partition
    have cut:=T.partition
    have twoLe : 2≤(deepSites M.diagram.center).card := by
      have sub : ({S.point (deep 0),S.point (deep 1)}:Finset (Fin M.diagram.m))⊆deepSites M.diagram.center := by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl <;> exact S.inside _
      have hc:=Finset.card_le_card sub
      rw [Finset.card_pair (S.point.injective.ne (by decide : deep 0≠deep 1))] at hc
      exact hc
    have le14 : (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (originalBlock M.root)).card≤14 := by
      rw [T.full,←all]
      exact Finset.card_image_le.trans (by simp)
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  have fi:Function.Injective F:=fun i j h=>Finset.card_image_iff.mp count (Finset.mem_univ i) (Finset.mem_univ j) h
  have stars (j:Fin 2):(inc k j).image F=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (S.point (deep j)):=by
    ext g
    rw [DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star]
    have h (i:Face):S.point (deep j)∈(F i).val ↔ deep j∈tri k i:=by
      change S.point (deep j)∈(tri k i).image S.point ↔ _
      rw [Finset.mem_image]
      exact ⟨fun ⟨u,hu,e⟩=>S.point.injective e ▸ hu,fun h=>⟨_,h,rfl⟩⟩
    constructor
    · intro member
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp member
      exact (h i).mpr (Finset.mem_filter.mp hi).2
    · intro member
      have inner:=at_deep D (S.inside j) member
      have belongs:g∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (interiorSites M.diagram.center):=by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(core_iff D g).mp inner⟩
      obtain ⟨i,_,e⟩:=Finset.mem_image.mp (all.symm ▸ belongs)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h i).mp (e.symm ▸ member)⟩,e⟩
  exact ⟨⟨S.point,⟨F,fi⟩,fun _=>rfl,fun j=>mem_interiorSites.mp (Finset.mem_sdiff.mp (S.inside j)).1,stars⟩,all⟩

include T S in
/-- The full normalized area estimate holds on every diagram of the same
frozen trace, so its currency is the squared minimum radius in the limit. -/
theorem credit : PhysicalCredit M (debit k) := by
  by_cases live:0<debit k
  · obtain ⟨G,all⟩:=physical M P T k S live
    have seed:∃H:DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareBill.Frame (original M).val k,Finset.univ.image H.F=DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces (original M).val.center (interiorSites (original M).val.center):=by
      rw [M.trace_initial];exact ⟨G,all⟩
    obtain ⟨H,core⟩:=seed
    let tag:=fun i:Face=>labels (original M) (H.F i)
    have sample (t:ℕ):(∑i:Face,B15.PositiveCells.StarSamples.value (points (M.trace t)) (tag i))≤
        (14*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)-(debit k:ℝ)/1000)*(M.trace t).val.rho^2:=by
      obtain ⟨B,bind⟩:=freeze (original M) (M.trace t) (M.frozen t) k H
      have atFace (i:Face):B15.PositiveCells.StarSamples.value (points (M.trace t)) (tag i)=
          DiskCovering.N30.Lower.B16.StarFaceGeometry.area (B.F i) (M.trace t).val.rho*(M.trace t).val.rho^2:=by
        rw [show tag i=labels (M.trace t) (B.F i) from (bind i).symm]
        exact B15.PositiveCells.StarSamples.sample_value _ _
      simp_rw [atFace];rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareBill.budget _ k B live) (sq_nonneg _)
    have cont:Continuous (fun p:Slot M.count→Point=>∑i:Face,B15.PositiveCells.StarSamples.value p (tag i)):=by
      fun_prop [B15.PositiveCells.StarSamples.value,sites,orient,cross,vsub]
    have cap:=le_of_tendsto_of_tendsto' ((cont.tendsto _).comp M.trace_points)
      (tendsto_const_nhds.mul (M.trace_minimum.pow 2)) sample
    have same (i:Face):B15.PositiveCells.StarSamples.value M.positions (tag i)=B15.PositiveCells.OriginalRows.originalArea M (H.F i):=by
      simp only [tag,B15.PositiveCells.StarSamples.value,labels,B15.PositiveCells.OriginalRows.originalArea,originalCenter,←M.trace_sites]
    change (∑i:Face,B15.PositiveCells.StarSamples.value M.positions (tag i))≤
      (14*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)-(debit k:ℝ)/1000)*(optimalRadius M.count)^2 at cap
    simp_rw [same] at cap
    apply Exists.intro _;apply Exists.intro (debit k)
    refine ⟨Payment.central _ ?_,le_rfl⟩
    rw [coreDeficit,←core,Finset.sum_image H.F.injective.injOn,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    linarith only [cap]
  · have zero:debit k=0:=by omega
    rw [zero];exact credit_zero M

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareTransfer
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveCapPrices
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches
open DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement
open scoped Classical
noncomputable section

def Clear (k : Fin 814) (w : I→ℕ) : Prop :=
  ∀(p : DiskCovering.N30.Lower.B16.SingleCap.Price),p∈DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.rows → p.ring.k=12 → p.ring.debit≤DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.payment k →
    ∀(g : I) (b : Bool),digits 12 p.ring.code=ordered w g b →
      ({name g b false p.a,name g b false p.b,name g b false p.c}:Finset Z)∉original k

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=12)

include T in
theorem clear (hm : M.diagram.m=30) (hb : M.diagram.B=16) (S : Spine M.diagram Q) (k : Fin 814) (s : I) (n : ℕ)
    (actual : (original k).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (move s n j)))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q) (restriction : DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.Restrictions M P T.full) :
    Clear k (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) := by
  intro p mem size debit g b word inside
  let v:=fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (move s n j)
  obtain ⟨a,back,sync⟩:=align (s+⟨(n/4)%12, Nat.mod_lt _ (by decide)⟩) g (decide ((n/2)%2=1)) b
  let start:=a.cast hk.symm
  let R:=Individual.CyclicPlacement.patch P start
  have spoken:=word.trans (read M P T hk hm hb s g a n b back sync)
  have call:=restriction start back p mem (size.trans hk.symm) (by simpa only [size] using spoken)
  have eq (j:ℕ) (small:j<12) : R.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.Price.slot p back j))=v (name g b false j) := by
    rw [name,dite_eq_left small]
    change R.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot p.ring.k back j))=_
    rw [size]
    exact shell_position M P hk S s g a n b back sync j small
  let corners:Finset Z:={name g b false p.a,name g b false p.b,name g b false p.c}
  have h : corners.image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := actual ▸ Finset.mem_image_of_mem _ inside
  let f:M.diagram.Face:=⟨corners.image v,(Finset.mem_filter.mp h).1⟩
  have shape:=(DiskCovering.N30.Lower.B16.SingleCap.conditions (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.accepted mem)).face
  rw [size] at shape
  have seen : Incides (D:=M.diagram) R (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.Price.slot p back p.a) (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.Price.slot p back p.b) (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.Price.slot p back p.c) := by
    refine ⟨f,?_,?_,?_⟩
    · rw [eq p.a (shape.1.trans (shape.2.1.trans shape.2.2))]
      exact Finset.mem_image_of_mem _ (by simp [corners])
    · rw [eq p.b (shape.2.1.trans shape.2.2)]
      exact Finset.mem_image_of_mem _ (by simp [corners])
    · rw [eq p.c shape.2.2]
      exact Finset.mem_image_of_mem _ (by simp [corners])
  obtain ⟨F,c,tax,limit⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.credit M P T hk S k s n actual
  exact call seen ⟨F,c,tax,debit.trans limit⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveCapPrices
end
