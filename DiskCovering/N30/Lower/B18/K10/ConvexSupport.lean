module

public import DiskCovering.N30.Lower.B18.K10.Directed

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenConvexSupport
open Root (upperRadius upperRadiusQ)
open Planar.Phases.B18Actual.PhaseBounds Planar.Phases.B18Actual.PhaseLines Four.B18Actual.FourCircle Chords.B18Actual.TenChordSupport
open scoped BigOperators

/-- The selected signed force is split between two independently valid
whole-window supports. Their two nonnegative masses sum to the original
conductance, even when the desired slope lies between signed grid entries. -/
structure Blend where
  left : Offer
  right : Offer
  mass : ℚ
  deriving Inhabited

def alpha (g : Nat) (p : Blend) : ℚ:=(g:ℚ)-p.mass
def coefficient (g : Nat) (p : Blend) := alpha g p*m (line p.left) + p.mass*m (line p.right)
def constant (g : Nat) (p : Blend) := alpha g p*b (line p.left) + p.mass*b (line p.right)
def applies (M : Matrix) (a : Chord) (p : Offer) := Chords.B18Actual.TenChordSupport.valid p &&
  decide ((line p).lo≤lower M a ∧ upper M a≤(line p).hi)
def certified (M : Matrix) (a : Chord) (g : Nat) (p : Blend) :=
  decide (0≤p.mass ∧ p.mass≤(g:ℚ)) && applies M a p.left && applies M a p.right

def slopes (g : Chord→Nat) (mix : Array Blend) := fun a=>coefficient (g a) (mix.getD a.val default)
def offsets (g : Chord→Nat) (mix : Array Blend) := fun a=>constant (g a) (mix.getD a.val default)
def charge (M : Matrix) (u : Chord→ℚ) (flow : Array Int) :=
  fun j : Fin 18=>slopeSum id u j+slopeSum (fun a : Chord=>(DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.windowAt M a).arc) (DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.multiplier flow) j
def threshold (c : Fin 18→ℚ) := (((List.finRange 18).map c).mergeSort (fun x y=>decide (x≤y))).getD 14 0
def estimate (M : Matrix) (u v : Chord→ℚ) (flow : Array Int) :=
  let c:=charge M u flow
  let t:=threshold c
  (∑a,v a)-correction (DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.windowAt M) (DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.multiplier flow)+t+Four.B18Actual.FourAngle.gapCap*∑j,min 0 (c j-t)
def paid (M : Matrix) (g : Chord→Nat) (mix : Array Blend) (flow : Array Int) :=
  (List.finRange 153).all (fun a=>certified M a (g a) (mix.getD a.val default)) &&
  decide ((Planar.Phases.B18Actual.PhaseRods.unit:ℚ)*upperRadiusQ^2<estimate M (slopes g mix) (offsets g mix) flow)

noncomputable section

theorem at_chord (M : Matrix) (a : Chord) (g : Nat) (p : Blend) (ok : certified M a g p=true)
    (x : Fin 18→ℝ) (box : Planar.Phases.B18Actual.PhaseBounds.valid x M) :
    (coefficient g p:ℝ)*time x a+(constant g p:ℝ)≤(g:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time x a):=by
  obtain ⟨rest,right⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨size,left⟩:=Bool.and_eq_true_iff.mp rest
  obtain ⟨nz,bnd⟩:=of_decide_eq_true size
  have pay (q : Offer) (h : applies M a q=true) :
      (m (line q):ℝ)*time x a+(b (line q):ℝ)≤Energy.Graph.RoundedSchurAngles.energy 1 (time x a):=by
    obtain ⟨cert,ends⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨lo,hi⟩:=of_decide_eq_true ends
    obtain ⟨l,r⟩:=Planar.Phases.B18Actual.PhaseBounds.window x M box a
    have l':((line q).lo:ℝ)≤(lower M a:ℝ):=by exact_mod_cast lo
    have r':(upper M a:ℝ)≤((line q).hi:ℝ):=by exact_mod_cast hi
    apply Chords.B18Actual.TenChordSupport.supported q cert
    · dsimp [tick];push_cast;linarith only [l',l]
    · dsimp [tick];push_cast;linarith only [r',r]
  have n0 : 0≤(p.mass:ℝ):=by exact_mod_cast nz
  have n1 : 0≤(alpha g p:ℝ):=by unfold alpha;exact_mod_cast (sub_nonneg.mpr bnd)
  have h0:=mul_le_mul_of_nonneg_left (pay p.left left) n1
  have h1:=mul_le_mul_of_nonneg_left (pay p.right right) n0
  dsimp [coefficient,constant,alpha] at h0 h1 ⊢
  push_cast at *
  linarith only [h0,h1]

theorem lower (M : Matrix) (g : Chord→Nat) (mix : Array Blend) (flow : Array Int) (ok : paid M g mix flow=true)
    (x : Fin 18→ℝ) (box : Planar.Phases.B18Actual.PhaseBounds.valid x M) (pos : ∀j,0≤gaps x j)
    (cap : ∀j,gaps x j≤(Four.B18Actual.FourAngle.gapCap:ℝ)) :
    (Planar.Phases.B18Actual.PhaseRods.unit:ℝ)*upperRadius^2<∑a,(g a:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time x a):=by
  obtain ⟨used,strict⟩:=Bool.and_eq_true_iff.mp ok
  let u:=slopes g mix
  let v:=offsets g mix
  let c:=charge M u flow
  let d:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.multiplier flow
  let win:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.windowAt M
  let t:=threshold c
  have supports:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>at_chord M a (g a) (mix.getD a.val default)
    (List.all_eq_true.mp used a (List.mem_finRange a)) x box)
  rw [Finset.sum_add_distrib] at supports
  change (∑a,((u a:ℝ)*time x (id a)))+(∑a,(v a:ℝ))≤_ at supports
  rw [←slope_account id u x] at supports
  have cuts (a : Chord) : (d a:ℝ)*time x a≤(d a:ℝ)*(side (win a) (d a):ℝ):=by
    obtain ⟨l,h⟩:=Planar.Phases.B18Actual.PhaseBounds.window x M box a
    by_cases sign : 0≤d a
    · simp only [side,sign,↓reduceIte]
      apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast sign)
      dsimp [win,DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.windowAt,tick];push_cast;linarith only [h]
    · simp only [side,sign,↓reduceIte]
      apply mul_le_mul_of_nonpos_left _ (by exact_mod_cast (le_of_not_ge sign))
      dsimp [win,DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.windowAt,tick];push_cast;linarith only [l]
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>cuts a)
  change ∑ a, (d a:ℝ)*time x (win a).arc ≤ ∑ a, (d a:ℝ)*(side (win a) (d a):ℝ) at total
  rw [←slope_account (fun a=>(win a).arc) d x] at total
  have minimum:=Classification.UnifiedKernels.RodResponse.threshold_lower (gaps x) (fun j=>(c j:ℝ)) (Four.B18Actual.FourAngle.gapCap:ℝ)
    (t:ℝ) pos cap (total_gaps x)
  have combine : (∑j,(c j:ℝ)*gaps x j)=
      (∑j,(slopeSum id u j:ℝ)*gaps x j)+(∑j,(slopeSum (fun a=>(win a).arc) d j:ℝ)*gaps x j):=by
    simp only [c,charge,win,d,Rat.cast_add,add_mul,Finset.sum_add_distrib]
  rw [combine] at minimum
  have cmp : (Planar.Phases.B18Actual.PhaseRods.unit:ℝ)*upperRadius^2<(estimate M u v flow:ℝ):=by unfold upperRadius; exact_mod_cast of_decide_eq_true strict
  change _<(((∑a,v a)-correction win d+t+Four.B18Actual.FourAngle.gapCap*∑j,min 0 (c j-t):ℚ):ℝ) at cmp
  unfold correction at cmp
  push_cast at cmp
  linarith only [cmp,minimum,total,supports]
end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenConvexSupport
