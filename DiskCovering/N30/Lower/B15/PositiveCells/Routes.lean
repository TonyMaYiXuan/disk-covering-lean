module

public import DiskCovering.N30.Lower.B15.PositiveCells.PinNeighbors

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Basic (cross dot sqNorm sqNorm_pos vsub)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)

def IsSite (x : Point) : Prop := ∃ j,(scaled M).c j=x

include H in
private theorem alternating {x y : Point} (h : LoadedStep (scaled M) w x y) :
    IsSite M y ↔ ¬IsSite M x := by
  obtain ⟨l,hl,hxy|hyx⟩:=h
  · obtain ⟨rfl,rfl⟩:=hxy
    have ht : ¬IsSite M (tip (scaled M) l) := by
      rintro ⟨i,hi⟩
      exact loaded_tip_not_site M H l hl i hi.symm
    have hs : IsSite M ((scaled M).c (site l)):=⟨site l,rfl⟩
    simp [ht,hs]
  · obtain ⟨rfl,rfl⟩:=hyx
    have ht : ¬IsSite M (tip (scaled M) l) := by
      rintro ⟨i,hi⟩
      exact loaded_tip_not_site M H l hl i hi.symm
    have hs : IsSite M ((scaled M).c (site l)):=⟨site l,rfl⟩
    simp [ht,hs]

def rodDelta {m : ℕ} (z : Fin (m+1)→Point) (e : Fin m) : Point :=
  vsub (z e.succ) (z e.castSucc)

/-- One fixed oriented frame orders every vertex and all complete rods of the
same physical path. The slope is horizontal displacement over vertical rise. -/
def SweepOrder {m : ℕ} (z : Fin (m+1)→Point) : Prop :=
  ∃ n : Point,n≠(0,0) ∧ StrictMono (fun j=>cross n (z j)) ∧
    Monotone (fun e=>dot n (rodDelta z e)/cross n (rodDelta z e))

theorem SweepOrder.injective {m : ℕ} {z : Fin (m+1)→Point} (order : SweepOrder z) :
    Function.Injective z := by
  obtain ⟨n,_,rises,_⟩:=order
  intro a b same
  exact rises.injective (congrArg (cross n) same)

/-- All successive or nonconsecutive forward rod directions are clockwise
ordered in the original plane. This is invariant under the sweep rotation. -/
theorem SweepOrder.clockwise {m : ℕ} {z : Fin (m+1)→Point} (order : SweepOrder z)
    (e f : Fin m) (ef : e≤f) : cross (rodDelta z e) (rodDelta z f)≤0 := by
  obtain ⟨n,hn,rises,slopes⟩:=order
  have pos (a : Fin m) : 0<cross n (rodDelta z a) := by
    have step:=rises (show a.castSucc<a.succ by exact Fin.lt_def.mpr (Nat.lt_succ_self _))
    have eq : cross n (rodDelta z a)=cross n (z a.succ)-cross n (z a.castSucc):=by
      dsimp [cross,rodDelta,vsub];ring
    rw [eq];exact sub_pos.mpr step
  have order':=(div_le_div_iff₀ (pos e) (pos f)).mp (slopes ef)
  have id : sqNorm n*cross (rodDelta z e) (rodDelta z f)=
      dot n (rodDelta z e)*cross n (rodDelta z f)-dot n (rodDelta z f)*cross n (rodDelta z e):=by
    dsimp [dot,cross,sqNorm];ring
  have cap : sqNorm n*cross (rodDelta z e) (rodDelta z f)≤0:=by
    rw [id];linarith only [order']
  exact nonpos_of_mul_nonpos_right cap (sqNorm_pos n hn)

/-- A finite directed path of real positive rods, using the two actual
facing owner legs to fix its cone. Vertices of the path may repeat. -/
structure GapRoute (w : Leg (original M).val → ℝ) (i : Fin (original M).val.B) (t : ℕ) where
  steps : ℕ
  z : Fin (steps+1) → Point
  first : z 0=(scaled M).q i
  last : z (Fin.last steps)=(scaled M).q (afterPin M i t)
  loaded : ∀ e : Fin steps,LoadedStep (scaled M) w (z e.castSucc) (z e.succ)
  cone : let s:=scaled M
    let j:=afterPin M i t
    ∀ e : Fin steps,InRodCone (vsub (s.c (site (.inr (i,true)))) (s.q i))
      (vsub (s.q j) (s.c (site (.inr (j,false))))) (vsub (z e.succ) (z e.castSucc))

include H in
theorem even_route {i : Fin (original M).val.B} {t : ℕ} (p : GapRoute M w i t) :
    ∃ a,p.steps=2*a := by
  have notPin (j : Fin (original M).val.B) : ¬IsSite M ((scaled M).q j) := by
    rintro ⟨v,hv⟩
    exact pin_not_site M j v hv.symm
  have odd (k : ℕ) : ∀ hk : k≤p.steps, IsSite M (p.z ⟨k,by omega⟩) ↔ k%2=1 := by
    induction k with
    | zero =>
      intro hk
      change IsSite M (p.z 0) ↔ _
      simp [p.first,notPin]
    | succ k ih =>
      intro hk
      let e:Fin p.steps:=⟨k,by omega⟩
      have h:=alternating M H (p.loaded e)
      change IsSite M (p.z e.succ) ↔ _
      have hih : IsSite M (p.z e.castSucc) ↔ k%2=1 := ih ((Nat.le_succ k).trans hk)
      rw [h,hih]
      omega
  have hh:=odd p.steps le_rfl
  change IsSite M (p.z (Fin.last p.steps)) ↔ _ at hh
  rw [p.last] at hh
  have h0:=notPin (afterPin M i t)
  have hodd : p.steps%2≠1 := fun h1 => h0 (hh.mpr h1)
  exact ⟨p.steps/2,by omega⟩

include hB H in
/-- A gap containing at least one intervening unloaded switch has no
directed cone route of any length. The two-step possibility is ruled out
on the original labels and odd lengths by actual site/witness alternation. -/
theorem no_gap_route (i : Fin (original M).val.B) (t : ℕ) (ht : 2≤t) (ht' : t≤15)
    (hi : 0<radialWeight (scaled M) w i)
    (hj : 0<radialWeight (scaled M) w (afterPin M i t))
    (empty : ∀ k : ℕ,0<k → k<t → radialWeight (scaled M) w (afterPin M i k)≤0) :
    ¬Nonempty (GapRoute M w i t) := by
  rintro ⟨p⟩
  have bound := gap_count M hB H i t ht' empty
  obtain ⟨a,ha⟩:=even_route M H p
  obtain ⟨steps,z,first,last,loaded,cone⟩:=p
  change steps=2*a at ha
  subst steps
  by_cases h : 2≤a
  · obtain ⟨k,hk⟩ : ∃ k,t=k+2 := ⟨t-2,by omega⟩
    subst t
    exact no_consecutive_gap_path M hB H i k a ht' h hi hj empty z ⟨first,last⟩ loaded cone
  · have ha1 : a≤1 := by omega
    interval_cases a
    · have eqn : z 0=(scaled M).q (afterPin M i t) := last
      have he := positive_switch_injective M hB (first.symm.trans eqn)
      have hb : (original M).val.B=15 := by rw [show (original M).val=M.diagram from M.trace_initial,hB]
      have inj:=sweep_inj M i 15 (by rw [hb])
      have eqt:=inj (x₁:=0) (Finset.mem_range.mpr (by omega)) (x₂:=t) (Finset.mem_range.mpr (by omega)) he
      omega
    · have l : LoadedStep (scaled M) w (z 0) (z 1) := loaded 0
      have r : LoadedStep (scaled M) w (z 1) (z (Fin.last 2)) := loaded 1
      rw [first] at l
      rw [last] at r
      exact no_two_step_gap M hB H i t ht bound (z 1) l r

end
end DiskCovering.N30.Lower.B15.PositiveCells
