module

public import DiskCovering.N29.Lower.B16.WideWindow
public import DiskCovering.N29.Lower.B16.WindowGraph

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open Residual.Bridge.Receiver.BridgeLeaf (steps rodCount turnLimit liftDiff lifted_short_of_rod lifted_step_bound)
open scoped BigOperators Fin.NatCast
variable {m : ℕ} [NeZero m]
def start (g : Fin m→ℕ) (x : Fin m) : O := ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g x.val:ℕ):O)
def touches (g : Fin m→ℕ) (x : Fin m) (i : O) : Prop :=
  ∃ k : Fin 6,k.val≤g x+1 ∧ i+1=start g x+(k.val:O)
instance (g : Fin m→ℕ) (x : Fin m) (i : O) : Decidable (touches g x i) := by unfold touches;infer_instance

def linked (wide : Bool) (x y : Fin m) : Prop := if wide then x+1=y ∨ y+1=x else x=y
instance (wide : Bool) (x y : Fin m) : Decidable (linked wide x y) := by unfold linked;infer_instance
noncomputable section
open Geometry.Rod.TwoLayerBoundaryCount (length_le_radius_of_sqDist_le)

def dist (a b : Point) := length (vsub a b)
theorem same_face {w a b : Point} {r : ℝ} (hr : 0≤r) (h : sqDist w a≤r^2) (h' : sqDist w b≤r^2) :
    dist a b≤2*r := by
  have l:=length_le_radius_of_sqDist_le hr h
  have l':=length_le_radius_of_sqDist_le hr h'
  unfold dist
  linarith only [length_vsub_triangle a w b,length_vsub_swap a w,l,l']

variable {r : ℝ} {g : Fin m→ℕ}

theorem shell_edge (B : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) (hr : 0≤r) (x : Fin m) :
    dist (B.inner x) (B.inner (x+1))≤2*r := by
  obtain ⟨w,pay⟩:=B.shell x
  exact same_face hr (pay _ (by simp)) (pay _ (by simp))

/-- At the terminal owner, including a zero-size run, take the actual SSO.
Interior owners use the SOO at their own offset in the run. -/
theorem owner_edge (B : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) (hr : 0≤r) (x : Fin m) (k : ℕ) (hk : k≤g x) :
    dist (B.outer (start g x+(k:O))) (B.inner x)≤2*r := by
  have add (u : ℕ) : ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g x.val+u:ℕ):O)=start g x+(u:O) := by simp [start]
  rcases lt_or_eq_of_le hk with inside|rfl
  · obtain ⟨w,pay⟩:=B.rim x k inside
    simp only [add] at pay
    exact same_face hr (pay _ (by simp)) (pay _ (by simp))
  · obtain ⟨w,pay⟩:=B.shell x
    simp only [add] at pay
    exact same_face hr (pay _ (by simp)) (pay _ (by simp))

theorem hand_near (B : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) (hr : 0≤r) {x : Fin m} {i : O} (atFan : touches g x i) :
    dist (B.hand i) (B.inner x)≤3*r := by
  obtain ⟨k,hi,whereAt⟩:=atFan
  obtain ⟨u,near,edge⟩ : ∃ u : O,sqDist (B.outer u) (B.hand i)≤r^2 ∧
      dist (B.outer u) (B.inner x)≤2*r := by
    cases e : k.val with
    | zero =>
      have atEnd : i+1=start g x := by simpa only [e,Nat.cast_zero,add_zero] using whereAt
      refine ⟨i+1,(B.seam i).2,?_⟩
      simpa only [atEnd,Nat.cast_zero,add_zero] using owner_edge B hr x 0 (Nat.zero_le _)
    | succ t =>
      have step : i=start g x+(t:O) := by
        have sum : i+1=(start g x+(t:O))+1 := by simpa only [e,Nat.cast_succ,add_assoc] using whereAt
        exact add_right_cancel sum
      refine ⟨i,(B.seam i).1,?_⟩
      simpa only [step] using owner_edge B hr x t (by omega)
  have h:=length_le_radius_of_sqDist_le hr near
  unfold dist at edge ⊢
  linarith only [length_vsub_triangle (B.hand i) (B.outer u) (B.inner x),length_vsub_swap (B.hand i) (B.outer u),h,edge]

theorem hand_rod (B : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) (hr : 0≤r) (wide : Bool) {x y : Fin m} {i j : O}
    (a : touches g x i) (b : touches g y j) (link : linked wide x y) :
    dist (B.hand i) (B.hand j)≤(rodCount wide:ℝ)*r := by
  have l:=hand_near B hr a
  have h:=hand_near B hr b
  cases wide
  · change x=y at link
    subst y
    dsimp [dist,rodCount] at l h ⊢
    linarith only [l,h,length_vsub_triangle (B.hand i) (B.inner x) (B.hand j),length_vsub_swap (B.hand j) (B.inner x)]
  · change x+1=y ∨ y+1=x at link
    have mid : dist (B.inner x) (B.inner y)≤2*r := by
      rcases link with eq|eq
      · exact eq ▸ shell_edge B hr x
      · rw [dist,length_vsub_swap,←eq];exact shell_edge B hr y
    dsimp [dist,rodCount] at l h mid ⊢
    linarith only [l,h,mid,length_vsub_swap (B.hand j) (B.inner y),
      length_vsub_triangle (B.inner x) (B.inner y) (B.hand j),length_vsub_triangle (B.hand i) (B.inner x) (B.hand j)]
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs
