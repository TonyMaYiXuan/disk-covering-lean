module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily
public import DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport
public import DiskCovering.N27.Lower.Residual.PhaseClosure.JointPathExclusion

@[expose] public section

/-! Shared finite dispatch semantics. A graph exit excludes every actual
realization after a single global owner frame, and is upward closed under
inclusion of necessary edges. All source arms and auxiliary paths retain
one composed site map. Saved frontier exits must supply this same semantic
exclusion; membership in a saved table alone is never an exit. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch

open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual.SourcePathDomain
open DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport

def Included {B m : ℕ} (g h : Target B m) : Prop :=
  g.owner=h.owner ∧ ∀ a b, g.edge a b=true → h.edge a b=true

instance {B m : ℕ} (g h : Target B m) : Decidable (Included g h) := by
  unfold Included; infer_instance

def checkIncluded {B m : ℕ} (g h : Target B m) : Bool := decide (Included g h)

def Excluded {n m : ℕ} (g : Target (n+1) m) : Prop :=
  ∀ {R : ℝ} (C : ActualCompetitor R) (hcount : C.ownerCycle.count=n+1)
    {l : ℕ} (actual : Target (n+1) l) (outer : Fin (n+1)) (reverse : Bool),
    DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport.Relabel g actual outer reverse →
    Realization C hcount actual → False

theorem included_refl {B m : ℕ} (g : Target B m) : Included g g :=
  ⟨rfl,fun _ _ h => h⟩

theorem included_trans {B m : ℕ} {g h k : Target B m}
    (gh : Included g h) (hk : Included h k) : Included g k :=
  ⟨gh.1.trans hk.1,fun a b hab => hk.2 a b (gh.2 a b hab)⟩

def restrict {n m l : ℕ} {g h : Target (n+1) m} {actual : Target (n+1) l}
    (inc : Included g h) {outer : Fin (n+1)} {reverse : Bool}
    (r : DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport.Relabel h actual outer reverse) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport.Relabel g actual outer reverse where
  label := r.label
  injective := r.injective
  owner := by intro i; rw [inc.1]; exact r.owner i
  edge := fun a b hab => r.edge a b (inc.2 a b hab)

@[simp] theorem restrict_same_site {n m l : ℕ} {g h : Target (n+1) m}
    {actual : Target (n+1) l} (inc : Included g h) {outer : Fin (n+1)} {reverse : Bool}
    (r : DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport.Relabel h actual outer reverse) (v : Fin m) :
    (restrict inc r).label v=r.label v := rfl

theorem mono {n m : ℕ} {g h : Target (n+1) m}
    (inc : Included g h) (hg : Excluded g) : Excluded h := by
  intro R C hcount l actual outer reverse r I
  exact hg C hcount actual outer reverse (restrict inc r) I

theorem source {n m : ℕ} {g : Target (n+1) m} (hB : n+1=16 ∨ n+1=17)
    {d : Data} {inner : Fin (n+1)} {reverse : Bool}
    (t : DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport.Certificate d g (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame inner reverse))
    (ht : t.check=true) (hd : DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.Excluded n d) : Excluded g := by
  intro R C hcount l actual outer ro r I
  exact r.excludes hB t ht hd I

theorem paired {n m : ℕ} {g : Target (n+1) m} (hB : n+1=16 ∨ n+1=17)
    {d auxiliary : Data} {inner : Fin (n+1)} {reverse : Bool}
    (t : DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport.Certificate d g (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame inner reverse))
    (u : DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport.Certificate auxiliary g (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame inner reverse))
    (ht : t.check=true) (hu : u.check=true) (same : t.center=u.center)
    (hd : DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.Excluded n d auxiliary) : Excluded g := by
  intro R C hcount l actual outer ro r I
  have ht' : (r.transport t).check=true :=
    decide_eq_true (r.transport_valid hB t (of_decide_eq_true ht))
  have hu' : (r.transport u).check=true :=
    decide_eq_true (r.transport_valid hB u (of_decide_eq_true hu))
  apply hd C hcount (FrameGraphTransport.Relabel.composedFrame outer inner ro reverse)
    (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame_checked hB _ _) ((r.transport t).incidence ht' I)
    ((r.transport u).incidence hu' I)
  change (fun v => I.site (r.label (t.center v))) =
    (fun v => I.site (r.label (u.center v)))
  rw [same]

theorem path {n m : ℕ} {g : Target (n+1) m} (hB : n+1=16 ∨ n+1=17)
    (auxiliary : Data) (rules : List (DiskCovering.N27.Lower.Residual.PhaseClosure.JointPathExclusion.Rule (n+1) auxiliary))
    (hc : DiskCovering.N27.Lower.Residual.PhaseClosure.JointPathExclusion.check auxiliary rules=true)
    {inner : Fin (n+1)} {reverse : Bool}
    (t : DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport.Certificate auxiliary g (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame inner reverse))
    (ht : t.check=true) : Excluded g :=
  source hB t ht (DiskCovering.N27.Lower.Residual.PhaseClosure.JointPathExclusion.framed_excluded auxiliary rules hc)

/-- An executable family gate over the actual finite domain. The selector
names a retained original exit; an out-of-range/default lookup cannot be
hidden because the finite selector and actual inclusion are both checked. -/
def checkCover {B m count exits : ℕ} (domain : Fin count → Target B m)
    (allowed : Fin count → Bool) (exit : Fin exits → Target B m)
    (select : Fin count → Fin exits) : Bool :=
  (List.finRange count).all (fun i => !allowed i || checkIncluded (exit (select i)) (domain i))

theorem checkCover_sound {B m count exits : ℕ} (domain : Fin count → Target B m)
    (allowed : Fin count → Bool) (exit : Fin exits → Target B m)
    (select : Fin count → Fin exits) (hc : checkCover domain allowed exit select=true)
    (i : Fin count) (hi : allowed i=true) : Included (exit (select i)) (domain i) := by
  have h := List.all_eq_true.mp hc i (List.mem_finRange i)
  simpa only [hi,Bool.not_true,Bool.false_or,checkIncluded,decide_eq_true_eq] using h

theorem covered_excluded {n m count exits : ℕ} (domain : Fin count → Target (n+1) m)
    (allowed : Fin count → Bool) (exit : Fin exits → Target (n+1) m)
    (select : Fin count → Fin exits) (hc : checkCover domain allowed exit select=true)
    (he : ∀ j, Excluded (exit j)) (i : Fin count) (hi : allowed i=true) :
    Excluded (domain i) :=
  mono (checkCover_sound domain allowed exit select hc i hi) (he (select i))








end DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch
