module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Layout
public import DiskCovering.N25.Lower.B15.K9.Exterior.NormalizedWindows

@[expose] public section

/-! Short negative circuits use the signed differences of one set of fifteen
original phases. A row pays for one responsibility step, a common shell
site, two adjacent shell sites, or the one true marked outer ear. -/
namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi K9.Exterior.NineExterior
open K9.Exterior.NineExterior.WindowReplay (width scale ticks)
open K9.Exterior.NineExterior.WindowFrame (wrap gap)
open K9.Exterior.SupportOrder.NineExterior
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout
open DoubleFan.Balanced (Anchor Shell Site)
open scoped BigOperators

def sees (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) (i : Shell) (a : Anchor) : Bool :=
  decide (a+1=left w i ∨ K9.Exterior.SupportOrder.NineExterior.Arc.position (left w i) a≤w i)

inductive Step where
  | rise (a : Anchor)
  | back (a : Anchor)
  | same (a b : Anchor) (i : Shell)
  | linked (a b : Anchor) (i j : Shell)
  | ear (a b : Anchor)
  deriving Inhabited

def Step.start : Step → Anchor
  | .rise a | .same a _ _ | .linked a _ _ _ | .ear a _ => a
  | .back a => a+1

def Step.finish : Step → Anchor
  | .rise a => a+1
  | .back a | .same _ a _ | .linked _ a _ _ | .ear _ a => a

def Step.cost (s : Step) : Int :=
  let correction := wrap s.start s.finish*scale
  match s with
  | .rise _ => ticks 0-correction
  | .back a => wrap a (a+1)*scale
  | .same _ _ _ => ticks 2-correction
  | .linked _ _ _ _ => ticks 3-correction
  | .ear _ _ => ticks 1-correction

def fits (a b : Anchor) (k : Fin 4) : Bool :=
  decide ((width a b : Int)*ticks 0+ticks k≤scale)

def Step.paid (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) (m : Option Anchor) : Step → Bool
  | .rise _ | .back _ => true
  | .same a b i => fits a b 2 && sees w i a && sees w i b
  | .linked a b i j => fits a b 3 && decide (i+1=j ∨ j+1=i) && sees w i a && sees w j b
  | .ear a b => fits a b 1 && decide (m=some (a+2) ∧ b=a+3)

def follow (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) (m : Option Anchor) : Anchor → List Step → Anchor → Bool
  | a,[],b => decide (a=b)
  | a,r::rs,b => decide (a=r.start) && r.paid w m && follow w m r.finish rs b

def excludes (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) (m : Option Anchor) (rs : List Step) : Bool :=
  match rs with
  | [] => false
  | r::_ => follow w m r.start rs r.start && decide ((rs.map Step.cost).sum<0)

structure Bounds (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) (marked : Option Anchor) where
  phase : Anchor → ℝ
  nonneg : ∀a b,0≤gap phase a b
  rise : ∀a, gap phase a (a+1)≤(ticks 0 : ℝ)
  same : ∀a b i, fits a b 2=true → sees w i a=true → sees w i b=true →
    gap phase a b≤(ticks 2 : ℝ)
  linked : ∀a b i j, fits a b 3=true → (i+1=j ∨ j+1=i) →
    sees w i a=true → sees w j b=true → gap phase a b≤(ticks 3 : ℝ)
  ear : ∀a b, fits a b 1=true → marked=some (a+2) → b=a+3 → gap phase a b≤(ticks 1 : ℝ)

def empty_mark {w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word} {m : Option Anchor} (H : Bounds w m) : Bounds w none :=
  ⟨H.phase,H.nonneg,H.rise,H.same,H.linked,fun _ _ _ h _ => nomatch h⟩

theorem Step.bound {w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word} {m : Option Anchor} (H : Bounds w m)
    (s : Step) (h : s.paid w m=true) :
    H.phase s.finish-H.phase s.start≤(s.cost:ℝ) := by
  cases s with
  | rise a =>
    have h := H.rise a
    dsimp only [Step.start,Step.finish,Step.cost,gap] at *
    push_cast
    linarith
  | back a =>
    have h := H.nonneg a (a+1)
    dsimp only [Step.start,Step.finish,Step.cost,gap] at *
    push_cast
    linarith
  | same a b i =>
    simp only [Step.paid,Bool.and_eq_true_iff] at h
    have bound := H.same a b i h.1.1 h.1.2 h.2
    dsimp only [Step.start,Step.finish,Step.cost,gap] at *
    push_cast
    linarith
  | linked a b i j =>
    simp only [Step.paid,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    have bound := H.linked a b i j h.1.1.1 h.1.1.2 h.1.2 h.2
    dsimp only [Step.start,Step.finish,Step.cost,gap] at *
    push_cast
    linarith
  | ear a b =>
    simp only [Step.paid,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    have bound := H.ear a b h.1 h.2.1 h.2.2
    dsimp only [Step.start,Step.finish,Step.cost,gap] at *
    push_cast
    linarith

theorem chain {w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word} {m : Option Anchor} (H : Bounds w m) (a b : Anchor)
    (rs : List Step) (h : follow w m a rs b=true) :
    H.phase b-H.phase a ≤ (((rs.map Step.cost).sum : Int):ℝ) := by
  induction rs generalizing a with
  | nil => have eqn : a=b := of_decide_eq_true h; simp [eqn]
  | cons r rs ih =>
    simp only [follow,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    have first := r.bound H h.1.2
    have last := ih r.finish h.2
    rw [h.1.1]
    simp only [List.map_cons,List.sum_cons,Int.cast_add]
    linarith

theorem impossible {w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word} {m : Option Anchor} (H : Bounds w m)
    (rs : List Step) (h : excludes w m rs=true) : False := by
  cases rs with
  | nil => contradiction
  | cons r rs =>
    obtain ⟨closed,neg⟩ := Bool.and_eq_true_iff.mp h
    have bound := chain H r.start r.start (r::rs) closed
    have bad : (((((r::rs).map Step.cost).sum : Int):ℝ))<0 := by
      exact_mod_cast (of_decide_eq_true neg : ((r::rs).map Step.cost).sum<0)
    linarith

end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows
