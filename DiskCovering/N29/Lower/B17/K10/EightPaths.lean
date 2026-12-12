module

public import DiskCovering.N29.Lower.B17.K10.SparsePlacement
public import DiskCovering.N29.Lower.B17.K10.SourceDrawGeneral
public import DiskCovering.N29.Lower.B17.ChordWalk

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length sqNorm vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r} {src : Central.Classification.SeventeenCentral.Catalog.Root}

structure Drawn (T : Placed D src) where
  points : Nat→Point
  gaps : Fin 17→ℝ
  winds : PhysicalGaps points gaps
  sites : ∀ i : Fin 29,points (17+i.val)=d (T.label i)
  disk : ∀ j,sqNorm (points j)≤1
  count : (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row (packet T.pattern (ear src) T.word))).card=151
  bounds : ∀ uv∈Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row (packet T.pattern (ear src) T.word)),
    length (vsub (points uv.1) (points uv.2))≤r

def Placed.as_layout (T : Placed D src) : General.Layout D (packet T.pattern (ear src) T.word):=⟨T.label,T.turns,T.order,T.arcs,T.faces⟩
def Drawn.as_general {T : Placed D src} (P : Drawn T) : General.Drawn T.as_layout :=
  ⟨P.points,P.gaps,P.winds,P.sites,P.disk,P.count,P.bounds⟩

theorem draw (T : Placed D src) (L : CappedMinimum 29 n r d) : Nonempty (Drawn T) := by
  let A : General.Layout D (packet T.pattern (ear src) T.word):=⟨T.label,T.turns,T.order,T.arcs,T.faces⟩
  obtain ⟨P⟩:=General.draw A L
  exact ⟨⟨P.points,P.gaps,P.winds,P.sites,P.disk,P.count,P.bounds⟩⟩

structure SourceNetworks (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends Dispatched D Q hb cover where
  actual : ∀ E : EarOffset (origins D hb) frame cumulative,
    let C:=toDispatched.toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    ∀ src∈entries key (actualIndex C E),src∈remainingRoots ∧
      ∃ (b : Bool) (H : PhysicalDiagram (centers b d) (marks b mark) r),H.labels.1=D.labels.1 ∧ H.labels.2=border b D.labels.2 ∧
        ∃ T : Placed H src,T.word=usedWord b (word E) ∧ Nonempty (Drawn T)

theorem original_networks (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (source : Nonempty (Dispatched D Q hb cover)) : Nonempty (SourceNetworks D Q hb cover) := by
  obtain ⟨A⟩ := source
  refine ⟨⟨A, ?_⟩⟩
  intro E
  dsimp only
  intro src hit
  have one : (origins D hb).card=1:=by rw [E.sole];simp
  have ok:=source_member E (A.single one)
  have live:=List.mem_filter.mp hit
  have tag:=of_decide_eq_true (Bool.and_eq_true_iff.mp live.2).1
  refine ⟨remaining_iff.mpr ⟨live.1,tag.1,fun eq=>A.unit22_out E (eq ▸ hit)⟩,?_⟩
  obtain ⟨b,H,f,e,T,id⟩:=placed _ E ok hit L cap
  have L' : CappedMinimum 29 n r (centers b d):=by cases b with
    | false=>exact L
    | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum L
  exact ⟨b,H,f,e,T,id,draw T L'⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (blend length vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {src : Central.Classification.SeventeenCentral.Catalog.Root}

/-- The actual closed arc has too few small steps on either side to admit a chord of eight radius units. -/
theorem opposite {p : Nat→Point} {g : Fin 17→ℝ} (G : PhysicalGaps p g)
    (cap : r≤(Root.cap:ℝ)) (a : Nat) (m : Nat) (distance : m=8 ∨ m=9) :
    8*r<length (vsub (p (a%17)) (p ((a+m)%17))) := by
  obtain ⟨u,lift⟩:=B17Unit22.ChordWalk.lift_of_gaps G
  have upper:=B17Unit22.ChordWalk.lift_span lift a m
  have other:=B17Unit22.ChordWalk.lift_span lift (a+m) (17-m)
  have blend : a+m+(17-m)=a+17:=by rcases distance with h|h <;> omega
  rw [blend,lift.period] at other
  have first : (m:ℝ)*(turnCap:ℝ)<1-(B17Unit22.ChordWalk.cost 8:ℝ):=by rcases distance with rfl|rfl <;> norm_num [turnCap,B17Unit22.ChordWalk.cost]
  have last : ((17-m:Nat):ℝ)*(turnCap:ℝ)<1-(B17Unit22.ChordWalk.cost 8:ℝ):=by rcases distance with rfl|rfl <;> norm_num [turnCap,B17Unit22.ChordWalk.cost]
  by_contra! rod
  rw [lift.point,lift.point] at rod
  have small:=Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length 8 upperBound (B17Unit22.ChordWalk.cost 8) r (u a) (u (a+m))
    (by norm_num [B17Unit22.ChordWalk.cost]) (by norm_num [B17Unit22.ChordWalk.cost]) cap upper.1
    (by linarith only [upper.2,first,show (0:ℝ)≤(B17Unit22.ChordWalk.cost 8:ℝ) by norm_num [B17Unit22.ChordWalk.cost]]) (upper.2.trans_lt first) rod
    (B17Unit22.ChordWalk.sine_margin (Or.inr (Or.inr rfl)))
  linarith only [small,other.2,last]

def rodList (sheet : Central.Classification.SeventeenCentral.SourceRods.Word) : List (Nat × Nat) :=
  (((Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row sheet)).image toLex).sort (· ≤ ·)).map ofLex

attribute [local irreducible] Central.Classification.SeventeenCentral.SourceRods.rods in
@[simp] theorem mem_rodList {sheet : Central.Classification.SeventeenCentral.SourceRods.Word} {uv : Nat × Nat} :
    uv ∈ rodList sheet ↔ uv ∈ Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row sheet) := by
  simp only [rodList, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact hv
  · intro h
    exact ⟨toLex uv, ⟨uv, h, rfl⟩, rfl⟩

def edges (k : Fin 471) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (w : List Int) : List (Nat × Nat) :=
  rodList (packet k e w)

attribute [local irreducible] Central.Classification.SeventeenCentral.SourceRods.rods in
@[simp] theorem mem_edges {k : Fin 471} {e : Central.Classification.SeventeenCentral.Annular.ShellSlot} {w : List Int} {uv : Nat × Nat} :
    uv ∈ edges k e w ↔ uv ∈ Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row (packet k e w)) :=
  mem_rodList (sheet := packet k e w) (uv := uv)

structure Witness where
  start : Fin 17
  steps : Fin 10
  code : Nat
  deriving DecidableEq,Inhabited

def accepted (k : Fin 471) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (w : List Int) (s : Witness) : Bool :=
  decide (s.steps.val=8 ∨ s.steps.val=9) &&
    checkPath (edges k e w) ⟨s.start.val,(s.start.val+s.steps.val)%17,0,8⟩ s.code

attribute [local irreducible] Central.Classification.SeventeenCentral.SourceRods.rods in
theorem no_path {T : Placed D src} (P : Drawn T) (hr : 0≤r) (cap : r≤(Root.cap:ℝ)) (s : Witness) :
    accepted T.pattern (ear src) T.word s=false := by
  cases h : accepted T.pattern (ear src) T.word s with
  | false=>rfl
  | true=>
    obtain ⟨mode,ok⟩:=Bool.and_eq_true_iff.mp h
    have actual : ∀ z∈edges T.pattern (ear src) T.word,length (vsub (P.points z.1) (P.points z.2))≤r:=by
      intro z m
      exact P.bounds z (mem_edges (k := T.pattern) (e := ear src) (w := T.word) (uv := z) |>.mp m)
    have short:=checkPath_sound hr actual ok
    have long:=opposite P.winds cap s.start.val s.steps.val (of_decide_eq_true mode)
    rw [Nat.mod_eq_of_lt s.start.isLt] at long
    exact False.elim (lt_irrefl _ (lt_of_lt_of_le long short))

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod
