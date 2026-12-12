module

public import DiskCovering.N29.Lower.B17.K10.Zero.AreaCore

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
open DiskCovering.N29.Lower.Classification (DiagramLabels Orientation tripleArea tripleEdges)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OriginalArea Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.FiniteComplex.FiniteLinkEuler
open Central.Classification.SeventeenCentral Zero.Classification.SeventeenTen.FanLength.ZeroSource
open scoped Classical BigOperators

abbrev Trio (α : Type) := α×α×α
def verts {α} [DecidableEq α] (a : Trio α) : Finset α:={a.1,a.2.1,a.2.2}
def edges {α} [DecidableEq α] (a : Trio α) : Finset (α×α):={(a.1,a.2.1),(a.2.1,a.2.2),(a.2.2,a.1)}
def turn {α} (b : Bool) (e : α×α) := if b then e.swap else e
def lift3 {α β} (v : α→β) (a : Trio α) : Trio β:=(v a.1,v a.2.1,v a.2.2)
noncomputable def value {α} (v : α→Point) (a : Trio α) := orient (v a.1) (v a.2.1) (v a.2.2)/2
def directed (b : Bool) (s : ℝ) := if b then -s else s

noncomputable section
variable {n : Nat} {K : DiagramLabels n}
structure Sign (T : Orientation K) (v : Trio (Fin n)) (m : verts v∈K.1) (b : Bool) : Prop where
  «matches» : ∀ e∈edges v,turn b e∈tripleEdges (T.val ⟨verts v,m⟩)
  oriented : ∀ d : Fin n→Point,directed b (value (DiskCovering.N29.Lower.Classification.OriginalArea.p d) v)=DiskCovering.N29.Lower.Classification.OriginalArea.area T d (verts v)

theorem sign_exists (T : Orientation K) (v : Trio (Fin n)) (m : verts v∈K.1) :
    ∃ b : Bool,Sign T v m b:=by
  let a:=T.val ⟨verts v,m⟩
  obtain ⟨same,ab,ac,bc⟩:=T.property.1 ⟨verts v,m⟩
  change verts a=verts v at same
  have rotate : ∃ b : Bool,(∀ e∈edges v,turn b e∈edges a) ∧
      ∀ z : Fin n→Point,directed b (value z v)=value z a:=by
    have one : a.1∈verts v:=by rw [←same];simp [verts]
    have two : a.2.1∈verts v:=by rw [←same];simp [verts]
    have three : a.2.2∈verts v:=by rw [←same];simp [verts]
    change a.1≠a.2.1 at ab;change a.1≠a.2.2 at ac;change a.2.1≠a.2.2 at bc
    clear_value a
    obtain ⟨i,j,k⟩:=a;obtain ⟨x,y,z⟩:=v
    simp only [verts,Finset.mem_insert,Finset.mem_singleton] at one two three
    rcases one with rfl|rfl|rfl <;> rcases two with h|h|h <;> rcases three with h'|h'|h'
    all_goals dsimp only at h h' ab ac bc ⊢
    all_goals try solve | exfalso; grind only
    all_goals subst_vars
    all_goals first
      | exact ⟨false,by intro e he;simp only [edges,Finset.mem_insert,Finset.mem_singleton,turn,Bool.false_eq_true,ite_false] at he ⊢;tauto,
          by intro z; first | rfl | (simp [directed,value,orient,cross,vsub]; ring)⟩
      | exact ⟨true,by intro e he;simp only [edges,Finset.mem_insert,Finset.mem_singleton] at he ⊢;rcases he with rfl|rfl|rfl <;> simp [turn],
          by intro z;simp [directed,value,orient,cross,vsub]; ring⟩
  obtain ⟨b,«matches»,equal⟩:=rotate
  refine ⟨b,«matches»,fun d=>?_⟩
  simpa [DiskCovering.N29.Lower.Classification.OriginalArea.area,m,tripleArea,value,a] using equal (DiskCovering.N29.Lower.Classification.OriginalArea.p d)

theorem connected_sign (T : Orientation K) {v w : Trio (Fin n)} {hv : verts v∈K.1} {hw : verts w∈K.1}
    {a b : Bool} (sv : Sign T v hv a) (sw : Sign T w hw b) (different : verts v≠verts w)
    {u z : Fin n} (left : (u,z)∈edges v) (right : (z,u)∈edges w) : a=b:=by
  have x:=sv.«matches» _ left
  have y:=sw.«matches» _ right
  cases a <;> cases b <;> first |rfl|exact (different (congrArg Subtype.val (T.property.2.1 _ _ _ x y))).elim

theorem lift_edges {α β} [DecidableEq α] [DecidableEq β] (v : α→β) (f : Trio α)
    {a b : α} (mem : (a,b)∈edges f) : (v a,v b)∈edges (lift3 v f):=by
  simp only [edges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at mem ⊢
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [lift3]
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
