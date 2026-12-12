module

public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.RealRoute
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.Sweep
open DiskCovering.Geometry.Basic (cross dot)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Drawing
open scoped Classical
noncomputable section

def view (n p : Point) : Point := (dot n p,cross n p)
def source {d : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover d R} (s : State D) (l : Leg D) : Point×Point :=
  (s.c (site l),tip s l)

def realEdges {d : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover d R} (s : State D) (w : Leg D → ℝ) : Finset (Point×Point) :=
  (Finset.univ.filter (fun l => 0<w l)).image (source s)

def vertices (E : Finset (Point×Point)) : Finset Point := E.image Prod.fst ∪ E.image Prod.snd

theorem actual_edge {d : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover d R} (s : State D)
    (w : Leg D → ℝ) (e : Point×Point) :
    e∈realEdges s w ↔ ∃ l,0<w l ∧ source s l=e := by simp [realEdges]

variable (E : Finset (Point×Point)) (n : Point)

def levels : Finset ℝ := (vertices E).image (fun p => (view n p).2)
abbrev count := (levels E n).card
def levelAt : Fin (count E n) ≃o (levels E n) := (levels E n).orderIsoOfFin rfl

theorem level_mem {p : Point} (hp : p∈vertices E) : (view n p).2∈levels E n :=
  Finset.mem_image.mpr ⟨p,hp,rfl⟩

def rank (p : Point) : ℕ :=
  if h : p∈vertices E then ((levelAt E n).symm ⟨(view n p).2,level_mem E n h⟩).val else 0

theorem lift (k : Fin (count E n)) :
    ∃ p∈vertices E,(view n p).2=(levelAt E n k).val :=
  Finset.mem_image.mp (levelAt E n k).property

def world (k : ℕ) : Point :=
  if h : k<count E n then (lift E n ⟨k,h⟩).choose else (0,0)

def chart (q : ℝ) (k : ℕ) : Point :=
  if k<count E n then view n (world E n k) else (0,q+k+1)

theorem world_mem (k : ℕ) (hk : k<count E n) : world E n k∈vertices E := by
  rw [world,dite_eq_left hk]
  exact (lift E n ⟨k,hk⟩).choose_spec.1

theorem chart_height (q : ℝ) (k : ℕ) (hk : k<count E n) :
    (chart E n q k).2=(levelAt E n ⟨k,hk⟩).val := by
  rw [chart,ite_eq_left hk,world,dite_eq_left hk]
  exact (lift E n ⟨k,hk⟩).choose_spec.2

theorem rank_lt {p : Point} (hp : p∈vertices E) : rank E n p<count E n := by
  rw [rank,dite_eq_left hp]
  exact Fin.isLt _

theorem world_rank {p : Point} (hp : p∈vertices E)
    (sep : Set.InjOn (fun x => (view n x).2) (vertices E : Set Point)) :
    world E n (rank E n p)=p := by
  apply sep (world_mem E n _ (rank_lt E n hp)) hp
  have h:=chart_height E n 0 _ (rank_lt E n hp)
  have hr : (⟨rank E n p,rank_lt E n hp⟩ : Fin (count E n))=
      (levelAt E n).symm ⟨(view n p).2,level_mem E n hp⟩ := by
    apply Fin.ext
    dsimp only [rank]; rw [dite_eq_left hp]
  rw [chart,ite_eq_left (rank_lt E n hp)] at h
  rw [hr] at h
  exact h.trans (congrArg Subtype.val ((levelAt E n).apply_symm_apply _))

theorem chart_strict (q : ℝ) (bound : ∀ p∈vertices E,(view n p).2≤q) :
    StrictMono (fun k => (chart E n q k).2) := by
  intro a b hab
  dsimp only
  by_cases h1 : a<count E n
  · by_cases h2 : b<count E n
    · rw [chart_height E n q _ h1,chart_height E n q _ h2]
      exact (levelAt E n).strictMono (show (⟨a,h1⟩ : Fin (count E n))<⟨b,h2⟩ from hab)
    · rw [chart,ite_eq_left h1,chart,ite_eq_right h2]
      exact lt_of_le_of_lt (bound _ (world_mem E n a h1))
        (by change q<q+(b:ℝ)+1; linarith only [(Nat.cast_nonneg b : (0:ℝ)≤b)])
  · have h2 : ¬b<count E n:=by omega
    rw [chart,ite_eq_right h1,chart,ite_eq_right h2]
    change q+(a:ℝ)+1<q+(b:ℝ)+1
    linarith only [(by exact_mod_cast hab : (a:ℝ)<b)]

theorem first_mem (e : E) : e.val.1∈vertices E :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.val,e.property,rfl⟩)

theorem second_mem (e : E) : e.val.2∈vertices E :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.val,e.property,rfl⟩)

def down (e : E) : Point := if (view n e.val.1).2<(view n e.val.2).2 then e.val.1 else e.val.2
def up (e : E) : Point := if (view n e.val.1).2<(view n e.val.2).2 then e.val.2 else e.val.1

theorem physical_order (e : E) :
    (down E n e=e.val.1 ∧ up E n e=e.val.2) ∨ (down E n e=e.val.2 ∧ up E n e=e.val.1) := by
  by_cases h : (view n e.val.1).2<(view n e.val.2).2 <;> simp [up,down,h]

theorem down_mem (e : E) : down E n e∈vertices E := by
  rcases physical_order E n e with h|h <;> rw [h.1]
  · exact first_mem E e
  · exact second_mem E e

theorem up_mem (e : E) : up E n e∈vertices E := by
  rcases physical_order E n e with h|h <;> rw [h.2]
  · exact second_mem E e
  · exact first_mem E e

theorem down_lt (e : E) (ne : e.val.1≠e.val.2)
    (sep : Set.InjOn (fun x => (view n x).2) (vertices E : Set Point)) :
    (view n (down E n e)).2<(view n (up E n e)).2 := by
  have hh : (view n e.val.1).2≠(view n e.val.2).2 := fun eqn => ne (sep (first_mem E e) (second_mem E e) eqn)
  by_cases h : (view n e.val.1).2<(view n e.val.2).2
  · simp [up,down,h]
  · simpa [up,down,h] using lt_of_le_of_ne (le_of_not_gt h) hh.symm

structure GeneralAxis (q : ℝ) : Prop where
  bound : ∀ p∈vertices E,(view n p).2≤q
  separate : Set.InjOn (fun x => (view n x).2) (vertices E : Set Point)
  nonloop : ∀ e : E,e.val.1≠e.val.2

variable {E n} {q : ℝ}

def ranked (h : GeneralAxis E n q) : Drawing E where
  point := chart E n q
  heights := chart_strict E n q h.bound
  lo e := rank E n (down E n e)
  hi e := rank E n (up E n e)
  ordered e := by
    let a:=down E n e
    let b:=up E n e
    change rank E n a<rank E n b
    apply (chart_strict E n q h.bound).lt_iff_lt.mp
    rw [chart,ite_eq_left (rank_lt E n (down_mem E n e)),world_rank E n (down_mem E n e) h.separate,
      chart,ite_eq_left (rank_lt E n (up_mem E n e)),world_rank E n (up_mem E n e) h.separate]
    exact down_lt E n e (h.nonloop e) h.separate

theorem ranked_at (h : GeneralAxis E n q) {p : Point} (hp : p∈vertices E) :
    (ranked h).point (rank E n p)=view n p := by
  change chart E n q (rank E n p)=_
  rw [chart,ite_eq_left (rank_lt E n hp),world_rank E n hp h.separate]

theorem ranked_lo (h : GeneralAxis E n q) (e : E) :
    (ranked h).point ((ranked h).lo e)=view n (down E n e) := ranked_at h (down_mem E n e)

theorem ranked_hi (h : GeneralAxis E n q) (e : E) :
    (ranked h).point ((ranked h).hi e)=view n (up E n e) := ranked_at h (up_mem E n e)

end
end DiskCovering.N30.Lower.B15.PositiveCells.Sweep
