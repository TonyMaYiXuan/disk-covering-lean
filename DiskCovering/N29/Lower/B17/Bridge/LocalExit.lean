module

public import DiskCovering.N29.Lower.B17.Bridge.Word
public import DiskCovering.N29.Lower.B17.ThreeEarsExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear K10.Classification.SeventeenTen.BridgeChain Exact.Interval
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

def realCell (x : ℝ) : Cell := ⟨min 99 ⌊100*(x-((B18.Classification.Eighteen.Chord.q:ℝ)-1))⌋₊,by omega⟩
def slab (v : Cell) : Bounds :=
  ⟨B18.Classification.Eighteen.Chord.q-1+(v.val:ℚ)/100,B18.Classification.Eighteen.Chord.q-1+((v.val:ℚ)+1)/100⟩

theorem in_slab {x : ℝ} (h : Contains DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.ownerRange x) : Contains (slab (realCell x)) x := by
  let q := (B18.Classification.Eighteen.Chord.q:ℝ)
  let u := 100*(x-(q-1))
  have lo := h.1
  have hi := h.2
  have h0 : 0≤u := by norm_num [DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.ownerRange,DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.far,B18.Classification.Eighteen.Chord.q] at lo;dsimp [u,q,B18.Classification.Eighteen.Chord.q];linarith only [lo]
  have h1 : u<100 := by norm_num [DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.ownerRange,DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.far,B18.Classification.Eighteen.Chord.q] at hi;dsimp [u,q,B18.Classification.Eighteen.Chord.q];linarith only [hi]
  have low := Nat.floor_le h0
  have upper := Nat.lt_floor_add_one u
  have nlt : ⌊u⌋₊<100 := by exact_mod_cast low.trans_lt h1
  have id : (realCell x).val=⌊u⌋₊ := by
    change min 99 ⌊u⌋₊=⌊u⌋₊
    exact min_eq_right (by omega)
  change ((B18.Classification.Eighteen.Chord.q-1+((realCell x).val:ℚ)/100:ℚ):ℝ)≤x ∧ x≤((B18.Classification.Eighteen.Chord.q-1+(((realCell x).val:ℚ)+1)/100:ℚ):ℝ)
  rw [id];push_cast;dsimp only [u,q] at low upper
  constructor <;> linarith only [low,upper]

/-- In each realized span and ear count a validated integer table forces
some actual local tariff to fail. Both incident radii use their own fixed
physical slot's cell even when the second half-path is read backwards. -/
def LocalFailure (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z p : Fin n) : Prop :=
  let S := origins D hb
  let T := ownerSlots D hb z
  let radial := fun j : Slot => length (scaled d (ownerAt D hb j))
  let c := fun j => realCell (radial j)
  (∀ j,Contains (slab (c j)) (radial j)) ∧
  ∃ a : Slot,∃ t : Fin 6,∃ e : Fin 3,∃ E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb,∃ ori : Orientation D.labels,
    (∀ f,0<tripleArea d (ori.val f)) ∧ 2≤t.val ∧ t.val≤3 ∧ Fits T a t ∧ Describes S T a t ∧
    e.val=ears S (leftHalf S T a t)+ears S (rightHalf S T a t) ∧
    ∀ A : Tables,validate A t e=true →
      (10000000*virtualCost D hb z p a t<(A.jump (c a) (c (finish a t)):ℝ)) ∨
      (∃ i∈leftHalf S T a t,10000000*ordinaryCost E ori i<
        (A.step (decide (i∈S)) (c (src S true i)) (c (dst S true i)):ℝ)) ∨
      ∃ i∈rightHalf S T a t,10000000*ordinaryCost E ori i<
        (A.step (decide (i∈S)) (c (src S false i)) (c (dst S false i)):ℝ)

theorem original_failure (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n≤29) {z p : Fin n} (zo : z∉positiveOwners d)
    (star : Remaining D hb z p) (budget : PathBudget D hb z p) : LocalFailure D hb z p := by
  let S := origins D hb
  let T := ownerSlots D hb z
  let c := fun j : Slot => realCell (length (scaled d (ownerAt D hb j)))
  have radii := DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap
  refine ⟨fun j => in_slab (radii j),?_⟩
  obtain ⟨_,_,_,_,actual,_,_,_,_⟩ := star
  obtain ⟨a,t,small,fit,_,_,E,_,cost⟩ := budget
  have wd := actual_word D hb zo small fit actual (DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars.at_most_two D hb M coarse cap hn)
  obtain ⟨ori,pos⟩ := D.incidences.recurs.original_orientation M
  let l := leftHalf S T a t
  let r' := rightHalf S T a t
  let e : Fin 3 := ⟨ears S l+ears S r',wd.2.2.1⟩
  refine ⟨a,t,e,E,ori,pos,fit.1,small,fit,wd,rfl,?_⟩
  intro A ck
  by_contra! no
  have H := close_sound A ck S c (ordinaryCost E ori) a (finish a t) l r' wd.1 wd.2.1
    wd.2.2.2.1 wd.2.2.2.2.1 rfl fit.1 no.2.1 no.2.2 no.1
  rw [word_sum wd] at H
  have limit := cost ori pos
  exact (not_lt_of_ge limit) H

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics
