module

public import DiskCovering.N29.Lower.B17.Bridge.LocalExit
public import DiskCovering.N29.Lower.Classification.AnnularRimFaces
meta import DiskCovering.N29.Lower.B17.Bridge.LocalExit
meta import DiskCovering.N29.Lower.Classification.AnnularRimFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim cycleNext positiveOwners tripleArea)
open Geometry.Basic (cross length vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.Classification.AnnularPrice B15.Classification.AnnularPrice Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Basic.VectorAngle
open scoped Classical BigOperators

def samplePrice : DiskCovering.N29.Lower.Classification.AnnularPrice.Price := ⟨DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta,slope,-16611713/10000000⟩
def sampleAngle : Bounds := ⟨0,7299/20000⟩
def startCell (flip : Bool) : Cell := if flip then 74 else 18
def endCell (flip : Bool) : Cell := if flip then 18 else 74

theorem original_cell_checks : ∀ flip : Bool,
    let V := slab (startCell flip)
    let W := slab (endCell flip)
    (angleRow V B18.Classification.Eighteen.Chord.q).check V B18.Classification.Eighteen.Chord.q=true ∧ (angleRow W B18.Classification.Eighteen.Chord.q).check W B18.Classification.Eighteen.Chord.q=true ∧
    (angleRow V B18.Classification.Eighteen.Chord.q).upper+(angleRow W B18.Classification.Eighteen.Chord.q).upper≤sampleAngle.hi ∧
    DiskCovering.N29.Lower.Classification.AnnularPrice.run samplePrice V W sampleAngle 14=true := by native_decide

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

/-- Check an entire actual original matrix entry for both traversals.
The source integer is the minimum over the whole permitted angular interval. -/
theorem original_normal (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb)
    (ori : Orientation D.labels) (pos : ∀ f,0<tripleArea d (ori.val f)) (i : Slot)
    (ki : i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) (normal : i∉origins D hb) (flip : Bool)
    (first : realCell (length (scaled d (ownerAt D hb i)))=startCell flip)
    (second : realCell (length (scaled d (ownerAt D hb (tip i))))=endCell flip) :
    (-16611713:ℝ)≤10000000*ordinaryCost E ori i := by
  let j := finCongr hb.symm i
  let o := ownerAt D hb
  let l := o i
  let u := o (tip i)
  let k := E.w i
  let f : Finset (Fin n) := {k,l,u}
  let X := scaled d l
  let Y := scaled d u
  let β := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f k
  have shift {b : ℕ} (h : b=17) (i : Slot) : cycleNext (finCongr h.symm i)=finCongr h.symm (tip i) := by
    subst b;exact (show ∀ j : Slot,cycleNext j=tip j by decide) i
  have right : D.owner (cycleNext j)=u := congrArg D.owner (shift hb i)
  have eq : K11.Classification.SeventeenEleven.Ear.Many.face E i=f := by simp [K11.Classification.SeventeenEleven.Ear.Many.face,K11.Classification.SeventeenEleven.Ear.Many.ends,K11.Classification.SeventeenEleven.Ear.Many.next,normal,f,k,l,u,o]
  have mf : f∈D.labels.1 := eq ▸ E.actual i ki
  have orig : ({k,D.owner j,D.owner (cycleNext j)}:Finset (Fin n))∈D.labels.1 := by rw [right];exact mf
  have kn := E.non i ki
  have h := DiskCovering.N29.Lower.Classification.AnnularPrice.original_local D M coarse cap ori pos j kn (next_ne (by omega) j) orig
  rw [right] at h
  obtain ⟨R,L,_,_,_⟩ := h
  change Local (length X) (length Y) (angle X Y) (length (vsub X Y)) R β (area ori d f) at L
  let V := slab (startCell flip)
  let W := slab (endCell flip)
  have radii := DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap
  have sv : Contains V (length X) := by
    change Contains (slab (startCell flip)) (length (scaled d (ownerAt D hb i)))
    rw [←first]
    exact in_slab (radii i)
  have sw : Contains W (length Y) := by
    change Contains (slab (endCell flip)) (length (scaled d (ownerAt D hb (tip i))))
    rw [←second]
    exact in_slab (radii (tip i))
  obtain ⟨v,w,cut,ck⟩ := original_cell_checks flip
  have vmax := (angleRow V B18.Classification.Eighteen.Chord.q).sound v sv
  have wmax := (angleRow W B18.Classification.Eighteen.Chord.q).sound w sw
  have upper : ((angleRow V B18.Classification.Eighteen.Chord.q).upper:ℝ)+(angleRow W B18.Classification.Eighteen.Chord.q).upper≤(sampleAngle.hi:ℝ) := by exact_mod_cast cut
  have common := L.common
  have sameQ : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)=(B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q,B18.Classification.Eighteen.Chord.q]
  rw [sameQ] at common
  have st : Contains sampleAngle (angle X Y) := ⟨by simpa [sampleAngle] using L.turn0,
    (common.trans (add_le_add vmax wmax)).trans upper⟩
  have result := DiskCovering.N29.Lower.Classification.AnnularPrice.run_sound (c:=samplePrice) L 14 sv sw st ck
  have owns (g : Slot) : o g∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ g)
  have outside : f\positiveOwners d={k} := by
    ext h;simp only [f,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|rfl,h⟩
      · rfl
      · exact (h (owns i)).elim
      · exact (h (owns (tip i))).elim
    · rintro rfl;exact ⟨Or.inl rfl,kn⟩
  have apex : innerAngle d f=β := by change (∑ x∈f\positiveOwners d,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)=_;rw [outside,Finset.sum_singleton]
  have positive := (owner_step_of_large D M cap hb (fun j => by linarith only [DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.radius_large radii j]) i).1
  have orient : wedge d l u=length X*length Y*Real.sin (angle X Y)/2 := by
    have nonneg : 0≤cross X Y := positive
    change cross X Y/2=_
    rw [cross_eq_of_nonneg nonneg]
  have same : K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i=tip i := ite_eq_right normal
  have g : K11.Classification.SeventeenEleven.Ear.Many.advance D hb i=angle X Y := by simp [K11.Classification.SeventeenEleven.Ear.Many.advance,normal,ownerTurn,X,Y,l,u,o,tip]
  change (-16611713:ℝ)≤10000000*(wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i))-
    (area ori d (K11.Classification.SeventeenEleven.Ear.Many.face E i)+(DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta:ℝ)*innerAngle d (K11.Classification.SeventeenEleven.Ear.Many.face E i))-(slope:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i)
  rw [eq,apex,same,g,orient]
  norm_num [samplePrice] at result
  linarith only [result]

def sampleCells (i j : Cell) := (i=18 ∧ j=74) ∨ (i=74 ∧ j=18)
def sourceCompatible (A : Tables) := decide (A.step false 18 74≤ -16611713 ∧ A.step false 74 18≤ -16611713)

private theorem member_pos {j : Slot} {v : List Slot} (m : j∈v) : 0<occurrences j v := by
  induction v with
  | nil => simp at m
  | cons i v ih =>
    by_cases h : i=j
    · simp [occurrences,h]
    · have mem := (List.mem_cons.mp m).resolve_left (Ne.symm h)
      simpa [occurrences,h] using ih mem

theorem member_kept {S T : Finset Slot} {a : Slot} {t : Fin 6} (wd : Describes S T a t) (rev : Bool) (i : Slot)
    (mem : i∈(if rev then leftHalf S T a t else rightHalf S T a t)) : i∈K11.Classification.SeventeenEleven.Ear.Many.kept S := by
  have one := member_pos mem
  have counts := wd.2.2.2.2.2 i
  have inside : i∈keptStarts S T := by
    by_contra no
    rw [ite_eq_right no] at counts
    cases rev <;> simp at one <;> omega
  exact (Finset.mem_sdiff.mp inside).1

/-- A local SOO failure from the physical halves must avoid the two directed
forms of the certified source entry, unless it is a genuinely skipped edge. -/
theorem exclude_normal (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (ori : Orientation D.labels) (pos : ∀ f,0<tripleArea d (ori.val f))
    {z : Fin n} {a : Slot} {t : Fin 6} (wd : Describes (origins D hb) (ownerSlots D hb z) a t)
    (A : Tables) (ck : sourceCompatible A=true) (rev : Bool) (i : Slot)
    (mem : i∈(if rev then leftHalf (origins D hb) (ownerSlots D hb z) a t else rightHalf (origins D hb) (ownerSlots D hb z) a t)) :
    let S := origins D hb
    let c := fun j : Slot => realCell (length (scaled d (ownerAt D hb j)))
    10000000*ordinaryCost E ori i<(A.step (decide (i∈S)) (c (src S rev i)) (c (dst S rev i)):ℝ) →
    i∈S ∨ ¬sampleCells (c i) (c (K11.Classification.SeventeenEleven.Ear.Many.next S i)) := by
  let S := origins D hb
  let T := ownerSlots D hb z
  let c := fun j : Slot => realCell (length (scaled d (ownerAt D hb j)))
  have orig := member_kept wd rev i mem
  change (10000000*ordinaryCost E ori i < (A.step (decide (i∈S)) (c (src S rev i)) (c (dst S rev i)):ℝ)) →
    i∈S ∨ ¬sampleCells (c i) (c (K11.Classification.SeventeenEleven.Ear.Many.next S i))
  intro bad
  by_cases h : i∈S
  · exact Or.inl h
  refine Or.inr ?_;intro same
  have nx : K11.Classification.SeventeenEleven.Ear.Many.next S i=tip i := ite_eq_right h
  change 10000000*ordinaryCost E ori i<(A.step (decide (i∈S)) (c (src S rev i)) (c (dst S rev i)):ℝ) at bad
  rw [show decide (i∈S)=false by simp [h]] at bad
  obtain ⟨p,q⟩ := of_decide_eq_true ck
  have p' : (A.step false 18 74:ℝ)≤ -16611713 := by exact_mod_cast p
  have q' : (A.step false 74 18:ℝ)≤ -16611713 := by exact_mod_cast q
  change (c i=18 ∧ c (K11.Classification.SeventeenEleven.Ear.Many.next S i)=74) ∨ (c i=74 ∧ c (K11.Classification.SeventeenEleven.Ear.Many.next S i)=18) at same
  rw [nx] at same
  rcases same with ⟨x,y⟩|⟨x,y⟩
  · have paid := original_normal D hb M coarse cap E ori pos i orig h false x y
    cases rev <;> simp only [src,dst,Bool.false_eq_true,ite_false,ite_true,nx,x,y] at bad <;> linarith only [bad,paid,p',q']
  · have paid := original_normal D hb M coarse cap E ori pos i orig h true x y
    cases rev <;> simp only [src,dst,Bool.false_eq_true,ite_false,ite_true,nx,x,y] at bad <;> linarith only [bad,paid,p',q']

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics
