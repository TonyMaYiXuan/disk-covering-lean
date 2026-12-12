module

public import Mathlib.Data.Nat.Digits.Lemmas
public import DiskCovering.N24.Lower.B14.NormalChart
public import DiskCovering.N24.Lower.B14.LeafOriginalCore

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafChart
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.OwnerFan DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.AnnularPacket DiskCovering.N24.Lower.B14.LeafCoreFrame DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
noncomputable section
open scoped Classical
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

/-- The original owner sequence at the attachment has two shell sides and
one detour through the original leaf. The two transition owners support the
two actual bridge triangles. -/
def RootFaces (a : Fin D.m) (s : Fin C.rim.size) : Prop :=
  let leaf := (neighbors D.center a).card-2
  let rr := (star D C s).length-5
  let start := guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim s)
  let own (n : ℕ) := D.boundary.owner (DiskCovering.N24.Lower.B14.Footprint.run D start n)
  ∃ left≤rr,
    (∀ p<span D C s,∃ f : D.Face,f.val={
      if left≤p ∧ p<left+leaf then a else C.rim.vertex s,own p,own (p+1)}) ∧
    (∃ f : D.Face,f.val={a,C.rim.vertex s,own left}) ∧
    (∃ g : D.Face,g.val={a,C.rim.vertex s,own (left+leaf)})

/-- Every numerical unit in a genuine ordinary shell fan is attached either
to its original SOO face or to the unique genuinely skipped ear. -/
def RegularFaces (s : Fin C.rim.size) : Prop :=
  ∀ t : Fin C.rim.size,t≠s → ∀ p : ℕ,p<span D C t →
    (Ear D (DiskCovering.N24.Lower.B14.NoAttachment.vertex D C t p) → p+2≤span D C t ∧ DiskCovering.N24.Lower.B14.NoAttachment.ActualStep D C t p (p+2)) ∧
    (¬Ear D (DiskCovering.N24.Lower.B14.NoAttachment.vertex D C t p) →
      (∀ v : Fin D.B,D.boundary.next v=DiskCovering.N24.Lower.B14.NoAttachment.vertex D C t p → ¬Ear D v) →
      DiskCovering.N24.Lower.B14.NoAttachment.ActualStep D C t p (p+1))

/-- Use the actual rim phase/reflection of the chosen core. Owner zero
is placed on the true oriented start guard. -/
def placementOf (hb : D.B=14) (hk : C.rim.size=8) (F : Frame) : Placement D C :=
  makePlacement D C hb (F.base.cast hk.symm) F.reflected

theorem shell_of (hb : D.B=14) (hk : C.rim.size=8) (F : Frame) (i : Fin 8) :
    (placementOf D C hb hk F).S (i.cast hk.symm)=(F.shell i).cast hk.symm := by
  have e := i.isLt
  have b := F.base.isLt
  let _ : NeZero C.rim.size := ⟨by omega⟩
  apply Fin.ext
  cases d : F.reflected
  · change ((cyclic _ F.reflected) _).val=(F.shell i).val
    simp only [cyclic,LeafCoreFrame.Frame.shell,d,Bool.false_eq_true,ite_false]
    change (F.base.val+i.val)%C.rim.size=(F.base.val+i.val)%8
    rw [hk]
  · change ((cyclic _ F.reflected) _).val=(F.shell i).val
    simp only [cyclic,LeafCoreFrame.Frame.shell,d,ite_true,Equiv.coe_fn_mk,Fin.val_sub,Fin.val_cast,hk]
    omega

def word (hb : D.B=14) (hk : C.rim.size=8) (F : Frame) : List ℕ :=
  List.ofFn fun i : Fin C.rim.size=>span D C ((placementOf D C hb hk F).S i)

def ticket (hb : D.B=14) (hk : C.rim.size=8) (F : Frame) : Ticket :=
  ⟨C.rim.size,Nat.ofDigits 4 (word D C hb hk F),marker (placementOf D C hb hk F),0⟩

theorem read (hR : R≤comparisonRadius) (hb : D.B=14) (hk : C.rim.size=8) (F : Frame)
    (small : ∀ t,span D C t≤3) : Chart (ticket D C hb hk F) (placementOf D C hb hk F) := by
  let W := word D C hb hk F
  have wbound : ∀ x∈W,x<4 := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact Nat.lt_succ_of_le (small _)
  have Wl : W.length=C.rim.size := List.length_ofFn
  have digits (i : Fin C.rim.size) :
      (Nat.ofDigits 4 W/4^i.val)%4=span D C ((placementOf D C hb hk F).S i) := by
    have b : i.val<W.length := Wl.symm ▸ i.isLt
    rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i.val (by decide) W wbound,
      Nat.ofDigits_mod_eq_head!,List.drop_eq_getElem_cons b]
    change W[i.val] % 4 = _
    rw [Nat.mod_eq_of_lt (wbound _ (List.getElem_mem b))]
    simp only [W,word,List.getElem_ofFn]
  apply chart_from_numbers hb hR (F.base.cast hk.symm) F.reflected rfl _ rfl
  intro i
  have ib : i.val<(ticket D C hb hk F).word.length := by simp [AnnularPacket.Ticket.word,ticket]
  rw [width,List.getD_eq_getElem?_getD,getElem?_pos (ticket D C hb hk F).word i.val ib,Option.getD_some]
  simp only [AnnularPacket.Ticket.word,List.getElem_ofFn]
  change (Nat.ofDigits 4 W / 4^i.val)%4=span D C ((placementOf D C hb hk F).S i)
  exact digits i

theorem word_width {T : Ticket} {P : Placement D C} (chart : Chart T P) (hk : C.rim.size=8)
    {rt sig : ℕ} (widths : ∀ i : Fin 8,DiskCovering.N24.Lower.B14.LeafLayouts.widthAt rt sig i.val=span D C (P.S (i.cast hk.symm)))
    (i : Fin 8) : width T i.val=DiskCovering.N24.Lower.B14.LeafLayouts.widthAt rt sig i.val :=
  (chart.width_eq (i.cast hk.symm)).trans (widths i).symm

theorem word_positions {T : Ticket} {P : Placement D C} (chart : Chart T P) (hk : C.rim.size=8)
    {rt sig : ℕ} (widths : ∀ i : Fin 8,DiskCovering.N24.Lower.B14.LeafLayouts.widthAt rt sig i.val=span D C (P.S (i.cast hk.symm)))
    (i : Fin 8) (p : ℕ) (small : p≤DiskCovering.N24.Lower.B14.LeafLayouts.widthAt rt sig i.val) :
    P.O (DiskCovering.N24.Lower.B14.LeafLayouts.ringLabel (DiskCovering.N24.Lower.B14.LeafLayouts.prefixAt rt sig i.val+p))=
      DiskCovering.N24.Lower.B14.NoAttachment.vertex D C (P.S (i.cast hk.symm)) (DiskCovering.N24.Lower.B14.NoAttachment.orient P.rev (DiskCovering.N24.Lower.B14.LeafLayouts.widthAt rt sig i.val) p) := by
  have ws := word_width D C chart hk widths
  have prefixValue (k : ℕ) (bound : k≤8) : startAt T k=DiskCovering.N24.Lower.B14.LeafLayouts.prefixAt rt sig k := by
    induction k with
    | zero => simp [startAt,DiskCovering.N24.Lower.B14.LeafLayouts.prefixAt]
    | succ k ih =>
      have size : T.word.length=8 := by simp [AnnularPacket.Ticket.word,chart.size_eq,hk]
      have e := DiskCovering.N24.Lower.B14.NoAttachment.prefix_cons T.word k (by omega)
      have v := ws ⟨k,by omega⟩
      change T.word.getD k 0=DiskCovering.N24.Lower.B14.LeafLayouts.widthAt rt sig k at v
      change (T.word.take (k+1)).sum=_
      rw [e,v]
      change startAt T k+_=_
      rw [ih (by omega)]
      simp [DiskCovering.N24.Lower.B14.LeafLayouts.prefixAt,List.range_succ]
  have eq := chart.vertex_eq (i.cast hk.symm) p (by simpa only [Fin.val_cast,ws i] using small)
  change P.O (ownerIndex (startAt T i.val+p))=DiskCovering.N24.Lower.B14.NoAttachment.vertex D C _ (DiskCovering.N24.Lower.B14.NoAttachment.orient P.rev (width T i.val) p) at eq
  rw [prefixValue i.val i.isLt.le,ws i] at eq
  exact eq

theorem group_root (F : Frame) : DiskCovering.N24.Lower.B14.LeafRoutes.root (F.group false)<8 := by
  have low (i : Fin 20) : DiskCovering.N24.Lower.B14.LeafRoutes.root ⟨2*i.val,by have := i.isLt; omega⟩ < 8 := by
    fin_cases i <;> decide +kernel
  exact low F.model

/-- Arithmetic binding of all ten priced fan digits and of all eight shell
widths. Positions one through seven skip exactly the chosen root. -/
theorem original_digits (r : Fin 8) (v : Fin 7→ℕ) (rr leaf : ℕ)
    (bound : ∀ i,v i<4) (rb : rr<4) (lb : leaf<4) :
    let sig := DiskCovering.N24.Lower.B14.LeafDomain.signature (DiskCovering.N24.Lower.B14.LeafDomain.fanCode r.val (List.ofFn v) rr leaf) 0
    DiskCovering.N24.Lower.B14.LeafLayouts.fan sig 9=leaf ∧ DiskCovering.N24.Lower.B14.LeafLayouts.fan sig r.val=rr ∧
    ∀ j : Fin 7,DiskCovering.N24.Lower.B14.LeafLayouts.fan sig (r.succAbove j).val=v j := by
  let d := DiskCovering.N24.Lower.B14.LeafDomain.digits r.val (List.ofFn v) rr leaf
  have every : ∀ i : Fin 10,d i.val<4 := by
    intro i
    have lim := r.isLt
    by_cases eq : i.val=r.val
    · simpa [d,DiskCovering.N24.Lower.B14.LeafDomain.digits,eq] using rb
    by_cases n : i.val=9
    · have ne : 9 ≠ r.val := by omega
      simpa only [d,n,DiskCovering.N24.Lower.B14.LeafDomain.digits,ite_eq_right ne,ite_true] using lb
    by_cases inside : i.val<8
    · let j : Fin 8 := ⟨i.val,inside⟩
      have ne : j≠r := fun h=>eq (congrArg Fin.val h)
      obtain ⟨k,h⟩ := (Fin.exists_succAbove_eq_iff.mpr ne)
      have t := DiskCovering.N24.Lower.B14.LeafDomain.omitted_digit r v rr leaf k
      rw [h] at t
      change d j.val = v k at t
      rw [show i.val = j.val from rfl,t]
      exact bound k
    · simp [d,DiskCovering.N24.Lower.B14.LeafDomain.digits,eq,n,inside]
  let sig := DiskCovering.N24.Lower.B14.LeafDomain.signature (DiskCovering.N24.Lower.B14.LeafDomain.fanCode r.val (List.ofFn v) rr leaf) 0
  have val (i : Fin 10) : DiskCovering.N24.Lower.B14.LeafLayouts.fan sig i.val=d i.val := by
    have s := DiskCovering.N24.Lower.B14.LeafDomain.fan_digit r.val (List.ofFn v) rr leaf every i
    have key : sig / 16 = DiskCovering.N24.Lower.B14.LeafDomain.fanCode r.val (List.ofFn v) rr leaf := by
      dsimp only [sig,DiskCovering.N24.Lower.B14.LeafDomain.signature]
      omega
    rw [DiskCovering.N24.Lower.B14.LeafLayouts.fan,key]
    exact s
  have r9 : 9≠r.val := by have := r.isLt; omega
  refine ⟨(val 9).trans (by simp [d,DiskCovering.N24.Lower.B14.LeafDomain.digits,r9]),
    (val ⟨r.val,by have:=r.isLt;omega⟩).trans (by simp [d,DiskCovering.N24.Lower.B14.LeafDomain.digits]),?_⟩
  intro j
  exact (val ⟨(r.succAbove j).val,by have:=(r.succAbove j).isLt;omega⟩).trans (DiskCovering.N24.Lower.B14.LeafDomain.omitted_digit r v rr leaf j)

end
end DiskCovering.N24.Lower.B14.LeafChart
