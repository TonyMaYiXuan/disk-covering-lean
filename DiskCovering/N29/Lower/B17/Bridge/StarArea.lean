module

public import DiskCovering.N29.Lower.B17.Bridge.AngleExit
meta import DiskCovering.N29.Lower.B17.Bridge.AngleExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K10.Classification.SeventeenTen.BridgeChain
open DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

abbrev Link := Slot×Slot
def pair (l : Link) : Finset Slot := {l.1,l.2}
def links (s : Finset Slot) : Finset Link := (s×ˢs).filter (fun l => pair l∈sides s ∧
  (l.2=dest l.1 false ∨ l.2=dest l.1 true))

theorem path_keys : ∀ (a : Slot) (t : Fin 6),t.val≤3 → ∀ s∈(window a t.val).powerset,Fits s a t →
    (links s).image pair=sides s ∧ Set.InjOn pair (links s) ∧
    ∀ i : Slot,((links s).filter (fun l => l.1=i)).card+(if i=finish a t then 1 else 0)=
      ((links s).filter (fun l => l.2=i)).card+(if i=a then 1 else 0) := by native_decide

private theorem telescope {s : Finset Slot} {a : Slot} {t : Fin 6} (small : t.val≤3) (fit : Fits s a t) (v : Slot→ℝ) :
    (∑ l∈links s,(v l.1-v l.2))=v a-v (finish a t) := by
  have counts := (path_keys a t small s (Finset.mem_powerset.mpr fit.2.2.2.1) fit).2.2
  let N := fun (f : Link→Slot) (k : Slot) => ((links s).filter (fun l => f l=k)).card
  have group (f : Link→Slot) : (∑ l∈links s,v (f l))=∑ k : Slot,(N f k:ℝ)*v k := by
    calc
      _ = ∑ l∈links s,∑ k : Slot,if f l=k then v k else 0 := by simp
      _ = ∑ k : Slot,∑ l∈links s,if f l=k then v k else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl;intro k _
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have point (k : Slot) : (N Prod.fst k:ℝ)*v k+(if k=finish a t then v k else 0)=
      (N Prod.snd k:ℝ)*v k+(if k=a then v k else 0) := by
    have c : N Prod.fst k+(if k=finish a t then 1 else 0)=
        N Prod.snd k+(if k=a then 1 else 0) := counts k
    have mulIf (p : Prop) [Decidable p] :
        (if p then (1:ℝ) else 0)*v k=(if p then v k else 0) := by
      split_ifs <;> simp
    have cast := congrArg (fun u : ℕ => (u:ℝ)*v k) c
    change ((N Prod.fst k+(if k=finish a t then 1 else 0):ℕ):ℝ)*v k=
      ((N Prod.snd k+(if k=a then 1 else 0):ℕ):ℝ)*v k at cast
    simpa only [Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,add_mul,mulIf] using cast
  have H : (∑ k : Slot,((N Prod.fst k:ℝ)*v k+(if k=finish a t then v k else 0)))=
      ∑ k : Slot,((N Prod.snd k:ℝ)*v k+(if k=a then v k else 0)) := Finset.sum_congr rfl (fun k _ => point k)
  simp [Finset.sum_add_distrib] at H
  rw [Finset.sum_sub_distrib,group,group];linarith only [H]

def StarArea (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z p : Fin n) (i : Slot) (t : Fin 6) : Prop :=
  ∀ (ori : Orientation D.labels), (∀ f,0<tripleArea d (ori.val f)) →
    let o := ownerAt D hb
    let Z := scaled d
    let v := fun j k => cross (Z j) (Z k)/2
    (∑ f∈sideFaces D.labels.1 (positiveOwners d) z,DiskCovering.N29.Lower.Classification.OriginalArea.area ori d f)+
      DiskCovering.N29.Lower.Classification.OriginalArea.area ori d {z,p,o i}+DiskCovering.N29.Lower.Classification.OriginalArea.area ori d {z,p,o (finish i t)}=
      (∑ l∈links (ownerSlots D hb z),v (o l.1) (o l.2))+v p (o i)+v (o (finish i t)) p

theorem star_area (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) {z p : Fin n} (zo : z∉positiveOwners d) (po : p∉positiveOwners d) (zp : z≠p)
    {i : Slot} {t : Fin 6} (small : t.val≤3) (fit : Fits (ownerSlots D hb z) i t)
    (actual : sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z))
    (left : ({z,p,ownerAt D hb i}:Finset (Fin n))∈D.labels.1)
    (right : ({z,p,ownerAt D hb (finish i t)}:Finset (Fin n))∈D.labels.1) :
    StarArea D hb z p i t := by
  intro ori pos
  let o := ownerAt D hb
  let s := ownerSlots D hb z
  let Z := scaled d
  let v := fun j k => cross (Z j) (Z k)/2
  let val := fun j : Slot => v z (o j)
  let H := fun l : Link => siteFace D hb z (pair l)
  have own (j : Slot) : o j∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have sep (j : Slot) : o j≠z := fun eq => zo (eq ▸ own j)
  obtain ⟨pairs,pi,_⟩ := path_keys i t small s (Finset.mem_powerset.mpr fit.2.2.2.1) fit
  have range : (links s).image H=sideFaces D.labels.1 (positiveOwners d) z := by
    rw [actual,←pairs,Finset.image_image];rfl
  have ids (l : Link) : (H l).erase z=(pair l).image o := by
    have out : z∉(pair l).image o := by rintro m;obtain ⟨k,_,eq⟩ := Finset.mem_image.mp m;exact sep k eq
    exact Finset.erase_insert out
  have inj : Set.InjOn H (links s) := by
    intro l ll k kl eq;apply pi ll kl
    apply Finset.image_injective (rim17 D hb).1
    change Finset.image o (pair l)=Finset.image o (pair k)
    rw [←ids l,←ids k,eq]
  have ar (a b c : Fin n) (f : ({a,b,c}:Finset (Fin n))∈D.labels.1) (sg : 0<orient (d a) (d b) (d c)) :
      DiskCovering.N29.Lower.Classification.OriginalArea.area ori d {a,b,c}=v a b+v b c+v c a := by
    have sp : 0<orient (DiskCovering.N29.Lower.Classification.OriginalArea.p d a) (DiskCovering.N29.Lower.Classification.OriginalArea.p d b) (DiskCovering.N29.Lower.Classification.OriginalArea.p d c) := by
      rw [DiskCovering.N29.Lower.Classification.OriginalArea.p,DiskCovering.N29.Lower.Classification.OriginalArea.p,DiskCovering.N29.Lower.Classification.OriginalArea.p,DiskCovering.N29.Lower.Classification.OriginalArea.scaled_orient]
      exact mul_pos (by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]) sg
    rw [DiskCovering.N29.Lower.Classification.OriginalArea.area_three ori pos f]
    change |orient (DiskCovering.N29.Lower.Classification.OriginalArea.p d a) (DiskCovering.N29.Lower.Classification.OriginalArea.p d b) (DiskCovering.N29.Lower.Classification.OriginalArea.p d c)|/2=_
    rw [abs_of_pos sp]
    change orient (Z a) (Z b) (Z c)/2=v a b+v b c+v c a
    dsimp only [v,orient,cross,vsub];ring
  have rev (a b : Fin n) : v a b= -v b a := by dsimp [v,cross];ring
  have entry (l : Link) (hit : l∈links s) : DiskCovering.N29.Lower.Classification.OriginalArea.area ori d (H l)=v (o l.1) (o l.2)+(val l.1-val l.2) := by
    have atFace := (Finset.mem_filter.mp (range ▸ Finset.mem_image_of_mem H hit)).1
    have eq : H l={o l.1,o l.2,z} := by ext u; simp [H,siteFace,pair,o]; tauto
    have actualFace : ({o l.1,o l.2,z}:Finset (Fin n))∈D.labels.1 := eq ▸ atFace
    have hop := (Finset.mem_filter.mp hit).2.2
    have sg (b : Bool) (v : l.2=dest l.1 b) : 0<orient (d (o l.1)) (d (o l.2)) (d z) := by
      have f : ({o l.1,o (dest l.1 b),z}:Finset (Fin n))∈D.labels.1 := v ▸ actualFace
      have front := compressed D hb ori zo l.1 b f
      have order := (around (d:=d) ori (sep _) (sep _) f front).2.2
      rw [v,order];exact pos _
    have forward : 0<orient (d (o l.1)) (d (o l.2)) (d z) := hop.elim (sg false) (sg true)
    rw [eq,ar _ _ _ actualFace forward,rev (o l.2) z]
    dsimp only [val];ring
  have sum := Finset.sum_congr rfl (fun l (m : l∈links s) => entry l m)
  rw [Finset.sum_add_distrib,telescope small fit] at sum
  have total : (∑ f∈sideFaces D.labels.1 (positiveOwners d) z,DiskCovering.N29.Lower.Classification.OriginalArea.area ori d f)=
      (∑ l∈links s,v (o l.1) (o l.2))+(val i-val (finish i t)) := by
    rw [←range,Finset.sum_image inj];exact sum
  obtain ⟨ls,rs⟩ := positive_flanks D hb M zo po zp small fit actual left right
  have L : ({z,p,o i}:Finset (Fin n))={p,o i,z} := by ext u;simp;tauto
  have R : ({z,p,o (finish i t)}:Finset (Fin n))={p,z,o (finish i t)} := by ext u;simp;tauto
  change (∑ f∈sideFaces D.labels.1 (positiveOwners d) z,DiskCovering.N29.Lower.Classification.OriginalArea.area ori d f)+
    DiskCovering.N29.Lower.Classification.OriginalArea.area ori d {z,p,o i}+DiskCovering.N29.Lower.Classification.OriginalArea.area ori d {z,p,o (finish i t)}=_
  rw [total,L,R,ar _ _ _ (L ▸ left) ls,ar _ _ _ (R ▸ right) rs]
  have r₁ := rev z p
  have r₂ := rev (o i) z
  have r₃ := rev (o (finish i t)) z
  dsimp only [val,o,s,v,Z] at r₁ r₂ r₃ ⊢
  linarith only [r₁,r₂,r₃]

def Remaining (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z p : Fin n) : Prop :=
  ∃ a : Slot,∃ t : Fin 6,t.val≤3 ∧ Fits (ownerSlots D hb z) a t ∧
    sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z) ∧
    ({z,p,ownerAt D hb a}:Finset (Fin n))∈D.labels.1 ∧
    ({z,p,ownerAt D hb (finish a t)}:Finset (Fin n))∈D.labels.1 ∧
    Price.Paid (scaled d p) (scaled d (ownerAt D hb a)) (scaled d z) (scaled d (ownerAt D hb (finish a t))) ∧
    StarArea D hb z p a t

theorem original_ledger (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) {z p : Fin n} (zo : z∉positiveOwners d) (po : p∉positiveOwners d) (zp : z≠p)
    (T : ChartWith Price.Paid D hb z p) : Remaining D hb z p := by
  obtain ⟨a,t,small,fit,actual,left,right,cost⟩ := T
  exact ⟨a,t,small,fit,actual,left,right,cost,star_area D hb M zo po zp small fit actual left right⟩

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
