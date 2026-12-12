module

public import DiskCovering.N29.Lower.B17.Bridge.Retained

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
open DiskCovering.N29.Lower.Classification (Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear K10.Classification.SeventeenTen.BridgeChain B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

/-- Actual remaining SOO bases minus their original fan areas and apex charges,
plus the single parent replacement, including its signed area and reflex angle. -/
def price (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z p : Fin n)
    (a : Slot) (t : Fin 6) (ori : Orientation D.labels) :=
  let o := ownerAt D hb
  let Z := scaled d
  let S := origins D hb
  let A := o a
  let B := o (finish a t)
  let leaf := sideFaces D.labels.1 (positiveOwners d) z
  let eta := (Price.eta:ℝ)
  (∑ i∈free D hb z,wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next S i)))-
    (∑ f∈row D 2\leaf,(area ori d f+eta*innerAngle d f))+
    wedge d A B-orient (Z p) (Z A) (Z B)/2-eta*omega (Z p) (Z A) (Z z) (Z B)+2*Real.pi*eta

private theorem leaf_subset (D : PhysicalDiagram d mark r) {z : Fin n} (zo : z∉positiveOwners d) :
    sideFaces D.labels.1 (positiveOwners d) z⊆row D 2 := by
  intro f h
  obtain ⟨real,zf,only⟩ := Finset.mem_filter.mp h
  have members : f∩positiveOwners d=f.erase z := by
    ext v;simp only [Finset.mem_inter,Finset.mem_erase]
    constructor
    · rintro ⟨vf,vo⟩;exact ⟨fun e => zo (e ▸ vo),vf⟩
    · rintro ⟨ne,vf⟩;exact ⟨vf,only (Finset.mem_erase.mpr ⟨ne,vf⟩)⟩
  exact Finset.mem_filter.mpr ⟨real,by rw [members,Finset.card_erase_of_mem zf,(D.incidences.faces _ real).1]⟩

private theorem flank_subset {z p : Fin n} (zo : z∉positiveOwners d) (po : p∉positiveOwners d)
    {u : Fin n} (own : u∈positiveOwners d) (face : ({z,p,u}:Finset (Fin n))∈D.labels.1) :
    {z,p,u}∈row D 1 := by
  have only : ({z,p,u}:Finset (Fin n))∩positiveOwners d={u} := by
    ext v;simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|e,m⟩
      · exact (zo m).elim
      · exact (po m).elim
      · exact e
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),own⟩
  exact Finset.mem_filter.mpr ⟨face,by rw [only,Finset.card_singleton]⟩

theorem price_paid (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) {z p : Fin n}
    (zo : z∉positiveOwners d) (po : p∉positiveOwners d) {a : Slot} {t : Fin 6} (small : t.val≤3)
    (fit : Fits (ownerSlots D hb z) a t)
    (actual : sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z))
    (left : ({z,p,ownerAt D hb a}:Finset (Fin n))∈D.labels.1)
    (right : ({z,p,ownerAt D hb (finish a t)}:Finset (Fin n))∈D.labels.1)
    (short : K11.Classification.SeventeenEleven.Ear.Many.Ordinary D hb) (starArea : StarArea D hb z p a t) (turn : RemainingAngle D z p)
    (ori : Orientation D.labels) (pos : ∀ f,0<tripleArea d (ori.val f)) :
    let o := ownerAt D hb
    let wings : Finset (Finset (Fin n)) := {{z,p,o a},{z,p,o (finish a t)}}
    price D hb z p a t ori=(∑ f∈row D 0,area ori d f)+(∑ f∈row D 1\wings,charged Price.eta ori f) := by
  let o := ownerAt D hb
  let A := o a
  let B := o (finish a t)
  let Z := scaled d
  let L : Finset (Fin n) := {z,p,A}
  let R : Finset (Fin n) := {z,p,B}
  let wings : Finset (Finset (Fin n)) := {L,R}
  let leaf := sideFaces D.labels.1 (positiveOwners d) z
  let base := fun (j k : Slot) => wedge d (o j) (o k)
  let eta := (Price.eta:ℝ)
  have own (i : Slot) : o i∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have ab : A≠B := (rim17 D hb).1.ne ((by decide : ∀ (i : Slot) (k : Fin 6),2≤k.val → i≠finish i k) a t fit.1)
  have az : A≠z := fun e => zo (e ▸ own a)
  have ap : A≠p := fun e => po (e ▸ own a)
  have unlike : L≠R := by intro e;have m : A∈R := e ▸ (by simp [L] : A∈L);simp [R,az,ap,ab] at m
  have incl : wings⊆row D 1 := by
    simpa [wings,Finset.insert_subset_iff] using And.intro (flank_subset zo po (own a) left) (flank_subset zo po (own _) right)
  have cuts := Finset.sum_sdiff (f:=area ori d) incl
  have wingSet : wings=({L,R}:Finset (Finset (Fin n))) := rfl
  rw [wingSet,Finset.sum_insert (by simpa using unlike),Finset.sum_singleton] at cuts
  have subs := Finset.sum_sdiff (f:=area ori d) (leaf_subset D zo)
  have ar := graded_area D hb short ori pos
  have rim := split_rim D hb zo small fit actual base
  have «local» := starArea ori pos
  have ang := turn A (own a) B (own _) ab left right
  have virtual : wedge d A B-orient (Z p) (Z A) (Z B)/2= -wedge d p A-wedge d B p := by
    dsimp [wedge,Z,orient,cross,vsub];ring
  change (∑ f∈leaf,area ori d f)+area ori d L+area ori d R=
    (∑ l∈links (ownerSlots D hb z),base l.1 l.2)+wedge d p A+wedge d B p at «local»
  change (∑ f∈row D 2\leaf,innerAngle d f)+omega (Z p) (Z A) (Z z) (Z B)-(∑ f∈row D 1\wings,ownerAngle d f)=2*Real.pi at ang
  change (∑ j∈free D hb z,base j (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) j))-(∑ f∈row D 2\leaf,(area ori d f+eta*innerAngle d f))+
    wedge d A B-orient (Z p) (Z A) (Z B)/2-eta*omega (Z p) (Z A) (Z z) (Z B)+2*Real.pi*eta=
      (∑ f∈row D 0,area ori d f)+(∑ f∈row D 1\wings,(area ori d f-eta*ownerAngle d f))
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have weighted := congrArg (fun x : ℝ => eta*x) ang
  linarith only [rim,ar,cuts,subs,«local»,virtual,weighted]

def Budget (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z p : Fin n) : Prop :=
  ∃ a : Slot,∃ t : Fin 6,t.val≤3 ∧ Fits (ownerSlots D hb z) a t ∧
    Price.Paid (scaled d p) (scaled d (ownerAt D hb a)) (scaled d z) (scaled d (ownerAt D hb (finish a t))) ∧
    ∀ (ori : Orientation D.labels),(∀ f,0<tripleArea d (ori.val f)) → price D hb z p a t ori≤5303/250

theorem original_budget {Q : Finset (Fin n)} (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) {z p : Fin n}
    (zo : z∉positiveOwners d) (po : p∉positiveOwners d) (short : K11.Classification.SeventeenEleven.Ear.Many.Ordinary D hb)
    (star : Remaining D hb z p) (ang : RemainingAngle D z p) (shell : Shell.Budget D Q z p) : Budget D hb z p := by
  obtain ⟨a,t,small,fit,actual,left,right,corner,ar⟩ := star
  refine ⟨a,t,small,fit,corner,?_⟩
  intro ori pos
  rw [price_paid D hb zo po small fit actual left right short ar ang ori pos]
  have own (j : Slot) := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem (ownerAt D hb) (Finset.mem_univ j)
  have neq := (rim17 D hb).1.ne ((by decide : ∀ (i : Slot) (k : Fin 6),2≤k.val → i≠finish i k) a t fit.1)
  exact shell.2.2.2 _ (own a) _ (own _) neq left right ori pos

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
