module

public import DiskCovering.N29.Lower.B17.Bridge.FaceMap
public import DiskCovering.N29.Lower.B17.Bridge.EndpointSample

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (length vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear K10.Classification.SeventeenTen.BridgeChain DiskCovering.N29.Lower.Classification.AnnularPrice B15.Classification.AnnularPrice
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

def slope : ℚ := 76/10
def span (a : Slot) (t : Fin 6) := (window a t.val).erase (finish a t)
def mergeTurn (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z : Fin n) :=
  ∑ l∈links (ownerSlots D hb z),K11.Classification.SeventeenEleven.Ear.Many.advance D hb l.1

private theorem add_turn (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) :
    (∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),K11.Classification.SeventeenEleven.Ear.Many.advance D hb i)=∑ i,ownerTurn D hb i := by
  let S := origins D hb
  let K := K11.Classification.SeventeenEleven.Ear.Many.kept S
  have sub := K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb
  have same : K.filter (·∈S)=S := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr sub)
  have part := Finset.sum_sdiff (f:=ownerTurn D hb) (Finset.subset_univ (S.image tip))
  rw [Finset.sum_image (fun _ _ _ _ e => K11.Classification.SeventeenEleven.Ear.Many.keys.1 e)] at part
  change (∑ i∈K,(ownerTurn D hb i+(if i∈S then ownerTurn D hb (tip i) else 0)))=_
  rw [Finset.sum_add_distrib,←Finset.sum_filter,same];exact part

def ordinaryCost (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (ori : Orientation D.labels) (i : Slot) :=
  let o := ownerAt D hb
  let f := K11.Classification.SeventeenEleven.Ear.Many.face E i
  wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i))-(area ori d f+(Price.eta:ℝ)*innerAngle d f)-(slope:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i

def virtualCost (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z p : Fin n) (a : Slot) (t : Fin 6) :=
  let o := ownerAt D hb
  let A := o a
  let B := o (finish a t)
  let Z := scaled d
  wedge d A B-orient (Z p) (Z A) (Z B)/2-(Price.eta:ℝ)*omega (Z p) (Z A) (Z z) (Z B)-(slope:ℝ)*mergeTurn D hb z

/-- One single response for the actual two flanks and their actual endpoints,
every remaining SOO with its own original face and sector, and both global
angle credits. This is the geometry inequality contradicted by original_floors. -/
def PathBudget (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z p : Fin n) : Prop :=
  ∃ a : Slot,∃ t : Fin 6,t.val≤3 ∧ Fits (ownerSlots D hb z) a t ∧
    let Z := scaled d
    let A := ownerAt D hb a
    let B := ownerAt D hb (finish a t)
    let apex := orient (Z p) (Z A) (Z B)/2+(Price.eta:ℝ)*omega (Z p) (Z A) (Z z) (Z B)
    apex≤Price.endpoint Price.eta (length (vsub (Z A) (Z B))) ∧
    ((14705/2048:ℝ)≤sqDist (Z A) (Z B) ∧ sqDist (Z A) (Z B)≤(14706/2048:ℝ) → apex≤(Price.sampleSourceFee:ℝ)) ∧
    ∃ E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb,(free D hb z).image (K11.Classification.SeventeenEleven.Ear.Many.face E)=row D 2\sideFaces D.labels.1 (positiveOwners d) z ∧
      ∀ (ori : Orientation D.labels),(∀ f,0<tripleArea d (ori.val f)) →
        (∑ i∈free D hb z,ordinaryCost E ori i)+virtualCost D hb z p a t+2*Real.pi*((slope:ℝ)+(Price.eta:ℝ))≤5303/250

theorem scoped_price {Q : Finset (Fin n)} (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) {z p : Fin n} (zo : z∉positiveOwners d) (po : p∉positiveOwners d)
    {a : Slot} {t : Fin 6} (small : t.val≤3) (fit : Fits (ownerSlots D hb z) a t)
    (actual : sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z))
    (left : ({z,p,ownerAt D hb a}:Finset (Fin n))∈D.labels.1)
    (right : ({z,p,ownerAt D hb (finish a t)}:Finset (Fin n))∈D.labels.1)
    (short : K11.Classification.SeventeenEleven.Ear.Many.Ordinary D hb) (count : (outerRows D).card=17) (ar : StarArea D hb z p a t)
    (ang : RemainingAngle D z p) (shell : Shell.Budget D Q z p) (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb)
    (ori : Orientation D.labels) (pos : ∀ f,0<tripleArea d (ori.val f)) :
      (∑ i∈free D hb z,ordinaryCost E ori i)+virtualCost D hb z p a t+2*Real.pi*((slope:ℝ)+(Price.eta:ℝ))≤5303/250 := by
  let o := ownerAt D hb
  let Z := scaled d
  let hit := free D hb z
  let leaf := sideFaces D.labels.1 (positiveOwners d) z
  have table := free_faces D hb E short count zo small fit actual
  have own (i : Slot) := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem (ownerAt D hb) (Finset.mem_univ i)
  have neq := (rim17 D hb).1.ne ((by decide : ∀ (i : Slot) (t : Fin 6),2≤t.val → i≠finish i t) a t fit.1)
  have pay := shell.2.2.2 _ (own a) _ (own _) neq left right ori pos
  have net := price_paid D hb zo po small fit actual left right short ar ang ori pos
  have cap : price D hb z p a t ori≤5303/250 := net.trans_le pay
  let fee := fun f => area ori d f+(Price.eta:ℝ)*innerAngle d f
  have image : (∑ f∈row D 2\leaf,fee f)=∑ i∈hit,fee (K11.Classification.SeventeenEleven.Ear.Many.face E i) := by
    rw [←table,Finset.sum_image]
    intro i im j jm e;exact face_injective E (Finset.mem_sdiff.mp im).1 (Finset.mem_sdiff.mp jm).1 e
  have rim := split_rim D hb zo small fit actual (fun i _ => K11.Classification.SeventeenEleven.Ear.Many.advance D hb i)
  change _=(∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),K11.Classification.SeventeenEleven.Ear.Many.advance D hb i) at rim
  rw [add_turn] at rim
  have angles : 2*Real.pi≤(∑ i∈hit,K11.Classification.SeventeenEleven.Ear.Many.advance D hb i)+mergeTurn D hb z := (border_turn D hb M).trans_eq rim.symm
  have credit := mul_le_mul_of_nonneg_left angles (show 0≤(slope:ℝ) by norm_num [slope])
  unfold price at cap;change _≤_ at cap
  change (∑ i∈hit,wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)))-(∑ f∈row D 2\leaf,fee f)+
    wedge d (o a) (o (finish a t))-orient (Z p) (Z (o a)) (Z (o (finish a t)))/2-
    (Price.eta:ℝ)*omega (Z p) (Z (o a)) (Z z) (Z (o (finish a t)))+2*Real.pi*(Price.eta:ℝ)≤5303/250 at cap
  rw [image] at cap
  simp only [ordinaryCost,virtualCost,Finset.sum_sub_distrib,←Finset.mul_sum]
  dsimp only [fee] at cap
  linarith only [credit,cap]

theorem original_paths {Q : Finset (Fin n)} (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) {z p : Fin n} (zo : z∉positiveOwners d) (po : p∉positiveOwners d)
    (short : K11.Classification.SeventeenEleven.Ear.Many.Ordinary D hb) (count : (outerRows D).card=17) (star : Remaining D hb z p)
    (ang : RemainingAngle D z p) (shell : Shell.Budget D Q z p) : PathBudget D hb z p := by
  obtain ⟨a,t,small,fit,actual,left,right,corner,ar⟩ := star
  obtain ⟨E⟩ := K11.Classification.SeventeenEleven.Ear.Many.packet D hb short
  have table := free_faces D hb E short count zo small fit actual
  refine ⟨a,t,small,fit,Price.endpoint_sound corner.1 (by norm_num [Price.eta]),Price.source_bin corner.1,E,table,?_⟩
  exact scoped_price D hb M zo po small fit actual left right short count ar ang shell E

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
