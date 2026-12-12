module

public import DiskCovering.N29.Lower.B17.Fan.PairTariff

@[expose] public section

/-! Internal owner prices from the original one-ear fan. The two bottom
angles at each shared, actual owner cancel against the two radial sectors,
including the reflex and collinear exterior-ray cases. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCorners
open DiskCovering.N29.Lower.B17.B17Unit22 (faces words)
open Geometry.Basic (cross vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.FanTriangle DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords Geometry.Basic.VectorAngle

noncomputable section
def leftCorner (p : Nat→Point) (s j : Nat) := let a := p (chord j).1;let b := p (chord j).2
  Geometry.Basic.VectorAngle.angle (vsub b a) (vsub (p s) a)-Geometry.Basic.VectorAngle.angle (vsub b a) (vsub (0,0) a)
def rightCorner (p : Nat→Point) (s j : Nat) := let a := p (chord j).1;let b := p (chord j).2
  Geometry.Basic.VectorAngle.angle (vsub (p s) b) (vsub a b)-Geometry.Basic.VectorAngle.angle (vsub (0,0) b) (vsub a b)

theorem same_subdivision {u w v z : Point} (uw : 0<cross u w) (wv : 0<cross w v)
    (uz : 0<cross u z) (zv : 0<cross z v) :
    Geometry.Basic.VectorAngle.angle u w+Geometry.Basic.VectorAngle.angle w v=Geometry.Basic.VectorAngle.angle u z+Geometry.Basic.VectorAngle.angle z v := by
  rcases lt_trichotomy 0 (cross u v) with pos|zero|neg
  · rw [angle_add_of_cross_pos uw wv pos,angle_add_of_cross_pos uz zv pos]
  · rw [angle_add_eq_pi_of_cross_zero uw wv zero.symm,angle_add_eq_pi_of_cross_zero uz zv zero.symm]
  · have swapped : 0<cross v u := by dsimp [cross] at neg ⊢;linarith
    linarith only [three_angles_eq_two_pi uw wv swapped,three_angles_eq_two_pi uz zv swapped]

theorem actual_corner {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (outer : outerRows w=true)
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (cap : r≤(Root.cap:ℝ))
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) (s : Step) (physical : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.physical w s=true)
    {j k : Nat} (jm : j∈slots s) (km : k∈slots s) (jo : j∈1::ordinary) (ko : k∈1::ordinary)
    (joint : (chord j).2=(chord k).1) :
    rightCorner (scaled d label) (17+s.shell) j + leftCorner (scaled d label) (17+s.shell) k=0 := by
  let p := scaled d label
  let old := p (chord j).1
  let mid := p (chord j).2
  let new_ := p (chord k).2
  let S := p (17+s.shell)
  obtain ⟨_,_,_,faces⟩ := of_decide_eq_true physical
  have ring := from_original w freq L.covering cap H (Bool.and_eq_true_iff.mp outer).1 real
  have side (x : Nat) (h : x∈slots s) (xr : x∈1::ordinary) :
      0<cross (vsub (p (chord x).1) S) (vsub (p (chord x).2) S) := by
    simpa [rowFor,faces x h,p,S] using
      orientation_of_word outer L freq order real xr
  have g := side j jm jo
  have g' := side k km ko
  have u := consecutive_cross ring L order H jo
  have v := consecutive_cross ring L order H ko
  rw [←joint] at g' v
  change 0<cross (vsub old S) (vsub mid S) at g
  change 0<cross (vsub mid S) (vsub new_ S) at g'
  change 0<cross old mid at u
  change 0<cross mid new_ at v
  have four := same_subdivision (u:=vsub new_ mid) (v:=vsub old mid) (w:=vsub S mid) (z:=vsub (0,0) mid)
    (by dsimp [cross,vsub] at g' ⊢;nlinarith only [g'])
    (by dsimp [cross,vsub] at g ⊢;nlinarith only [g])
    (by dsimp [cross,vsub] at v ⊢;nlinarith only [v])
    (by dsimp [cross,vsub] at u ⊢;nlinarith only [u])
  unfold rightCorner leftCorner
  rw [←joint]
  dsimp only at four ⊢
  linarith only [four]

def bill (w : List Int) (p : Nat→Point) (s : Nat) (h : ℝ) : List Nat→Bool→ℝ
  | [],_ => 0
  | j::js,previous =>
      net w p j-h*((if previous then leftCorner p s j else 0)+(if js.isEmpty then 0 else rightCorner p s j))+
        bill w p s h js true
def InOrder (xs : List Nat) (test : Nat→Nat→Prop) : Prop :=
  match xs with
  | [] | [_] => True
  | i::j::js => test i j ∧ InOrder (j::js) test

theorem joined {xs : List Nat} {first last : Nat} (ok : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.joinedSites first xs last=true) :
    InOrder xs (fun i j => (chord i).2=(chord j).1) := by
  induction xs generalizing first with
  | nil => trivial
  | cons i xs ih =>
    cases xs with
    | nil => trivial
    | cons j ys =>
      obtain ⟨_,tail⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨(of_decide_eq_true (Bool.and_eq_true_iff.mp tail).1).symm,ih tail⟩

theorem weighted (w : List Int) (p : Nat→Point) (s : Nat) (h : ℝ) (xs : List Nat)
    (links : InOrder xs (fun i j => (chord i).2=(chord j).1))
    (pairs : ∀ i∈xs,∀ j∈xs,(chord i).2=(chord j).1 → rightCorner p s i+leftCorner p s j=0) :
    ∀ pre : Bool,bill w p s h xs pre=((xs.map (net w p)).sum)-
      (if pre then h*(xs.head?.map (leftCorner p s)).getD 0 else 0) := by
  induction xs with
  | nil => intro pre;cases pre <;> simp [bill]
  | cons i xs ih =>
    intro pre
    cases xs with
    | nil => cases pre <;> simp [bill]
    | cons j ys =>
      have tail := ih links.2 (fun k km l lm => pairs k (by simp [km]) l (by simp [lm])) true
      have atOwner := pairs i (by simp) j (by simp) links.1
      simp only [List.head?_cons,Option.map_some,Option.getD_some,ite_true] at tail
      cases pre <;> simp only [bill,List.isEmpty_cons,Bool.false_eq_true,ite_false,ite_true,
        List.head?_cons,Option.map_some,Option.getD_some,List.map_cons,List.sum_cons] at tail ⊢ <;>
        nlinarith only [tail,congrArg (fun x : ℝ => h*x) atOwner]

theorem original_bill {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} {i : Nat} (hit : words[i]?=some w)
    (live : needsFan w i=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1)
    (s : Step) (sk : stepOK w s=true) :
    bill w (scaled d label) (17+s.shell) (1/5) (slots s) false=charge w (scaled d label) s := by
  have checks := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sk).1).1
  have geo := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks.1).1).1
  obtain ⟨_,_,_,ids,rows⟩ := of_decide_eq_true checks.2
  have edge {j k : ℕ} := actual_corner (outer_rows_of_original hit live) L freq cap order H real s geo (j:=j) (k:=k)
  simpa only [charge,Bool.false_eq_true,ite_false,sub_zero] using
    weighted w (scaled d label) (17+s.shell) (1/5) (slots s) (joined ids)
      (fun j jm k km => edge jm km (rows j jm).1 (rows k km).1) false

end
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCorners
