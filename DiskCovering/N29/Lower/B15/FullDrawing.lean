module

public import DiskCovering.N29.Lower.B15.FullMark
public import DiskCovering.N29.Lower.B15.Bridge.WordRods

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim cycleNext positiveOwners switchPoint)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Equidistant Full Measured side)
open Geometry.Radial (sqDist_swap)
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n m : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def startAt (g : Fin m→ℕ) (x : ℕ) := ∑ i∈Finset.range x,g (i:Fin m)
def runs {T : Frame m} (P : Course T) (j : Fin m) := histogram (cursor P.localSteps P.start) j.val
def site {T : Frame m} (P : Course T) (j : Fin m) := point (T.side P.start) P.flip j.val

theorem prefix_sum {T : Frame m} (P : Course T) {x : ℕ} (h : x≤m) :
    startAt (runs P) x=before (cursor P.localSteps P.start) x := by
  induction x with
  | zero => simp [startAt,before]
  | succ i ih =>
    rw [startAt,Finset.sum_range_succ,before_step,show (∑ t∈Finset.range i,runs P (t:Fin m))=startAt (runs P) i from rfl,
      ih (by omega)]
    simp only [runs,Fin.val_natCast,Nat.mod_eq_of_lt (show i<m by omega)]

theorem actual_lengths {T : Frame m} (P : Course T) (j : Fin m) :
    runs P j=multiplicity T (site P j) := by
  let C := cursor P.localSteps P.start
  have axis (i : O) : C i.val=j.val ↔ T.side (P.start+i)=site P j := by
    rw [P.sides,site]
    have cap : C i.val<m := P.proper i
    have eq : ((C i.val:ℕ):Fin m)=(j.val:Fin m) ↔ C i.val=j.val := by
      constructor
      · intro same
        have val := congrArg (fun i : Fin m => i.val) same
        simpa only [Fin.val_natCast,Nat.mod_eq_of_lt cap,Nat.mod_eq_of_lt j.isLt] using val
      · intro same;rw [same]
    constructor
    · intro h
      change point (T.side P.start) P.flip (C i.val)=point (T.side P.start) P.flip j.val
      rw [h]
    · intro h
      apply eq.mp
      change point (T.side P.start) P.flip (C i.val)=point (T.side P.start) P.flip j.val at h
      unfold point at h
      split_ifs at h
      · exact sub_right_inj.mp h
      · exact add_left_cancel h
  let cost := fun i : O => if T.side i=site P j then (1:ℕ) else 0
  have sum := Equiv.sum_comp (Equiv.addLeft P.start) cost
  change (∑ i : O,cost (P.start+i))=∑ i : O,cost i at sum
  change (Finset.univ.filter (fun i : O => C i.val=j.val)).card=
    (Finset.univ.filter (fun i : O => T.side i=site P j)).card
  simp only [cost,←axis,Finset.sum_boole] at sum
  exact sum

/-- Coordinates, witnesses and handovers of the executable annular word.
The sector index counts the real SOO apices between consecutive original SSO edges. -/
structure Drawn (g : Fin m→ℕ) (r : ℝ) where
  inner : Fin m→Point
  outer : O→Point
  hand : O→Point
  angle : O→ℝ
  ordered : Bridge.Classification.FifteenBridgeTrace.RunBook.Ordered hand angle
  rim : ∀ j (t : ℕ),t<g j →
    let i := ((startAt g j.val+t:ℕ):O)
    ∃ w,∀ y∈({inner j,outer i,outer (i+1)}:Finset Point),sqDist w y≤r^2
  shell : ∀ j,
    let i := ((startAt g j.val+g j:ℕ):O)
    ∃ w,∀ y∈({inner j,inner (j+1),outer i}:Finset Point),sqDist w y≤r^2
  seam : ∀ i,sqDist (outer i) (hand i)≤r^2 ∧ sqDist (outer (i+1)) (hand i)≤r^2

  tied : ∀ i, sqDist (outer i) (hand i) = sqDist (outer (i+1)) (hand i)

theorem drawn {A : Full D Q v o} (physical : Measured A) {hb : (positiveOwners d).card=15} {T : Frame m}
    (R : Reading A hb T) (P : Course T) :
    ∃ B : Drawn (runs P) r,
      (∀ j,B.inner j=d (v (site P j))) ∧ (∀ i,B.outer i=d (ownerAt D hb (P.start+i))) ∧
      (∀ i,B.hand i=switchPoint D.turns (slot hb (P.start+i))) := by
  let g := runs P
  let C := cursor P.localSteps P.start
  let s := P.start
  let inside := fun j => d (v (site P j))
  let outside := fun i => d (ownerAt D hb (s+i))
  let q := fun i => switchPoint D.turns (slot hb (s+i))
  obtain ⟨ang,order⟩ := Bridge.Classification.FifteenBridgeTrace.RunBook.shifted hb D.arcs s
  have pay {x y z : Fin n} {w : Point} (H : Equidistant d r {x,y,z} w) :
      ∀ u∈({d x,d y,d z}:Finset Point),sqDist w u≤r^2 := by
    intro u h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> exact H.2.1 _ (by simp)
  refine ⟨⟨inside,outside,q,ang,order,?_,?_,?_,?_⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · intro j t bound
    let i : O := ((startAt g j.val+t:ℕ):O)
    have beginAt : startAt g j.val=before C j.val := prefix_sum P j.isLt.le
    have c := sector C (monotone P.localSteps s) (j:=j.val) (t:=t) bound
    have li : before C j.val+t<before C (j.val+1) := by rw [before_step];change t<histogram C j.val at bound;omega
    have hi : before C (j.val+1)≤15 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have iv : i.val=before C j.val+t := by
      change (startAt g j.val+t)%15=_
      rw [beginAt,Nat.mod_eq_of_lt (li.trans_le hi)]
    have sh : T.side (s+i)=site P j := by
      rw [P.sides];change point _ _ (C i.val)=_;rw [iv,c]
      rfl
    obtain ⟨w,rods⟩ := R.rim (s+i)
    rw [sh] at rods
    exact ⟨w,by simpa only [inside,outside,i,add_assoc] using pay rods⟩
  · intro j
    let e := edge (T.side s) P.flip j.val
    have stamp : T.port e=s+((startAt g j.val+g j:ℕ):O) := by
      rw [P.switches,before_step,←prefix_sum P j.isLt.le]
      rfl
    obtain ⟨w,rods⟩ := R.shell e
    rw [finRotate_apply,stamp] at rods
    have endpoints : ({v e,v (e+1)}:Finset (Fin n))={v (site P j),v (site P (j+1))} := by
      simpa only [e,site,Finset.image_insert,Finset.image_singleton] using congrArg (Finset.image v) (P.pairs j)
    have join (a b c : Fin n) : ({a,b,c}:Finset (Fin n))=insert c {a,b} := by ext z;simp;tauto
    rw [join,endpoints,←join] at rods
    exact ⟨w,pay rods⟩
  · intro i
    have h := physical.anchor (slot hb (s+i))
    have ix : cycleNext (slot hb (s+i))=slot hb (s+(i+1)) := by
      change cycleNext (finCongr hb.symm (s+i))=finCongr hb.symm (s+(i+1))
      rw [slot_next hb,add_assoc]
    rw [ix] at h
    exact ⟨(sqDist_swap _ _).trans_le h.2.2,(sqDist_swap _ _).trans_le (h.2.1.symm.trans_le h.2.2)⟩
  · intro i
    have h := physical.anchor (slot hb (s+i))
    have ix : cycleNext (slot hb (s+i))=slot hb (s+(i+1)) := by
      change cycleNext (finCongr hb.symm (s+i))=finCongr hb.symm (s+(i+1))
      rw [slot_next hb,add_assoc]
    rw [ix] at h
    exact (sqDist_swap _ _).trans (h.2.1.trans (sqDist_swap _ _))

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths
