module

public import DiskCovering.N28.Lower.B17.DeepDegree

@[expose] public section

namespace DiskCovering.N28.Lower.B17.RimEar
open Root (upperRadius)
open Geometry.Basic (cross sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.AnnularReading Classification.ActualCentral
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.Basic.OrthogonalPhase
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.BandWords
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt)
open scoped Classical BigOperators

def port (k : Nat) : Site := siteAt (51+2*k)

def safeArcs (hole : Site) (as : List Arc) : Prop := ∀ e∈as,e.i≠hole ∧ e.j≠hole
instance (hole : Site) (as : List Arc) : Decidable (safeArcs hole as) := by unfold safeArcs; infer_instance

def avoid (hole : Site) (q : Charge) : Bool :=
  match q with
  | .rod a c _ _ => decide (a≠hole ∧ c≠hole)
  | .diagonal a _ => decide (a≠hole)
  | .upperArea as _ _ | .lowerArea as _ _ => decide (safeArcs hole as)
  | _ => false

def portShell {k : Nat} [NeZero k] (t : Fin k) (j : Fin 3) : Site :=
  siteAt (34+(t+Fin.ofNat k j.val).val)

def extra {k : Nat} [NeZero k] (t : Fin k) (q : Charge) : Bool :=
  match q with
  | .rod a c _ l => decide (a=port k ∧ l=1 ∧ ∃ j : Fin 3,c=portShell t j)
  | _ => false

def suffix (k : Nat) := if k=9 then ascii ":ear" else ascii ":ear:"
def scale (k : Nat) := if k=9 then 256^5 else 256^6
def key {k : Nat} (w : Nat) (t : Fin k) := w*scale k+(suffix k*256+48+t.val)
def first (k n : Nat) := n/scale k
def atPort (k n : Nat) [NeZero k] : Fin k := Fin.ofNat k (n%256-48)
def earKey (k n : Nat) [NeZero k] := n == key (first k n) (atPort k n)

private theorem decode {k : Nat} [NeZero k] (size : k=9 ∨ k=10) (w : Nat) (t : Fin k) :
    first k (key w t)=w ∧ atPort k (key w t)=t ∧ earKey k (key w t)=true := by
  have hu := t.isLt
  have a : ascii ":ear" = 979722610 := by decide +kernel
  have b : ascii ":ear:" = 250808988218 := by decide +kernel
  have scalePos : 0 < scale k := by
    unfold scale
    split <;> decide
  have tailSmall : suffix k*256+48+t.val < scale k := by
    rcases size with rfl|rfl
    · change ascii ":ear"*256+48+t.val < 256^5
      rw [a]
      omega
    · simp only [scale, suffix, ite_eq_right (show (10:Nat)≠9 by decide), b]
      omega
  have hf : first k (key w t)=w := by
    unfold first key
    rw [Nat.mul_comm w, Nat.mul_add_div scalePos, Nat.div_eq_of_lt tailSmall, Nat.add_zero]
  have hp : atPort k (key w t)=t := by
    apply Fin.ext
    change ((key w t%256-48)%k)=t.val
    have divides : 256 ∣ scale k := by
      unfold scale
      split <;> decide
    unfold key
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (divides.trans (Nat.dvd_mul_left _ _)), Nat.zero_add,
      Nat.mod_mod, Nat.add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 48+t.val<256)]
    rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hu]
  exact ⟨hf,hp,by simp [earKey,hf,hp]⟩

def rowCheck (k : Nat) [NeZero k] (r : Row) : Bool :=
  !(earKey k r.key) || r.charges.all (fun q =>
    (Classification.AnnularRodRows.test 17 (fun i : Fin k => Classification.WordKey.digit k (first k r.key) i.val) q && avoid (port k) q) ||
      extra (atPort k r.key) q)

noncomputable section

private theorem keep {hole : Site} {z z' : Site → Point} (agree : ∀ i,i≠hole → z' i=z i) (q : Charge)
    (ha : avoid hole q=true) (h : q.Physical z) : q.Physical z' := by
  cases q with
  | rod a c w l =>
    obtain ⟨pa,pc⟩ := of_decide_eq_true (p:=a≠hole ∧ c≠hole) ha
    change sqDist (z' a) (z' c)≤_
    rw [agree a pa,agree c pc]; exact h
  | diagonal a w =>
    change sqNorm (z' a)=1
    rw [agree a (of_decide_eq_true ha)]; exact h
  | upperArea as w c =>
    have hs : safeArcs hole as := of_decide_eq_true ha
    have sameMap : as.map (fun e => (e.sign:ℝ)*cross (z' e.i) (z' e.j)) =
        as.map (fun e => (e.sign:ℝ)*cross (z e.i) (z e.j)) := by
      apply List.map_congr_left
      intro e he
      rw [agree _ (hs e he).1,agree _ (hs e he).2]
    have same : area as z'=area as z := congrArg (fun v : List ℝ => v.sum/2) sameMap
    change area as z'≤_
    rw [same]; exact h
  | lowerArea as w l =>
    have hs : safeArcs hole as := of_decide_eq_true ha
    obtain ⟨g,hg,s,he⟩ := h
    refine ⟨g,hg,s,fun i => ?_⟩
    have mem := List.getElem_mem (l:=as) i.isLt
    rw [agree _ (hs _ mem).1,agree _ (hs _ mem).2]
    exact he i
  | _ => contradiction

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable {k : Nat} [NeZero k] {rev : Bool} (S : Reading k A.rim.size rev)

def HasEar (t : Fin k) : Prop :=
  ∃ f : VoronoiFace d,∀ j : Fin 3,A.rim.vertex (S.map (t+Fin.ofNat k j.val))∈f.val

/-- A port row extends the realized ring assignment at exactly one fresh
original Voronoi witness. Every old rod, polygon and gap retains its endpoint. -/
theorem excluded (size : k=9 ∨ k=10) (hb : C.count=17) (hQ : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    (span : ∀ i,A.advance i≤3) (t : Fin k) (ear : HasEar A S t)
    {ks : List Nat} (B : Block ks) (r : Row) (hr : r∈B.rows) (ok : rowCheck k r=true)
    (name : r.key=key (appendDigits "" (word A S)) t) : False := by
  obtain ⟨f,head⟩ := ear
  obtain ⟨O,H⟩ := actual_faces A S hb (NeZero.pos k) hQ ho
  let z := Classification.AnnularRodRows.point A S O
  let z' := fun i : Site => if i=port k then reflected rev f.witness else z i
  have agree (i : Site) (hi : i≠port k) : z' i=z i := by simp [z',hi]
  obtain ⟨firstEq,tEq,tagEq⟩ := decode size (appendDigits "" (word A S)) t
  let g := fun i : Fin k => A.advance (S.map i)
  have read : (fun i : Fin k => Classification.WordKey.digit k (first k r.key) i.val)=g := by
    funext i
    rw [name,firstEq]
    exact Classification.WordKey.of_digits g (fun j => by dsimp [g]; have := span (S.map j); omega) i
  have tags : earKey k r.key=true := by rw [name]; exact tagEq
  have site : atPort k r.key=t := by rw [name]; exact tEq
  simp only [rowCheck,tags,Bool.not_true,Bool.false_or,read,site] at ok
  apply excludes r (B.checked_rows r hr) z'
  intro q hq
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok q hq) with left | right
  · obtain ⟨old,away⟩ := Bool.and_eq_true_iff.mp left
    exact keep agree q away (Classification.AnnularRodRows.physical A S O (by omega) hb hu hn H q old)
  cases q with
  | rod a c w l =>
    obtain ⟨rfl,rfl,j,rfl⟩ := of_decide_eq_true (p:=a=port k ∧ l=1 ∧ ∃ j : Fin 3,c=portShell t j) right
    let i := t+Fin.ofNat k j.val
    have away : portShell t j≠port k := by
      intro eq
      have val := congrArg Fin.val eq
      change (34+i.val)%86=(51+2*k)%86 at val
      have hi := i.isLt
      rcases size with rfl|rfl <;> omega
    change sqDist (z' (port k)) (z' (portShell t j))≤_
    rw [agree _ away]
    change sqDist (if port k=port k then reflected rev f.witness else z (port k))
      (Classification.AnnularRodRows.point A S O (siteAt (34+i.val)))≤_
    rw [ite_eq_left rfl,Classification.AnnularRodRows.rim A S O (by omega) i,reflected_distance]
    have h := cell_distance_le hn.covering (f.witness_mem hn.no_three_collinear _ (head j))
    simpa only [upperRadius, i, Rat.cast_one, one_mul] using h
  | _ => contradiction

end
end DiskCovering.N28.Lower.B17.RimEar
