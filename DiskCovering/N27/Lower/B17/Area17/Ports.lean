module

public import DiskCovering.N27.Lower.B17.Area17.Anchor
public import DiskCovering.N27.Lower.B17.Area17.Geometry

@[expose] public section

namespace DiskCovering.N27.Classification.Area17

open Area

inductive Port where
  | anchor : Fin 17 → Port
  | owner : Fin 17 → Port
  | shell : Nat → Port
  | witness : Nat → Port
  | fan : Nat → Nat → Port
  | deep : Port
  | central : Nat → Port
  deriving DecidableEq, Repr

def oi (n : Nat) : Fin 17 := ⟨n%17,Nat.mod_lt _ (by decide)⟩

abbrev Arm := Port × Port

def groups (w : List Nat) : List (List Arm) :=
  (List.finRange 17).map (fun i => [(Port.anchor i,Port.owner i),
    (Port.anchor i,Port.owner (successor i))]) ++
  (List.range w.length).map (fun j =>
    [(Port.witness j,Port.shell j),(Port.witness j,Port.shell ((j+1)%w.length)),
     (Port.witness j,Port.owner (oi (certificateSum (w.take j))))])

def rim (k : Nat) : List Arm :=
  (List.range k).map fun j => (Port.shell j,Port.shell ((j+1)%k))

def switches : List Arm :=
  (List.finRange 17).map fun i => (Port.anchor i,Port.anchor (successor i))

def sectorPort (w : List Nat) (i t : Nat) : Port :=
  if t=0 then .shell ((i+1)%w.length) else .owner (oi (certificateSum (w.take i)+(t-1)))

def sectorBoundary (w : List Nat) (j : Nat) : List Arm :=
  let n := w.getD j 0+2
  (List.range n).map (fun t => (sectorPort w j t,sectorPort w j ((t+1)%n)))

def localIndices (t : Nat) : List Nat :=
  if t<8 then [0,t+1,t+2]
  else let n := t-8; [n/64,(n/8)%8,n%8]

def soo (w : List Nat) (j t : Nat) : List Port := (localIndices t).map (sectorPort w j)

def fanGroup (w : List Nat) (u : Nat × Nat) : List Arm :=
  (soo w u.1 u.2).map (fun v => (.fan u.1 u.2,v))

def extended (w : List Nat) (xs : List (Nat × Nat)) (ys : List (List Arm)) : List (List Arm) :=
  groups w ++ (xs.map (fanGroup w) ++ ys)

def paired (w : List Nat) (xs : List (Nat × Nat) := []) (ys : List (List Arm) := []) : List (Arm × Arm) :=
  (extended w xs ys).flatMap fun g => g.flatMap fun a => g.map (fun b => (a,b))

def rope (w : List Nat) (xs : List (Nat × Nat) := []) (ys : List (List Arm) := []) : List (Arm × Nat) :=
  ((extended w xs ys).flatten.map (fun e => (e,1))) ++ (rim w.length).flatMap (fun e => [(e,4),(e.swap,4)])

noncomputable def area (g : List Arm) (z : Port → Point) : ℝ :=
  (g.map fun e => cross (z e.1) (z e.2)).sum

def Original (w : List Nat) (r : ℝ) (z : Port → Point) : Prop :=
  (∀ i, sqNorm (z (.anchor i)) = 1) ∧
  (∀ g ∈ groups w, ∀ a ∈ g, ∀ b ∈ g,
    sqDist (z a.1) (z a.2) = sqDist (z b.1) (z b.2)) ∧
  (∀ g ∈ groups w, ∀ a ∈ g, sqDist (z a.1) (z a.2) ≤ r^2) ∧
  (∀ a ∈ rim w.length, sqDist (z a.1) (z a.2) ≤ 4*r^2) ∧
  (∀ i, (1-upperRadius)^2 ≤ sqNorm (z (.owner i))) ∧
  (∀ j, j<w.length → (1-3*upperRadius)^2 ≤ sqNorm (z (.shell j))) ∧
  (area (rim w.length) z ≤ 2*((18-w.length : Nat) : ℝ)*(12990381057/10000000000 : ℝ)*r^2) ∧
  (2*(30323/10000 : ℝ) ≤ area switches z)

namespace Original

variable {w : List Nat} {r : ℝ} {z : Port → Point}

theorem unit (h : Original w r z) : ∀ i, sqNorm (z (.anchor i)) = 1 :=
  h.1

theorem tied (h : Original w r z) : ∀ g ∈ groups w, ∀ a ∈ g, ∀ b ∈ g,
    sqDist (z a.1) (z a.2) = sqDist (z b.1) (z b.2) :=
  h.2.1

theorem arm (h : Original w r z) : ∀ g ∈ groups w, ∀ a ∈ g, sqDist (z a.1) (z a.2) ≤ r^2 :=
  h.2.2.1

theorem chord (h : Original w r z) : ∀ a ∈ rim w.length, sqDist (z a.1) (z a.2) ≤ 4*r^2 :=
  h.2.2.2.1

theorem ownerFar (h : Original w r z) : ∀ i, (1-upperRadius)^2 ≤ sqNorm (z (.owner i)) :=
  h.2.2.2.2.1

theorem shellFar (h : Original w r z) : ∀ j, j<w.length → (1-3*upperRadius)^2 ≤ sqNorm (z (.shell j)) :=
  h.2.2.2.2.2.1

theorem shell (h : Original w r z) : area (rim w.length) z ≤ 2*((18-w.length : Nat) : ℝ)*(12990381057/10000000000 : ℝ)*r^2 :=
  h.2.2.2.2.2.2.1

theorem lower (h : Original w r z) : 2*(30323/10000 : ℝ) ≤ area switches z :=
  h.2.2.2.2.2.2.2

end Original

structure Mount where
  reverse : Bool
  ports : Array Port
  deriving DecidableEq, Repr

def Mount.atSite (m : Mount) (i : Fin 80) : Port := m.ports[i.val]?.getD (.anchor 0)
def Mount.atEdge (m : Mount) (e : Edge) : Arm := (m.atSite e.1,m.atSite e.2)
def Mount.orient (m : Mount) (e : Edge) : Arm := if m.reverse then (m.atEdge e).swap else m.atEdge e

def Mount.Binds (m : Mount) (s : Shape) (w : List Nat) (xs : List (Nat × Nat) := []) (ys : List (List Arm) := []) : Prop :=
  (∀ j∈s.sectors, ∃ v ∈ List.range w.length, 0<w.getD v 0 ∧ s.word.getD j 0=w.getD v 0 ∧
    ((s.sectorCycle j).map m.orient).Perm (sectorBoundary w v)) ∧ s.word.length=w.length ∧
  (∀ i ∈ List.range 17, ∃ j : Fin 17, m.atSite (site i)=.anchor j) ∧
  (∀ e ∈ s.equalities, (m.atEdge e.1,m.atEdge e.2) ∈ paired w xs ys) ∧
  (∀ e ∈ s.main, (m.atEdge e.1,e.2) ∈ rope w xs ys) ∧
  (∀ i : Nat, i ∈ List.range (34+s.word.length) → (17 : Nat) ≤ i →
    if i<34 then ∃ j : Fin 17, m.atSite (site i)=.owner j
    else ∃ j ∈ List.range w.length, m.atSite (site i)=.shell j) ∧
  ((cycle s.word.length 34).map m.orient).Perm (rim w.length) ∧
  ((cycle 17 0).map m.orient).Perm switches

instance (m : Mount) (s : Shape) (w : List Nat) (xs : List (Nat × Nat)) (ys : List (List Arm)) : Decidable (m.Binds s w xs ys) := by
  unfold Mount.Binds
  letI (i : Nat) : Decidable
      (if i < 34 then ∃ j : Fin 17, m.atSite (site i) = .owner j
       else ∃ j ∈ List.range w.length, m.atSite (site i) = .shell j) := by
    split <;> infer_instance
  refine @instDecidableAnd _ _ ?_
    (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_
      (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_))))))
  all_goals infer_instance

noncomputable def Mount.place (m : Mount) (z : Port → Point) (i : Fin 80) : Point :=
  mirror m.reverse (z (m.atSite i))

private theorem distance_swap (p q : Point) : sqDist p q=sqDist q p := by
  dsimp [sqDist]
  ring

theorem mount_area (m : Mount) (z : Port → Point) (g : List Edge) (t : List Arm)
    (h : (g.map m.orient).Perm t) : Physical.twiceArea g (m.place z) = area t z := by
  have hev (e : Edge) : cross (m.place z e.1) (m.place z e.2) =
      cross (z (m.orient e).1) (z (m.orient e).2) := by
    cases hr : m.reverse
    · simp [Mount.place,mirror,Mount.orient,Mount.atEdge,hr]
    · simp [Mount.place,mirror,Mount.orient,Mount.atEdge,hr,cross]
      ring
  unfold Physical.twiceArea area
  simpa only [List.map_map,Function.comp_def,hev] using
    (h.map (fun e : Arm => cross (z e.1) (z e.2))).sum_eq

theorem placed_over (s : Shape) (w : List Nat) (m : Mount) (xs : List (Nat × Nat))
    (ys : List (List Arm)) (h : m.Binds s w xs ys) {r : ℝ} {z : Port → Point} (o : Original w r z)
    (fans : ∀ u∈xs, ∃ d : ℝ, d≤r^2 ∧ ∀ a∈fanGroup w u, sqDist (z a.1) (z a.2)=d)
    (centers : ∀ g∈ys, ∃ d : ℝ, d≤r^2 ∧ ∀ a∈g, sqDist (z a.1) (z a.2)=d)
    (sectors : ∀ _j∈s.sectors, ∀ v<w.length, 0<w.getD v 0 → area (sectorBoundary w v) z ≤
      2*(w.getD v 0 : ℝ)*(12990381057/10000000000 : ℝ)*r^2) : Model s (m.place z) r := by
  have equal (g) (hg : g∈extended w xs ys) (a) (ha : a∈g) (b) (hb : b∈g) :
      sqDist (z a.1) (z a.2)=sqDist (z b.1) (z b.2) := by
    obtain h|h := List.mem_append.mp hg
    · exact o.tied g h a ha b hb
    · obtain h|h := List.mem_append.mp h
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
        obtain ⟨_,hd,he⟩ := fans u hu
        exact (he a ha).trans (he b hb).symm
      · obtain ⟨_,hd,he⟩ := centers g h
        exact (he a ha).trans (he b hb).symm
  have bound (g) (hg : g∈extended w xs ys) (a) (ha : a∈g) : sqDist (z a.1) (z a.2)≤r^2 := by
    obtain h|h := List.mem_append.mp hg
    · exact o.arm g h a ha
    · obtain h|h := List.mem_append.mp h
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
        obtain ⟨_,hd,he⟩ := fans u hu
        exact (he a ha).trans_le hd
      · obtain ⟨_,hd,he⟩ := centers g h
        exact (he a ha).trans_le hd
  obtain ⟨hsector,hlen,hq,ht,hl,hf,hs,ha⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := hq i hi
    simp [Mount.place,mirror_norm,hj,o.unit j]
  · intro e he
    obtain ⟨g,hg,hit⟩ := List.mem_flatMap.mp (ht e he)
    obtain ⟨a,hag,hit'⟩ := List.mem_flatMap.mp hit
    obtain ⟨b,hbg,eqv⟩ := List.mem_map.mp hit'
    have ex : a = m.atEdge e.1 := congrArg Prod.fst eqv
    have ey : b = m.atEdge e.2 := congrArg Prod.snd eqv
    simp only [Mount.place,mirror_dist]
    change sqDist (z (m.atEdge e.1).1) (z (m.atEdge e.1).2) =
      sqDist (z (m.atEdge e.2).1) (z (m.atEdge e.2).2)
    rw [←ex,←ey]
    exact equal g hg a hag b hbg
  · intro e he
    have mem := hl e he
    obtain hit|hit := List.mem_append.mp mem
    · obtain ⟨a,hag,eqv⟩ := List.mem_map.mp hit
      obtain ⟨g,hg,hg'⟩ := List.mem_flatten.mp hag
      have ex := congrArg Prod.fst eqv
      have ep := congrArg Prod.snd eqv
      change a=m.atEdge e.1 at ex
      change 1=e.2 at ep
      simp only [Mount.place,mirror_dist,←ep,Nat.cast_one,one_mul]
      change sqDist (z (m.atEdge e.1).1) (z (m.atEdge e.1).2) ≤ r^2
      rw [←ex]
      exact bound _ hg _ hg'
    · obtain ⟨a,ha,hit'⟩ := List.mem_flatMap.mp hit
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit'
      obtain eqv|eqv := hit'
      all_goals
        have ex := congrArg Prod.fst eqv
        have ep := congrArg Prod.snd eqv
        change e.2=4 at ep
        change sqDist (m.place z e.1.1) (m.place z e.1.2) ≤ (e.2 : ℝ)*r^2
        simp only [Mount.place,mirror_dist,ep,Nat.cast_ofNat]
        change sqDist (z (m.atEdge e.1).1) (z (m.atEdge e.1).2) ≤ 4*r^2
      · change m.atEdge e.1=a at ex
        simpa only [ex] using o.chord a ha
      · change m.atEdge e.1=a.swap at ex
        simpa only [ex,Prod.fst_swap,Prod.snd_swap,distance_swap (z a.2) (z a.1)] using o.chord a ha
  · intro i hlo hhi
    have pos := hf i (List.mem_range.mpr hhi) hlo
    by_cases hs : i<34
    · simp only [hs,ite_true] at pos ⊢
      obtain ⟨j,hj⟩ := pos
      simpa only [Mount.place,mirror_norm,hj,one_mul] using o.ownerFar j
    · simp only [hs,ite_false] at pos ⊢
      obtain ⟨j,hj,e⟩ := pos
      simpa only [Mount.place,mirror_norm,e] using o.shellFar j (List.mem_range.mp hj)
  · rw [mount_area m z _ _ hs,hlen]
    exact o.shell
  · intro j hj
    obtain ⟨v,hlo,hpos,hval,hturn⟩ := hsector j hj
    rw [mount_area m z _ _ hturn,hval]
    exact sectors j hj v (List.mem_range.mp hlo) hpos
  · rw [mount_area m z _ _ ha]
    exact o.lower

theorem placed_extended (s : Shape) (w : List Nat) (m : Mount) (xs : List (Nat × Nat))
    (h : m.Binds s w xs) {r : ℝ} {z : Port → Point} (o : Original w r z)
    (fans : ∀ u∈xs, ∃ d : ℝ, d≤r^2 ∧ ∀ a∈fanGroup w u, sqDist (z a.1) (z a.2)=d)
    (sectors : ∀ _j∈s.sectors, ∀ v<w.length, 0<w.getD v 0 → area (sectorBoundary w v) z ≤
      2*(w.getD v 0 : ℝ)*(12990381057/10000000000 : ℝ)*r^2) : Model s (m.place z) r :=
  placed_over s w m xs [] h o fans (by simp) sectors

theorem placed_model (s : Shape) (w : List Nat) (m : Mount) (h : m.Binds s w)
    {r : ℝ} {z : Port → Point} (o : Original w r z) (hempty : s.sectors=[]) :
    Model s (m.place z) r :=
  placed_extended s w m [] h o (by simp) (by simp [hempty])

end DiskCovering.N27.Classification.Area17
