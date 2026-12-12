module

public import DiskCovering.N29.Lower.B16.Leaf.Run
meta import DiskCovering.N29.Lower.B16.Leaf.Run

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen (ownerAt)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot nextOwner prevOwner rim16 knot two_rods)
open Residual.Bridge.Receiver.BridgeLeaf (steps rest site_cases sideFaces NoChord linkFaces supportTri only_shell_support parent_faces three_owners_two_sides original_owner_link_at)
open scoped Classical BigOperators
noncomputable section

private def joined {α : Type*} (xs : List α) (a b : α) :=
  (a,b)∈xs.zip xs.tail ∨ (b,a)∈xs.zip xs.tail

private theorem front {α : Type*} {p x : α} {xs : List α} (nd : xs.Nodup) (h : xs.head?=some p)
    (ne : p≠x) (pair : joined xs p x) : ∃ l,xs=p::x::l := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    have eq : a=p := by simpa using h
    subst a
    cases xs with
    | nil => simp [joined] at pair
    | cons b xs =>
      have pn := (List.nodup_cons.mp nd).1
      have e : b=x := by
        rcases pair with f|f
        · rcases List.mem_cons.mp f with eq|tail
          · exact (congrArg Prod.snd eq).symm
          · exact (pn (Residual.Receiver.BridgeLeaf.Cut.zip_members _ _ tail).1).elim
        · rcases List.mem_cons.mp f with eq|tail
          · exact (ne (congrArg Prod.fst eq).symm).elim
          · exact (pn (List.mem_cons_of_mem b (Residual.Receiver.BridgeLeaf.Cut.zip_members _ _ tail).2)).elim
      exact ⟨xs,by rw [e]⟩

private theorem path {α : Type*} {p x q : α} {xs : List α} (nd : xs.Nodup)
    (h : xs.head?=some p) (t : xs.getLast?=some q)
    (px : p≠x) (pq : p≠q) (xq : x≠q)
    (left : joined xs p x) (right : joined xs x q) : xs=[p,x,q] := by
  obtain ⟨zs,rfl⟩ := front nd h px left
  have inside : joined (x::zs) x q := by
    rcases right with f|f
    · rcases List.mem_cons.mp f with eq|tail
      · exact (px (congrArg Prod.fst eq).symm).elim
      · exact Or.inl tail
    · rcases List.mem_cons.mp f with eq|tail
      · exact (pq (congrArg Prod.fst eq).symm).elim
      · exact Or.inr tail
  have nx := (List.nodup_cons.mp nd).2
  obtain ⟨tail,tt⟩ := front nx rfl xq inside
  have zz : zs=q::tail := (List.cons.inj tt).2
  subst zs
  cases tail with
  | nil => rfl
  | cons z l =>
    exact ((List.nodup_cons.mp ((List.nodup_cons.mp nx).2)).1
      (Residual.Receiver.BridgeLeaf.Cut.last_mem (z::l) q (by simpa using t))).elim

private theorem link_pair {n : ℕ} {c u v : Fin n} {xs : List (Fin n)} (uc : u≠c) (vc : v≠c) (uv : u≠v)
    (member : ({c,u,v}:Finset (Fin n))∈linkFaces c xs) : joined xs u v := by
  obtain ⟨⟨a,b⟩,h,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
  have U : u∈({c,a,b}:Finset (Fin n)) := eq.symm ▸ (by simp : u∈({c,u,v}:Finset (Fin n)))
  have V : v∈({c,a,b}:Finset (Fin n)) := eq.symm ▸ (by simp : v∈({c,u,v}:Finset (Fin n)))
  simp only [Finset.mem_insert,Finset.mem_singleton,uc,vc,false_or] at U V
  rcases U with a'|a' <;> rcases V with b'|b'
  · exact (uv (a'.trans b'.symm)).elim
  · exact Or.inl (by simpa [←a',←b'] using h)
  · exact Or.inr (by simpa [←a',←b'] using h)
  · exact (uv (a'.trans b'.symm)).elim

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=16} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {x : Fin n}

/-- An owner flanked by two actual leaf rows has its entire retained link
equal to [next owner,leaf,previous owner]. It cannot supply a shell edge. -/
theorem fan_middle (Z : OuterRows D Q hb P x) (k : Slot)
    (left : Z.w (prevOwner k)=x) (right : Z.w k=x) :
    ∀ u∈neighbors D.labels.1 (ownerAt D hb k),u=ownerAt D hb (nextOwner k) ∨ u=x ∨ u=ownerAt D hb (prevOwner k) := by
  let o := ownerAt D hb
  obtain ⟨oi,all,R⟩ := rim16 D hb
  have owns (l : Slot) : o l∈positiveOwners d := all ▸ Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have xo : x∉positiveOwners d := right ▸ Z.inner k
  have xne (l : Slot) : x≠o l := fun eq => xo (eq.symm ▸ owns l)
  have ring := (by decide : ∀ k : Slot,nextOwner (prevOwner k)=k ∧ nextOwner k≠k ∧ prevOwner k≠k ∧
    nextOwner k≠prevOwner k) k
  obtain ⟨next,mn,pn,apart⟩ := ring
  have rim (l : Slot) : (o l,o (nextOwner l))∈D.labels.2 := R.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ l)
  obtain ⟨xs,nd,_,head,tail,mem,faces⟩ := original_owner_link_at D o nextOwner prevOwner (by decide) rim k
  have F (u v : Fin n) (uc : u≠o k) (vc : v≠o k) (uv : u≠v)
      (hr : ({o k,u,v}:Finset (Fin n))∈D.labels.1) : joined xs u v :=
    link_pair uc vc uv (faces ▸ Finset.mem_filter.mpr ⟨hr,by simp⟩)
  have rrow := Z.actual k
  have lrow := Z.actual (prevOwner k)
  unfold rimTriple at lrow rrow
  rw [right] at rrow
  rw [left,next] at lrow
  have L := F (o (nextOwner k)) x (oi.ne mn) (xne k) (xne _).symm
    (by
      change ({x,o k,o (nextOwner k)}:Finset (Fin n))∈D.labels.1 at rrow
      convert rrow using 1
      ext z
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto)
  have J := F x (o (prevOwner k)) (xne k) (oi.ne pn) (xne _)
    (by
      change ({x,o (prevOwner k),o k}:Finset (Fin n))∈D.labels.1 at lrow
      convert lrow using 1
      ext z
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto)
  have full := path nd head tail (xne _).symm (oi.ne apart) (xne _) L J
  intro u hu
  simpa [full] using (mem u).mpr hu

def finish (j : Slot) (m : Fin 6) := j+(⟨m.val,m.isLt.trans (by decide : 6<16)⟩ : Slot)

private theorem flank : ∀ (j k : Slot) (m : Fin 6),2≤m.val → k∈window j m.val →
    k≠j → k≠finish j m → prevOwner k∈innerPairs (window j m.val) ∧ k∈innerPairs (window j m.val) := by native_decide

/-- The two real bridge owners are exactly the two ends of the positive
leaf run in the original rim orientation. All internal owners of the run
have no other retained inner neighbor. -/
theorem leaf_endpoints (A : Autonomous d mark r D.labels Q) (Z : OuterRows D Q hb P x)
    (alone : rest (positiveOwners d) Q={x}) (H : NoChord D) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) :
    ∃ j : Slot,∃ m : Fin 6,2≤m.val ∧ ownerSlots D hb x=window j m.val ∧
      (∀ i,Z.w i=x ↔ i∈innerPairs (window j m.val)) ∧
      ({Z.a,Z.b}:Finset (Fin n))={ownerAt D hb j,ownerAt D hb (finish j m)} ∧
      ∀ k∈window j m.val,k≠j → k≠finish j m → ∀ u∈neighbors D.labels.1 (ownerAt D hb k),
        u∈positiveOwners d ∨ u=x := by
  let o := ownerAt D hb
  obtain ⟨j,m,hm,run,cls⟩ := leaf_owner_run A P alone H Z M hu
  have owns (k : Slot) : o k∈positiveOwners d := by
    have mem := Finset.mem_image_of_mem (ownerAt D hb) (Finset.mem_univ k)
    rw [(rim16 D hb).2.1] at mem
    exact mem
  have middle (k : Slot) (hw : k∈window j m.val) (kj : k≠j) (km : k≠finish j m) :
      ∀ u∈neighbors D.labels.1 (o k),u∈positiveOwners d ∨ u=x := by
    obtain ⟨l,r⟩ := flank j k m hm hw kj km
    intro u ad
    rcases fan_middle Z k ((cls _).mpr l) ((cls _).mpr r) u ad with e|e|e
    · exact Or.inl (e.symm ▸ owns _)
    · exact Or.inr e
    · exact Or.inl (e.symm ▸ owns _)
  have xo := (Finset.mem_sdiff.mp (alone.symm ▸ Finset.mem_singleton_self x : x∈rest (positiveOwners d) Q)).2
  have yq := (Finset.mem_filter.mp (Z.parent.symm ▸ Finset.mem_singleton_self Z.y)).1
  have yn : Z.y∉positiveOwners d := Finset.disjoint_left.mp A.nonowners yq
  have yx : Z.y≠x := fun eq => xo (Finset.mem_union_left _ (eq ▸ yq))
  have endpoint (b : Fin n) (bo : b∈positiveOwners d) (face : ({x,Z.y,b}:Finset (Fin n))∈D.labels.1) :
      b=o j ∨ b=o (finish j m) := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ((rim16 D hb).2.1.symm ▸ bo)
    change ({x,Z.y,o k}:Finset (Fin n))∈D.labels.1 at face
    have xn : x≠o k := fun eq => xo (Finset.mem_union_right _ (eq.symm ▸ bo))
    have adj := adjacent_of_face face xn (by simp) (by simp)
    have win : k∈window j m.val := run ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj⟩ : k∈ownerSlots D hb x)
    by_cases e : k=j
    · exact Or.inl (congrArg o e)
    by_cases f : k=finish j m
    · exact Or.inr (congrArg o f)
    have adjY := adjacent_of_face face (show o k≠Z.y from fun ex => yn (ex ▸ bo)) (by simp) (by simp)
    exact ((middle k win e f Z.y adjY).elim yn yx).elim
  have ao := endpoint Z.a Z.a_owner Z.bridgeA
  have bo := endpoint Z.b Z.b_owner Z.bridgeB
  refine ⟨j,m,hm,run,cls,?_,middle⟩
  change ({Z.a,Z.b}:Finset (Fin n))={o j,o (finish j m)}
  rcases ao with a|a <;> rcases bo with b|b
  · exact (Z.distinct (a.trans b.symm)).elim
  · rw [a,b]
  · rw [a,b,Finset.pair_comm]
  · exact (Z.distinct (a.trans b.symm)).elim

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf
