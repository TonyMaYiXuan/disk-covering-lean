module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.Sector37

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing

abbrev Faces := Finset (Fin 12) → Prop

/-- Forward step on the original shell; local label 11 is never a shell label. -/
def shellStep (i : Fin 11) (j : Nat) : Fin 11 := ⟨(i.val + j) % 11, by omega⟩

@[simp] theorem shellStep_zero (i : Fin 11) : shellStep i 0 = i := by
  apply Fin.ext
  simp [shellStep, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem shellStep_add (i : Fin 11) (a b : Nat) :
    shellStep (shellStep i a) b = shellStep i (a + b) := by
  apply Fin.ext
  simp only [shellStep, Nat.mod_add_mod, Nat.add_assoc]

def ear (faces : Faces) (i : Fin 11) : Prop :=
  faces {i.castSucc, (shellStep i 1).castSucc, (shellStep i 2).castSucc}

def deepFace (faces : Faces) (i : Fin 11) (span : Nat) : Prop :=
  faces {i.castSucc, (shellStep i span).castSucc, 11}

/-- The chord of this shell interval has a filling formed from real faces.
A one-edge interval is empty. Otherwise its incident triangle splits it
into two smaller shell intervals. -/
inductive ShellPocket (faces : Faces) : Fin 11 → Nat → Prop
  | edge (i : Fin 11) : ShellPocket faces i 1
  | split (i : Fin 11) (left right : Nat)
      (face : faces {i.castSucc, (shellStep i left).castSucc, (shellStep i (left + right)).castSucc})
      (first : ShellPocket faces i left) (second : ShellPocket faces (shellStep i left) right) :
      ShellPocket faces i (left + right)

/-- Only the three shell edges of the rejected fan need a gap description,
and only when their own face does not meet the unique deep point. -/
def FanGaps (faces : Faces) : Prop :=
  ∀ i : Fin 11, 6 ≤ i.val → i.val ≤ 8 → ¬deepFace faces i 1 →
    ∃ start : Fin 11, ∃ span : Nat, 2 ≤ span ∧ span ≤ 4 ∧
    (∃ offset < span, i = shellStep start offset) ∧
    ShellPocket faces start span ∧ deepFace faces start span

private theorem ShellPocket.span_pos {faces : Faces} {i : Fin 11} {span : Nat}
    (pocket : ShellPocket faces i span) : 0 < span := by
  induction pocket <;> omega

private theorem ShellPocket.exists_ear {faces : Faces} {i : Fin 11} {span : Nat}
    (pocket : ShellPocket faces i span) (hspan : 2 ≤ span) :
    ∃ offset, offset + 2 ≤ span ∧ ear faces (shellStep i offset) := by
  induction pocket with
  | edge i => omega
  | split i left right hface first second ihl ihr =>
    have hl := first.span_pos
    have hr := second.span_pos
    by_cases hleft : 2 ≤ left
    · obtain ⟨offset, ho, he⟩ := ihl hleft
      exact ⟨offset, by omega, he⟩
    by_cases hright : 2 ≤ right
    · obtain ⟨offset, ho, he⟩ := ihr hright
      exact ⟨left + offset, by omega, by simpa only [shellStep_add] using he⟩
    have hl' : left = 1 := by omega
    have hr' : right = 1 := by omega
    subst left right
    exact ⟨0, by omega, by simpa [ear] using hface⟩

private theorem ShellPocket.ear_of_two {faces : Faces} {i : Fin 11}
    (pocket : ShellPocket faces i 2) : ear faces i := by
  obtain ⟨offset, ho, he⟩ := pocket.exists_ear (by omega)
  have : offset = 0 := by omega
  simpa [this] using he

private theorem ShellPocket.split_of_two {faces : Faces} {i : Fin 11} {span : Nat}
    (pocket : ShellPocket faces i span) (hs : 2 ≤ span) :
    ∃ left right, left + right = span ∧
      faces {i.castSucc, (shellStep i left).castSucc, (shellStep i span).castSucc} ∧
      ShellPocket faces i left ∧ ShellPocket faces (shellStep i left) right := by
  cases pocket with
  | edge i => omega
  | split i left right hface first second => exact ⟨left, right, rfl, hface, first, second⟩

private theorem interval_with_ear_crosses_fan {start : Fin 11} {span offset earOffset : Nat}
    (hspan : span ≤ 4) (ho : offset < span) (heOffset : earOffset + 2 ≤ span)
    (hf : 6 ≤ (shellStep start offset).val ∧ (shellStep start offset).val ≤ 8)
    (he : shellStep start earOffset = 0 ∨ shellStep start earOffset = 1 ∨
      shellStep start earOffset = 3) :
    start = 3 ∧ span = 4 := by
  have hstart := start.isLt
  change 6 ≤ (start.val + offset) % 11 ∧ (start.val + offset) % 11 ≤ 8 at hf
  rcases he with h | h | h
  · have e : (start.val + earOffset) % 11 = 0 := congrArg Fin.val h
    omega
  · have e : (start.val + earOffset) % 11 = 1 := congrArg Fin.val h
    omega
  · have e : (start.val + earOffset) % 11 = 3 := congrArg Fin.val h
    exact ⟨Fin.ext (by omega), by omega⟩

/-- The 3–7 pentagon can use neither of the ears starting at 4 or 5, so
its split from the 3–7 chord must go through 6, and then through 5. -/
private theorem pentagon_faces {faces : Faces} (pocket : ShellPocket faces 3 4)
    (h4 : ¬ ear faces 4) (h5 : ¬ ear faces 5) :
    faces {3,4,5} ∧ faces {3,5,6} ∧ faces {3,6,7} := by
  obtain ⟨left, right, hsum, ht, p, q⟩ := pocket.split_of_two (by decide)
  have hl := p.span_pos
  have hr := q.span_pos
  have hs : left = 1 ∨ left = 2 ∨ left = 3 := by omega
  rcases hs with rfl | rfl | rfl
  · have hright : right = 3 := by omega
    subst right
    obtain ⟨offset, ho, he⟩ := q.exists_ear (by decide)
    have hcases : offset = 0 ∨ offset = 1 := by omega
    rcases hcases with rfl | rfl
    · exact False.elim (h4 he)
    · exact False.elim (h5 he)
  · have hright : right = 2 := by omega
    subst right
    exact False.elim (h5 q.ear_of_two)
  · obtain ⟨left, right, hsum, ht', p', q'⟩ := p.split_of_two (by decide)
    have hl := p'.span_pos
    have hr := q'.span_pos
    have hs : left = 1 ∨ left = 2 := by omega
    rcases hs with rfl | rfl
    · have hright : right = 2 := by omega
      subst right
      exact False.elim (h4 q'.ear_of_two)
    · exact ⟨p'.ear_of_two, ht', ht⟩

/-- Every allowed filling has the same four original faces. The three
missing-face possibilities use one interval argument, not a filling table. -/
theorem sector_faces_of_ear_starts {faces : Faces} (gaps : FanGaps faces)
    (ears : ∀ i, ear faces i → i = 0 ∨ i = 1 ∨ i = 3)
    (fan : ¬ (deepFace faces 6 1 ∧ deepFace faces 7 1 ∧ deepFace faces 8 1)) :
    ∀ i, faces {(sectorFace i).1, (sectorFace i).2.1, (sectorFace i).2.2} := by
  classical
  have hmissing : ∃ j : Fin 11, 6 ≤ j.val ∧ j.val ≤ 8 ∧ ¬ deepFace faces j 1 := by
    by_contra! h
    exact fan ⟨h 6 (by decide) (by decide), h 7 (by decide) (by decide),
      h 8 (by decide) (by decide)⟩
  obtain ⟨j, hjlo, hjhi, hj⟩ := hmissing
  obtain ⟨start, span, hspan, hhi, ⟨offset, ho, rfl⟩, pocket, dss⟩ := gaps j hjlo hjhi hj
  obtain ⟨earOffset, heOffset, he⟩ := pocket.exists_ear hspan
  obtain ⟨rfl, rfl⟩ := interval_with_ear_crosses_fan hhi ho heOffset ⟨hjlo, hjhi⟩ (ears _ he)
  have h4 : ¬ ear faces 4 := fun h =>
    (by decide : ¬ ((4 : Fin 11) = 0 ∨ (4 : Fin 11) = 1 ∨ (4 : Fin 11) = 3)) (ears _ h)
  have h5 : ¬ ear faces 5 := fun h =>
    (by decide : ¬ ((5 : Fin 11) = 0 ∨ (5 : Fin 11) = 1 ∨ (5 : Fin 11) = 3)) (ears _ h)
  obtain ⟨h0, h1, h2⟩ := pentagon_faces pocket h4 h5
  intro i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact dss

def bannedEarStarts : Finset (Fin 11) := {4,5,6,7,8,9}

end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing
