module

public import DiskCovering.N18.Lower.Classification.Kernels

@[expose] public section

/-!
The complete bounded cap/fan parameter domain.

The input predicate describes caps by polygon dissections and bounds the actual
removed-owner count and total advance. It does not contain generator membership.
`admissible_mem_fullDomain` proves membership. A separate geometric step must
produce the decomposition and a literal relabeling to the selected core.
-/
namespace DiskCovering.N18.Lower.Classification.Census

structure Cap where
  removed : Nat
  faces : Faces
  deriving DecidableEq, Repr

abbrev Fan := List Cap
abbrev Fans := List Fan

def capWeight (c : Cap) : Nat := c.removed + 1

def fanWeight (fan : Fan) : Nat := (fan.map capWeight).sum

def totalWeight (fans : Fans) : Nat := (fans.map fanWeight).sum

def CapDissection (maxRemoved : Nat) (c : Cap) : Prop :=
  c.removed ≤ maxRemoved ∧
    PolygonDissection (List.range (c.removed + 2)) c.faces

def capGenerate (maxRemoved : Nat) : List Cap :=
  (List.range (maxRemoved + 1)).flatMap fun e =>
    (polygonGenerate (e + 2) (List.range (e + 2))).map fun fs => ⟨e, fs⟩

theorem cap_complete {e : Nat} {c : Cap} (h : CapDissection e c) :
    c ∈ capGenerate e := by
  apply List.mem_flatMap.mpr
  refine ⟨c.removed, List.mem_range.mpr (Nat.lt_succ_of_le h.1), ?_⟩
  exact List.mem_map.mpr ⟨c.faces, polygon_complete h.2 _ (by simp), by cases c; rfl⟩

/-- At most `fuel` cap edges, with at most `budget` original owner steps. -/
def fanGenerate (maxRemoved : Nat) : Nat → Nat → List Fan
  | 0, _ => [[]]
  | fuel + 1, budget => [[]] ++ (capGenerate maxRemoved).flatMap fun c =>
      if capWeight c ≤ budget then
        (fanGenerate maxRemoved fuel (budget - capWeight c)).map fun tail => c :: tail
      else []

theorem fan_length_le_weight (fan : Fan) : fan.length ≤ fanWeight fan := by
  induction fan with
  | nil => simp [fanWeight]
  | cons c tail ih =>
      change tail.length + 1 ≤ capWeight c + fanWeight tail
      have hc : 0 < capWeight c := Nat.succ_pos c.removed
      omega

theorem fan_complete {maxRemoved fuel budget : Nat} {fan : Fan}
    (hcaps : ∀ c ∈ fan, CapDissection maxRemoved c)
    (hlen : fan.length ≤ fuel) (hweight : fanWeight fan ≤ budget) :
    fan ∈ fanGenerate maxRemoved fuel budget := by
  induction fan generalizing fuel budget with
  | nil => cases fuel <;> simp [fanGenerate]
  | cons c tail ih =>
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hc := hcaps c (by simp)
          have ht : ∀ d ∈ tail, CapDissection maxRemoved d := by
            intro d hd; exact hcaps d (by simp [hd])
          have hl : tail.length ≤ fuel := by simpa using Nat.le_of_succ_le_succ hlen
          have hw : capWeight c + fanWeight tail ≤ budget := by
            simpa [fanWeight] using hweight
          simp only [fanGenerate]
          apply List.mem_append_right
          apply List.mem_flatMap.mpr
          refine ⟨c, cap_complete hc, ?_⟩
          rw [ite_eq_left (by omega)]
          exact List.mem_map.mpr ⟨tail, ih ht hl (by omega), rfl⟩

/-- Remaining-weight recursion, retaining only exact total B at the leaf. -/
def rowGenerate (options : List Fan) : Nat → Nat → List Fans
  | 0, remaining => if remaining = 0 then [[]] else []
  | slots + 1, remaining => options.flatMap fun fan =>
      if fanWeight fan ≤ remaining then
        (rowGenerate options slots (remaining - fanWeight fan)).map fun tail => fan :: tail
      else []

theorem row_complete {options : List Fan} {fans : Fans} {slots total : Nat}
    (hopts : ∀ fan ∈ fans, fan ∈ options)
    (hlen : fans.length = slots) (hweight : totalWeight fans = total) :
    fans ∈ rowGenerate options slots total := by
  induction fans generalizing slots total with
  | nil =>
      have hs : slots = 0 := by simpa using hlen.symm
      have ht : total = 0 := by simpa [totalWeight] using hweight.symm
      subst slots
      subst total
      simp [rowGenerate, totalWeight]
  | cons fan tail ih =>
      cases slots with
      | zero => simp at hlen
      | succ slots =>
          have hl : tail.length = slots := by simpa using hlen
          have hw : fanWeight fan + totalWeight tail = total := by
            simpa [totalWeight] using hweight
          simp only [rowGenerate]
          apply List.mem_flatMap.mpr
          refine ⟨fan, hopts fan (by simp), ?_⟩
          rw [ite_eq_left (by omega)]
          apply List.mem_map.mpr
          refine ⟨tail, ih (fun f hf => hopts f (by simp [hf])) hl (by omega), rfl⟩

def positiveBranch (b : Branch) : Bool := decide (b.deep = 1 ∨ b.B = 13)

def minimumGuards (b : Branch) : Nat := if b.B = 11 then 6 else 5

def fanOptions (b : Branch) : List Fan :=
  (fanGenerate (b.B - 11) (b.B - 9) (b.B - 9)).filter fun fan =>
    !positiveBranch b || !fan.isEmpty

def guardCount (fans : Fans) : Nat :=
  (fans.filter (fun fan => !fan.isEmpty)).length

/-- Actual neighbors in the retained inner triangle table. -/
def coreDegree (core : Faces) (v : Nat) : Nat :=
  (((core.filter (fun f => f.contains v)).flatten.filter
    (fun w => decide (w ≠ v))).eraseDups).length

def degreeCheck (ker : Kernel) (fans : Fans) : Bool :=
  (List.range ker.branch.k).all fun v =>
    decide (4 ≤ coreDegree ker.faces v + (fans.getD v []).length + 1)

structure NormalForm where
  kernel : Kernel
  fans : Fans
  deriving DecidableEq, Repr

/-- This is the post-normalization combinatorial input. The separate
`DiskDissection` theorem supplies the core orbit; geometric annulus cutting
and relabeling must still bind the physical face table to this normal form. -/
structure Admissible (m : NormalForm) : Prop where
  kernel_mem : m.kernel ∈ kernels
  caps : ∀ fan ∈ m.fans, ∀ c ∈ fan, CapDissection (m.kernel.branch.B - 11) c
  fan_bound : ∀ fan ∈ m.fans, fanWeight fan ≤ m.kernel.branch.B - 9
  positive : positiveBranch m.kernel.branch = true → ∀ fan ∈ m.fans, fan ≠ []
  length : m.fans.length = m.kernel.branch.k
  total : totalWeight m.fans = m.kernel.branch.B
  guards : minimumGuards m.kernel.branch ≤ guardCount m.fans
  degree : degreeCheck m.kernel m.fans = true

def fullDomain : List NormalForm :=
  kernels.flatMap fun ker =>
    ((rowGenerate (fanOptions ker.branch) ker.branch.k ker.branch.B).filter
      (fun fans => decide (minimumGuards ker.branch ≤ guardCount fans) &&
        degreeCheck ker fans)).map fun fans => ⟨ker, fans⟩

theorem admissible_mem_fullDomain {m : NormalForm} (h : Admissible m) :
    m ∈ fullDomain := by
  apply List.mem_flatMap.mpr
  refine ⟨m.kernel, h.kernel_mem, ?_⟩
  apply List.mem_map.mpr
  refine ⟨m.fans, ?_, by cases m; rfl⟩
  apply List.mem_filter.mpr
  constructor
  · apply row_complete ?_ h.length h.total
    intro fan hfan
    apply List.mem_filter.mpr
    constructor
    · exact fan_complete (h.caps fan hfan)
        (Nat.le_trans (fan_length_le_weight fan) (h.fan_bound fan hfan))
        (h.fan_bound fan hfan)
    · by_cases hp : positiveBranch m.kernel.branch = true
      · have hn := h.positive hp fan hfan
        cases fan <;> simp_all
      · cases he : positiveBranch m.kernel.branch <;> simp_all
  · simp [h.guards, h.degree]

/-- The model constructor retains III faces, every transition BII face,
every active-edge BBI face, and all BBB triangles in every cap. -/
def capAttachment (B owner inner : Nat) (c : Cap) : Faces :=
  [ [owner % B, (owner + capWeight c) % B, inner] ] ++
    c.faces.map (fun f => f.map (fun v => (owner + v) % B))

def attachFan (B inner : Nat) : Nat → Fan → Nat × Faces
  | p, [] => (p, [])
  | p, c :: tail =>
      let rest := attachFan B inner (p + capWeight c) tail
      (rest.1, capAttachment B p inner c ++ rest.2)

def attachFans (B k : Nat) : Nat → Nat → Fans → Faces
  | _, _, [] => []
  | i, p, fan :: rest =>
      let attached := attachFan B (B + i) p fan
      [[p % B, B + ((i + k - 1) % k), B + i]] ++ attached.2 ++
        attachFans B k (i + 1) attached.1 rest

def modelFaces (m : NormalForm) : Faces :=
  let b := m.kernel.branch
  faceCode ((m.kernel.faces.map (fun f => f.map (fun v => b.B + v))) ++
    attachFans b.B b.k 0 0 m.fans)

end DiskCovering.N18.Lower.Classification.Census
