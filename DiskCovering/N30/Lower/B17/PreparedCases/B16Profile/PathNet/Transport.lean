module

public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Net

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net
open DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net (Network Node circle gap node)
open Root (upperRadius)

noncomputable section

def perm (shift : Fin 16) (flip : Bool) (i : Fin 16) : Fin 16 :=
  if flip then shift-i else shift+i

/-- A rod in the representative can be subscribed to either orientation of an
actual rod. Only the sixteen ordered unit-circle labels constrain the relabelling. -/
structure Variant (E0 E1 : Network) where
  V : Node→Node
  shift : Fin 16
  flip : Bool
  pin_index : ∀ i : Fin 16,V (node i.val)=node (perm shift flip i).val
  rods : ∀ e : Fin 152,∃ j : Fin 152,
    (V (E0 e).1,V (E0 e).2)=E1 j ∨ (V (E0 e).2,V (E0 e).1)=E1 j

def crossSeam (s : Fin 16) (b : Bool) (i : Fin 16) : ℕ :=
  if b then (if s < i then 1 else 0) else (if s + i < s then 1 else 0)

def jump (i : Fin 16) : ℕ:=if i+1 < i then 1 else 0

def sourceGap (s : Fin 16) (b : Bool) (i : Fin 16) :=
  if b then perm s b (i+1) else perm s b i

private theorem cyclic : ∀ (s i : Fin 16) (b : Bool),
    crossSeam s b (i+1)+jump i=crossSeam s b i+jump (sourceGap s b i) := by decide +kernel

private theorem forward : ∀ s i : Fin 16,perm s false (i+1)=perm s false i+1 := by decide +kernel
private theorem backward : ∀ s i : Fin 16,perm s true i=perm s true (i+1)+1 := by decide +kernel

def moved (s : Fin 16) (b : Bool) (p : Fin 16→ℝ) (i : Fin 16) :=
  (if b then -(p (perm s b i)) else p (perm s b i))+(crossSeam s b i:ℝ)

def mirror (b : Bool) (v : Point) : Point := if b then (v.1,-v.2) else v

theorem paid_gap (s : Fin 16) (b : Bool) (p : Fin 16→ℝ) (i : Fin 16) :
    gap (moved s b p) i=gap p (sourceGap s b i) := by
  have h : (crossSeam s b (i+1):ℝ)+(jump i:ℝ)=(crossSeam s b i:ℝ)+(jump (sourceGap s b i):ℝ):=by
    exact_mod_cast cyclic s i b
  have seam (a : Fin 16) : (jump a:ℝ)=(if a+1<a then 1 else 0):=by unfold jump;split <;> norm_num
  rw [seam,seam] at h
  cases b
  · change (crossSeam s false (i+1):ℝ)+_=(crossSeam s false i:ℝ)+(if perm s false i+1<perm s false i then 1 else 0) at h
    simp only [gap,moved,sourceGap,Bool.false_eq_true,ite_false,forward]
    linarith only [h]
  · change (crossSeam s true (i+1):ℝ)+_=(crossSeam s true i:ℝ)+(if perm s true (i+1)+1<perm s true (i+1) then 1 else 0) at h
    simp only [gap,moved,sourceGap,ite_true]
    rw [←backward] at h ⊢
    linarith only [h]

theorem moved_circle (s : Fin 16) (b : Bool) (p : Fin 16→ℝ) (i : Fin 16) :
    mirror b (circle (2*Real.pi*p (perm s b i)))=circle (2*Real.pi*moved s b p i) := by
  have period (x : ℝ) : circle (2*Real.pi*(x+1))=circle (2*Real.pi*x):=by
    simp [circle,mul_add,Real.cos_add_two_pi,Real.sin_add_two_pi]
  cases b
  · simp only [mirror,moved,crossSeam,Bool.false_eq_true,ite_false]
    split <;> norm_num [period]
  · simp only [mirror,moved,crossSeam,ite_true]
    have neg (x : ℝ) : ((circle (2*Real.pi*x)).1,-(circle (2*Real.pi*x)).2)=circle (2*Real.pi*(-x)):=by
      simp [circle]
    rw [neg]
    split <;> norm_num [period]

theorem mirror_distance (b : Bool) (u v : Point) : sqDist (mirror b u) (mirror b v)=sqDist u v:=by
  cases b
  · rfl
  · dsimp [mirror,sqDist];ring

private theorem distance_comm (x y : Point) : sqDist x y = sqDist y x := by
  unfold sqDist
  ring

namespace Variant

variable {E0 E1 : Network} (h : Variant E0 E1)

include h in
theorem install (z : Node→Point) (p : Fin 16→ℝ)
    (pin : ∀ i : Fin 16,z (node i.val)=circle (2*Real.pi*p i))
    (upper : ∀ i,gap p i≤7/100) (rod : ∀ e,sqDist (z (E1 e).1) (z (E1 e).2)≤upperRadius^2) :
    ∃ (z0 : Node→Point) (p0 : Fin 16→ℝ),
      (∀ i : Fin 16,z0 (node i.val)=circle (2*Real.pi*p0 i)) ∧
      (∀ i,gap p0 i≤7/100) ∧ (∀ e,sqDist (z0 (E0 e).1) (z0 (E0 e).2)≤upperRadius^2) := by
  refine ⟨fun j=>mirror h.flip (z (h.V j)),moved h.shift h.flip p,?_,?_,?_⟩
  · intro i
    change mirror h.flip (z (h.V (node i.val))) = _
    rw [h.pin_index i, pin, moved_circle]
  · intro i;rw [paid_gap];exact upper _
  · intro e
    rw [mirror_distance]
    obtain ⟨j,same|rev⟩:=h.rods e
    · have budget:=rod j
      rw [←same] at budget
      exact budget
    · have budget:=rod j
      rw [←rev] at budget
      rw [distance_comm]; exact budget

include h in
theorem install_full (z : Node→Point) (p : Fin 16→ℝ)
    (pin : ∀ i : Fin 16,z (node i.val)=circle (2*Real.pi*p i))
    (upper : ∀ i,0≤gap p i ∧ gap p i≤7/100) (rod : ∀ e,sqDist (z (E1 e).1) (z (E1 e).2)≤upperRadius^2) :
    ∃ (z0 : Node→Point) (p0 : Fin 16→ℝ),
      (∀ i : Fin 16,z0 (node i.val)=circle (2*Real.pi*p0 i)) ∧
      (∀ i,0≤gap p0 i ∧ gap p0 i≤7/100) ∧ (∀ e,sqDist (z0 (E0 e).1) (z0 (E0 e).2)≤upperRadius^2) := by
  refine ⟨fun j=>mirror h.flip (z (h.V j)),moved h.shift h.flip p,?_,?_,?_⟩
  · intro i
    change mirror h.flip (z (h.V (node i.val))) = _
    rw [h.pin_index i, pin, moved_circle]
  · intro i;simp only [paid_gap];exact upper _
  · intro e
    rw [mirror_distance]
    obtain ⟨j,same|rev⟩:=h.rods e
    · have budget:=rod j
      rw [←same] at budget
      exact budget
    · have budget:=rod j
      rw [←rev] at budget
      rw [distance_comm]; exact budget

include h in
theorem lift_exclusion
    (excluded : ∀ (z : Node→Point) (p : Fin 16→ℝ),
      (∀ i : Fin 16,z (node i.val)=circle (2*Real.pi*p i)) →
      (∀ i,gap p i≤7/100) → (∀ e,sqDist (z (E0 e).1) (z (E0 e).2)≤upperRadius^2) → False)
    (z : Node→Point) (p : Fin 16→ℝ) (pin : ∀ i : Fin 16,z (node i.val)=circle (2*Real.pi*p i))
    (upper : ∀ i,gap p i≤7/100) (rod : ∀ e,sqDist (z (E1 e).1) (z (E1 e).2)≤upperRadius^2) : False := by
  obtain ⟨u,a,on,limit,paid⟩:=h.install z p pin upper rod
  exact excluded u a on limit paid

include h in
theorem lift_full
    (excluded : ∀ (z : Node→Point) (p : Fin 16→ℝ),
      (∀ i : Fin 16,z (node i.val)=circle (2*Real.pi*p i)) →
      (∀ i,0≤gap p i ∧ gap p i≤7/100) → (∀ e,sqDist (z (E0 e).1) (z (E0 e).2)≤upperRadius^2) → False)
    (z : Node→Point) (p : Fin 16→ℝ) (pin : ∀ i : Fin 16,z (node i.val)=circle (2*Real.pi*p i))
    (upper : ∀ i,0≤gap p i ∧ gap p i≤7/100) (rod : ∀ e,sqDist (z (E1 e).1) (z (E1 e).2)≤upperRadius^2) : False := by
  obtain ⟨u,a,on,limit,paid⟩:=h.install_full z p pin upper rod
  exact excluded u a on limit paid

end Variant
end
end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net
