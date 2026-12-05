module

public import DiskCovering.N27.Lower.B14.Area
public import DiskCovering.N27.Lower.B14.Area14.Transport

@[expose] public section

namespace DiskCovering.N27.Classification.Area14

open DiskCovering.N27.Area.B14

def mapGood (m : AreaMap) : Bool :=
  decide ((m.key.val,m.strip,m.source) ∈ certified.val) &&
    decide (m.frame.Binds m.strip m.source m.target)

noncomputable section

def mirror (reverse : Bool) (p : Point) : Point :=
  if reverse then (p.1,-p.2) else p

def Pullback.place (f : Pullback) (z : Nat → Point) (i : Nat) : Point :=
  mirror f.reverse (z (f.label i))

theorem Pullback.unit (f : Pullback) (z : Nat → Point) (i : Nat) :
    sqNorm (f.place z i) = sqNorm (z (f.label i)) := by
  rcases f with ⟨r,image⟩
  cases r <;> simp [Pullback.place,mirror,sqNorm]

theorem Pullback.distance (f : Pullback) (z : Nat → Point) (e : Nat × Nat) :
    sqDist (f.place z e.1) (f.place z e.2) =
      sqDist (z (f.edge e).1) (z (f.edge e).2) := by
  rcases f with ⟨r,image⟩
  cases r <;> dsimp [Pullback.place,Pullback.edge,mirror,sqDist] ; ring

theorem Pullback.cross (f : Pullback) (z : Nat → Point) (e : Nat × Nat) :
    DiskCovering.cross (f.place z e.1) (f.place z e.2) =
      DiskCovering.cross (z (f.oriented e).1) (z (f.oriented e).2) := by
  rcases f with ⟨r,image⟩
  cases r <;> dsimp [Pullback.place,Pullback.edge,Pullback.oriented,mirror,DiskCovering.cross] ; ring

theorem Pullback.area (f : Pullback) (z : Nat → Point) {n s m t : Nat}
    (h : ((cycleEdges n s).map f.oriented).Perm (cycleEdges m t)) :
    polygon n s (f.place z) = polygon m t z := by
  unfold polygon
  apply congrArg (fun a : ℝ => a / 2)
  have hfun : (fun e : Nat × Nat => DiskCovering.cross (f.place z e.1) (f.place z e.2)) =
      (fun e : Nat × Nat => DiskCovering.cross (z e.1) (z e.2)) ∘ f.oriented :=
    funext (f.cross z)
  rw [hfun, ← List.map_map]
  exact (h.map (fun e : Nat × Nat => DiskCovering.cross (z e.1) (z e.2))).sum_eq

theorem transported (m : AreaMap) (hg : mapGood m = true) : Excluded false m.target := by
  obtain ⟨hk,hf⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨hunit,hrods,harea,hshell⟩ := (of_decide_eq_true hf :
    m.frame.Binds m.strip m.source m.target)
  intro z s hs hu hq hr hS hl
  apply excludes m.key m.strip m.source (of_decide_eq_true hk) (m.frame.place z) s hs hu
  · intro i hi
    rw [Pullback.unit]
    exact hq _ (hunit i (List.mem_range.mpr hi))
  · intro e he
    rw [Pullback.distance]
    exact hr _ (hrods e he).2.2
  · intro hstrip
    rcases hshell with rem | ⟨hlen,hperm⟩
    · simp [hstrip] at rem
    · rw [m.frame.area z hperm,hlen]
      exact hS rfl
  · rw [m.frame.area z harea]
    exact hl

abbrev WordBlock := {words : List (List Nat) // ∀ w ∈ words, Excluded false w}

def wordBlock (rows : List AreaMap) (h : rows.all mapGood = true) : WordBlock :=
  ⟨rows.map AreaMap.target, by
    intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    exact transported r (List.all_eq_true.mp h r hr)⟩

def joinWordBlocks (blocks : List WordBlock) : WordBlock :=
  ⟨blocks.flatMap Subtype.val, by
    intro w hw
    obtain ⟨b,_,h⟩ := List.mem_flatMap.mp hw
    exact b.property w h⟩

end
end DiskCovering.N27.Classification.Area14
