module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Scope

@[expose] public section

namespace DiskCovering.N30.Lower.B15.OneDeep
open DiskCovering.Geometry.Basic (sqNorm sqNorm_scale vsmul)
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.OneDeep
open scoped Classical

/-- The two probe sets test one and the same owner, in scales 1:3. -/
def tripleSpan (s : Span) : Span := ⟨3*s.lo,3*s.hi⟩
def tripleBox (b : Classification.TenDisk.Box) : Classification.TenDisk.Box := ⟨tripleSpan b.x,tripleSpan b.y⟩

theorem triple_mem {b : Classification.TenDisk.Box} {c : Point} (h : b.Mem c) :
    (tripleBox b).Mem (vsmul 3 c) := by
  rcases h with ⟨⟨a,b₁⟩,⟨d,e⟩⟩
  dsimp [Classification.TenDisk.Box.Mem,tripleBox,tripleSpan,Classification.TenDisk.Span.Mem,vsmul]
  push_cast
  constructor <;> constructor <;> linarith

def paired (a b : Tree) (cap : ℕ) : ℕ → Classification.TenDisk.Box → Bool
  | fuel,v =>
    if normCeiling (tripleBox v)<35820^2 then true
    else if upper v a + upper (tripleBox v) b ≤ cap then true
    else match fuel with
      | 0 => false
      | k+1 => paired a b cap k v.left && paired a b cap k v.right

theorem paired_sound {s : Span} {a b : Tree} (ha : Sound s a) (hb : Sound s b)
    {u : ℝ} (hu : s.Mem u) {c : Point} (rad : 35820^2≤sqNorm (vsmul 3 c))
    {cap : ℕ} (fuel : ℕ) {v : Classification.TenDisk.Box} (hv : v.Mem c)
    (accepted : paired a b cap fuel v=true) :
    score u c a.rows+score u (vsmul 3 c) b.rows≤cap := by
  have keep (v : Classification.TenDisk.Box) (h : v.Mem c) : ¬normCeiling (tripleBox v)<35820^2 := by
    exact not_lt.mpr (by exact_mod_cast rad.trans (norm_le_ceiling (triple_mem h)))
  have prices (v : Classification.TenDisk.Box) (h : v.Mem c) :=
    Nat.add_le_add (ha.bounds v c u h hu) (hb.bounds _ _ u (triple_mem h) hu)
  induction fuel generalizing v with
  | zero =>
    have hprice : upper v a + upper (tripleBox v) b ≤ cap := by
      by_contra denied
      simp only [paired,ite_eq_right (keep v hv),ite_eq_right denied,Bool.false_eq_true] at accepted
    exact (prices v hv).trans hprice
  | succ fuel ih =>
    simp only [paired,ite_eq_right (keep v hv)] at accepted
    split at accepted
    next bound => exact (prices v hv).trans bound
    next =>
      rcases Classification.TenDisk.Box.split hv with l|r
      · exact ih l (Bool.and_eq_true_iff.mp accepted).1
      · exact ih r (Bool.and_eq_true_iff.mp accepted).2

def insidePrimary (s : Span) (p : Probe) : Bool :=
  p.moving && decide (10000^2<9*(p.x^2+p.y^2) ∧ 9*(p.x^2+p.y^2)≤10017^2 ∧ 9*normCeiling (p.enclosure s)≤45820^2)

theorem mirror_target {s : Span} {p : Probe} {u : ℝ} (h : s.Mem u)
    (pass : insidePrimary s p=true) :
    10000^2<sqDist (vsmul 3 (p.point u)) (3*u,0) ∧
      sqNorm (vsmul 3 (p.point u))≤45820^2 := by
  obtain ⟨mv,hp⟩:=Bool.and_eq_true_iff.mp pass
  have nums:=of_decide_eq_true hp
  have miss : (10000:ℝ)^2<9*((p.x:ℝ)^2+(p.y:ℝ)^2) := by exact_mod_cast nums.1
  have target : (9:ℝ)*(normCeiling (p.enclosure s):ℝ)≤45820^2 := by exact_mod_cast nums.2.2
  constructor
  · dsimp [Classification.TenDisk.Probe.point,sqDist,vsmul]
    rw [ite_eq_left (show p.moving=true from mv)]
    nlinarith only [miss]
  · rw [sqNorm_scale]
    linarith only [target,norm_le_ceiling (p.mem h)]

theorem probe_ceiling {s : Span} {p : Probe} (u : ℝ) (pass : insidePrimary s p=true) :
    sqDist (vsmul 3 (p.point u)) (3*u,0)≤10017^2 := by
  obtain ⟨mv,hp⟩:=Bool.and_eq_true_iff.mp pass
  have nums:=of_decide_eq_true hp
  have bound : (9:ℝ)*((p.x:ℝ)^2+(p.y:ℝ)^2)≤10017^2 := by exact_mod_cast nums.2.1
  dsimp [Classification.TenDisk.Probe.point,sqDist,vsmul]
  rw [ite_eq_left (show p.moving=true from mv)]
  nlinarith only [bound]

def probe (r : Ring) (i : ℕ) : Probe :=
  ringProbe Classification.OneDeep.Directions.points r (2*i)

def tree (s : Span) (r : Ring) : Tree := build s (probe r) 10 0
attribute [irreducible] tree

theorem tree_sound (s : Span) (r : Ring) : Sound s (tree s r) := by
  unfold tree
  exact build_sound _ _ _ _

def world : Classification.TenDisk.Box := ⟨⟨-15300,15300⟩,⟨-15300,15300⟩⟩
theorem world_mem {c : Point} (dom : sqNorm (vsmul 3 c)≤45820^2) : world.Mem c := by
  dsimp [world,Classification.TenDisk.Box.Mem,Classification.TenDisk.Span.Mem]
  norm_num
  rw [sqNorm_scale] at dom
  dsimp only [sqNorm] at dom
  have coordinate (x y : ℝ) (bound : 3^2*(x^2+y^2)≤45820^2) : -15300≤x ∧ x≤15300 := by
    apply abs_le.mp
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤15300)).mp
    rw [sq_abs]
    nlinarith only [bound,sq_nonneg y]
  exact ⟨coordinate _ _ dom, coordinate _ _ (by rw [add_comm (c.2^2) (c.1^2)]; exact dom)⟩

structure Profile where
  span : Span
  inner : Tree
  outer : Tree
  cap : ℕ
  inner_sound : Sound span inner
  outer_sound : Sound span outer
  inner_valid : inner.rows.all (insidePrimary span)=true
  outer_valid : outer.rows.all (Classification.TwoFanAttached.outerTarget span)=true
  priced : paired inner outer cap 34 world=true
  total : 15*cap<mass inner.rows + mass outer.rows

end DiskCovering.N30.Lower.B15.OneDeep
