module

public import DiskCovering.Energy.Schur.SharedSchurKernel

@[expose] public section

/-!
Each sector uses the three retained roles anchor, owner and shell, in
that order. Its private variables are local to the source block. All port
terms cancel only after transport to actual ambient labels. The original
ordered area path is checked against the concatenation of the sector paths.
-/
namespace DiskCovering.Energy.Schur.OrientedSectorTransferKernel
open Geometry.Basic (cross)

open DiskCovering.Energy.Schur.Exact.HermitianSchur DiskCovering.Energy.Schur.SharedSchurKernel

abbrev Edge (n : ℕ) := Fin n × Fin n

def areaTerms {n : ℕ} (price : ℚ) (path : List (Edge n)) : Terms n :=
  path.map fun (a,b) => (price, .cross a b)

structure Fan (n : ℕ) where
  privateCount : ℕ
  site : Fin (3 + privateCount) → Fin n
  rods : Terms (3 + privateCount)
  path : List (Edge (3 + privateCount))
  gain : Terms 3
  loss : Terms 3
  lower : Terms 3
  privateMargin : ℚ

def Fan.ports {n : ℕ} (f : Fan n) : Fin 3 → Fin n :=
  f.site ∘ Fin.castAdd f.privateCount

def Fan.originalPath {n : ℕ} (f : Fan n) : List (Edge n) :=
  f.path.map fun (a,b) => (f.site a, f.site b)

def Fan.located {n : ℕ} (f : Fan n) (price : ℚ) : LocatedBlock n :=
  ⟨3, f.privateCount, f.site, ⟨f.rods ++ areaTerms price f.path ++
    relabel (Fin.castAdd f.privateCount) (f.gain ++ scale (-1) f.loss),
    f.lower, f.privateMargin⟩⟩

structure Certificate (n : ℕ) where
  areaPrice : ℚ
  originalPath : List (Edge n)
  fans : List (Fan n)

def Certificate.gain {n : ℕ} (c : Certificate n) : Terms n :=
  c.fans.flatMap fun f => relabel f.ports f.gain

def Certificate.loss {n : ℕ} (c : Certificate n) : Terms n :=
  c.fans.flatMap fun f => relabel f.ports f.loss

def Certificate.lower {n : ℕ} (c : Certificate n) : Terms n :=
  c.fans.flatMap fun f => relabel f.ports f.lower

def Certificate.original {n : ℕ} (c : Certificate n) : Terms n :=
  (c.fans.flatMap fun f => relabel f.site f.rods) ++ areaTerms c.areaPrice c.originalPath

def check {n : ℕ} (c : Certificate n) : Bool :=
  (c.fans.all fun f => (f.located c.areaPrice).check) &&
    (decide (c.fans.flatMap Fan.originalPath = c.originalPath) && c.gain.isPerm c.loss)

private theorem eval_perm {n : ℕ} {a b : Terms n} (h : a.Perm b) (z : Fin n → Point) :
    eval z a = eval z b := by
  induction h with
  | nil => rfl
  | cons a _ h => obtain ⟨w,k⟩ := a; simp [eval, h]
  | swap a b l => obtain ⟨w,k⟩ := a; obtain ⟨v,j⟩ := b; simp [eval]; ring
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem path_transport {n m : ℕ} (f : Fin n → Fin m) (z : Fin m → Point)
    (price : ℚ) (path : List (Edge n)) :
    eval (z ∘ f) (areaTerms price path) =
      eval z (areaTerms price (path.map fun (a,b) => (f a, f b))) := by
  induction path with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨a,b⟩ := a
    simp only [areaTerms, List.map_cons, eval, DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval, Function.comp_apply] at ih ⊢
    rw [ih]

private theorem eval_area_append {n : ℕ} (z : Fin n → Point) (q : ℚ) (a b : List (Edge n)) :
    eval z (areaTerms q (a ++ b)) =
      eval z (areaTerms q a) + eval z (areaTerms q b) := by
  rw [areaTerms, List.map_append, eval_append]
  rfl

private theorem fan_sum {n : ℕ} (price : ℚ) (fans : List (Fan n)) (z : Fin n → Point) :
    eval z (fans.flatMap fun f => (f.located price).original) =
      eval z (fans.flatMap fun f => relabel f.site f.rods) +
      eval z (areaTerms price (fans.flatMap Fan.originalPath)) +
      eval z (fans.flatMap fun f => relabel f.ports f.gain) -
      eval z (fans.flatMap fun f => relabel f.ports f.loss) := by
  induction fans with
  | nil => simp [eval, areaTerms]
  | cons f fs ih =>
    simp only [List.flatMap_cons, eval_append, eval_area_append, ih]
    simp only [Fan.located, SharedSchurKernel.LocatedBlock.original, eval_relabel, eval_append, eval_scale,
      Rat.cast_neg, Rat.cast_one, Fan.ports, Fan.originalPath]
    rw [path_transport]
    simp only [Function.comp_def]
    ring

theorem sound {n : ℕ} {c : Certificate n} (h : check c = true) (z : Fin n → Point) :
    eval z c.lower ≤ eval z c.original := by
  obtain ⟨hf, hr⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp, he⟩ := Bool.and_eq_true_iff.mp hr
  have hpath : c.fans.flatMap Fan.originalPath = c.originalPath := of_decide_eq_true hp
  have hcancel := eval_perm (List.isPerm_iff.mp he) z
  let blocks := c.fans.map (fun f => f.located c.areaPrice)
  have hblocks : blocks.all SharedSchurKernel.LocatedBlock.check = true := by simpa [blocks, List.all_map] using hf
  have hh := blocks_sound hblocks z
  have hglue := fan_sum c.areaPrice c.fans z
  simp only [blocks, List.flatMap_map, Function.comp_def, Fan.located, SharedSchurKernel.LocatedBlock.lower] at hh
  change eval z c.lower ≤ eval z (c.fans.flatMap fun f => (f.located c.areaPrice).original) at hh
  change eval z c.gain = eval z c.loss at hcancel
  rw [hglue, hpath] at hh
  rw [Certificate.original, eval_append]
  change eval z (c.fans.flatMap fun f => relabel f.ports f.gain) =
    eval z (c.fans.flatMap fun f => relabel f.ports f.loss) at hcancel
  linarith only [hh, hcancel]

private def fan (rev : Bool) : Fan 3 :=
  ⟨0, id, [(5, .norm 0), (5, .norm 1), (1, .norm 2)], [(0, 1)],
    (if rev then [] else [(1, .rod 0 1)]),
    (if rev then [(1, .rod 0 1)] else []), [(1, .norm 0)], 1⟩

private def exampleFanPair : Certificate 3 :=
  ⟨1, [(0,1), (0,1)], [fan false, fan true]⟩

example : check exampleFanPair = true := by decide +kernel

example : check { exampleFanPair with originalPath := [(1,0), (0,1)] } = false := by
  decide +kernel

end DiskCovering.Energy.Schur.OrientedSectorTransferKernel
