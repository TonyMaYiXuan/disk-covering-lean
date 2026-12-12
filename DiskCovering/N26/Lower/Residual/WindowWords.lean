module

public import DiskCovering.N26.Lower.Residual.FanTopology

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.WindowWords
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- An open window occupies consecutive fan steps, a closed or inward window
occupies the whole walk. In the inward case the final natural is its rim edge. -/
inductive Usage where
  | window
  | ring
  | inward (index : ℕ)
  deriving DecidableEq

structure Key where
  word : List ℕ
  usage : Usage

structure Job where
  key : Key
  size : ℕ
  code : Exact.Certificate.CompactStream.Payload
  checked : checkFan size code = true
  faces : DiskCovering.N26.Lower.Residual.FanTopology.Faces
  source_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo size faces code = true

def rotateFrom (w : List ℕ) (i : ℕ) : List ℕ := w.drop i ++ w.take i

def matchAt (k : Key) (w : List ℕ) (reverse : Bool) (i : ℕ) : Bool :=
  let v := rotateFrom (if reverse then w.reverse else w) i
  decide (k.word.length ≤ w.length) &&
    ((match k.usage with
    | .window => true
    | .ring | .inward _ => decide (k.word.length=w.length)) &&
    decide (v.take k.word.length=k.word))

def hits (w : List ℕ) (j : Job) : Bool :=
  (List.range w.length).any fun i => matchAt j.key w false i || matchAt j.key w true i

def words : ℕ → ℕ → List (List ℕ)
  | 0, s => if s=0 then [[]] else []
  | n+1,s => (List.range 3).flatMap fun a =>
    if a≤s ∧ s-a≤2*n then (words n (s-a)).map (a::·) else []

private theorem sum_bound {w : List ℕ} (h : ∀ a ∈ w, a≤2) : w.sum ≤ 2*w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := h a (.head _)
    have ht := ih (fun j hj => h j (.tail _ hj))
    simp only [List.sum_cons,List.length_cons]
    omega

theorem words_complete (w : List ℕ) (small : ∀ a∈w,a≤2) : w ∈ words w.length w.sum := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    have ht : ∀ b∈w,b≤2 := fun b hb => small b (.tail _ hb)
    have ha := small a (.head _)
    simp only [List.length_cons,List.sum_cons,words]
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr (by omega),?_⟩
    have sub : a+w.sum-a=w.sum := by omega
    rw [sub,ite_eq_left ⟨by omega,sum_bound ht⟩]
    exact List.mem_map.mpr ⟨w,ih ht,rfl⟩

theorem read_hit (w : List ℕ) (jobs : List Job) (ok : jobs.any (hits w)=true) :
    ∃ j∈jobs, ∃ i<w.length, ∃ rev, matchAt j.key w rev i=true ∧
      ∃ p, Exact.Certificate.CompactStream.parse j.code (readFan j.size)=some p ∧
        DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices=true := by
  obtain ⟨j,hj,hmatch⟩ := List.any_eq_true.mp ok
  obtain ⟨i,hi,hh⟩ := List.any_eq_true.mp hmatch
  refine ⟨j,hj,i,List.mem_range.mp hi,?_⟩
  rcases Bool.or_eq_true_iff.mp hh with h | h
  · exact ⟨false,h,fan_sound j.checked⟩
  · exact ⟨true,h,fan_sound j.checked⟩

/-- The raw price rows and their original contact types have both been
checked on the same payload; no arithmetic hypothesis is left to a caller. -/
theorem Job.excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (job : Job)
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D job.faces) (hm : D.m=26) (hb : D.B=14) (hR : R≤workingUpper) : False :=
  T.excludes job.checked job.source_faces hm hb hR

end DiskCovering.N26.Lower.Residual.WindowWords
