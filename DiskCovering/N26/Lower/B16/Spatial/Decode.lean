module

public import DiskCovering.N26.Lower.B16.Spatial.Axes

@[expose] public section

namespace DiskCovering.N26.Residual.B16Spatial
open B16Ring B16Uniform Candidate CompactData Classification Classification.Uniform

def readAxis : Reader Axis := fun c => do
  let (k,c) ← index 48 c
  return (axes k,c)

def readConstraint : Reader (Constraint × Nat) := fun c => do
  let (tag,c) ← readNat c
  let (w,c) ← readNat c
  match tag with
  | 0 | 1 => do
    let (i,c) ← index 16 c
    let (d,c) ← readAxis c
    return ((.rod (.edgePin i (tag==1)) d,w),c)
  | 2 => do
    let (i,c) ← index 34 c
    let (v,c) ← index 26 c
    let (d,c) ← readAxis c
    return ((.rod (.corner i v) d,w),c)
  | 3 => do
    let (i,c) ← index 16 c
    let (d,c) ← readAxis c
    return ((.unit i d,w),c)
  | 4 => do
    let (i,c) ← index 16 c
    let (m,c) ← readInt c
    let (h,c) ← readNat c
    let (s,c) ← readInt c
    let (x,c) ← readInt c
    let (y,c) ← readInt c
    let (z,c) ← readInt c
    return ((.lower ⟨i,m,h,s,⟨x,y,0⟩,z⟩,w),c)
  | _ => none

def readJob : Reader Job := fun c => do
  let (ps,c) ← readList (index 16) c
  let (rows,c) ← readArray readConstraint c
  return (⟨ps,rows⟩,c)

def jobs (src : Payload) := (parse src (readList readJob)).getD []
def accepted (src : Payload) : Bool :=
  match parse src (readList readJob) with | none => false | some l => l.all Job.ok

theorem decoded_sound {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (src : Payload)
    (ok : accepted src=true) (j : Job) (member : j∈jobs src)
    (T : RealizationOf D (ringFaces j.ps)) (cap : R≤workingUpper) : False := by
  cases h : parse src (readList readJob) with
  | none => simp [accepted,h] at ok
  | some l =>
    have all : l.all Job.ok=true := by simpa [accepted,h] using ok
    have mem : j∈l := by simpa [jobs,h] using member
    exact job_excludes j T cap (List.all_eq_true.mp all _ mem)

end DiskCovering.N26.Residual.B16Spatial
