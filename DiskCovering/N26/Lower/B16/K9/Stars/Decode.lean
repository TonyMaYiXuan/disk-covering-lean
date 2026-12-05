module

public import DiskCovering.N26.Lower.B16.K9.Stars.Sound

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineStars

open B16Uniform B16Uniform.Census CompactData Candidate Classification.Uniform
open B16Ring B16Caps.Fans

def readPrice : Reader (Form×Nat) := fun c => do
  let (w,c) ← readNat c
  let (tag,c) ← readNat c
  match tag with
  | 0 => do
    let (kind,c) ← readNat c
    match kind with
    | 0 | 1 => do
      let (i,c) ← index 16 c
      let (k,c) ← index 48 c
      return ((.rod (.edgePin i (kind==1)) k,w),c)
    | 2 => do
      let (i,c) ← index 34 c
      let (v,c) ← index 26 c
      let (k,c) ← index 48 c
      return ((.rod (.corner i v) k,w),c)
    | _ => none
  | 1 => do
    let (k,c) ← index 6 c
    let (i,c) ← index 16 c
    return ((.pin k i,w),c)
  | 2 => do
    let (i,c) ← index 16 c
    let (j,c) ← index 16 c
    return ((.pair i j,w),c)
  | 3 => do
    let (b,c) ← index 2 c
    return ((.total (b.val==1),w),c)
  | 4 => do
    let (i,c) ← index 64 c
    let (k,c) ← index 48 c
    return ((.dir i k,w),c)
  | 5 => do
    let (i,c) ← index 64 c
    let (k,c) ← index 11 c
    return ((.tangent i k,w),c)
  | 6 => do
    let (i,c) ← index 64 c
    let (k,c) ← index 3 c
    return ((.box i k,w),c)
  | 7 => do
    let (v,c) ← index 10 c
    return ((.star v,w),c)
  | _ => none

def readEdge : Reader (Center×Center) := fun c => do
  let (a,c) ← index 26 c
  let (b,c) ← index 26 c
  return ((a,b),c)

def readSystem : Reader System := fun c => do
  let (w,c) ← readList (readList readNat) c
  let (k,c) ← readNat c
  let (fs,c) ← readList three c
  let (bands,c) ← readArray B15TenCore.Projection.readBand c
  let (edges,c) ← readArray readEdge c
  let (prices,c) ← readArray readPrice c
  return (⟨w,k,fs,bands,edges,prices⟩,c)

def rows (code : Payload) := (parse code (readList readSystem)).getD []
def accepted (code : Payload) : Bool :=
  match parse code (readList readSystem) with
  | none => false
  | some l => l.all System.valid

theorem checked_system {code : Payload} {s : System} (valid : accepted code=true)
    (mem : s∈rows code) : s.valid=true := by
  cases h : parse code (readList readSystem) with
  | none => simp [accepted,h] at valid
  | some l =>
    have all : l.all System.valid=true := by simpa only [accepted,h] using valid
    exact List.all_eq_true.mp all s (by simpa only [rows,h,Option.getD_some] using mem)

end DiskCovering.N26.Residual.B16NineStars
