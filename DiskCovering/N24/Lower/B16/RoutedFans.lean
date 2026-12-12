module

public import DiskCovering.N24.Lower.B16.PhaseIncidence
public import DiskCovering.N24.Lower.B16.Paths
public import DiskCovering.N24.Lower.B16.DihedralPhase
public import DiskCovering.N24.Lower.B16.Profile

@[expose] public section

namespace DiskCovering.N24.Lower.B16.RoutedFans
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
abbrev Triangle := Finset ℕ

inductive Terminal where
  | stress (i : Fin DiskCovering.N24.Lower.B16.Stresses.checkedRows.val.size)
  | path (i : Fin Paths.Block000.rows.length)
  | phase (i : Fin 5)

def terminal (kind row : ℕ) : Option Terminal :=
  match kind with
  | 0 => if h : row<DiskCovering.N24.Lower.B16.Stresses.checkedRows.val.size then some (.stress ⟨row,h⟩) else none
  | 1 => if h : row<Paths.Block000.rows.length then some (.path ⟨row,h⟩) else none
  | 2 => if h : row<5 then some (.phase ⟨row,h⟩) else none
  | _ => none

def slot (es : List (DiskCovering.N24.Lower.B16.StressPacket.V×DiskCovering.N24.Lower.B16.StressPacket.V)) (f : Fin 40) :=
  (es.filter (fun e=>e.1.val=40+f.val)).map (fun e=>e.2.val)
def rodFaces (es : List (DiskCovering.N24.Lower.B16.StressPacket.V×DiskCovering.N24.Lower.B16.StressPacket.V)) :=
  ((List.finRange 40).map (slot es)).filter (fun xs=>!xs.isEmpty)
def Terminal.rods : Terminal → List (DiskCovering.N24.Lower.B16.StressPacket.V×DiskCovering.N24.Lower.B16.StressPacket.V)
  | .stress i => DiskCovering.N24.Lower.B16.OriginalRodLabels.rodList (DiskCovering.N24.Lower.B16.Stresses.checkedRows.val.get i)
  | .path i => (Paths.Block000.rows.get i).rods
  | .phase i => DiskCovering.N24.Lower.B16.DihedralPhase.rods i

def Terminal.faces (t : Terminal) := rodFaces t.rods

structure Assignment where
  kind : ℕ
  row : ℕ
  flipped : Bool
  outer : ℕ
  shell : ℕ

def readAssignment : Reader Assignment := fun c=>do
  let (k,c) ← readNat c
  let (r,c) ← readNat c
  let (flip,c) ← readNat c
  let (u,c) ← readNat c
  let (v,c) ← readNat c
  if flip>1 ∨ u≥16 ∨ v≥7 then none else return (⟨k,r,flip=1,u,v⟩,c)

def permute (a : Assignment) (v : ℕ) :=
  if v < 16 then ((if a.flipped then 16-v else v)+a.outer)%16
  else if v < 23 then 16+((if a.flipped then 7-(v-16) else v-16)+a.shell)%7
  else v

def digit (s j : ℕ) := (s/17^j)%17
def start (p : Row) (i : ℕ) := ((List.range i).map (fun j=>digit p.t j+digit p.y j)).sum
def earSite (p : Row) := ((List.range 7).find? (fun i=>0<digit p.y i)).getD 7
def width (f : Family) (p : Row) := if f.ears=0 then 1 else digit p.t (earSite p)

def triple (a b c : ℕ) : Triangle := {a,b,c}
def fanFaces (p : Row) (offset i : ℕ) : List Triangle :=
  let u:=start p i
  let hasEar:=0<digit p.y i
  triple (u%16) (16+(i+6)%7) (16+i) ::
    (List.range (digit p.t i)).flatMap (fun j=>
      let v:=u+j+(if hasEar ∧ offset<j then 1 else 0)
      if hasEar ∧ j=offset then [triple (16+i) (v%16) ((v+2)%16),triple (v%16) ((v+1)%16) ((v+2)%16)]
      else [triple (16+i) (v%16) ((v+1)%16)])

def full (f : Family) (p : Row) (offset : ℕ) : Finset Triangle :=
  ((f.faces.map (fun g=>triple (16+g.a.val) (16+g.b.val) (16+g.c.val))) ++
    (List.range 7).flatMap (fanFaces p offset)).toFinset

def Fits (f : Family) (p : Row) (k : ℕ) (a : Assignment) (t : Terminal) : Prop :=
  ∀ tri∈t.faces,(tri.map (permute a)).toFinset∈full f p k

def matchOne (f : Family) (p : Row) (k : ℕ) (a : Assignment) :=
  match terminal a.kind a.row with
  | none => false
  | some t => let fs:=full f p k
              t.faces.all (fun face=>(face.map (permute a)).toFinset∈fs)

theorem match_sound {f p k a} (h : matchOne f p k a=true) :
    ∃ t,terminal a.kind a.row=some t ∧ Fits f p k a t := by
  cases e : terminal a.kind a.row with
  | none => simp [matchOne,e] at h
  | some t =>
    refine ⟨t,rfl,?_⟩
    simpa [matchOne,e,List.all_eq_true,Fits] using h

def lineCheck (f : Family) (p : Row) (xs : List Assignment) :=
  decide (f.ears≤1 ∧ 0<width f p ∧ xs.length=width f p) &&
    xs.zipIdx.all (fun q=>matchOne f p q.2 q.1)

def tableCheck (f : Family) : List Row → List (List Assignment) → Bool
  | [],rs => rs.isEmpty
  | p::ps,rs => if p.priceID≠0 then tableCheck f ps rs else
    match rs with
    | [] => false
    | l::ls => lineCheck f p l && tableCheck f ps ls

theorem lookup_line {f ps rs} (h : tableCheck f ps rs=true) {p : Row} (mem : p∈ps) (zero : p.priceID=0) :
    ∃ l,lineCheck f p l=true := by
  induction ps generalizing rs with
  | nil => simp at mem
  | cons a ps ih =>
    by_cases ha : a.priceID=0
    · cases rs with
      | nil => simp [tableCheck,ha] at h
      | cons l ls =>
        have both : lineCheck f a l=true ∧ tableCheck f ps ls=true := by simpa [tableCheck,ha] using h
        rcases List.mem_cons.mp mem with rfl|hm
        · exact ⟨l,both.1⟩
        · exact ih both.2 hm
    · have tail : tableCheck f ps rs=true := by simpa [tableCheck,ha] using h
      exact ih tail ((List.mem_cons.mp mem).resolve_left (fun e=>ha (e ▸ zero)))

theorem covers_of_table (f : Family) {ps rs} (ok : tableCheck f ps rs=true)
    (p : Row) (mem : p∈ps) (h : p.priceID=0) (k : ℕ) (hk : k<width f p) :
    ∃ a t,terminal a.kind a.row=some t ∧ Fits f p k a t := by
  obtain ⟨l,checked⟩:=lookup_line ok mem h
  obtain ⟨card,all⟩:=Bool.and_eq_true_iff.mp checked
  obtain ⟨_,_,hl⟩:=of_decide_eq_true card
  have hb : k<l.length := hl.symm ▸ hk
  let a:=l[k]
  have member : (a,k)∈l.zipIdx := by
    have mem:=List.getElem_mem (l:=l.zipIdx) (n:=k) (by simpa using hb)
    simpa [a] using mem
  obtain ⟨t,tg,ft⟩:=match_sound (List.all_eq_true.mp all _ member)
  exact ⟨a,t,tg,ft⟩

/-- One relabelling sends every required original face to an actual face of
the given cover. The same owner and shell indices are used for all faces. -/
theorem on_original {N : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover N R)
    {f p k a t} (h : Fits f p k a t) (s : ℕ → Fin D.m)
    (actual : ∀ tri∈full f p k,∃ g : D.Face,∀ j∈tri,s j∈g.val) :
    ∀ face∈t.faces,∃ g : D.Face,∀ v∈face,s (permute a v)∈g.val := by
  intro face mem
  obtain ⟨g,hg⟩:=actual _ (h face mem)
  exact ⟨g,fun v hv=>hg _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩))⟩

end DiskCovering.N24.Lower.B16.RoutedFans
