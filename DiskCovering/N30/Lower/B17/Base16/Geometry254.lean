module

public import DiskCovering.N30.Lower.B17.Base16.Geometry037
meta import DiskCovering.N30.Lower.B17.Base16.Geometry037
public import DiskCovering.N30.Lower.B17.Base16.Geometry045
meta import DiskCovering.N30.Lower.B17.Base16.Geometry045
public import DiskCovering.N30.Lower.B17.Base16.Geometry046
meta import DiskCovering.N30.Lower.B17.Base16.Geometry046
public import DiskCovering.N30.Lower.B17.Base16.Geometry177
meta import DiskCovering.N30.Lower.B17.Base16.Geometry177
public import DiskCovering.N30.Lower.B17.Base16.Geometry249
meta import DiskCovering.N30.Lower.B17.Base16.Geometry249
public import DiskCovering.N30.Lower.B17.Base16.Geometry251
meta import DiskCovering.N30.Lower.B17.Base16.Geometry251
public import DiskCovering.N30.Lower.B17.Base16.Geometry253
meta import DiskCovering.N30.Lower.B17.Base16.Geometry253
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularLanguage (U live digit)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (decode shell)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage (turn inverse)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair (permitAt Allowed)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure (Pin)
abbrev L:=Fin 173
def keys:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordData.words.decode.getD #[]
def offsets:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordData.offsets.decode.getD #[]
def pairs:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordData.pairs.decode.getD #[]
def views:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordData.views.decode.getD #[]
def canonical (l:L):=digit (DiskCovering.N30.Lower.B16.Individual.digits 11 ((keys[l.val]?.getD 0).toNat))
def start (i:ℕ):=(offsets[i]?.getD 0).toNat
def edges (l:L):=(List.range (start (l.val+1)-start l.val)).map
  (fun j:ℕ=>(pairs[start l.val+j]?.getD 0).toNat)
def first (e:ℕ):I:=Fin.ofNat 11 (e/11)
def last (e:ℕ):I:=Fin.ofNat 11 (e%11)
def view (u:U):=(views[u.val]?.getD 0).toNat
def leader (u:U):L:=Fin.ofNat 173 (view u/22)
def shift (u:U):I:=Fin.ofNat 11 (view u/2%11)
def flip (u:U):=decide (view u%2=1)

def checked (l:L) (g:I) (b:Bool):Bool:=
  let es:=edges l
  if es.isEmpty then true else
  let xs:=List.ofFn (fun i:I=>canonical l (inverse g b i))
  let q:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k:=11) 0 xs
  let y:=turn g b
  es.all fun e=> !(permitAt 0 xs q (y (first e)) (y (last e)) && permitAt 0 xs q (y (last e)) (y (first e)))

set_option maxRecDepth 100000 in
theorem all_checked : ∀(l:L)(g:I)(b:Bool),checked l g b=true:=by native_decide

theorem aligned : ∀u:U,canonical (leader u)=fun t:I=>live u (turn (shift u) (flip u) t):=by native_decide

theorem forbidden (l:L) (e:ℕ) (he:e∈edges l):¬Allowed (canonical l) (first e) (last e):=by
  rintro ⟨g,b,h⟩
  obtain ⟨ab,ba⟩:=h
  have hne : (edges l).isEmpty = false := by cases h : edges l <;> simp_all
  have hchk := all_checked l g b
  simp only [checked, hne, Bool.false_eq_true, ↓reduceIte] at hchk
  have tested:=List.all_eq_true.mp hchk e he
  unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.permit at ab ba
  simp at ab ba
  simp [ab,ba] at tested

def Clear (m:Fin 2297) (u:U):Prop:=
  ∀e∈edges (leader u),∀f∈decode m,shell (turn (shift u) (flip u) (first e))∈f →
    shell (turn (shift u) (flip u) (last e))∉f

theorem clear (m:Fin 2297) (u:U) (actual:DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.Rule (decode m) shell (live u)):Clear m u:=by
  intro e he f hf a b
  have yes:=actual (shift u) (flip u) (first e) (last e) f hf a b
  rw [←aligned u] at yes
  exact forbidden _ e he yes

end DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ReceiverTwinChord
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.OwnerWindows Classification.PinRodWindow
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure (Pin)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows (left right)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage (turn inverse)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair (permitAt combine)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi

def fare (a z:Pin):ℤ:=337280000-(if z<a then 1000000000 else 0)

def circuit {k:ℕ} (p:Pin) (w:List ℕ) (q:Matrix) (i j h l:Fin k):Bool:=
  let a:=left p w i;let z:=right p w j
  let b:=left p w h;let t:=right p w l
  if steps a z≤9 ∧ steps b t≤9 then decide (0≤fare a z+bound q z b+fare b t+bound q t a) else true

def passes {k:ℕ} (p:Pin) (w:List ℕ) (q:Matrix) (i j h l:Fin k):Bool:=
  permitAt p w q i j && permitAt p w q j i && permitAt p w q h l && permitAt p w q l h &&
  circuit p w q i j h l && circuit p w q i j l h && circuit p w q j i h l && circuit p w q j i l h

def closeTest {k:ℕ} [NeZero k] (p:Pin) (w:List ℕ) (i j h l:Fin k):Bool:=
  passes p w (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k:=k) p w) i j h l

def Allowed {k:ℕ} [NeZero k] (w:Fin k→ℕ) (i j h l:Fin k):Prop:=
  ∃(g:Fin k)(b:Bool),
    let xs:=List.ofFn (fun v:Fin k=>w (inverse g b v))
    let y:=turn g b
    closeTest 0 xs (y i) (y j) (y h) (y l)=true

def Hits {k:ℕ} (fs:Finset (Finset (Fin 14))) (sh:Fin k→Fin 14) (i j:Fin k):Prop:=
  ∃f∈fs,sh i∈f ∧ sh j∈f
instance {k:ℕ} (fs:Finset (Finset (Fin 14))) (sh:Fin k→Fin 14) (i j:Fin k):Decidable (Hits fs sh i j):=by
  unfold Hits
  infer_instance

def Rule {k:ℕ} [NeZero k] (fs:Finset (Finset (Fin 14))) (sh:Fin k→Fin 14) (w:Fin k→ℕ):Prop:=
  ∀(a:Fin k)(rev:Bool)(i j h l:Fin k),
    Hits fs sh (turn a rev i) (turn a rev j) → Hits fs sh (turn a rev h) (turn a rev l) →
    Allowed (fun t:Fin k=>w (turn a rev t)) i j h l

theorem cast_test {n k:ℕ} [NeZero n] [NeZero k] (h:n=k) (p:Pin) (w:List ℕ) (a b c d:Fin k):
    closeTest p w (a.cast h.symm) (b.cast h.symm) (c.cast h.symm) (d.cast h.symm)=closeTest p w a b c d:=by
  subst n
  rfl

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hb:M.diagram.B=16)
local notation "W" => DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full

include hb in
theorem circuit_physical [NeZero P.size] (hm:M.diagram.m≤30) (zero:ears D=0) (i j h l:Fin P.size)
    (f g:M.diagram.Face) (one:P.vertex i∈f.val) (two:P.vertex j∈f.val)
    (three:P.vertex h∈g.val) (four:P.vertex l∈g.val):
    circuit 0 W (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k:=P.size) 0 W) i j h l=true:=by
  let b : Pin := (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb
  let q:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k:=P.size) 0 W
  unfold circuit
  dsimp only
  split
  · rename_i short
    apply decide_eq_true
    obtain ⟨F,profile⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.physical M P T hb hm zero
    let F0 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.rotateCollar F
    have initialF:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.rotate_initial_valid M P T hb hm profile
    have cap (x y:Fin P.size) (face:M.diagram.Face) (hx:P.vertex x∈face.val) (hy:P.vertex y∈face.val)
        (span:steps (left 0 W x) (right 0 W y)≤9):
        1000000000*(F0.x (right 0 W y)-F0.x (left 0 W x))≤(fare (left 0 W x) (right 0 W y):ℝ):=by
      have hspan : steps (left b W x) (right b W y) ≤ 9 := by
        rw [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.left_shift,
            DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.right_shift,
            DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.steps_shift]
        exact span
      have upper:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.chordBound M P T hb (x,y) face hx hy hspan
      rw [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.left_shift,
          DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.right_shift] at upper
      have hdelta := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.rotateCollar_delta F (left 0 W x) (right 0 W y)
      rw [profile (b + right 0 W y), profile (b + left 0 W x)] at hdelta
      by_cases seam:right 0 W y<left 0 W x <;> norm_num [F0,fare,delta,seam] at upper hdelta ⊢ <;> linarith only [upper, hdelta]
    have ab:=cap i j f one two short.1
    have cd:=cap h l g three four short.2
    have bc:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.extended F0 (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.all_from F0 initialF) (right 0 W j) (left 0 W h)
    have da:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.extended F0 (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.all_from F0 initialF) (right 0 W l) (left 0 W i)
    change 1000000000*(F0.x (left 0 W h)-F0.x (right 0 W j))≤(bound q (right 0 W j) (left 0 W h):ℝ) at bc
    change 1000000000*(F0.x (left 0 W i)-F0.x (right 0 W l))≤(bound q (right 0 W l) (left 0 W i):ℝ) at da
    have good:(0:ℝ)≤(fare (left 0 W i) (right 0 W j):ℝ)+(bound q (right 0 W j) (left 0 W h):ℝ)+
        (fare (left 0 W h) (right 0 W l):ℝ)+(bound q (right 0 W l) (left 0 W i):ℝ):=by
      linarith only [ab,bc,cd,da]
    exact_mod_cast good
  · rfl

include hb in
theorem physical [NeZero P.size] (hm:M.diagram.m≤30) (zero:ears D=0) (i j h l:Fin P.size)
    (f g:M.diagram.Face) (one:P.vertex i∈f.val) (two:P.vertex j∈f.val)
    (three:P.vertex h∈g.val) (four:P.vertex l∈g.val):closeTest 0 W i j h l=true:=by
  have ab:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.physical M P T hb hm zero i j f one two
  have ba:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.physical M P T hb hm zero j i f two one
  have cd:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.physical M P T hb hm zero h l g three four
  have dc:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.physical M P T hb hm zero l h g four three
  unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.permit at ab ba cd dc
  simp only [closeTest,passes,ab,ba,cd,dc,
    circuit_physical M P T hb hm zero i j h l f g one two three four,
    circuit_physical M P T hb hm zero i j l h f g one two four three,
    circuit_physical M P T hb hm zero j i h l f g two one three four,
    circuit_physical M P T hb hm zero j i l h f g two one four three,Bool.and_self]

include hb in
theorem twelve (hm:M.diagram.m=30) (hk:P.size=12) (spine:Classification.TwoFanJunctions.Spine D Q)
    (m:Fin 814) (s:Fin 12) (n:ℕ)
    (actual:(DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk spine (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move s n j)))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q):
    Rule (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m) DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n):=by
  let : NeZero P.size:=⟨by omega⟩
  intro a rev i j h l leftFaces rightFaces
  let g₀ : Fin 12:=s+⟨(n/4)%12, Nat.mod_lt _ (by decide)⟩
  let b₀:=decide ((n/2)%2=1)
  let g:=turn g₀ b₀ a
  let b:=Bool.xor b₀ rev
  let v:=fun z=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk spine (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move s n z)
  have order:DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.slot s n=turn g₀ b₀:=rfl
  have sync (t:Fin 12):DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.slot s n (turn a rev t)=turn g b t:=
    (congrFun order _).trans (combine g₀ a b₀ rev t)
  have rim (t:Fin 12):v (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell t)=P.vertex ((DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.slot s n t).cast hk.symm):=by
    unfold v
    rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move_shell]
    exact dite_eq_left (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.slot s n t).isLt
  have atSite (t:Fin 12):v (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (turn a rev t))=P.vertex ((turn g b t).cast hk.symm):=
    (rim _).trans (congrArg (fun z:Fin 12=>P.vertex (z.cast hk.symm)) (sync t))
  have lift (x y:Fin 12) (member:Hits (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m) DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (turn a rev x) (turn a rev y)):
      ∃f:M.diagram.Face,P.vertex ((turn g b x).cast hk.symm)∈f.val ∧ P.vertex ((turn g b y).cast hk.symm)∈f.val:=by
    obtain ⟨f,hf,one,two⟩:=member
    have old:f.image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q:=actual ▸ Finset.mem_image_of_mem _ hf
    refine ⟨⟨f.image v,(Finset.mem_filter.mp old).1⟩,?_,?_⟩
    · rw [←atSite];exact Finset.mem_image_of_mem _ one
    · rw [←atSite];exact Finset.mem_image_of_mem _ two
  obtain ⟨f,one,two⟩:=lift i j leftFaces
  obtain ⟨f',three,four⟩:=lift h l rightFaces
  have trace:W=List.ofFn (fun t:Fin 12=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n (turn a rev (inverse g b t))):=by
    rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.original_digits M P T hk]
    apply congrArg List.ofFn
    funext t
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word,sync,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage.turn_inverse]
  refine ⟨g,b,?_⟩
  have good:=physical M P T hb hm.le (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) _ _ _ _ f f' one two three four
  rw [trace,cast_test hk] at good
  exact good

end
end DiskCovering.N30.Lower.B17.Base16.B16.ReceiverTwinChord
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveOrientedCaps
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches
open DiskCovering.N30.Lower.B16.Individual DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles LongCells.Double.Source
open scoped Classical
noncomputable section

def Prepared (k : Fin 814) (p : DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price) (g : I) (b : Bool) : Prop :=
  (p.faces.map (fun f=>f.sites (name g b false))).Nodup ∧
    ∀f∈p.faces,f.sites (name g b false)∈original k ∧
      (Fin.ofNat 12 f.a+1=Fin.ofNat 12 f.b ∨ Fin.ofNat 12 f.b+1=Fin.ofNat 12 f.c ∨ Fin.ofNat 12 f.c+1=Fin.ofNat 12 f.a)

def Clear (k : Fin 814) (w : I→ℕ) : Prop :=
  ∀ (p : DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price),p∈DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.rows → p.ring.k=12 → p.ring.debit≤DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.payment k →
    ∀ (g : I) (b : Bool),digits 12 p.ring.code=ordered w g b → ¬Prepared k p g b

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=12)

private theorem direction (f : M.diagram.Face) (central : f.val⊆Q) (i : Fin P.size)
    (a : P.vertex i∈f.val) (b : P.vertex (finRotate P.size i)∈f.val) :
    (P.vertex i,P.vertex (finRotate P.size i))∈directedEdges (positiveTriangle f) := by
  have fits:=directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph M.diagram.center) (positiveTriangle f) (positiveTriangle_valid M.diagram.normalizedCover f)
    (P.vertex i) (P.vertex (finRotate P.size i))
  rw [positiveTriangle_vertices] at fits
  rcases fits.mpr ⟨P.consecutive_ne M.diagram.normalizedCover i,a,b⟩ with yes|opposite
  · exact yes
  · have eq:=directed_edge_unique M.diagram.normalizedCover f (P.outsideFace i) _ opposite (P.outside_edge i)
    exact (P.outside_not_subset (originalBlock_subset M.root) i (eq ▸ central)).elim

private theorem next (j:I) : finRotate P.size (j.cast hk.symm)=(j+1).cast hk.symm := by
  apply Fin.ext
  simp only [finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,hk]

private theorem marks (back : Bool) (f : M.diagram.Face) (central : f.val⊆Q) (a b c:I)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (adjacent : a+1=b ∨ b+1=c ∨ c+1=a)
    (points : I→Fin M.diagram.m) (ids : ∀j,points j=P.vertex ((reflection back j).cast hk.symm))
    (A : points a∈f.val) (B : points b∈f.val) (C : points c∈f.val) :
    Mark D back f (points a) (points b) (points c) := by
  have ri : Function.Injective (reflection back):=by cases back <;> first | exact Function.injective_id | exact Fin.rev_injective
  have inj : Function.Injective points:=by
    intro i j eq
    rw [ids,ids] at eq
    exact ri (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective eq)))
  have side {u v:I} (uv : u+1=v) (fu : points u∈f.val) (fv : points v∈f.val) :
      (if back then (points v,points u) else (points u,points v))∈directedEdges (positiveTriangle f) := by
    subst v
    cases back
    · have endId : finRotate P.size (u.cast hk.symm)=(u+1).cast hk.symm:=next M P hk u
      rw [ids] at fu fv
      simpa only [ids,reflection,Bool.false_eq_true,↓reduceIte,endId] using direction M P f central (u.cast hk.symm) fu (endId.symm ▸ fv)
    · have reverse : (u+1).rev+1=u.rev := (by decide : ∀j:I,(j+1).rev+1=j.rev) u
      have endId : finRotate P.size ((u+1).rev.cast hk.symm)=u.rev.cast hk.symm := (next M P hk _).trans (congrArg (Fin.cast hk.symm) reverse)
      rw [ids] at fu fv
      simpa only [ids,reflection,↓reduceIte,endId] using direction M P f central ((u+1).rev.cast hk.symm) fv (endId.symm ▸ fu)
  have rotate : ∀(rev:Bool)(t:M.diagram.Face)(x y z:Fin M.diagram.m),Mark D rev t x y z → Mark D rev t y z x := by
    rw [←M.trace_initial]
    exact fun _ _ _ _ _ m=>LongCells.SixPlain.Strips.Windows.rotate_mark M m
  rcases adjacent with first|second|third
  · exact ⟨side first A B,C,inj.ne ac.symm,inj.ne bc.symm⟩
  · exact rotate _ _ _ _ _ (rotate _ _ _ _ _ ⟨side second B C,A,inj.ne ab,inj.ne ac⟩)
  · exact rotate _ _ _ _ _ ⟨side third C A,B,inj.ne bc,inj.ne ab.symm⟩

include T in
theorem clear (hm : M.diagram.m=30) (hb : M.diagram.B=16) (S : Spine D Q) (k : Fin 814) (s : I) (n : ℕ)
    (actual : (original k).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (move s n j)))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q) (restriction : DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.PaidRestrictions M P T.full) :
    Clear k (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) := by
  intro p member size free g b word screened
  let v:=fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (move s n j)
  have inj : Function.Injective v:=(DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex_inj M P hk S).comp (DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.move_bij s n)
  obtain ⟨a,back,sync⟩:=align (s+⟨(n/4)%12, Nat.mod_lt _ (by decide)⟩) g (decide ((n/2)%2=1)) b
  let start:=a.cast hk.symm
  let R:=Individual.CyclicPlacement.patch P start
  have spoken:=word.trans (read M P T hk hm hb s g a n b back sync)
  obtain ⟨F₀,t₀,paid,enough,support⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.deep_credit M P T hk S k s n actual
  have no:=restriction start back p member (size.trans hk.symm) ⟨F₀,t₀,paid,free.trans enough,support⟩ (by simpa only [size] using spoken)
  let tags:=fun f:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Triangle=>f.sites (name g b false)
  have real (f:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Triangle) (h:f∈p.faces) :
      (tags f).image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := actual ▸ Finset.mem_image_of_mem _ ((screened.2 f h).1)
  let F:=fun f:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Triangle=>if h:f∈p.faces then (⟨(tags f).image v,(Finset.mem_filter.mp (real f h)).1⟩:M.diagram.Face) else P.outsideFace (a.cast hk.symm)
  have face (f:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Triangle) (hf:f∈p.faces) : (F f).val=(tags f).image v := by simp [F,hf]
  have named (j:ℕ) (h:j<12) :
      DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.vertex D R p.ring.k back j=v (name g b false j) := by
    rw [size,name,dite_eq_left h]
    exact shell_position M P hk S s g a n b back sync j h
  let points:=fun j:I=>R.vertex ((reflection back j).cast hk.symm)
  have shellEq (j:ℕ) (h:j<12) : DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.vertex D R p.ring.k back j=points (Fin.ofNat 12 j) := by
    rw [size]
    apply congrArg R.vertex
    apply Fin.ext
    change (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 12 back j)%P.size=(reflection back (Fin.ofNat 12 j)).val
    rw [hk]
    cases back
    · simp [reflection,DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot,Nat.mod_eq_of_lt h]
    · change (12-1-j)%12=12-((j%12)+1)
      omega
  apply no.false
  refine ⟨F,?_,?_⟩
  · intro f hf
    obtain ⟨ab,bc,lim⟩:=of_decide_eq_true (List.all_eq_true.mp (DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.verified (DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.accepted member)).2.2.2.1 f hf)
    rw [size] at lim
    have aL:=ab.trans (bc.trans lim);have bL:=bc.trans lim
    have distinct {x y:ℕ} (xy:x<y) (ylo:y<12) : Fin.ofNat 12 x≠Fin.ofNat 12 y := by
      intro eq
      have e:=congrArg Fin.val eq
      change x%12=y%12 at e
      rw [Nat.mod_eq_of_lt (xy.trans ylo),Nat.mod_eq_of_lt ylo] at e
      omega
    have all (j:ℕ) (small:j<12) (m:j=f.a ∨ j=f.b ∨ j=f.c) : points (Fin.ofNat 12 j)∈(F f).val := by
      rw [←shellEq _ small,named _ small,face f hf]
      apply Finset.mem_image_of_mem
      rcases m with rfl|rfl|rfl <;> simp [tags,DeepPatch.Triangle.sites]
    rw [shellEq _ aL,shellEq _ bL,shellEq _ lim]
    apply marks M R hk back (F f) (by rw [face f hf];exact (Finset.mem_filter.mp (real f hf)).2)
      _ _ _ (distinct ab bL) (distinct (ab.trans bc) lim) (distinct bc lim) (screened.2 f hf).2 points (fun _=>rfl)
    · exact all _ aL (Or.inl rfl)
    · exact all _ bL (Or.inr (Or.inl rfl))
    · exact all _ lim (Or.inr (Or.inr rfl))
  · apply List.Nodup.of_map Subtype.val
    have eq : (p.faces.map F).map Subtype.val=(p.faces.map tags).map (Finset.image v) := by
      simp only [List.map_map]
      exact List.map_congr_left face
    rw [eq]
    exact List.Nodup.map (Finset.image_injective inj) screened.1

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveOrientedCaps
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open B15.PositiveCells DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder (I)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches (ordered)
open scoped BigOperators
noncomputable section

private theorem newRings_k : DiskCovering.N30.Lower.B17.Base16.B16.TwelveNewRings.rows.all (fun r => decide (r.k = 12)) = true := by native_decide

def funded (m:Fin 814) (d:ℕ):Prop:=d≤DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.payment m ∨ d≤DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareLedger.debit m
def Clear (m:Fin 814) (v:I→ℕ):Prop:=
  (∀(g:I)(b:Bool)(d:ℕ),funded m d → (12,Nat.ofDigits 4 (ordered v g b).reverse,d)∉originalHeaders) ∧
  ∀p∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveNewRings.rows,funded m p.debit → ∀(g:I)(b:Bool),digits 12 p.code≠ordered v g b

def Joint (m:Fin 814) (v:I→ℕ):Prop:=
  ∀p:DiskCovering.N30.Lower.B16.Individual.Row,((∃i:Fin 6513,p=DiskCovering.N30.Lower.B16.Individual.entry i) ∨ p∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveNewRings.rows ∨ p∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveJointRings.rows) → p.k=12 →
  ∀d:ℕ,funded m d → p.debit*p.corePrice≤d*(p.ownerPrice+p.corePrice) →
    ∀(g:I)(b:Bool),digits 12 p.code≠ordered v g b

def Split (m:Fin 814) (v:I→ℕ):Prop:=
  ∀p:DiskCovering.N30.Lower.B16.Individual.Row,((∃i:Fin 6513,p=DiskCovering.N30.Lower.B16.Individual.entry i) ∨ p∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveNewRings.rows ∨ p∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveJointRings.rows) → p.k=12 →
  ∀(G:Finset (Fin 14))(d:ℕ),funded m d →
    (∀i∈G,∀j∈G,i≠j → ∀f∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m,i∈f → j∉f) →
    p.debit*p.corePrice≤(∑i∈G,Individual.MinimumPlacement.siteCredit (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.fullValence m v i))*p.ownerPrice+d*p.corePrice →
    ∀(g:I)(b:Bool),digits 12 p.code≠ordered v g b

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=12)

theorem clear (hm:M.diagram.m=30) (hb:M.diagram.B=16) (spine:Classification.TwoFanJunctions.Spine D (originalBlock M.root)) (m:Fin 814) (s:I) (n:ℕ)
    (disk:(DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk spine (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move s n j)))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root))
    {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅) :
    Clear m (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) := by
  have credit (d:ℕ) (h:funded m d):PhysicalCredit M d:=by
    rcases h with old|area
    · obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.credit M P T hk spine m s n disk
      exact ⟨F,r,proof,old.trans le⟩
    · obtain ⟨V⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareTransfer.place M P hk spine m s n disk
      obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareTransfer.credit M P T m V
      exact ⟨F,r,proof,area.trans le⟩
  have zero:=DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  constructor
  · intro g b d bill
    obtain ⟨a,back,aligned⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.align (s+⟨(n/4)%12, Nat.mod_lt _ (by decide)⟩) g (decide ((n/2)%2=1)) b
    have talked:=DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.read M P T hk hm hb s g a n b back aligned
    rw [Individual.CyclicPlacement.source_rotates M P T.full hm.le hb zero] at talked
    have cleared:=Individual.ReflectedPlacement.physical_dihedral M hm.le hb P T.full zero (a.cast hk.symm) back S A empty (credit d bill)
    rw [talked]
    cases back <;> simpa [hk] using cleared
  · intro p mem bill g b matchWord
    have ok:=List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.TwelveNewRings.verified.2 p mem
    have size:p.k=12:=of_decide_eq_true (List.all_eq_true.mp newRings_k p mem)
    obtain ⟨a,back,aligned⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.align (s+⟨(n/4)%12, Nat.mod_lt _ (by decide)⟩) g (decide ((n/2)%2=1)) b
    have spoken:=matchWord.trans (DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.read M P T hk hm hb s g a n b back aligned)
    exact DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.physical M (j:=12) (by decide) hm.le hb (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full zero
      S A empty p ok (size.trans hk.symm) back (by simpa only [size] using spoken) (credit p.debit bill)

theorem joint (hm:M.diagram.m=30) (hb:M.diagram.B=16) (spine:Classification.TwoFanJunctions.Spine D (originalBlock M.root)) (m:Fin 814) (s:I) (n:ℕ)
    (disk:(DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk spine (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move s n j)))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root))
    {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅) :
    Joint m (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) := by
  have credit (d:ℕ) (h:funded m d):PhysicalCredit M d:=by
    rcases h with old|area
    · obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.credit M P T hk spine m s n disk
      exact ⟨F,r,proof,old.trans le⟩
    · obtain ⟨V⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareTransfer.place M P hk spine m s n disk
      obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareTransfer.credit M P T m V
      exact ⟨F,r,proof,area.trans le⟩
  have zero:=DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  intro p member size d bill rate g b matchWord
  have ok:DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.checkAt 12 p=true:=by
    rcases member with ⟨i,rfl⟩|new|joined
    · exact size ▸ DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.entry_checked i
    · exact List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.TwelveNewRings.verified.2 p new
    · exact List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.TwelveJointRings.verified.2 p joined
  obtain ⟨a,back,aligned⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.align (s+⟨(n/4)%12, Nat.mod_lt _ (by decide)⟩) g (decide ((n/2)%2=1)) b
  have spoken:=matchWord.trans (DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.read M P T hk hm hb s g a n b back aligned)
  exact DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.physical_joint M (j:=12) (by decide) hm.le hb (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full zero
    S A empty p ok (size.trans hk.symm) back (by simpa only [size] using spoken) d rate (credit d bill)

theorem split (hm:M.diagram.m=30) (hb:M.diagram.B=16) (spine:Classification.TwoFanJunctions.Spine D (originalBlock M.root)) (m:Fin 814) (s:I) (n:ℕ)
    (disk:(DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk spine (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move s n j)))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root))
    {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅)
    (owners:DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.OwnerProfile M (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m) (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.fullValence m (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n))) :
    Split m (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) := by
  have credit (d:ℕ) (h:funded m d):PhysicalCredit M d:=by
    rcases h with old|area
    · obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.credit M P T hk spine m s n disk
      exact ⟨F,r,proof,old.trans le⟩
    · obtain ⟨V⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareTransfer.place M P hk spine m s n disk
      obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareTransfer.credit M P T m V
      exact ⟨F,r,proof,area.trans le⟩
  have zero:=DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  intro p member size vertices d bill independent rate g b matchWord
  have ok:DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.checkAt 12 p=true:=by
    rcases member with ⟨i,rfl⟩|new|joined
    · exact size ▸ DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.entry_checked i
    · exact List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.TwelveNewRings.verified.2 p new
    · exact List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.TwelveJointRings.verified.2 p joined
  obtain ⟨a,back,aligned⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.align (s+⟨(n/4)%12, Nat.mod_lt _ (by decide)⟩) g (decide ((n/2)%2=1)) b
  have spoken:=matchWord.trans (DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.read M P T hk hm hb s g a n b back aligned)
  exact DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.physical_split M (j:=12) (by decide) hm.le hb (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full zero
    S A empty p ok (size.trans hk.symm) back (by simpa only [size] using spoken) _ d rate (owners vertices independent).2 (credit d bill)

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement
end
