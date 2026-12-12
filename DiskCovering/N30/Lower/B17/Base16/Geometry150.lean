module

public import DiskCovering.N30.Lower.B17.Base16.Geometry148
public import DiskCovering.N30.Lower.B17.Base16.Geometry149
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.FaceStressModel Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress Classification.MinimumWeights
open Classification.B17Profile.Outer.SeventeenProfile B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical BigOperators Fin.NatCast Fin.CommRing
noncomputable section

variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m} (R : Ring D a x)
def atSlot (j : ℕ) := (finRotate R.K)^[j] R.mark
def walked (j : ℕ) := ∑i∈Finset.range j,R.count (atSlot R i)

theorem at_base (j : ℕ) : R.base (atSlot R j)=path D a (walked R j):=by
  induction j with
  | zero=>simpa [atSlot,walked,path] using R.origin
  | succ j ih=>
    have eq : atSlot R (j+1)=finRotate R.K (atSlot R j):=Function.iterate_succ_apply' _ _ _
    rw [eq,R.next,ih,SixRing.Bank.path_merge]
    simp only [walked,Finset.sum_range_succ]

theorem all_steps : walked R R.K=16:=by
  let e:=Equiv.ofBijective (rotateAt R.mark) (rotateAt_bijective R.mark)
  have h:=e.sum_comp R.count
  change (∑i : Fin R.K,R.count (atSlot R i.val))=_ at h
  rw [walked,←Fin.sum_univ_eq_sum_range,h,R.mass]

theorem other_position {s : Fin R.K} (different : s≠R.mark) (three : R.count s=3) :
    ∃ k,3≤k ∧ k≤13 ∧ R.base s=path D a k:=by
  obtain ⟨v,h⟩:=(rotateAt_bijective R.mark).surjective s
  change atSlot R v.val=s at h
  have positive : 1≤v.val:=by
    by_contra! no
    have z : v.val=0:=by omega
    rw [z] at h
    exact different h.symm
  have mono {i j : ℕ} (lt : i≤j) : walked R i≤walked R j:=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr lt) (fun _ _ _=>Nat.zero_le _)
  have initial : walked R 1=3:=by simp [walked,atSlot,R.center]
  have lo:=mono positive
  rw [initial] at lo
  have hi:=mono (show v.val+1≤R.K from v.isLt)
  rw [all_steps] at hi
  change (∑j∈Finset.range (v.val+1),R.count (atSlot R j))≤16 at hi
  rw [Finset.sum_range_succ,h,three] at hi
  refine ⟨walked R v.val,lo,?_,h ▸ at_base R v.val⟩
  change (∑j∈Finset.range v.val,R.count (atSlot R j))≤13
  omega

def previous (s : Fin R.K) := (finRotate R.K).symm s
def following (s : Fin R.K) := finRotate R.K s
def tipFace (s : Fin R.K) : D.Face:=Classical.choose (R.sso s)
theorem tip_tags (s : Fin R.K) :
    (tipFace R s).val={R.shell s,R.shell (following R s),D.boundary.owner (R.base (following R s))}:=
  (Classical.choose_spec (R.sso s)).1

theorem off_owner (s : Fin R.K) (o : Fin D.B) : R.shell s≠D.boundary.owner o:=
  fun eq=>(Finset.mem_sdiff.mp (R.interior s)).2 (eq ▸ (D.owner_iff (D.boundary.owner o)).mpr ⟨o,rfl⟩)

theorem distinct_next (s : Fin R.K) : R.shell s≠R.shell (following R s):=by
  intro eq
  have v:=congrArg Fin.val (R.shell.injective eq)
  change s.val=(finRotate R.K s).val at v
  rw [finRotate_val] at v
  have k:=R.size
  have lt:=s.isLt
  by_cases seam : s.val+1<R.K
  · rw [Nat.mod_eq_of_lt seam] at v;omega
  · rw [show s.val+1=R.K by omega,Nat.mod_self] at v;omega

theorem flank (s : Fin R.K) :
    Mark D false (tipFace R s) (R.shell s) (D.boundary.owner (R.base (following R s))) (R.shell (following R s)) ∧
    Mark D false (tipFace R s) (D.boundary.owner (R.base (following R s))) (R.shell (following R s)) (R.shell s):=by
  let t:=following R s
  let o:=D.boundary.owner (R.base t)
  let f:=tipFace R s
  have sh : R.shell s∈f.val:=by rw [tip_tags];simp
  have nx : R.shell t∈f.val:=by rw [tip_tags];simp [t]
  have ow : o∈(positiveTriangle f).vertices:=by rw [positiveTriangle_vertices,tip_tags];simp [o,t]
  have dir : (R.shell t,R.shell s)∈directedEdges (positiveTriangle f):=(Classical.choose_spec (R.sso s)).2
  obtain ⟨sy,yt⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover f) dir ow
    (off_owner R t _).symm (off_owner R s _).symm
  exact ⟨⟨sy,nx,(distinct_next R s).symm,off_owner R t _⟩,⟨yt,sh,off_owner R s _,distinct_next R s⟩⟩

structure Five (s : Fin R.K) (k : ℕ) where
  middle : Fin 3→D.Face
  fronts : ∀ j : Fin 3,Mark D false (middle j) (ownAt D a (k+j.val)) (ownAt D a (k+j.val+1)) (R.shell s)
  left : Mark D false (tipFace R (previous R s)) (ownAt D a k) (R.shell s) (R.shell (previous R s))
  right : Mark D false (tipFace R s) (R.shell s) (ownAt D a (k+3)) (R.shell (following R s))
  nodup : [middle 0,middle 1,middle 2,tipFace R (previous R s),tipFace R s].Nodup

theorem five {s : Fin R.K} {k : ℕ} (hB : D.B=16) (start : R.base s=path D a k) (three : R.count s=3) :
    Nonempty (Five R s k):=by
  have h (j : Fin 3) : ∃f : D.Face,Mark D false f (ownAt D a (k+j.val)) (ownAt D a (k+j.val+1)) (R.shell s):=by
    obtain ⟨f,lab,edge⟩:=R.soo s j.val (three.symm ▸ j.isLt)
    rw [start,SixRing.Bank.path_merge,SixRing.Bank.path_merge] at lab edge
    rw [←Nat.add_assoc] at lab edge
    exact ⟨f,edge,by rw [lab];simp,off_owner R s _,off_owner R s _⟩
  choose fs order using h
  let l:=previous R s
  let t:=following R s
  have inv : following R l=s:=(finRotate R.K).apply_symm_apply s
  have other : R.base t=path D a (k+3):=by dsimp only [t];rw [following,R.next,start,SixRing.Bank.path_merge,three]
  have lhs:= (flank R l).2
  rw [inv,start] at lhs
  have rhs:=(flank R s).1
  rw [other] at rhs
  have tags (j : Fin 3) : (fs j).val={ownAt D a (k+j.val),ownAt D a (k+j.val+1),R.shell s}:=by
    let A:=order j
    obtain ⟨_,_,af,bf,ne,_⟩:=directed_edge_owners D.normalizedCover _ A.side
    exact face_vertices_of_three D.normalizedCover _ ne A.ca.symm A.cb.symm af bf A.third
  have distinct : Function.Injective fs:=by
    intro u v eq
    by_contra! different
    have pair (i : Fin 3) (j : Fin 3) (same : fs i=fs j) :
        ((k+i.val:ℕ):Fin 16)=((k+j.val:ℕ):Fin 16) ∨ ((k+i.val:ℕ):Fin 16)=((k+j.val+1:ℕ):Fin 16):=by
      have ha:=(tags i).symm ▸ (by simp : ownAt D a (k+i.val)∈{ownAt D a (k+i.val),ownAt D a (k+i.val+1),R.shell s})
      rw [same,tags j,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at ha
      have idx {b c : ℕ} (eq : ownAt D a b=ownAt D a c) : (b:Fin 16)=(c:Fin 16):=by
        have step:=congrArg (Fin.cast hB) (D.boundary.owner_injective eq)
        rw [SixRing.Bank.owner_phase,SixRing.Bank.owner_phase] at step
        exact add_left_cancel step
      exact ha.elim (fun p=>Or.inl (idx p)) (fun p=>Or.inr (idx (p.resolve_right (off_owner R s _).symm)))
    have p:=pair u v eq
    have q:=pair v u eq.symm
    push_cast at p q
    have algebra : ∀ a : Fin 16,∀u v : Fin 3,
        ((a+u.val:Fin 16)=a+v.val ∨ (a+u.val:Fin 16)=a+v.val+1) →
        ((a+v.val:Fin 16)=a+u.val ∨ (a+v.val:Fin 16)=a+u.val+1) → u=v:=by decide +kernel
    exact different (algebra (k:Fin 16) u v p q)
  have separates (j : Fin 3) (u : Fin R.K) (ne : R.shell u≠R.shell s) (f : D.Face) (hit : R.shell u∈f.val) :
      fs j≠f:=by
    intro equal
    rw [←equal,tags,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hit
    exact hit.elim (off_owner R u _) (fun rest=>rest.elim (off_owner R u _) ne)
  have lp : R.shell l≠R.shell s:=inv ▸ distinct_next R l
  have rp:=distinct_next R s
  have neq : tipFace R l≠tipFace R s:=by
    intro same
    have ow : ownAt D a k∈(tipFace R l).val:=(directed_edge_owners D.normalizedCover _ lhs.side).choose_spec.2.1
    rw [same,tip_tags,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at ow
    have diff : ownAt D a k≠ownAt D a (k+3):=by
      intro eq
      have step:=congrArg (Fin.cast hB) (D.boundary.owner_injective eq)
      rw [SixRing.Bank.owner_phase,SixRing.Bank.owner_phase,Nat.cast_add] at step
      have zero : (3:Fin 16)=0:=by linear_combination -step
      exact (by decide : (3:Fin 16)≠0) zero
    exact ow.elim (off_owner R s _).symm (fun rest=>rest.elim (off_owner R t _).symm (fun eq=>diff (by dsimp only [t] at other;rw [other] at eq;exact eq)))
  refine ⟨⟨fs,order,lhs,rhs,?_⟩⟩
  have left (j : Fin 3) : fs j≠tipFace R l:=separates j l lp _ lhs.third
  have right (j : Fin 3) : fs j≠tipFace R s:=separates j t rp.symm _ rhs.third
  dsimp only [l,t] at left right neq
  simp [List.nodup_cons,left,right,neq,distinct.ne,show (0:Fin 3)≠1 by decide,
    show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide]

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}

def MarkedFans (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (six : C.band=.six),C.inside=2 →
  let D:=(Classification.MinimumStress.original M).val
  ∃ B f g,Double.PairedTen.Six M C six B f g ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling D B 0 ∧
    ∃R : Ring D (D.boundary.next C.first) B.middle,Nonempty (Five R R.mark 0) ∧
      ∀s : Fin R.K,s≠R.mark → R.count s=3 → ∃k,3≤k ∧ k≤13 ∧ R.base s=path D (D.boundary.next C.first) k ∧ Nonempty (Five R s k)

theorem actual_fans (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    MarkedFans M w:=by
  intro C six two
  obtain ⟨B,f,g,F,fill,⟨R⟩⟩:=original M hn hb S A C six two
  have card : (Classification.MinimumStress.original M).val.B=16:=M.trace_initial.symm ▸ hb
  refine ⟨B,f,g,F,fill,R,five R card R.origin R.center,?_⟩
  intro s off three
  obtain ⟨k,lo,hi,atBase⟩:=other_position R off three
  exact ⟨k,lo,hi,atBase,five R card atBase three⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress
open Classification.MinimumWeights Classification.FaceStressModel B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns LongCells.Double LongCells.Double.Source DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price
open scoped Classical Fin.NatCast Fin.CommRing
noncomputable section

private theorem reversedOwner (c : Fin 16) (k j : ℕ) (hk : k≤15) (hj : j≤3) :
    c+3-((15-k+j:ℕ):Fin 16)=c+((k+(3-j)+1:ℕ):Fin 16) := by
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_sub hk,Nat.cast_sub hj]
  calc
    _=c+((3:Fin 16)-15)+(k:Fin 16)-(j:Fin 16) := by abel
    _=_ := by rw [show (3:Fin 16)-15=3+1 by decide];abel

private theorem reversedPin (c : Fin 16) (k j : ℕ) (hk : k≤15) (hj : j≤2) :
    c+3-((15-k+j+1:ℕ):Fin 16)=c+((k+(2-j)+1:ℕ):Fin 16) := by
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_sub hk,Nat.cast_sub hj]
  calc
    _=c+((3:Fin 16)-15-1)+(k:Fin 16)-(j:Fin 16) := by abel
    _=_ := by rw [show (3:Fin 16)-15-1=2+1 by decide];abel

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)

theorem reverse_frame (hb : (((original M).val).B)=16) (s : Fin (((original M).val).B)) (y : Site→Point) (i : Fin P.size) (k : ℕ) (hk : k≤13)
    (root : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z=(M.trace_initial ▸ (((original M).val).boundary.next) s))
    (start : first M P i=path D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z) k) :
    ReverseFrame M P i (15-k) (circleChart M hb (s.cast hb+3) true y) := by
  let a:=s.cast hb+3
  have actual:=trace_addresses M P full Z hb s i k root start
  constructor
  · intro j hj
    let t : Fin 16:=((15-k+j:ℕ):Fin 16)
    have tag : own (15-k+j)=own t.val:=by dsimp only [t];simp only [own,Fin.val_natCast,Nat.mod_mod]
    have eq : idx M hb a true t=idx M hb (s.cast hb) false (k+(3-j)+1:ℕ):= by
      dsimp only [idx,order,a,t]
      simp only [Equiv.coe_fn_mk]
      exact congrArg (Fin.cast hb.symm) (reversedOwner (s.cast hb) k j (by omega) hj)
    rw [tag,owner_at,(actual (3-j)).1]
    change placed M true ((((original M).val).boundary.owner) (idx M hb a true t))=_
    rw [eq]
  · intro j hj
    let t : Fin 16:=((15-k+j+1:ℕ):Fin 16)
    have tag : pin (15-k+j+1)=pin t.val:=by dsimp only [t];simp only [pin,Fin.val_natCast,Nat.mod_mod]
    have eq : idx M hb a true t=idx M hb (s.cast hb) false (k+(2-j)+1:ℕ):= by
      dsimp only [idx,order,a,t]
      simp only [Equiv.coe_fn_mk]
      exact congrArg (Fin.cast hb.symm) (reversedPin (s.cast hb) k j (by omega) (by omega))
    rw [tag,on_pin,(actual (2-j)).2]
    change reflect true (originalPin M (idx M hb a true t))=_
    rw [eq]

/-- The reversed chart uses owner offset 3 minus the chart position, and
its switch is one step earlier. The same seven faces occur in reverse
order and retain their measured area after reflection. -/
theorem reverse_impossible {w : Leg (original M).val→ℝ} {C : DiskCovering.N30.Lower.B16.LongCells.MinimumCell M w} {ear kernel : (((original M).val).Face)} (hb : (((original M).val).B)=16)
    (R : OneEar.FourChart.OrdinaryRods M) (E : OneEar.TriplePrice.MeasuredExit M hb C ear kernel true)
    (root : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z=(M.trace_initial ▸ (((original M).val).boundary.next) C.first))
    (earName : Classification.BoundaryFacePrices.face D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z)=(M.trace_initial ▸ ear))
    (rootName : Classification.EighteenFan.OuterPairs.atom M P full Z.root Z.seam=(M.trace_initial ▸ kernel))
    {i : Fin P.size} {n : B15.PositiveCells.ShellFan.width M P full i=3}
    (H : Patch M P full Z i n) (S : Signed M P full i n)
    (k : ℕ) (lo : 6≤k) (hi : k≤13) (start : first M P i=path D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z) k) : False := by
  obtain ⟨a,y,eq,wired,residual,extra,excluded⟩:=E (tail M P i true)
  have named : a=C.first.cast hb+3:=by simpa only [ite_true] using eq
  subst a
  have extra' : ∀v : Site,35≤v.val →
      circleChart M hb (C.first.cast hb+3) true y v=reflect true (tail M P i true v) := by
    simpa only [ite_true] using extra
  have residual' : ∀ L : Finset (((original M).val).Face),
      valuation (circleChart M hb (C.first.cast hb+3) true y) (cycle own)-8*∑ f∈L,B15.PositiveCells.OriginalRows.originalArea M f ≤
      8*((42-L.card:ℕ):ℝ)*(triCap:ℝ)*(optimalRadius M.count)^2 := by
    simpa only [ite_true] using residual
  have wired' : Wired M (circleChart M hb (C.first.cast hb+3) true y) (four 0 32) 34 [ear] [kernel] := by
    simpa only [ite_true] using wired
  have hcore : CoreAmounts M (circleChart M hb (C.first.cast hb+3) true y)
      (originalFace M (Classification.BoundaryFacePrices.face D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z)))
      (originalFace M (Classification.EighteenFan.OuterPairs.atom M P full Z.root Z.seam)) := by
    apply core_amounts M
    change Wired M _ (four 0 32) 34 [M.trace_initial.symm ▸ (Classification.BoundaryFacePrices.face D _)]
      [M.trace_initial.symm ▸ (Classification.EighteenFan.OuterPairs.atom M P full Z.root Z.seam)]
    rw [earName,rootName,recoverFace,recoverFace]
    exact wired'
  apply excluded (15-k) (by omega) (by omega)
  simpa only [ite_true] using
    (reverse_rows M P full Z H S R (15-k) _ (reverse_frame M P full Z hb C.first y i k hi root start) extra' hcore residual').fan

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple
end
