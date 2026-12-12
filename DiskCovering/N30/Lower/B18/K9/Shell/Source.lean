module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ring
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ring

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource
open Root (radius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.Dominant.Triangle
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi Classification.BoundaryFacePrices B15.PositiveCells.ShellFan
open scoped BigOperators Classical Fin.NatCast

structure Binding where
  shift : Nat
  back : Bool
  mark : Nat
  offset : Nat
deriving BEq, DecidableEq, Repr

open scoped BigOperators

def own (j : Nat) := 18+j%18

def rim (i : Fin 9) := 36+i.val

def innerFaceFor (a c : Nat) (b : Binding) (j : Fin 13) : List Nat :=
  let move := fun i : Nat => 36 + (if b.back then b.shift+9-i%9 else b.shift+i)%9
  let face := fun a c d : Nat => if b.back then [a,d,c] else [a,c,d]
  if j.val<9 then
    face (45 + (if j.val<a then 0 else if j.val<a+c then 1 else 2)) (move j.val) (move (j.val+1))
  else if j.val=9 then face 45 (move a) 46
  else if j.val=10 then face 46 (move (a+c)) 47
  else if j.val=11 then face 47 (move 0) 45
  else face 45 46 47

def cutAt (b : Binding) (i : Fin 9) : Option Nat :=
  if b.mark=i.val+1 then some b.offset else none

def GoodCut (b : Binding) (w : Fin 9 → Nat) :=
  ∀ i h, cutAt b i=some h → h+2≤w i

def ownerFace (b : Binding) (i : Fin 9) (s d : Nat) : List Nat :=
  let j := s+d
  if b.mark=i.val+1 ∧ d=b.offset then [own j,own (j+1),own (j+2)]
  else if b.mark=i.val+1 ∧ d=b.offset+1 then [own (j-1),own (j+1),rim i]
  else [own j,own (j+1),rim i]

def edgeFace (i : Fin 9) (s : Nat) := [rim i,own s,rim (i+1)]
def «prefix» (w : Fin 9 → Nat) (i : Nat) := ∑ j ∈ Finset.range i,w (j : Fin 9)

/-- The weights are ordered by original shell, original owner offset and
original corner. The OOO and cut SOO use the two consecutive skipped-edge
slots. The same shell shift and direction act on every inner face. -/
def sourceFor (a c : Nat) (b : Binding) (w : Fin 9 → Nat) : List (List Nat) :=
  ((List.finRange 9).flatMap (fun i => (List.range (w i)).map (ownerFace b i («prefix» w i.val))) ++
    (List.finRange 9).map (fun i => edgeFace i («prefix» w (i.val+1)))) ++
    (List.finRange 13).map (innerFaceFor a c b)

def neutral (mark offset : Nat) : Binding := ⟨0,false,mark,offset⟩

def Shape (a c : Nat) := (a,c)∈([(2,3),(2,4),(3,3)] : List (Nat × Nat))

noncomputable section

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {hk : P.size=9} {a c : Nat} (T : Marking M P hk a c)
variable (whole : originalBlock M.root=interiorSites M.diagram.center) (hb : M.diagram.B=18)

def label (v : ℕ) : Fin M.diagram.m :=
  if v<36 then O M.diagram (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.ownerNumbering T hb ((v-18 : Nat) : Fin 18))
  else siteAt T ((v-36 : Nat) : Fin 12)

private theorem label_own (j : ℕ) : label T hb (own j) = O M.diagram (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.ownerAt T j) := by
  have lim := Nat.mod_lt j (by decide : 0<18)
  have hm : ((j % 18 : Nat) : Fin 18) = (j : Fin 18) := Fin.ext (by simp [Fin.val_natCast])
  simp [label,own,show 18+j%18<36 by omega,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.owner_number T hb,hm]

private theorem label_core (v : Fin 12) : label T hb (36+v.val)=siteAt T v := by
  simp [label]

private theorem label_rim (i : Fin 9) :
    label T hb (rim i) = P.vertex (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) := by
  have h := label_core T hb (Classification.ThreeFan.shell i)
  change label T hb (36+i.val) = siteAt T (Classification.ThreeFan.shell i) at h
  rw [Classification.EighteenFan.Dominant.Triangle.shellAt] at h
  simpa [rim,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell,Classification.TwoFanTours.vertex] using h

theorem next_owner (j : Nat) : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.ownerAt T (j+1) = N M.diagram (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.ownerAt T j) := by
  unfold DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.ownerAt N
  rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate M.diagram.boundary]
  exact Function.iterate_succ_apply' _ _ _

private theorem next_shell (i : Fin 9) :
    DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T ((i+1).val) = DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T (i.val+1) := by
  simp only [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell,Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self]

private theorem central_labels (shape : Shape a c) (i : Fin 13) :
    (innerFaceFor a c (neutral 0 0) i).toFinset =
      Finset.univ.image (fun k => 36+(Classification.EighteenFan.Dominant.Triangle.face a c i k).val) := by
  have cert : ∀ pair ∈ ([(2,3),(2,4),(3,3)] : List (Nat × Nat)), ∀ j : Fin 13,
      (innerFaceFor pair.1 pair.2 (neutral 0 0) j).toFinset =
      Finset.univ.image (fun k => 36+(Classification.EighteenFan.Dominant.Triangle.face pair.1 pair.2 j k).val) := by
    intro pair hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> decide +kernel
  exact cert (a,c) shape i

theorem core_mem (shape : Shape a c) (b : Binding) (hs : b.shift=0) (hd : b.back=false) (i : Fin 13) :
    ∃ f : M.diagram.Face, ∀ v ∈ innerFaceFor a c b i, label T hb v ∈ f.val := by
  have same : innerFaceFor a c b i = innerFaceFor a c (neutral 0 0) i := by simp [innerFaceFor,neutral,hs,hd]
  refine ⟨DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.innerWitness T i, ?_⟩
  intro v hv
  rw [same] at hv
  have mem := List.mem_toFinset.mpr hv
  rw [central_labels shape] at mem
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp mem
  rw [label_core]
  exact Classical.choose_spec (Classification.EighteenFan.Dominant.Triangle.contains T i) k

theorem edge_real (few : ears M.diagram≤1) (i : Fin 9) :
    ∃ f : M.diagram.Face,f.val=((edgeFace i («prefix» (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) (i.val+1))).map
      (label T hb)).toFinset := by
  refine ⟨P.outsideFace (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val),?_⟩
  rw [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.rim_face T whole few]
  ext v
  simp [edgeFace,label_rim,label_own,next_shell,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix,«prefix»,or_left_comm,or_comm]

/-- The physical jump at each real port decides whether its SOO uses one
original edge or the two outer edges incident to the unique original OOO. -/
def JumpWord (b : Binding) : Prop :=
  ∀ (i : Fin 9) (j : Fin (width M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val))),
    jump M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j =
      if b.mark=i.val+1 ∧ b.offset=j.val then 2 else 1

theorem physical_cut (few : ears M.diagram≤1) :
    ∃ b, b.shift=0 ∧ b.back=false ∧ JumpWord T whole b := by
  rcases DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.cut_word whole few with ⟨_,raw⟩ | ⟨_,cut,raw⟩
  · refine ⟨neutral 0 0,rfl,rfl,?_⟩
    intro i j
    simpa [neutral] using raw _ j
  · let e := (Equiv.addLeft (T.base.cast hk)).trans (finCongr hk.symm)
    let i0 := e.symm cut.1
    refine ⟨neutral (i0.val+1) cut.2.val,rfl,rfl,?_⟩
    intro i j
    have inj : Function.Injective (fun u : Fin 9 => DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T u.val) := by
      simpa [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell] using Classification.TwoFanTours.index_injective hk T.base
    have fixed : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i0.val = cut.1 := by
      simp only [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell,Fin.cast_val_eq_self]
      exact e.apply_symm_apply cut.1
    have eq : (⟨DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val,j⟩ : Classification.EighteenFan.OuterPairs.Port M P whole)=cut ↔
        i0.val+1=i.val+1 ∧ cut.2.val=j.val := by
      constructor
      · intro h
        have k := congrArg Sigma.fst h
        have iv := inj (k.trans fixed.symm)
        exact ⟨congrArg (fun x : Fin 9 => x.val+1) iv.symm,(congrArg (fun p : Classification.EighteenFan.OuterPairs.Port M P whole => p.2.val) h).symm⟩
      · rintro ⟨hi,hj⟩
        have same : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val=cut.1 := by
          rw [show i=i0 from Fin.ext (by omega)]
          exact fixed
        exact Sigma.ext same ((Fin.heq_ext_iff (congrArg (width M P whole) same)).mpr hj.symm)
    have hr := raw (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j
    by_cases hc : i0.val+1=i.val+1 ∧ cut.2.val=j.val
    · rw [ite_eq_left (eq.mpr hc)] at hr
      rw [ite_eq_left (by simpa [neutral] using hc)]
      exact hr
    · rw [ite_eq_right (mt eq.mp hc)] at hr
      rw [ite_eq_right (by simpa [neutral] using hc)]
      exact hr

theorem running_offset (b : Binding) (J : JumpWord T whole b) (i : Fin 9) (d : Nat)
    (fit : d ≤ width M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val)) :
    Planar.B18Actual.RunGeometry.offset M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) d =
      d + if b.mark=i.val+1 ∧ b.offset<d then 1 else 0 := by
  induction d with
  | zero => simp [Planar.B18Actual.RunGeometry.offset]
  | succ d ih =>
    have lt : d < width M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) := by omega
    have next : Planar.B18Actual.RunGeometry.offset M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) (d+1) =
        Planar.B18Actual.RunGeometry.offset M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) d +
          jump M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) ⟨d,lt⟩ := by
      simp [Planar.B18Actual.RunGeometry.offset,Finset.sum_range_succ,Planar.B18Actual.RunGeometry.cost,lt]
    rw [next,ih lt.le,J]
    by_cases hm : b.mark=i.val+1
    · simp [hm]; split_ifs <;> omega
    · simp [hm]

theorem physical_cut_valid (few : ears M.diagram≤1) :
    ∃ b, b.shift=0 ∧ b.back=false ∧ b.mark≤9 ∧ JumpWord T whole b ∧ GoodCut b (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) := by
  obtain ⟨b,hs,hd,J⟩ := physical_cut T whole few
  by_cases existsCut : ∃ (j : Fin 9) (k : Fin (width M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T j.val))),
      jump M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T j.val) k=2
  · obtain ⟨j,k,double⟩ := existsCut
    have read := J j k
    rw [double] at read
    split_ifs at read with hit
    · refine ⟨b,hs,hd,by omega,J,?_⟩
      intro i h marked
      simp only [cutAt] at marked
      split_ifs at marked with eq
      · have ij : i=j := Fin.ext (by omega)
        subst i
        have off : h=k.val := by have he := Option.some.inj marked; omega
        have fit := running_offset T whole b J j (width M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T j.val)) le_rfl
        have ki := k.isLt
        have hk' : k.val < width M P whole (Classification.TwoFanTours.index hk T.base j) := by
          simpa [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell] using k.isLt
        have length : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole j = width M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T j.val)+1 := by
          simpa [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell,Planar.B18Actual.RunGeometry.steps,hit.1,hit.2,ite_eq_left hk'] using fit
        omega
    · contradiction
  · refine ⟨neutral 0 0,rfl,rfl,by decide,?_,?_⟩
    · intro i j
      have no := not_exists.mp (not_exists.mp existsCut i) j
      have eq := J i j
      split_ifs at eq <;> simp_all [neutral]
    · intro i h mem
      simp [cutAt,neutral] at mem

/-- A genuine original outer ear forces a marked receiver in every representation
of its jumps. The mark is at the original shell, with its own local offset. -/
theorem mark_positive (one : ears M.diagram=1) (b : Binding)
    (J : JumpWord T whole b) : 0<b.mark := by
  rcases DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.cut_word whole (show ears M.diagram ≤ 1 by omega) with ⟨none,_⟩|⟨_,c,atCut⟩
  · omega
  · let e:=(Equiv.addLeft (T.base.cast hk)).trans (finCongr hk.symm)
    let i:=e.symm c.1
    have fixed : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val=c.1 := by
      simp only [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell,Fin.cast_val_eq_self]
      exact e.apply_symm_apply c.1
    have all : ∃ j : Fin (width M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val)),
        jump M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j=2 := by
      rw [fixed]
      exact ⟨c.2,by simpa using atCut c.1 c.2⟩
    obtain ⟨j,pay⟩:=all
    rw [J] at pay
    split_ifs at pay <;> omega

def ordinary (i : Fin 9) (s : Nat) := [own s,own (s+1),rim i]
def skipped (s : Nat) := [own s,own (s+1),own (s+2)]
def chord (i : Fin 9) (s : Nat) := [own s,own (s+2),rim i]

def Actual (fs : List Nat) : Prop :=
  ∃ f : M.diagram.Face, f.val=(fs.map (label T hb)).toFinset

private theorem at_one (few : ears M.diagram ≤ 1) (i : Fin 9)
    (j : Fin (width M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val)))
    (one : jump M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j=1) :
    Actual T hb (ordinary i (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix T whole i.val +
      Planar.B18Actual.RunGeometry.offset M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j.val)) := by
  rcases DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.face_at T whole few i.val j with ⟨_,_,f⟩|⟨h,_⟩
  · refine ⟨atom M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j,?_⟩
    rw [f]
    ext v
    simp [ordinary,label_own,label_rim,next_owner,or_comm]; tauto
  · omega

private theorem at_two (few : ears M.diagram ≤ 1) (i : Fin 9)
    (j : Fin (width M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val)))
    (two : jump M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j=2) :
    let s := DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix T whole i.val + Planar.B18Actual.RunGeometry.offset M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j.val
    Actual T hb (skipped s) ∧ Actual T hb (chord i s) := by
  dsimp only
  rcases DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.face_at T whole few i.val j with ⟨h,_⟩|⟨_,_,ear,root⟩
  · omega
  · constructor
    · refine ⟨Classification.BoundaryFacePrices.face M.diagram (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.ownerAt T (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix T whole i.val + Planar.B18Actual.RunGeometry.offset M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j.val)),?_⟩
      rw [ear]
      ext v
      simp [skipped,label_own,show ∀ n : ℕ,n+2=n+1+1 from fun _ => rfl,next_owner]
    · refine ⟨atom M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j,?_⟩
      rw [root]
      ext v
      simp [chord,label_own,label_rim,show ∀ n : ℕ,n+2=n+1+1 from fun _ => rfl,next_owner,or_comm]; tauto

theorem owner_real (few : ears M.diagram≤1) (b : Binding) (J : JumpWord T whole b)
    (i : Fin 9) (d : Nat) (within : d < DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i) :
    Actual T hb (ownerFace b i («prefix» (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) i.val) d) := by
  let s := DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val
  let W := width M P whole s
  let begin := DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix T whole i.val
  have hpre : «prefix» (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) i.val = begin := rfl
  have length : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i = W + if b.mark=i.val+1 ∧ b.offset<W then 1 else 0 := by
    simpa [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell,Planar.B18Actual.RunGeometry.steps,s,W] using
      running_offset T whole b J i W le_rfl
  rw [length] at within
  by_cases onCut : b.mark=i.val+1 ∧ d=b.offset
  · have fit : d<W := by split_ifs at within <;> omega
    let j : Fin W := ⟨d,fit⟩
    have double : jump M P whole s j=2 := by simpa [j,onCut.1,onCut.2] using J i j
    have off : Planar.B18Actual.RunGeometry.offset M P whole s d = d := by
      simpa [onCut.2] using running_offset T whole b J i d fit.le
    have raw := (at_two T whole hb few i j double).1
    rw [ownerFace,hpre,ite_eq_left onCut]
    dsimp only [skipped,j,begin] at raw; rw [off] at raw; exact raw
  by_cases endCut : b.mark=i.val+1 ∧ d=b.offset+1
  · have fit : b.offset<W := by split_ifs at within <;> omega
    let j : Fin W := ⟨b.offset,fit⟩
    have double : jump M P whole s j=2 := by simpa [j,endCut.1] using J i j
    have off : Planar.B18Actual.RunGeometry.offset M P whole s b.offset = b.offset := by
      simpa using running_offset T whole b J i b.offset fit.le
    have raw := (at_two T whole hb few i j double).2
    rw [ownerFace,hpre,ite_eq_right onCut,ite_eq_left endCut]
    have eq : begin+d-1=begin+b.offset := by omega
    have eq' : begin+d+1=begin+b.offset+2 := by omega
    rw [eq,eq']
    dsimp only [chord,j,begin] at raw; rw [off] at raw; exact raw
  · let pos := if b.mark=i.val+1 ∧ b.offset<d then d-1 else d
    have fit : pos<W := by
      dsimp [pos]
      split_ifs at within ⊢ <;> omega
    let j : Fin W := ⟨pos,fit⟩
    have single : jump M P whole s j=1 := by
      have no : ¬(b.mark=i.val+1 ∧ b.offset=pos) := by dsimp [pos];split_ifs <;> omega
      simpa [j,no] using J i j
    have off : Planar.B18Actual.RunGeometry.offset M P whole s pos = d := by
      rw [running_offset T whole b J i pos fit.le]
      dsimp [pos]
      by_cases hm : b.mark=i.val+1
      · by_cases hb' : b.offset<d <;> simp [hm,hb'] ; split_ifs <;> omega
      · simp [hm]
    have raw := at_one T whole hb few i j single
    rw [ownerFace,hpre,ite_eq_right onCut,ite_eq_right endCut]
    dsimp only [ordinary,j,begin] at raw; rw [off] at raw; exact raw

theorem length_source (a c : Nat) (b : Binding) (w : Fin 9 → ℕ) (bill : ∑ i,w i=18) :
    (sourceFor a c b w).length=40 := by
  simp only [sourceFor,List.length_append,List.length_flatMap,List.length_map,List.length_finRange,List.length_range]
  rw [←Fin.sum_univ_def,bill]

theorem bounds_source (a c : Nat) (b : Binding) (w : Fin 9 → ℕ) (u : List Nat) (hu : u∈sourceFor a c b w)
    (n : Nat) (hn : n∈u) : 18≤n ∧ n<48 := by
  have o (a : Nat) : 18≤own a ∧ own a<48 := by unfold own;have := Nat.mod_lt a (by decide : 0<18);omega
  have r (i : Fin 9) : 18≤rim i ∧ rim i<48 := by unfold rim;omega
  rcases List.mem_append.mp hu with before|inner
  · rcases List.mem_append.mp before with outer|edge
    · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp outer
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
      unfold ownerFace at hn
      split_ifs at hn <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hn <;>
        rcases hn with rfl|rfl|rfl <;> first | exact o _ | exact r _
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp edge
      simp only [edgeFace,List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl|rfl|rfl <;> first | exact o _ | exact r _
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp inner
    have move (v : Nat) : 18≤36+v%9 ∧ 36+v%9<48 := by have := Nat.mod_lt v (by decide : 0<9);omega
    unfold innerFaceFor at hn
    split_ifs at hn <;> simp_all only [List.mem_cons,List.not_mem_nil,or_false] <;>
      rcases hn with rfl|rfl|rfl <;> first | exact move _ | omega

theorem get_face {fs : List (List Nat)} (n : Fin 40) (count : fs.length=40) :
    (fs[n.val]?).getD [] ∈ fs := by
  have fit : n.val < fs.length := by rw [count]; exact n.isLt
  rw [List.getElem?_eq_getElem fit]
  exact List.getElem_mem _

/-- The original face witness of each row, the original switch ordering and its physical sites. -/
structure Table {n : ℕ} (D : RadialStrictVoronoiCover n radius) (hb : D.B = 18)
    (fs : List (List Nat)) where
  start : Fin 18
  site : Nat → Fin D.m
  owners : ∀ j : Fin 18, site (18+j.val) = D.boundary.owner ((start+j).cast hb.symm)
  count : fs.length = 40
  range : ∀ i : Fin 40, ∀ v ∈ (fs[i.val]?).getD [], 18 ≤ v ∧ v < 48
  actual : ∀ i : Fin 40, ∃ f : D.Face, ∀ v ∈ (fs[i.val]?).getD [], site v ∈ f.val

def original_table (shape : Shape a c) (few : ears M.diagram≤1) (b : Binding)
    (hs : b.shift=0) (hd : b.back=false) (J : JumpWord T whole b) :
    Table M.diagram hb (sourceFor a c b (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole)) := by
  let w := DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole
  have count := length_source a c b w (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.total T whole hb few)
  refine {start := (Planar.B18Actual.RunGeometry.first M P (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T 0)).cast hb
          site := label T hb, owners := ?_, count := count, range := ?_, actual := ?_}
  · intro j
    have lim := j.isLt
    simp [label,show 18+j.val<36 by omega,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.ownerNumbering,O]
  · intro i n h
    exact bounds_source a c b w _ (get_face i count) n h
  · intro n
    have mem := get_face n count
    rcases List.mem_append.mp mem with before | inner
    · have source : Actual T hb (((sourceFor a c b w)[n.val]?).getD []) := by
        rcases List.mem_append.mp before with outer | between
        · obtain ⟨i, _, inside⟩ := List.mem_flatMap.mp outer
          obtain ⟨d, hd', eq⟩ := List.mem_map.mp inside
          rw [←eq]
          exact owner_real T whole hb few b J i d (List.mem_range.mp hd')
        · obtain ⟨i, _, eq⟩ := List.mem_map.mp between
          rw [←eq]
          exact edge_real T whole hb few i
      obtain ⟨f, eq⟩ := source
      refine ⟨f, ?_⟩
      intro v hv
      rw [eq]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)
    · obtain ⟨i, _, eq⟩ := List.mem_map.mp inner
      rw [←eq]
      exact core_mem T hb shape b hs hd i

end
end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource
