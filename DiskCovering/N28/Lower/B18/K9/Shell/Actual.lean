module

public import DiskCovering.N28.Lower.B18.K9.Shell.Census
public import Mathlib.Data.List.FinRange
public import DiskCovering.N28.Lower.B18.FourFanExclude
public import DiskCovering.N28.Lower.B18.ShellFilling
public import DiskCovering.N28.Lower.B18.OrientedLink
public import DiskCovering.N28.Lower.B18.UniformPayment
public import DiskCovering.N28.Lower.B18.DeepBudget
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
meta import DiskCovering.N28.Lower.B18.K9.Shell.Census
meta import DiskCovering.N28.Lower.B18.FourFanExclude
meta import DiskCovering.N28.Lower.B18.ShellFilling
meta import DiskCovering.N28.Lower.B18.OrientedLink
meta import DiskCovering.N28.Lower.B18.UniformPayment
meta import DiskCovering.N28.Lower.B18.DeepBudget

@[expose] public section

namespace DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Actual
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)

open DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.IndexedWords DiskCovering.N28.Lower.Energy.Area.Network Classification.ActualCentral Classification.AnnularReading
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open DiskCovering.N28.Lower.B18.OrientedLink (slot reading mask)
open SingleDeep.Links (site flags neighbor count site_next site_injective neighbor_maskOf actual_neighbors)
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N28.Lower.B18.PortShape
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
theorem permSlots : ∀ b t,Function.Bijective (slot b t) := by decide +kernel
private theorem forwardSlots : ∀ (b : Bool) (t i : Fin 9),
    (if b then slot b t (i+1)+1=slot b t i else slot b t (i+1)=slot b t i+1) := by decide +kernel

def shellOrder (h9 : A.rim.size=9) (o : Move) : Reading 9 A.rim.size o.flip where
  map := (Equiv.ofBijective (slot o.flip (Fin.ofNat 9 o.turn))
    (permSlots o.flip (Fin.ofNat 9 o.turn))).trans (finCongr h9.symm)
  step i := by
    have h := forwardSlots o.flip (Fin.ofNat 9 o.turn) i
    change (if o.flip = true then reading o (i+1)+1=reading o i
      else reading o (i+1)=reading o i+1) at h
    change (if o.flip = true then finRotate _ (Fin.cast h9.symm (reading o (finRotate 9 i))) =
        Fin.cast h9.symm (reading o i)
      else Fin.cast h9.symm (reading o (finRotate 9 i)) =
        finRotate _ (Fin.cast h9.symm (reading o i)))
    rw [finRotate_apply (n:=9) i]
    by_cases hb : o.flip = true
    · rw [ite_eq_left hb] at h ⊢
      rw [←site_next A h9]
      exact congrArg (Fin.cast h9.symm) h
    · rw [ite_eq_right hb] at h ⊢
      rw [←site_next A h9]
      exact congrArg (Fin.cast h9.symm) h

@[simp] theorem shellOrder_apply (h9 : A.rim.size=9) (o : Move) (i : Fin 9) :
    (shellOrder A h9 o).map i = Fin.cast h9.symm (reading o i) := rfl

theorem true_count (h9 : A.rim.size=9) (hd : (deepSites d).card=1) (o : Move) :
    count (mask A h9 o)=(neighbors d A.root.val).card := by
  let e := Equiv.ofBijective (reading o) (permSlots o.flip _)
  have q := congrArg Finset.card (actual_neighbors A h9 hd)
  rw [Finset.card_image_of_injective _ (site_injective A h9)] at q
  rw [←q]
  change (Finset.univ.filter (fun i : Fin 9 => neighbor (mask A h9 o) i=true)).card=_
  simp_rw [mask,neighbor_maskOf]
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ he => e.injective he
  · intro j hj
    refine ⟨e.symm j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply _⟩
    change flags A h9 (e (e.symm j))=true
    simpa using (Finset.mem_filter.mp hj).2

variable (h9 : A.rim.size=9) (o : Move)

private def lab (O : Reading 18 C.count o.flip) (x : Nat) := if x=45 then A.root.val else
  Classification.AnnularRodRows.label A (shellOrder A h9 o) O x

private theorem shell_lab (O : Reading 18 C.count o.flip) (t : Nat) :
    lab A h9 o O (shell t)=site A h9 (reading o (Fin.ofNat 9 t)) := by
  have h := Classification.AnnularRodRows.shell_id A (shellOrder A h9 o) O t
  have ht := Nat.mod_lt t (by decide : 0<9)
  simpa [lab,shell,site,Classification.AnnularRodRows.shell,show 36+t%9≠45 by omega] using h

/-- For every accepted nonuniform word the selected outer annulus, the clipped
shell ears, and the full seven-star triangles all use the original sites. -/
theorem chart {s : Shape} (O : Reading 18 C.count o.flip) (H : Faces A (shellOrder A h9 o) O)
    (wordEq : s.word=word A (shellOrder A h9 o)) (cut : s.cut=none)
    (fit : DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Links.fitsShape s (mask A h9 o)) (hd : (deepSites d).card=1)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) :
    ∃ L : DiskCovering.N28.Lower.B18.OriginalDeployment.Chart s C o.flip, DiskCovering.N28.Lower.B18.ShellFilling.Labels A (shellOrder A h9 o) L := by
  let S := shellOrder A h9 o
  let v (n : Nat) := site A h9 (reading o (Fin.ofNat 9 n))
  let vs (i : Fin 9) := site A h9 (reading o i)
  let label := lab A h9 o O
  have low : 45≤first s := by unfold first; split <;> decide
  have bound (i : Nat) : 18≤shell i ∧ shell i<first s := by
    have := Nat.mod_lt i (by decide : 0<9)
    dsimp [shell]
    omega
  have shells (i : Nat) : label (shell i)=v i := shell_lab A h9 o O i
  have add (u a : Nat) : Fin.ofNat 9 (u+a)=Fin.ofNat 9 u+Fin.ofNat 9 a := by
    apply Fin.ext
    simp [Fin.ofNat,Fin.val_add,Nat.add_mod]
  have one : Fin.ofNat 9 1 = 1 := by decide +kernel
  have two : Fin.ofNat 9 2 = 2 := by decide +kernel
  have front (u : Nat) (off : DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Links.occupied (mask A h9 o) (u+1)=false) :
      ∃ F : VoronoiFace d,F.val={v u,v (u+1),v (u+2)} := by
    have shape := DiskCovering.N28.Lower.B18.OrientedLink.ear_face A h9 hd hu hn o (Fin.ofNat 9 u)
      (by simpa only [DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Links.occupied,add,one] using off)
    refine ⟨⟨_,shape⟩,?_⟩
    change {vs (Fin.ofNat 9 u),vs (Fin.ofNat 9 u+2),vs (Fin.ofNat 9 u+1)}=_
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton,vs,v,add,one,two]
    tauto
  have adjacent {a b : Fin 28} (neq : a≠b) (F : VoronoiFace d) (left : a∈F.val) (right : b∈F.val) :
      VoronoiAdjacent d a b := ⟨neq,F.witness,F.witness_mem hn.no_three_collinear _ left,
        F.witness_mem hn.no_three_collinear _ right⟩
  have crossEdge {u t : Nat} (step : t%9=(u+1)%9 ∨
      (t%9=(u+2)%9 ∧ DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Links.occupied (mask A h9 o) (u+1)=false)) : VoronoiAdjacent d (v u) (v t) := by
    have diff := (by decide +kernel : ∀ i : Fin 9,i≠i+1 ∧ i≠i+2) (Fin.ofNat 9 u)
    have inj : Function.Injective vs := (site_injective A h9).comp (permSlots o.flip _).1
    rcases step with he|⟨he,off⟩
    · have e : Fin.ofNat 9 t=Fin.ofNat 9 u+1 := (Fin.ext he).trans (by simpa only [one] using add u 1)
      obtain ⟨F,hF⟩ := H.rim (Fin.ofNat 9 u)
      change VoronoiAdjacent d (vs _) (vs _)
      rw [e]
      exact adjacent (inj.ne diff.1) F
        (by change A.rim.vertex (S.map (Fin.ofNat 9 u))∈F.val; rw [hF]; exact Finset.mem_insert_self ..)
        (by change A.rim.vertex (S.map (Fin.ofNat 9 u+1))∈F.val
            rw [hF,finRotate_apply]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    · have e : Fin.ofNat 9 t=Fin.ofNat 9 (u+2) := Fin.ext he
      have j : v t=v (u+2) := congrArg vs e
      obtain ⟨F,hF⟩ := front u off
      rw [j]
      exact adjacent (inj.ne (by simpa only [add,two] using diff.2)) F (by simp [hF]) (by simp [hF])
  have deep (t : Nat) (hit : DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Links.occupied (mask A h9 o) t=true) : VoronoiAdjacent d A.root.val (v t) := by
    simpa [DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Links.occupied,mask,SingleDeep.Links.neighbor_maskOf,v,flags,mem_neighbors] using hit
  have core (full : s.full=true) (u t : Nat) (pair : (u,t)∈pairs s) :
      ∃ F : VoronoiFace d,F.val={v u,v t,A.root.val} := by
    obtain ⟨uh,th,step⟩ := fit.2.1 full (u,t) pair
    obtain ⟨ne,y,l,r⟩ := deep t th
    exact Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face A.diagram.normalized hp
      (crossEdge step) ⟨ne.symm,y,r,l⟩ (deep u uh)
  refine ⟨⟨O,label,?_,?_⟩,?_⟩
  · intro i
    have h := i.isLt
    simp [label,lab,show 18+i.val≠45 by omega,Classification.AnnularRodRows.label,
      show 18+i.val<2*18 by omega,Fin.ofNat,Nat.mod_eq_of_lt h]
  · intro f hf
    simp only [DiskCovering.N28.Lower.B18.PortShape.faces,cut,Option.isSome_none,Bool.false_eq_true,ite_false,
      List.append_nil,List.mem_append] at hf
    rcases hf with (band|ear)|fan
    · have read : (fun i : Fin 9 => s.word.getD i.val 0)=(fun i => A.advance (S.map i)) := by
        funext i
        rw [wordEq,List.getD_eq_getElem?_getD]
        change ((List.ofFn fun j : Fin 9 => A.advance (S.map j))[i.val]?).getD 0 = _
        have hi : i.val < 9 := i.isLt
        rw [List.getElem?_ofFn,dite_eq_left hi]
        rfl
      have hb : f∈Classification.AnnularRodRows.faces 18 (fun i => A.advance (S.map i)) := by
        simpa only [bandFaces,cut,Option.isSome_none,Bool.false_eq_true,ite_false,read] using band
      obtain ⟨F,legs⟩ := Classification.AnnularRodRows.original A S O H hb
      refine ⟨F,?_⟩
      intro x hx
      obtain ⟨bl,bh,mem⟩ := legs x hx
      exact ⟨bl,by omega,by simpa [label,lab,show x≠45 by omega] using mem⟩
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ear
      obtain ⟨F,hF⟩ := front i (fit.1 i hi)
      refine ⟨F,?_⟩
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> exact ⟨(bound _).1,(bound _).2,by simp [shells,hF]⟩
    · cases full : s.full with
      | false => simp [full] at fan
      | true =>
        simp only [full,ite_true,List.mem_map] at fan
        obtain ⟨⟨u,t⟩,hm,rfl⟩ := fan
        obtain ⟨F,hF⟩ := core full u t hm
        refine ⟨F,?_⟩
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl
        · exact ⟨(bound _).1,(bound _).2,by simp [shells,hF]⟩
        · exact ⟨(bound _).1,(bound _).2,by simp [shells,hF]⟩
        · exact ⟨by decide,by simp [first,full],by simp [label,lab,hF]⟩
  · intro i
    have idx : Fin.ofNat 9 i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have index : shell i.val = 36+i.val := by simp only [shell,Nat.mod_eq_of_lt i.isLt]
    change label (36+i.val)=A.rim.vertex (S.map i)
    simpa only [index,v,idx,site,shellOrder_apply,S] using shells i.val

/-- Of the 159 original words that survive the base annular prices, 103
have no zero advance and the other 56 have one. This refines the earlier
geometric bound of two, in exactly the reading used in the port lookup. -/
private theorem residual_zeros : DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Census.residual.all (fun n=>
    decide ((List.ofFn (fun i : Fin 9=>Classification.WordKey.digit 9 n i.val)).count 0≤1))=true := by native_decide

private theorem one_zero (h18 : C.count=18) (ho : IsEmpty (OwnerFace d))
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (fan : ∀i,A.advance i≤3) :
    (DiskCovering.N28.Lower.B18.AdvanceWord.word A h9).count 0≤1 := by
  have Q:=(A.saturated (by omega)).1
  obtain ⟨rev,S,hm⟩:=DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Census.remaining A h18 h9 Q ho hn hu fan
  let e : Equiv.Perm (Fin 9):=S.map.trans (finCongr h9)
  let f := DiskCovering.N28.Lower.B18.AdvanceWord.val A h9
  have same : word A S=List.ofFn (f ∘ e) := by
    apply congrArg List.ofFn
    funext i
    exact congrArg A.advance (Fin.ext rfl)
  have perm := e.ofFn_comp_perm f
  have dg (i : Fin 9) : Classification.WordKey.digit 9 (appendDigits "" (word A S)) i.val=A.advance (S.map i) :=
    Classification.WordKey.of_digits (fun j : Fin 9=>A.advance (S.map j)) (fun j=>by have:=fan (S.map j); omega) i
  have bound:=of_decide_eq_true (List.all_eq_true.mp residual_zeros _ hm)
  simp only [dg] at bound
  change (word A S).count 0≤1 at bound
  rw [same,perm.count_eq] at bound
  exact bound

/-- Every original uncut nine-shell competitor surviving all the indexed
direct-Schur prices would have all nine sites in its deep link. -/
theorem forced_nine (h9 : A.rim.size=9) (h18 : C.count=18) (hd : (deepSites d).card=1)
    (ho : IsEmpty (OwnerFace d)) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (fan : ∀ i,A.advance i≤3) (triple : ∃ j,A.advance j=3) :
    (neighbors d A.root.val).card=9 := by
  have ⟨hlen,_,cycle,sum⟩ := DiskCovering.N28.Lower.B18.AdvanceWord.coarse A h18 h9 hu hn
  have sum' : (DiskCovering.N28.Lower.B18.AdvanceWord.word A h9).sum=18 := by
    rw [Fintype.card_eq_zero_iff.mpr ho,Nat.add_zero] at sum
    exact sum
  have small (i : Fin 9) : DiskCovering.N28.Lower.B18.AdvanceWord.val A h9 i ≤3 := fan _
  have dig (x : Nat) (hx : x∈DiskCovering.N28.Lower.B18.AdvanceWord.word A h9) : x∈DiskCovering.N28.Lower.Energy.Area.IndexedWords.digits := by
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp hx
    subst x
    have := small i
    simp [DiskCovering.N28.Lower.Energy.Area.IndexedWords.digits]
    omega
  obtain ⟨move,turn,b,hb,code⟩ := DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Links.bank_at_word (DiskCovering.N28.Lower.B18.AdvanceWord.word A h9) hlen sum' dig ((one_zero A h9 h18 ho hu hn fan).trans (by decide)) cycle
  have ht : move.turn<9 := hlen ▸ turn
  let S := shellOrder A h9 move
  let g (i : Fin 9) := A.advance (S.map i)
  have eq : move.word (DiskCovering.N28.Lower.B18.AdvanceWord.word A h9)=List.ofFn g :=
    by
      have h := DiskCovering.N28.Lower.B18.OrientedLink.same_word move ht (DiskCovering.N28.Lower.B18.AdvanceWord.val A h9)
      simpa only [DiskCovering.N28.Lower.B18.AdvanceWord.word,DiskCovering.N28.Lower.B18.AdvanceWord.val,g,S,shellOrder_apply] using h
  rw [eq] at code
  have size (i : Fin 9) : g i<208 := (fan _).trans_lt (by decide)
  have digit (i : Fin 9) : Classification.WordKey.digit 9 b.word i.val=g i :=
    code ▸ Classification.WordKey.of_digits g size i
  by_cases same : b.word=ascii "222222222"
  · have all (i : Fin 9) : g i=2 := by
      rw [←digit i,same]
      exact (by decide +kernel : ∀ j : Fin 9,Classification.WordKey.digit 9 (ascii "222222222") j.val=2) i
    obtain ⟨j,hj⟩:=triple
    have two : A.advance j=2 := by simpa only [g,S.map.apply_symm_apply] using all (S.map.symm j)
    omega
  have mask := SingleDeep.Links.mask_classification (DiskCovering.N28.Lower.B18.OrientedLink.mask A h9 move)
    (DiskCovering.N28.Lower.B18.OrientedLink.true_or_next A h9 hd hu hn move)
  rcases mask with adm|full
  · obtain ⟨key,hk,s,hs,hw,cut,fit⟩ :=
      DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Links.realized_pattern hb same (DiskCovering.N28.Lower.B18.OrientedLink.mask A h9 move) adm
    have read : s.word=word A S := by
      rw [hw]
      exact congrArg List.ofFn (funext digit)
    have Q := (A.saturated (by omega)).1
    obtain ⟨O,H⟩ := actual_faces A S h18 (by decide) Q ho
    obtain ⟨L,labels⟩ := chart A h9 move O H read cut fit hd hu hn hp
    have cost : DiskCovering.N28.Lower.B18.PortArea.Credit s (neighbors d A.root.val).card := by
      rw [←true_count A h9 hd move]
      exact fit.2.2
    exact (DiskCovering.N28.Lower.B18.ShellFilling.excluded A S L labels (clipped:=false) hk hs hn cost).elim
  · rw [←true_count A h9 hd move]
    change (Finset.univ.filter (fun i => neighbor (DiskCovering.N28.Lower.B18.OrientedLink.mask A h9 move) i=true)).card=9
    rw [Finset.filter_true_of_mem (fun i _ => full i),Finset.card_univ,Fintype.card_fin]

theorem excluded (h9 : A.rim.size=9) (h18 : C.count=18) (hd : (deepSites d).card=1)
    (ho : IsEmpty (OwnerFace d)) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (fan : ∀i,A.advance i≤3) (triple : ∃j,A.advance j=3) : False :=
  DiskCovering.N28.Lower.B18.DeepBudget.no_nine C hn h18 ho (Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩)
    (forced_nine A h9 h18 hd ho hu hn hp fan triple)

end
end DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Actual
