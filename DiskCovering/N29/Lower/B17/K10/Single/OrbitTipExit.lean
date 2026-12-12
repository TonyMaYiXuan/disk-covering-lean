module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitTipFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.TipStar
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (innerRows inside_count)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (EarOffset word)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.Classification.OriginalArea
open Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter Bridge.Classification.SeventeenBridgeCorner DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource B17Unit22.SwitchMatrix
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

private theorem mapped_map (v : Station→Fin 29) (z : Fin 29 ↪ Fin n) (f : PatchFace):
    (mapped v f).map z=mapped (z ∘ v) f:=by
  simp [mapped,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.verts,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.lift3]

private theorem counts (z : Fin 29 ↪ Fin n) (rown : ∀ i,z i∈positiveOwners d ↔ i.val<17)
    (g : Finset (Fin 29)) : ((g.map z)∩positiveOwners d).card=(g.filter (fun i=>i.val<17)).card := by
  have id : (g.filter (fun i=>i.val<17)).map z=(g.map z)∩positiveOwners d := by
    ext x
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_inter]
    constructor
    · rintro ⟨i,⟨mem,low⟩,rfl⟩
      exact ⟨⟨i,mem,rfl⟩,(rown i).2 low⟩
    · rintro ⟨⟨i,mem,rfl⟩,own⟩
      exact ⟨i,⟨mem,(rown i).1 own⟩,rfl⟩
  rw [←id,Finset.card_map]

private theorem no_pair (w : Central.Classification.SeventeenCentral.SourceRods.Word) (z : Fin 29 ↪ Fin n) (rown : ∀ i,z i∈positiveOwners d ↔ i.val<17)
    (faces : ∀ j : Fin 39,(Central.Classification.SeventeenCentral.SourceRods.row w j).map z∈D.labels.1)
    (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (one : (origins D hb).card=1)
    (i j : Fin 10) (l r' : Bool) (bank : paired w i j l r'=true) : False := by
  obtain ⟨both,apart⟩:=Bool.and_eq_true_iff.mp bank
  obtain ⟨li,ri⟩:=Bool.and_eq_true_iff.mp both
  let a:=rings w i l
  let b:=rings w j r'
  obtain ⟨ab,full⟩:=of_decide_eq_true apart
  obtain ⟨T,positive⟩:=D.incidences.recurs.original_orientation M
  let cost:=DiskCovering.N29.Lower.Classification.OriginalArea.area T d
  have separate (u v : Finset (Fin 29)) (neq : u≠v) : u.map z ≠ v.map z:=fun eq=>neq (Finset.map_injective z eq)
  have oneStar (u : Station→Fin 29) (ok : booked w u=true) :
      ((∑ f : PatchFace,cost ((mapped u f).map z))<5149/1000) ∧
      (mapped u 0).map z∈row D 2 ∧ ∀ f : PatchFace,f≠0 → (mapped u f).map z∈innerRows D := by
    obtain ⟨found,owners,left,right⟩:=of_decide_eq_true ok
    have actual (f : PatchFace) : (mapped u f).map z∈D.labels.1 := by obtain ⟨j,e⟩:=found f;rw [e];exact faces j
    have consumed:=five_original (z ∘ u) M cap T positive (by simpa only [←mapped_map] using actual)
      (by simpa only [←mapped_map] using separate _ _ left) (by simpa only [←mapped_map] using separate _ _ right)
    refine ⟨by simpa only [cost,←mapped_map] using consumed,Finset.mem_filter.mpr ⟨actual 0,?_⟩,?_⟩
    · have count : ((mapped u 0).filter (fun i=>i.val<17)).card=2 := owners 0
      exact (counts z rown (mapped u 0)).trans count
    · intro f non
      have count:=(counts z rown (mapped u f)).trans (owners f)
      rw [ite_eq_right non] at count
      by_cases c : f=1 ∨ f=3
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨actual _,by simpa [c] using count⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨actual _,by simpa [c] using count⟩)
  obtain ⟨smallA,exA,inA⟩:=oneStar a li
  obtain ⟨smallB,exB,inB⟩:=oneStar b ri
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ h=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le h
  have two:=(enumerate D hb P A short).1
  obtain ⟨E⟩:=K11.Classification.SeventeenEleven.Ear.Many.packet D hb two
  have listed:=all_faces D hb E two (outer_count D hb P A short)
  obtain ⟨u,um,hu⟩:=Finset.mem_image.mp (listed.symm ▸ exA)
  obtain ⟨v,vm,hv⟩:=Finset.mem_image.mp (listed.symm ▸ exB)
  have diff : u≠v:=fun eq=>separate _ _ ab (hu.symm.trans ((congrArg (K11.Classification.SeventeenEleven.Ear.Many.face E) eq).trans hv))
  have twoCost:=two_bare M A P hn coarse cap T positive one E {u,v}
    (Finset.insert_subset um (Finset.singleton_subset_iff.mpr vm)) (by simp [diff])
  simp [diff,hu,hv] at twoCost
  let take:=fun t : Fin 8=>mapped (if t.val<4 then a else b) ((1+t.val%4:Nat):PatchFace)
  let physical:=fun t : Fin 8=>(take t).map z
  have distinct : Function.Injective take:=by
    have card : (Finset.univ.image take).card=(Finset.univ : Finset (Fin 8)).card:=by simpa [intake,take] using full
    intro x y eq
    exact (Finset.card_image_iff.mp card) (Finset.mem_univ x) (Finset.mem_univ y) eq
  have unique : Function.Injective physical:=(Finset.map_injective z).comp distinct
  let H:=Finset.univ.image physical
  have hcard : H.card=8:=by simp [H,Finset.card_image_of_injective _ unique]
  have incl : H⊆innerRows D:=by
    intro f mem
    obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp mem
    have n0 : ∀ t : Fin 8, ((1+t.val%4:Nat):PatchFace)≠0:=by decide
    by_cases lt:t.val<4
    · simpa only [physical,take,ite_eq_left lt] using inA _ (n0 t)
    · simpa only [physical,take,ite_eq_right lt] using inB _ (n0 t)
  have left:=Finset.card_sdiff_add_card_eq_card incl
  have all:=inside_count A P hb hn short
  have count : (innerRows D\H).card=14:=by omega
  have real {f} (hit : f∈innerRows D) : f∈D.labels.1:=by
    rcases Finset.mem_union.mp hit with lo|hi
    · exact (Finset.mem_filter.mp lo).1
    · exact (Finset.mem_filter.mp hi).1
  have omitted:=Finset.sum_le_sum (s:=innerRows D\H) (fun f h=>absolute_cap T positive M cap (real (Finset.mem_sdiff.mp h).1))
  have assemble:=Finset.sum_sdiff (f:=cost) incl
  have charged : (∑ f∈H,cost f)=∑ t:Fin 8,cost (physical t):=Finset.sum_image unique.injOn
  rw [charged] at assemble
  simp only [Finset.sum_const,count,nsmul_eq_mul] at omitted
  change (285/10:ℝ)<(∑f∈innerRows D,cost f)+
    (cost ((mapped a 0).map z)+cost ((mapped b 0).map z)) at twoCost
  norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,physical,take] at assemble smallA smallB
  change (∑f∈innerRows D\H,cost f)≤_ at omitted
  linarith only [smallA,smallB,omitted,assemble,twoCost]

variable {cover : covers n d r}
theorem actual (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : EarOffset (origins D hb) C.frame C.cumulative) (ok : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words) (p : Central.Classification.SeventeenCentral.Catalog.Pose)
    (agrees : Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (i j : Fin 10) (l b : Bool) :
    paired (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p) i j l b=false:=by
  obtain ⟨z,rown,rows⟩:=labeled C M cap E ok p agrees
  apply Bool.eq_false_iff.mpr
  intro pass
  exact no_pair _ z rown rows M A P hn coarse cap (by rw [E.sole];simp) i j l b pass
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.TipStar
