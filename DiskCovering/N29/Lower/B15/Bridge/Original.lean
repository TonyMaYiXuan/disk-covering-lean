module

public import DiskCovering.N29.Lower.B15.Bridge.Domain

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped Classical

private theorem shellShell (tri : Bool) (m : Word) (i j : Shell) :
    edge tri m (sx i) (sx j)=ss tri i j := by simp [edge,sx,i.isLt,j.isLt]
private theorem shellDeep (tri : Bool) (m : Word) (i : Shell) (j : Deep) :
    edge tri m (sx i) (dx j)=bit (tag m i) j := by simp [edge,sx,dx,i.isLt,show ¬10+j.val<10 by omega]
private theorem deepShell (tri : Bool) (m : Word) (i : Deep) (j : Shell) :
    edge tri m (dx i) (sx j)=bit (tag m j) i := by simp [edge,sx,dx,j.isLt,show ¬10+i.val<10 by omega]
private theorem deepDeep (tri : Bool) (m : Word) (i j : Deep) :
    edge tri m (dx i) (dx j)=dd tri i j := by simp [edge,dx,show ¬10+i.val<10 by omega,show ¬10+j.val<10 by omega]

theorem thirdDeep : ∀ (tri : Bool) (i j : Deep),dd tri i j=true →
    number (fun k => dd tri i k && dd tri j k)=(if tri then 1 else 0) := by decide +kernel

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hk : P.size=10} {C : Core D Q}

noncomputable section
theorem Frame.all_counts_of_degrees (fr : Frame C P hk)
    (measured : ∀ j : Deep,number (edge (innerType C) fr.word (dx j))=6) :
    admissible (innerType C) fr.word=true ∧ full (innerType C) fr.word=true := by
  let t := innerType C
  let m := fr.word
  have length : m.length=10 := word_length _
  have roomExact (f : Mask→Bool) (a : Nat) (eq : number (fun i : Shell => f (tag m i))=a) : room m f a=true := by
    have cnt : (m.filter f).length=a := (count_mixed fr f).trans eq
    simp [room,length,cnt]
  have one (j : Deep) : room m (bit · j) (degree t j)=true := by
    have raw := measured j
    rw [split_count] at raw
    simp only [deepShell,deepDeep] at raw
    change number (fun i : Shell => bit (tag m i) j) + number (dd t j) = 6 at raw
    apply roomExact
    unfold degree
    rw [count_list];omega
  have two (i j : Deep) (ed : dd t i j=true) :
      room m (fun b => bit b i && bit b j) (if t then 1 else 2)=true := by
    have raw := fr.incidence_count (dx i) (dx j) (by rwa [deepDeep])
    rw [ite_eq_right (fr.deep_not_rim _ j),split_count] at raw
    simp only [deepShell,deepDeep] at raw
    rw [thirdDeep t i j ed] at raw
    apply roomExact
    change number (fun a : Shell => bit (tag m a) i && bit (tag m a) j) + (if t then 1 else 0) = 2 at raw
    cases tt : t
    · rw [tt] at raw; simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at raw
      exact raw
    · rw [tt] at raw; simp only [ite_true] at raw ⊢
      omega
  have sides (i j : Shell) (ed : ss t i j=true) :
      shared (tag m i) (tag m j)=needShell t i j := by
    have raw := fr.incidence_count (sx i) (sx j) (by rwa [shellShell])
    rw [split_count] at raw
    simp only [fr.shell_rim,shellShell,shellDeep] at raw
    change number (fun k : Shell => ss t i k && ss t j k) +
      number (fun k : Deep => bit (tag m i) k && bit (tag m j) k) = (if rimPair i j then 1 else 2) at raw
    simp only [shared,needShell,commonShell,count_list]
    omega
  have joins (i : Shell) (j : Deep) (ed : bit (tag m i) j=true) :
      ((List.finRange 10).filter fun k => ss t i k && bit (tag m k) j).length+
      ((List.finRange 3).filter fun k => dd t j k && bit (tag m i) k).length=2 := by
    have raw := fr.incidence_count (sx i) (dx j) (by rwa [shellDeep])
    rw [ite_eq_right (fr.deep_not_rim _ j),split_count] at raw
    simp only [shellShell,shellDeep,deepShell,deepDeep] at raw
    have turn : (fun k : Deep => bit (tag m i) k && dd t j k)=(fun k => dd t j k && bit (tag m i) k) :=
      funext (fun k => Bool.and_comm _ _)
    change number (fun k : Shell => ss t i k && bit (tag m k) j) +
      number (fun k : Deep => bit (tag m i) k && dd t j k) = 2 at raw
    simpa only [count_list,turn] using raw
  change admissible t m=true ∧ full t m=true
  simp only [admissible,full,List.all_eq_true,Bool.and_eq_true_iff]
  refine ⟨⟨⟨fun j _ => one j,fun i _ j _ => ?_⟩,fun i _ j _ => ?_⟩,fun i _ j _ => ?_⟩
  · cases e : dd t i j with
    | false => simp []
    | true => simpa [e] using two i j e
  · cases e : ss t i j with
    | false => simp []
    | true => simp [length,i.isLt,j.isLt,sides i j e]
  · cases e : bit (tag m i) j with
    | false => simp []
    | true => simp [joins i j e]

theorem Frame.all_counts (fr : Frame C P hk) (A : Autonomous d mark r D.labels Q) (outside : Outside D Q) :
    admissible (innerType C) fr.word=true ∧ full (innerType C) fr.word=true :=
  fr.all_counts_of_degrees (fr.degree_count A outside)

/-- The actual geometry determines the ten shell labels, the deep labels and
the complete set of fourteen faces in one of the four original port models. -/
theorem original (A : Autonomous d mark r D.labels Q) (outer : Outside D Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (shape : Profile D P 13 10 12 14 3) (C : Core D Q)
    (drawing : Drawing C P shape.2.1) :
    ∃ (fr : Frame C P shape.2.1) (p : Pose),Finset.univ.image (namedFace p fr.point)=onBlock D.labels.1 Q := by
  obtain ⟨fr⟩ := original_frame P shape.2.1 C drawing
  obtain ⟨h,last⟩ := fr.all_counts A outer
  obtain ⟨p,hit⟩ := route_full (D:=D) fr.named.1 (innerType C) fr.word fr.edges
    (fun x y z _ _ _ => fr.clique x y z) shape.2.2.2.1 (word_length _) h last
  exact ⟨fr,p,hit⟩

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
