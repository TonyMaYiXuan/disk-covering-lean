module

public import DiskCovering.N29.Lower.B17.K10.DeepRimPhysical
public import DiskCovering.N29.Lower.B17.K10.OuterFaces
public import DiskCovering.N29.Lower.B17.ThreeChord

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open Bridge.Classification.SeventeenBridgeCorner
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

theorem clipped_turns (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (M : CappedMinimum 29 n r d) :
    2*Real.pi≤∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),K11.Classification.SeventeenEleven.Ear.Many.advance D hb i := by
  let s:=origins D hb;let K:=K11.Classification.SeventeenEleven.Ear.Many.kept s
  let turn:=ownerTurn D hb
  have sub : s⊆K:=K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb
  have same : K.filter (·∈s)=s := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr sub)
  have restored:=Finset.sum_sdiff (f:=turn) (Finset.subset_univ (s.image tip))
  rw [Finset.sum_image K11.Classification.SeventeenEleven.Ear.Many.keys.1.injOn] at restored
  change 2*Real.pi≤∑ i∈K,(turn i+if i∈s then turn (tip i) else 0)
  rw [Finset.sum_add_distrib,←Finset.sum_filter,same]
  exact (border_turn D hb M).trans_eq restored.symm

/-- Strict lower bound on the same 22 central and single-owner faces for each
actual count of ordinary ears. All clipped SOO charges use their original triangles. -/
theorem lower_area (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=17) (hn : n=29)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (e : Fin 3) (ec : (origins D hb).card=e.val) :
    (target.get e:ℝ)<∑ f∈innerRows D,area T d f := by
  let s:=origins D hb;let K:=K11.Classification.SeventeenEleven.Ear.Many.kept s;let o:=ownerAt D hb
  let v:=fun i : Slot=>wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next s i))
  let a:=area T d
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have two:=(enumerate D hb P A short).1
  obtain ⟨E⟩:=K11.Classification.SeventeenEleven.Ear.Many.packet D hb two
  let f:=K11.Classification.SeventeenEleven.Ear.Many.face E
  have listed:=all_faces D hb E two (outer_count D hb P A short)
  have total : (∑ i∈K,a (f i))=∑ h∈row D 2,a h := by
    rw [←listed,Finset.sum_image (face_injective E)]
  have sub : s⊆K:=K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb
  have both:=K11.Classification.SeventeenEleven.Ear.Many.size s
  change K.card+s.card=17 at both
  have n0 : (K\s).card=17-2*e.val := by have c:=Finset.card_sdiff_add_card_eq_card sub;change s.card=e.val at ec;omega
  have which : ∑ i∈K,((if i∈s then jump.get e else ordinary.get e:ℚ):ℝ)=
      (17-2*(e.val:ℝ))*(ordinary.get e:ℝ)+(e.val:ℝ)*(jump.get e:ℝ) := by
    let cost:=fun i : Slot=>((if i∈s then jump.get e else ordinary.get e:ℚ):ℝ)
    have split:=Finset.sum_sdiff (f:=cost) sub
    have l : (∑ i∈K\s,cost i)=((K\s).card:ℝ)*(ordinary.get e:ℝ) := by
      calc
        _=∑ _i∈K\s,(ordinary.get e:ℝ) := Finset.sum_congr rfl (fun i h=>by simp [cost,(Finset.mem_sdiff.mp h).2])
        _=_ := by simp
    have r : (∑ i∈s,cost i)=(s.card:ℝ)*(jump.get e:ℝ) := by
      calc
        _=∑ _i∈s,(jump.get e:ℝ) := Finset.sum_congr rfl (fun i h=>by simp [cost,h])
        _=_ := by simp
    change s.card=e.val at ec
    have exactSize : 2*e.val≤17 := by omega
    rw [l,r,n0,ec,Nat.cast_sub exactSize,Nat.cast_mul] at split
    push_cast at split
    change (∑ i∈K,cost i)=_
    simpa only [Nat.cast_ofNat] using split.symm
  have paid : (∑ i∈K,((rate.get e:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i-v i+a (f i)))≤
      ∑ i∈K,((if i∈s then jump.get e else ordinary.get e:ℚ):ℝ) :=
    Finset.sum_le_sum (fun i mem=>(original_charge M coarse cap E T pos e ec i mem).le)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,total,which] at paid
  have bound:=graded_area D hb two T pos
  change (∑ i∈K,v i)=(∑ f∈row D 0,a f)+(∑ f∈row D 1,a f)+(∑ f∈row D 2,a f) at bound
  have dis : Disjoint (row D 0) (row D 1) := Finset.disjoint_left.mpr (fun f l r=>by
    have v:=(Finset.mem_filter.mp l).2;have w:=(Finset.mem_filter.mp r).2;omega)
  have price : 0<(rate.get e:ℝ) := by exact_mod_cast (margins e).1
  have weighted:=mul_le_mul_of_nonneg_left (clipped_turns D hb M) price.le
  have pi0 : (31415/10000:ℝ)<Real.pi := by linarith only [Real.pi_gt_d4]
  have pi:=mul_lt_mul_of_pos_left pi0 (by linarith only [price] : 0<2*(rate.get e:ℝ))
  have src : (target.get e:ℝ)<2*(rate.get e:ℝ)*(31415/10000)-(17-2*(e.val:ℝ))*(ordinary.get e:ℝ)-(e.val:ℝ)*(jump.get e:ℝ) := by
    have h := (Rat.cast_lt (K:=ℝ)).2 (margins e).2
    push_cast at h
    exact h
  rw [innerRows,Finset.sum_union dis]
  linarith only [paid,bound,weighted,pi,src]

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim
