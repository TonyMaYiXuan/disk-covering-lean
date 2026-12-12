module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
public import DiskCovering.N29.Lower.B17.K10.ShellCluster
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalOriginal
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartExit
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainCycleBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainCycleBlocks.Block001
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitShortWalk
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
meta import DiskCovering.N29.Lower.B17.K10.ShellCluster
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalOriginal
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartExit
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainCycleBlocks.Block000
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainCycleBlocks.Block001
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitShortWalk
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim onBlock positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped Classical Fin.NatCast

def shellTip (k : Fin 471) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) :=
  decide (({DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j-1),DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1)}:Finset (Fin 12))∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model k)

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem repeated_owner (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (zero : origins D hb=∅) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot)
    (off : width C.cumulative C.pose j=0) :
    DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose (j-1)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j := by
  let c:=cut C.cumulative C.pose
  have one : c (j.val+1)=c j.val := by simpa [c,off] using step C.cumulative C.pose j.val
  unfold DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner
  change indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.o (c ((j-1).val+1):Slot))=indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.o (c (j.val+1):Slot))
  rw [one]
  by_cases atZero : j=0
  · subst j
    have eq : ((0:Central.Classification.SeventeenCentral.Annular.ShellSlot)-1).val+1=10:=by decide
    rw [eq]
    have last : c 10=17 := (full_turn C.cumulative C.pose zero).2
    have first : c 0=0 := (full_turn C.cumulative C.pose zero).1
    change indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.o (c 10 : Slot))=indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.o (c 0 : Slot))
    rw [last,first]
    rfl
  · have previous : ∀ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,j≠0 → (j-1).val+1=j.val:=by decide
    rw [previous j atZero]

/-- A repeated provider immediately before and after a real ear would induce a four-clique. -/
theorem no_zero_tip (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (A : Autonomous d m r D.labels Q)
    (empty : origins D hb=∅) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) (off : width C.cumulative C.pose j=0) :
    shellTip C.key j=false := by
  let key:=C.key
  let v:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C
  let x:=v ∘ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex
  let o:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j
  have distinct : Function.Injective x := v.injective.comp (by decide : Function.Injective DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex)
  have sep : j-1≠j ∧ j-1≠j+1 ∧ j≠j+1 :=
    (by decide : ∀ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,j-1≠j ∧ j-1≠j+1 ∧ j≠j+1) j
  have own : o∈positiveOwners d := by
    unfold o DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner
    rw [owner_at_pose]
    exact (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have apart (i : Central.Classification.SeventeenCentral.Annular.ShellSlot) : x i≠o := by
    have mem : x i∈Q := C.labels.core_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    intro h
    exact Finset.disjoint_left.mp A.nonowners mem (h.symm ▸ own)
  apply Bool.eq_false_iff.mpr
  intro tip
  let T : Finset (Fin 12):={DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j-1),DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1)}
  have hT : T∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model key:=of_decide_eq_true tip
  have inCore : T.map v∈onBlock D.labels.1 Q :=
    Central.Classification.SeventeenCentral.Catalog.transport C.labels C.key C.pose C.agrees ▸ Finset.mem_image_of_mem _ hT
  have real : ({x (j-1),x j,x (j+1)}:Finset (Fin n))∈D.labels.1 := by
    simpa [T,x] using (Finset.mem_filter.mp inCore).1
  have right : ({x (j+1),x j,o}:Finset (Fin n))∈D.labels.1 := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.side_real C j
  have left : ({x j,x (j-1),o}:Finset (Fin n))∈D.labels.1 := by
    have sub : j-1+1=j:=sub_add_cancel j 1
    simpa only [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.side,verts,sub,repeated_owner C empty j off,x,Function.comp_apply,v,o] using DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.side_real C (j-1)
  obtain ⟨_,_,_,e,_,norm,_,faces,_⟩:=D.incidences.recurs 1 zero_lt_one
  have edge {i k : Fin n} {t : Finset (Fin n)} (row : t∈D.labels.1) (ne : i≠k) (a : i∈t) (b : k∈t) : VoronoiAdjacent e i k := by
    let f : VoronoiFace e:=⟨t,faces.symm ▸ row⟩
    exact ⟨ne,f.witness,f.witness_mem norm.normalized.no_three_collinear i a,f.witness_mem norm.normalized.no_three_collinear k b⟩
  exact Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent norm.normalized norm.privatePoints
    (edge real (distinct.ne sep.1) (by simp) (by simp))
    (edge real (distinct.ne sep.2.1) (by simp) (by simp))
    (edge left (apart (j-1)) (by simp) (by simp))
    (edge real (distinct.ne sep.2.2) (by simp) (by simp))
    (edge left (apart j) (by simp) (by simp))
    (edge right (apart (j+1)) (by simp) (by simp))

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Domain
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (four high no_four wire word)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open scoped Classical
abbrev Family:=Fin 5
def kind (k : Fin 471) : Family :=
  if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=4 then (if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.FourPorts.grade k then 2 else 0) else
  if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=5 then (if DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=5 then 1 else 3) else 4

def accepts (f : Family) (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) := decide
  (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=4 ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.recorded i=false ∧ winding i=false ∧
    ((f=1 ∨ f=2 ∨ f=3) → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.recorded i=false) ∧
    (f=3 → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.marks i%2=1) ∧ (f=4 → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.marks i/2≠0))

theorem families : ∀ k : Fin 471,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k≤8 →
    ((kind k=1 ∨ kind k=2 ∨ kind k=3) → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=5 ∨ (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=4 ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.FourPorts.grade k=true)) ∧
    (kind k=3 → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.shapeClass k=3) ∧ (kind k=4 → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.shapeClass k=4) :=by native_decide

def digitWord (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) := ∑ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,g j*8^j.val
def decoded (v : Nat) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) := v/8^j.val%8
def spun (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) (b : Bool) := fun j=>DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i (perm s b j)

private theorem range_lt (k : Nat) (f : Nat → Nat) (hf : ∀ j, j < k → f j < 8) :
    (∑ j ∈ Finset.range k, f j * 8 ^ j) < 8 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have h2 := hf k (Nat.lt_succ_self k)
    have hmul : f k * 8 ^ k ≤ 7 * 8 ^ k := Nat.mul_le_mul_right _ (by omega)
    omega

private theorem range_div_mod (k : Nat) (f : Nat → Nat) (hf : ∀ j, j < k → f j < 8)
    (i : Nat) (hi : i < k) : (∑ j ∈ Finset.range k, f j * 8 ^ j) / 8 ^ i % 8 = f i := by
  induction k with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 := range_lt k f (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    by_cases hik : i = k
    · subst hik
      rw [Nat.add_comm, mul_comm (f i), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h1, add_zero]
      exact Nat.mod_eq_of_lt (hf i (Nat.lt_succ_self i))
    · have hik' : i < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hik
      have hkpow : 8 ^ k = 8 ^ i * (8 * 8 ^ (k - i - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hkpow, ← mul_assoc, mul_comm (f k) (8 ^ i), mul_assoc (8 ^ i), Nat.add_comm,
        Nat.mul_add_div (by positivity), add_comm, ← mul_assoc, mul_comm (f k) 8, mul_assoc 8,
        Nat.add_mul_mod_self_left]
      exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) hik'

theorem decoded_original : ∀ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,∀ s b,decoded (digitWord (spun i s b))=spun i s b := by
  intro i s b
  funext j
  have hlt : ∀ m, m < 10 → (if hm : m < 10 then spun i s b ⟨m, hm⟩ else 0) < 8 := by
    intro m hm
    simp only [hm, ↓reduceDIte, spun, DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g, digit]
    exact Nat.mod_lt _ (by decide)
  have hsum : digitWord (spun i s b) =
      ∑ m ∈ Finset.range 10, (if hm : m < 10 then spun i s b ⟨m, hm⟩ else 0) * 8 ^ m := by
    rw [digitWord, ← Fin.sum_univ_eq_sum_range (fun m => (if hm : m < 10 then spun i s b ⟨m, hm⟩ else 0) * 8 ^ m) 10]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [m.isLt]
  rw [decoded, hsum, range_div_mod 10 _ hlt j.val j.isLt]
  simp [j.isLt]

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
theorem original (S : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover) (X : Live (actual S)) (M : CappedMinimum 29 n r d)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (cap : r≤(Root.cap:ℝ)) (z : (origins D hb).card=0) :
    accepts (kind (actual S).key) X.word=true := by
  have grades:=families (actual S).key X.upper
  have ns:=nonsparse_grade S X M hn full cap z
  apply decide_eq_true
  refine ⟨DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Early.word_four X,X.no_high,lost_word X,?_,?_,?_⟩
  · intro h
    rcases grades.1 h with five|⟨four,paid⟩
    · exact X.no_five five
    · exact X.no_four (four.le.trans (by decide)) paid
  · intro h
    have id:=grades.2.1 h
    rcases ns with small|five|six
    · omega
    · exact five.2
    · omega
  · intro h
    have id:=grades.2.2 h
    rcases ns with small|five|six
    · omega
    · omega
    · exact six.2

theorem true_width (S : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover) (X : Live (actual S)) :
    decoded (digitWord (spun X.word X.shift X.reverse))=width (actual S).cumulative (actual S).pose :=
  (decoded_original X.word X.shift X.reverse).trans (funext X.chart).symm

def rootPose : Central.Classification.SeventeenCentral.Catalog.Pose:=(0,false,false)
theorem unit_pose : (∀ k : Fin 471,rootPose∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.group k) ∧
    ∀ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act rootPose j=j :=by native_decide
theorem restrictions (S : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover) (X : Live (actual S)) (M : CappedMinimum 29 n r d)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (cap : r≤(Root.cap:ℝ)) (z : (origins D hb).card=0) :
    Restrictions (wire (actual S).key (width (actual S).cumulative (actual S).pose)) := by
  have eq : atChart X.word X.shift X.reverse rootPose=width (actual S).cumulative (actual S).pose := by
    funext j
    simp only [atChart,unit_pose.2]
    exact (X.chart j).symm
  rw [←eq]
  exact original_chart S X M hn full cap z rootPose (unit_pose.1 _)
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Domain

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric.DomainCycles
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (check)
open B17Unit22.VariableRadius
def tariff : List B17Unit22.VariableRadius.Ledger.Tariff:=[
⟨0,0,4,146206/1000000⟩,
⟨0,0,6,231571/1000000⟩,
⟨0,0,8,346989/1000000⟩,
⟨0,1,1,35577/1000000⟩,
⟨0,1,3,115634/1000000⟩,
⟨0,1,5,211029/1000000⟩,
⟨0,1,7,336131/1000000⟩,
⟨0,2,2,73104/1000000⟩,
⟨0,2,4,172060/1000000⟩,
⟨0,2,6,317641/1000000⟩,
⟨0,3,3,115786/1000000⟩,
⟨0,3,5,277743/1000000⟩,
⟨0,4,4,173495/1000000⟩,
⟨1,0,5,211029/1000000⟩,
⟨1,0,7,336131/1000000⟩,
⟨1,1,2,91928/1000000⟩,
⟨1,1,4,192902/1000000⟩,
⟨1,1,6,326074/1000000⟩,
⟨1,2,1,45965/1000000⟩,
⟨1,2,3,158007/1000000⟩,
⟨1,2,5,308768/1000000⟩,
⟨1,3,4,270864/1000000⟩,
⟨2,0,4,172060/1000000⟩,
⟨2,0,6,317641/1000000⟩,
⟨2,1,3,158007/1000000⟩,
⟨2,1,5,308768/1000000⟩,
⟨2,2,2,130369/1000000⟩,
⟨2,2,4,293274/1000000⟩,
⟨2,3,3,258597/1000000⟩,
⟨2,4,2,146638/1000000⟩,
⟨3,0,5,277743/1000000⟩,
⟨3,1,4,270864/1000000⟩,
⟨3,2,3,258597/1000000⟩,
⟨3,3,2,230167/1000000⟩,
⟨3,4,1,115084/1000000⟩,
⟨4,2,2,146638/1000000⟩]
theorem tariff_ok : tariff.all B17Unit22.VariableRadius.Ledger.good=true:=by native_decide
def paidCycles : Array Recipe := (FinalDomainCycleBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Metric.DomainCycles.Block000.datas ++ FinalDomainCycleBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Metric.DomainCycles.Block001.datas).flatMap recipes |>.toArray
def verified (w : Central.Classification.SeventeenCentral.SourceRods.Word) (i : Nat) := (paidCycles[i]?).any (fun r => check w tariff r)
theorem cannot {w : Central.Classification.SeventeenCentral.SourceRods.Word} (M : Realization w) (i : Nat) : verified w i = false := by
  cases found : paidCycles[i]? with
  | none => simp [verified, found]
  | some R =>
    cases ok : check w tariff R with
    | false => simp [verified, found, ok]
    | true => exact (excluded M tariff tariff_ok R ok).elim
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric.DomainCycles

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Domain
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (sound wire word)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open scoped Classical Fin.NatCast

def tip (k : Fin 471) (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) :=
  (List.finRange 10).any (fun j=>decide (g j=0) && shellTip k j)

def inBox (w : Central.Classification.SeventeenCentral.SourceRods.Word) (a : Nat) :=
  match rectangle (firstPages.length+a/100) (a%100) with
  | none=>false
  | some B=>decide (w.shape=B.key) && DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.contains B.box w.cuts.toList

def poseOf (a : Nat) : Central.Classification.SeventeenCentral.Catalog.Pose := (↑(a/4),decide (a/2%2=1),decide (a%2=1))

def boxAt (k : Fin 471) (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) (a : Nat) :=
  let h:=poseOf (a%40)
  decide (h∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.group k) && inBox (wire k (fun j=>g (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act h j))) (a/40)

def billed (k : Fin 471) (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) (tag : Nat) :=
  let w:=wire k g
  if tag≥20000000 then Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.test w (tag-20000000) else if tag=1 then DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.named w else if tag=2 then tip k g else
  if tag≥10000 then boxAt k g (tag-10000) else if tag≥3 then Metric.DomainCycles.verified w (tag-3) else false

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem reject (S : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover) (X : Live (actual S)) (M : CappedMinimum 29 n r d)
    (A : Autonomous d m r D.labels Q) (hn : n=29) (full : Q=Finset.univ\positiveOwners d)
    (cap : r≤(Root.cap:ℝ)) (zero : (origins D hb).card=0) (tag : Nat) :
    billed (actual S).key (width (actual S).cumulative (actual S).pose) tag=false := by
  let C:=actual S
  let g:=width C.cumulative C.pose
  let w:=wire C.key g
  have R : Restrictions w := restrictions S X M hn full cap zero
  have noTip : tip C.key g=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨j,_,both⟩:=List.any_eq_true.mp h
    obtain ⟨absent,atTip⟩:=Bool.and_eq_true_iff.mp both
    exact Bool.false_ne_true ((no_zero_tip C A (Finset.card_eq_zero.mp zero) j
      (of_decide_eq_true absent)).symm.trans atTip)
  have noBox (a : Nat) : boxAt C.key g a=false := by
    apply Bool.eq_false_iff.mpr
    intro pass
    let h:=poseOf (a%40)
    change (decide (h∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.group C.key) &&
      inBox (wire C.key (fun j=>g (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act h j))) (a/40))=true at pass
    obtain ⟨member,paid⟩:=Bool.and_eq_true_iff.mp pass
    have H:=original_chart S X M hn full cap zero h (of_decide_eq_true member)
    have chord : (fun j=>g (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act h j))=atChart X.word X.shift X.reverse h:=by
      funext j
      exact X.chart _
    rw [chord] at paid
    let addr:=a/40
    change inBox (wire C.key (atChart X.word X.shift X.reverse h)) addr=true at paid
    unfold inBox at paid
    cases found:rectangle (firstPages.length+addr/100) (addr%100) with
    | none=>simp [found] at paid
    | some B=>
      simp only [found] at paid
      obtain ⟨shape,inside⟩:=Bool.and_eq_true_iff.mp paid
      exact H.rectangles _ _ B found (of_decide_eq_true shape) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.window_of_hit _ _ inside)
  obtain ⟨G⟩:=R.radialModel
  change billed C.key g tag=false
  unfold billed
  split
  · apply Bool.eq_false_iff.mpr
    intro ready
    have h:=Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.sound (tag-20000000) ready
    exact Bool.false_ne_true (R.named.symm.trans h)
  split
  · exact R.named
  split
  · exact noTip
  split
  · exact noBox _
  split
  · exact Metric.DomainCycles.cannot G _
  · rfl

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Domain

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Domain
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (inner)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (checked word)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource

def array (p : DiskCovering.Exact.Certificate.CompactStream.Payload) : Array Nat :=
  (DiskCovering.Exact.Certificate.CompactStream.parse p
    (DiskCovering.Exact.Certificate.CompactStream.readArray DiskCovering.Exact.Certificate.CompactStream.readNat)).getD #[]

def locate (arr : Array Nat) (v : Nat) : Nat→Nat→Nat→Nat
  | 0,l,_=>l
  | fuel+1,l,h=>
    if l≥h then l else
    let m:=(l+h)/2
    if arr.getD m 0<v then locate arr v fuel (m+1) h else locate arr v fuel l m

def index (arr : Array Nat) (v : Nat) :=locate arr v 16 0 arr.size
def present (arr : Array Nat) (v : Nat) :=decide (arr[index arr v]?=some v)
def atRow (k : Fin 471) (word tag : Nat) := if tag=0 then true else billed k (decoded word) tag

def check (k : Fin 471) (words fees : Array Nat) :=
  decide (words.size=fees.size) && (List.range words.size).all (fun j=>atRow k (words.getD j 0) (fees.getD j 0))

theorem scheduled {k : Fin 471} {words fees : Array Nat} (ok : check k words fees=true) {v : Nat}
    (mem : present words v=true) : atRow k v (fees.getD (index words v) 0)=true := by
  have eq : words[index words v]?=some v:=of_decide_eq_true mem
  have j : index words v<words.size := by
    by_contra! bad
    simp only [Array.getElem?_eq_none (by omega : words.size ≤ index words v),reduceCtorEq] at eq
  have inner:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ (List.mem_range.mpr j)
  have val : words.getD (index words v) 0=v:=by
    simp only [Array.getD_eq_getD_getElem?,eq,Option.getD_some]
  simpa [val] using inner

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem remaining (S : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover) (X : Live (actual S)) (M : CappedMinimum 29 n r d)
    (A : Autonomous d m r D.labels Q) (hn : n=29) (full : Q=Finset.univ\positiveOwners d)
    (cap : r≤(Root.cap:ℝ)) (zero : (origins D hb).card=0) (k : Fin 471) (words fees : Array Nat)
    (shape : k=(actual S).key) (good : check k words fees=true)
    (mem : present words (digitWord (spun X.word X.shift X.reverse))=true) :
    fees.getD (index words (digitWord (spun X.word X.shift X.reverse))) 0=0 := by
  let v:=digitWord (spun X.word X.shift X.reverse)
  let c:=fees.getD (index words v) 0
  have checked : atRow k v c=true:=scheduled good mem
  by_contra missing
  change c≠0 at missing
  change (if c=0 then true else billed k (decoded v) c)=true at checked
  rw [ite_eq_right missing,shape,true_width S X,reject S X M A hn full cap zero c] at checked
  contradiction

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Domain

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Domain

def source0 : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨4571, r"3jtF=HvuEt2k,_g2J#2~27(5V2jT~g2-e]d1(FW%1=r_k2IL5gF!BbTfCIpQ=DBbC;kR#lga=1tpeXb&f(ZNtfH-mYgg1geD3SvBKJqY,F=Ol_4vshEDUc^Hk?_$nf,&$fFZ2VyIDjXVf&+k%H-=9z@.(SL2nPfM784K+Lsmo?baEhe[5mEGB1IMe!~ooY7+1&~0WWj?=-EERFa&;LU[G&6Kab-zL4O1SIN%8aasbmNH?cxq6~,_Y3jM(Xf#tXoHXw,[6c!Eu4FDgr7.dDxK0o6*0Tcv~N1#IBlu#m[]GskYX(zZuP8t!za1LHkl(QDyuN0mK901Va$N&VWu0zNp?$q_W4vc?+KI6Xx,~:H@*a#R6(cA#m0Kotq@sj;a3GoOKZ~6/C5Eu;e=%ZWi95(Ps#^-^bHhu~j5dd2J@,[)Y1C#+iuz;&j;H/Hqac;N68X;1ZaM*#4=.-Z9jQy&Y3*LAmIM=J22aJn^fC68*Bme#^mxj-*24C(+5Fl9qgJsJ^,DCvNq6!uOLn9C26i4;2L0lJnZgLQS#AU!0VcdHF2@6~&a-yYUfSmvaIAg]hacP3ZFa;V@hc6A~pcMc).d5y)DFHcXzuUu9Qsoe[G97:ef,nwT]SPeU@ILbmgPfuZ55s~n!X?(R0y)Z?SD$(U1!TbjQ*Z$p&-SvM2b3%DBTD%21At%v@(E~VfMVWT2lBFV;a/2OU:T8zzZy9Nhk?K;L*X9q0h01a55Ugg004Zvl70ss9RL8AkC*;zxC5]t]6r6.%TPi@Bl7UnOc~3+JV0Rs:^lh71bY9y3-@z9J@C0JNbm-^0a&A8fN-.P5ID;oIUNo220^LQwC08oIiZUmzij[p4CMhE0+0kg/LjmS]I;Q70zubqa.3f,ZHMgvU&BT;d?+*U54.5Dh21hAJOTb2B1g?m0FL+o5J-Qc0,M]2rfx;OD(~n4AQtEa!6O6]F78PS.AK0v2%vXB0QN9EBYre/.&b#H$L(kU[FUz+j_0?t[$#7wUmuPsC-=-AY5xFc,Nzy!2n;0_cK~YO?Z*H7axolX2moVWh.,R65wml?z,I1ImD~e1:Ht;kO~N3Lz5wC;hYbOA7$nCi,-V$RO8y#u./EGdwg3=SpqfA)WnXdtgS,GBCk+4q&G^)m6l*K-gyxZO2nzT9AKZZi,ckTbA,#730FVXTvgMlMOaLs!8Uc87]($h@5Xc3t0MS$cfXpIo8Jjq2Ud,h%7[K%NBB.e@0SWlPi&O#Q,d,BnTZZ6%ND#pS07A)70u]i1ARs&s2jEV05&-1S0wZ6,KPUn8.77O3iNGi;Rv,X0KYXMSoYAfYf+yfHBX/+g!+&U[Kzv)v0uTeX[5Zuje~^v&!2oAB2mR/M4JG6xh4J7I-;=t@Kas;8HU9u@0r)^Ml_SdV2jRH4xU?#QHQ=o@hy_t7f8:w$UH:D;Lf2(_G:lsK34Z(=J=URtNE;U)8UZ+S.HcNl@1(%IKtE?:qmW1Y5DvSzjaAYJytW*0OJw1?7BU7812Uw*bRa)s#sshcKurh@X.&wQvCG4Fi2_;38iFSQ7yv2^R0gF4KA*Aq.[5bH!%GAJUQmEtng^,e+8[BjPs$!&j6a5e7Oa7[Ef8mjhFKVX196*=Vd4)FpC^zgZY:~w3gZtB1x4HrJwx)40JR7Xhzdr8iXZm!R?#y,pg,yz4SR.Basa#u+Y~il3#bF)74Xpqlp(-8fNI1A6($5R,-w!5KzVo%aDeYeL0akn9$5kifA,J.i(:+=Ist[UkX6wFyfnl1/#K&XLF0fY2zUjiASH0p-o/4sLTpkW9Ml(j+F,dF5KaRhjmp5+9tv?])etDliF#sTIfMja2j%4-D7%(=1GEa@06-Df1L!*(SVQ8:gaM=ihYcVDRPsM5GxnLi&JzTLS3n3SaRRg-IjsUj-;WXYEDw$V/Z,k^)uE(*C5I=R021,RjtF!=04+iT*yazBVi2Q/geU8OkL41E!?Igpal[_YG)/a^:!g4u1TcU%fIb_n9R$2kxg0;sO3)eY+z1?&5F,1AafgwB9$A455U3nDusW)M4k]u5%W?3A4bcJ_$M/#bFbNF]v4g(=?OpqV0lh$r1@D4M%t]@of7)*&KnX8Ei$)PSZ=[bs2^z%2K2iqaC/EY!.cs+35[b7E@dkK[+.*r41Sktu761Y/kOM%1R_h3t+.Sr?2$kgta6j8O=Cg^oE;=t~hGX9e4N^,SCj7iKV89fML-FZAfFkSoh,MH5[-i_&Kb13p48)/C5a.uw4][VKIs]0,PNTTvU(5SMq7!~Y.:9Fu0t.deR/=,;0%_GI1l&Li7]U^~2tA4zlqhUCD(4N;Zej[@5E+Fz1qlFQu5ZI.5a)ykBb7jUI.#&cmM!H00UN;*Xk!,OKu=IsmTAlToS/j#58:sAPUH5).CH#7xFC3J$[n4s&I5pJ?6(ykJ?PTCx*%$Ri9g-u]BiaKzVtyKUWeEWK:uJ!M32?d2X)]9]y&HSAPhhT54i(*zybpBJVTBL794=#rv0EJa3qWuKctT,h(T3w5/4#o2IpW93XEESjAGte%1.7q:weP3IEdm3jm203G/cvg3Hd,TKHu~*:[46X=&^@U@6#9(h($sS(21_160AYC2q3$KNYTJUM1979s&e6I9,.IPR0E=V1IrdU#)u2.2*=%Of+KN3hyZ_4ME2)E0pLN1j0wiT*-g@khKg&z&_Q40*o*b:NP,D0/w1fmtvCpUQ21)101j7v!6IM_fDCr4Ko$dsp:q!;Qc&&yzW^Svcwfp1$wT^@ye1EUzo0w?sGwGh+9^@G72J^P5aR%?[GMn+i%L2INB+;Q0;_N$$?s45-;xC6$]D%i8AV(V1TyYWemM9Lx^#qJ.p35,X26jIP5T9Uv,XGrw*e29L4e5=muLt_mOt8oz+t=KAY+z58QXxMDzz8l0u=&?BM4*02t2SL0m:Tk0dklKpcD2XG)Nxd-CSF16_k[*2zCSTkO&4s1E&C;7]P7?jRjx~.:d!jT!6wnFW:SkPFZ-gcoPAO)*#nz7$!i*nD#=5Y%POg!U6DvATfdoK%]wQcy8y8C&foV1#W,P*$Hf5!9=_Yl(2*ZA1l5@bfyGA2nNOh0o)J~9:yn-5Fmp9cxVXSdk[@Xi3@4ohcpltd+vvy#CO4bp_/RjLqi1vB;#JB@zVQV.*)+?t@%/^MA=Om8yEptfJI-+5:O/(Xr/^KI#eRDf+8A$JB.k=$BqXealns)k%yWI@J]]gp#Vt35Kn]vXon2^gcB0KpF#oy(GY^KBqV^;CbXcK7E^0n4uDS=s6Y;Bfg%tXxciYD3;Kvx6yApf6g?+=DJX?a&ClZbD~3~[9LL5Gmw?3/.H67[jNCFlxCBW1L#^$LJ(Qiu?AH_[ItD~x4:@XdT$z#hxh4bwK3;PJue]&_kqZ!ai)aU79#t+[@KHlwRzU#!7zE,=,k^_?V:swyU.U]Uugf^hhLN_se*_$#/!jGgUWNQ@:?I.neSsrG;2nKRUK%@IUPutm1P@MD+*&b!hKM2=mlOmO=[A5PhbT-)$N?9^dPjk2&KdbYYDXS%Eof&JT9dS7+lGh%mvGlKSVauNK!yorVhpNu=!bSLP68uBhTMeN0zhA_%57,~9#F~4zxLdB4W.MXMHlJ=5aG9U0iYnpZY_OT0D@v-Bb+oN2#mj/JCxo:4_kDKB0)GPAbGvO]/^XaP~is;Cwqp#8=#-h0ENaTchnF:)M76bLmw!GF&zSKg%mI=KvEPYsuPfeBts1x-Z!fktfBFPLI,1fFao#wYQR7;uj0_ITKYg3AZIEP4WklN5XqqdoQDAA-RSgD5CVh)35XeD4h76]l9Gtgii/MG!wbuXJO[Z995$Pzs.UFq9YO]bdH8X2ZW_*DP:+c13T8(DfRrH*M.hTVmQXTu0DAI/1N/Mzyb$eq2n$]EUFPu^fbf23aTQs!AWARHu$DD:5[e=7t]S3i[&$qvt4r[7gl!/PMviea,T.j:15*x/H,.xqDCL4x.BDDc6Pf=O5(Q2Q2vCYd?C+D](11,MG2yK84RFNZuc#DG2_VGXA,kp_+pIx8yg/)QKrICF7A?Zk=W:uOo0fBxgalzxLy~ZYAz%#1Ef5owxn~6qzbg:~fhP/cy?F9WQZd)Hsv2ql%Zo&O2]DD-$b$z&Czt]7xo8gIhYbpb1W*SMS&5CPA#DIQb~ylS5fBE#Sm#VYA)z1wrziyU1*Z6EZc.d_LRNxpT)?cVNK6s~=Qsbi$Kj^Jv??f+D:=1hT%#DYmllZCJIj?R0:y4vI#.I;n3Ny[z&H.3:@94(Ct.+P0CpJx]5~XM.$M*&yL-jX5zQcQ)#QQW!Un@&1@aZFBZKr-q(9sK0ul7z[4Oq4-iX:]fNn(P=X,J$v/B!N&#UF(E06-qKH$d;wMu60rw!r1qm!?W5n.cm1tU=V-h?$%k_%7Qjz28K2T=;3AYg,:KrcWJvJ.ko98i#n&-lF_fgl^f[%gb-(7bzZCir6N&-Sb]j8p?wI3A?iVR--W01#dj&,dhX.d3&;9vVIZ8=28aD*iec0boGl,W#RH?GBW:9~glWU$*iAKLiB*:-NJ^IA)S104PB+Z$NXwl84FIaU&;3d0oem1AKsypAp0oFaagx5XKeD^KcJ84hQjU=KDbDK$IiXLQwmD(1J*)g?yw.o,qFYN2kOwMdT46OGW_QLV%ql(16Q.*sb#L2*exkNpjvGFn_C_oq!/;zysn3Tu_Tq/nsa1N)Q7@vJSPp9!4A%=FUO(!MQsRHed/X]8T)/u+DqsZ@);5he1[S+~]&NK.0)Ls:XM2aD3./5IKmX.OtUdQ4D)pea*-zW(*GkNBcock(Zc+sjLCN/aCrY5_~Ip6#b$MH.X5E-EaMC2zYE?BacBj:4P^K5pbLkKWGNMVgSL3g-/x!m=eZ7-h=6S+5jN0,+U09]0..45J:xvfja?:$U6=o-[e;~Lk^3b9_8f&yq^&s-D6tc]0IVmz5*n14+8+gw~RpU9R/v0]5EfY=B$eF0APr!2w]c*t)e&&3/_3AUU9_C-Fpd9++BW@?%:8:A_[7lJO-?AJm6udm[W1J$d_:;/mFRvzmu:X0A_Q%J@q7/m1Y1ClOx5)#M76Ce=K6wn_Qb$Ac)lEe&f@OUt#Vj+r7k*06P)L0FWOe,F!5d9L:r-KmUOlJMn0Y4v-w;P+oW76uEQo.Oq@~Tk,(#0Fj*;NMLI3P(cs~03;,3!NQD=h9I*D-]o?Z&Inz30x)k~i?v3IF~k8UcMTZ7Uj/2]Sulw,5JOjnfovtQZUqS8l7@$Z0/CeU1c_=.2m/-[j45Nk)B9i?vx3uMm[U1Th_&fV5pV&LxM0NSM=Hf8Krk,km~=BxJ?+vH07t,aB=2oI/W)OoIyeNcqD2S*9H7Y7.X^ub1P/qp2pn5F#GQcrJ90OZ5JL*((j)vdBn1,xB:QqkyfjtEEa9?p-DjxQG#$x%N*5:qir17PVP~ia*kK51*Mf$J[OxGqd-?Do1TsDVi+?nZ1?:ANJYN9/hy^b!9xV@Ay*lm=UO?Cmjp#$1#72-WSG_,Gz.8u!b~/Z3hK86^).Owuz6GUz=Bkn,5y&C1/K/2h1:F&FzzzI_.uD6jK@!0-+5$C9ElGEOdHF&:;_oM~b590~^M4H%E2jkkCN1S4@3Tw:aDuJNyObgaVBhTo)B_G2o-l+NWJ?hOK$$Rrkb(t(xc^0b7q;(7AAs^k!5_^=fJ9KFZB03*NKOvbr;3G6gyjJPO,,bD/VV&&3bYt9h/K,D1e:xeAipmS4I;RoLO;e!4nT?^DI8*:HQbUiBLE-s=kPk,0TtjxSXuQrhlYq89aDRL(8eA_LySLt2K[U=9C!n$2(J)!afW?#D)R3EBYr5]rR0GG:)/W,UK#/_!2F?9AU*=h:$*nx.sX5,2XO;2x8pkkfY1o-@5AEaxFc[~,i9#$p@8!xi5Pdh=,!^Z$O8=Fv-,%YIQ=^S[~#PAf$kCs0De9QegPTy27cfV@v65Tfglf[KZpW,2Dt,%"⟩
attribute [irreducible] source0
def words0 := array source0

def source1 : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨3191, r"3jtF=ECCqz2k,_g2aX1i2mS@v1=s2-KmG?e1(H92F!C?h1)wkVfPxP21AveNDS[&%2#hg+Fpvn~gaiNZ1HbYwzk&^@l0WbR=&$x18~B1g4e~eg;gO_j0:Feo2A)2UxRfZ82nPfL784K+Lq.d!b#fqfKaRs!7;LnZ].h8lE5g3#ATIzo2-vFG/mGHz0;7-iEh7Jp3-ySh0mkBh07Me_]lOm%j[.ES5.:X=?nxW21c49~1r8hy0*(1V8.0Flx/6)f1$n:=-DyovmPg!o0^DEBmvPP+f5wmq0S=2;f/K=Wz-Y$n3xK3IfC~0N.#fjM,~qP]Fa+hkZzzZD5yN;LMF7qkjyHsWd(Q/U]u&=a=t?/ofC*p!^8hUJ-sg-Fw+,cT04j(B1VCEE0VRL%k?t*;N*;_ReC^DfB##XMkPpBv8ZPJuoVc@/=^Xg_4g-5l2Z$v/+rwcgaMI3S0N[.&;OI4nL/27qMjwX+m.lQ-./&7$7dSu@frj7!1$/SDJ[fBsmi[csdf_M27q:%LK@B~q04$f3-C:c&1B#dB087@D^KqNJ.H[vU+JX[]FAX:WXa@83=NoHY:-D%u1g;M(Abr./K(6I%4m-d12TLf#8XzZLf=txMCiD)4zYQ4W5OIJ7-z(K,Zd]X/cyos3f5~0_5y*TyAHey%5hLdOA+LM=V,dyx+:Sgn4PZbEHKJ^+]tyeq]bWQ2j#y86?3:IX4,GVd@[okD3,_T7@PSr!/:rnK.YKtPBaQ%Gem;+2!^;#b5J:z%2*8Bk=BkHn73cl:zyq%&z#QgJkX]HCIC2yGAVC]AfD%]tArT/L?0-.D1]fn2]($h(5U~fU9kit&4LsqhKn=OXIza/&5C&U.BoBs!**@=7G(fHpo(LCJLySL$a84UJ2ZNL~1=ZV0hyY-$&-x)2i+([x5JK.(l*5vs5MTI=AAkn%0Ab-viSOYFKW[^61N!3v2mR/OfhGMSbGccBA[l6m1TY@pFfh8*2AdX![#/t$!oTuY#iU%om-J%(KP%*b&6of#a1HVq:*Il[kU,)-D+q)h0W6WBa06K(2O^Vp/MaXZ#:xT!bC,sIU=8MThs(o62m(rg7;c6%9xde]K:B(RfKAFc[9m0Z4&?[z=d3HS55/Mga#G79H~=1KQ9&R.zi9(x9,IIKQUSPtNCzR#wOhUH5q_=:0fRre60;!KyaX!(9jwAy=E.[qo(7J%h(P=2&.Pj-]R%7gJV*$&j*vl8!Uz-VJO@vmq5z+w5*w7oZ,fCLP0I=~nt-.n$P]720dNtSsNtam1bDzwh%]vm]ShF+yr/_UK@~2d.)Nv$iOy~.-sJ1g2%JG/::vjq%Q$F&jB;Y+1XC9Bh#pgv37]H,Mu=_2h4H[-97rDp-Ddy4u-dEk9tZ$.0tI+Q1^bSD=JH:qzj5R@]?P@SU!e]#,:&dTj)Go5+:RiRw*!F)j4gy8%m[~gz~R91-V!yyF?mjo+yX0LJT(3I8_Ymn;m+lyfd%V?$V?HZ.:(LgA*Uz-0b4x)fYtvCNdSK0/kT&rOO42000Ofg!UmEi.AH$?(gA#T$oqxOz_tXA8h^4K&^fZIfLV?MKn=?GK2ij=&%k#g%t]_@0WBH$5.cU9;l]hY]ery!]l?;-Xaqq3^3Y(kA&eWVhBCuYavKhg0S[cC0Ky.85x5$]0IXtP8W0#k7JyKI-k2AL4X6R~IYgYI%MCd_u_M$E34Z@pQ~_;)fbq[j&jf$ok=iD.Ks*5m76I_6059KyemEQfC.T,N8gB$]BtYP.kOcJs#C],Xx:bNHg1@.j?SJKoKmpkS]iaY/$m&mLnL3.DBxwK=bH4*X1WrJxcp?89NE]%MPy/ZSOmWM=iYu[J9Y@7A#t3D;O&lZkr$hyT=?molz#o(ZzwQWuW#.79;!*8VLjYL/9^QpD2OYyf+-0Sm]#Fow@&/_T!5pFe0Pr_+-XI21=Pfo1JV/Ol/?h#P6ahuUEc=TrI0Jt[,az8s/8!xzNx;ubzWfljm,^UG0^B4pX95&CFhW3yt-#=gsQ[%)p+6&?K!8H2-sKap0BOXz5+.r;pqv,&5P^*NMj28NH2]LN1R]nH*bVNyvT)J:9KWPjZg:+3Gfp7gam)Kyg%w6l6L$ek&=]knRrWR0fG&JCJ8/Nn)yl-&x-Ov.Xc7(r&-(/zX!G(CcMyipFfolha,6@El%T=@#0HguKtBKs.%$9P=RhOV7[]ja.lt2n!d?0#K@dtb1.;RKxoGHO5aktU9ylNEhPXZpj68FfTgT,zz7P(/fe],PNRWQe2na6lL2s-E^BuVV8/N=6KOl7-tN%iv6#-_ycOP-i0W.(,]vdI2UvWdL]xYISw-Pe%r$~e)1&js^N8D!Vxs_Bz!0DI]]vIx4W?tL3xc!M9eLo1VKtS+,K#oWYfdH!H2E/YQiUSs;9e&VBfPhpX!pJ]p!k~NJla2T*-74S9764dr@~XD3P!LWVCpZDzpacLo0mG0y=P_F4H9!qA7=EQ^542;eg5*!KIrtAOh%qq$j0rx_32Jmez(jaroCH/tP]7zH4nPSQM:#:sK:-26OZpd!GD/[U0Px-Wh&CU9@mVxw%@HTIUYryc?e=~TP!w3BBx(n;0Ffii4qgMoiBLfh1.p/DbAXD#V28NGgeGKX2N&0z=InjlaNpWk[9h)Li$nnF?BDkLi$n-k/:S?4+Nd_yz^;RrG7u2s$b7ssP):s^9B=J+M3sZ9iX?+GA:cfM0Wl/qxHm!s&%+lnaM_7J0AwN~jv;[C0cb#wA/:_/loJkk;kIn?xbw~fpeP-R@[qtv*gs+vz.B?6#~yS;pbxW/5(1fu5Gx$zfjr~R?=E%=z%mC4-![1FZ5,TM748_a893_jO49-lFNg&~Vg/xDMg$1e%Z7*oE8~I!Sdj6^7)oG*hz/-gKypBF=YY_06NE:G:^&gtFKNXm@?NL!fUc+^8DvR@WD$#ae[tXK34.exp~W2@XlGG;Kn^xw0D8c@G1G/I#$Xu-WdL^i5fPb@FNfu*vY;P6v-m,iTZxX_fLZ&DpiA0v$NNw&w2%hi1@aaG!.uq]1PCD_%0c=;U-si=KWRgSFOc^7ejgIH&?[+RirfE)#w~Er7!i&d06oXt&-Uy#LJN-@f(~o]FAWES#N;:/1ejnYL/,@J0303r[#;Bp!=@nC9N,kV30]B4[hH*9%phnH7/qyf0ZGgckbcw#Fi7BWA.&2GBMO)Mfx#:IN&ft.@zVI*i1!DG^E1D#hsgMEDTg,.Kr8#694n1pMqv.xa-6YAV1?,!fpB0i7$X1]]xDh1.?UwTZzzCi.Nw5Xo%kF%IcNZt3BMpsxM)gjU+p700DArcAYMTc9h5DHR2ZW;xVJ(w1-;Q^V1W^VYkEK,FXUma9$C2sjWhl+$$Fqb#dm?21TJDXJrPLQ8G%$FFN%G$CtTcy8_Y#K5Q@h4e-j5LA]on5fF4[V8i8RE[*bjlsN^2~zC!?9?hA$[0R:]3(gHy$282Hg^NcK=2-5K$!5A#-A2*Yiyq_T!*+1Wq@zVIEK.*C.=MKGj%fJ4D^0R$/e.VXNanx[hea]Ox.A9f_Tf.a!.PJj+!T[[u*pZlFDri-q2t-5Z1?]2M=jHMw00:@L+IQTqCqp5B^M4H%@,*^qE-s?saU;)cALL$F9GC!*A*Tos5C7m+SNG&&@zR:C00LK;K1u&/qkceG0Rep6d0)aDkfan~h(1Cawfq2/$OU8p4h1=ErMUn=#:vwHK&/Q@8,YSV0Hv;_NDvLDx*5$NVg+#B0_ziCj^hTBxd2:d5.j@bCRk@XKJmE%eBku),vC4d%oGJlJsbj87m*5Nc/-F!/Rk$vfG2UnIv;dbd?DH=9$&?G/mq[xXgdk,U9bp$q7Lw=9WUkK=D3Zm3BUKH=o()gJa:Q+c;3l@F/8nLI#FJP3[r1y#$/jtQj9+CFeGSz5+Q+Jhqxo4/&lhB5*5RD3t^0Ae+_h-q)b62V,NTd&Br6db#w631)S8uf[Z5c3*n*=AdL_#s)7p6F=X9AL,i+(pkamxuQ5bP[+?NBY0Vr2$BeM*0EpCGq+ka0vqug6]h^gQf*.Wf0_HtQ5y11_=Z./Pk%m%0UCApV,-OxEI0Tj8JU8/)VF/sw@y7q9.=5eh3rtAg5&!WR0;EMr^KWdRxS#@6?@@tWr~r3ccyYmAaUX&iZwHm3fL1?lf[8:V!Xf*Ff4;9PAOG+cto(jI0T4jn"⟩
attribute [irreducible] source1
def words1 := array source1

def source2 : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨3191, r"3jtF=ECCqz2k,_g2aX1i2mS@v1=s2-KmG?e1(H92F!C?h1)wkVfPxP21AveNDS[&%2#hg+Fpvn~gaiNZ1HbYwzk&^@l0WbR=&$x18~B1g4e~eg;gO_j0:Feo2A)2UxRfZ82nPfL784K+Lq.d!b#fqfKaRs!7;LnZ].h8lE5g3#ATIzo2-vFG/mGHz0;7-iEh7Jp3-ySh0mkBh07Me_]lOm%j[.ES5.:X=?nxW21c49~1r8hy0*(1V8.0Flx/6)f1$n:=-DyovmPg!o0^DEBmvPP+f5wmq0S=2;f/K=Wz-Y$n3xK3IfC~0N.#fjM,~qP]Fa+hkZzzZD5yN;LMF7qkjyHsWd(Q/U]u&=a=t?/ofC*p!^8hUJ-sg-Fw+,cT04j(B1VCEE0VRL%k?t*;N*;_ReC^DfB##XMkPpBv8ZPJuoVc@/=^Xg_4g-5l2Z$v/+rwcgaMI3S0N[.&;OI4nL/27qMjwX+m.lQ-./&7$7dSu@frj7!1$/SDJ[fBsmi[csdf_M27q:%LK@B~q04$f3-C:c&1B#dB087@D^KqNJ.H[vU+JX[]FAX:WXa@83=NoHY:-D%u1g;M(Abr./K(6I%4m-d12TLf#8XzZLf=txMCiD)4zYQ4W5OIJ7-z(K,Zd]X/cyos3f5~0_5y*TyAHey%5hLdOA+LM=V,dyx+:Sgn4PZbEHKJ^+]tyeq]bWQ2j#y86?3:IX4,GVd@[okD3,_T7@PSr!/:rnK.YKtPBaQ%Gem;+2!^;#b5J:z%2*8Bk=BkHn73cl:zyq%&z#QgJkX]HCIC2yGAVC]AfD%]tArT/L?0-.D1]fn2]($h(5U~fU9kit&4LsqhKn=OXIza/&5C&U.BoBs!**@=7G(fHpo(LCJLySL$a84UJ2ZNL~1=ZV0hyY-$&-x)2i+([x5JK.(l*5vs5MTI=AAkn%0Ab-viSOYFKW[^61N!3v2mR/OfhGMSbGccBA[l6m1TY@pFfh8*2AdX![#/t$!oTuY#iU%om-J%(KP%*b&6of#a1HVq:*Il[kU,)-D+q)h0W6WBa06K(2O^Vp/MaXZ#:xT!bC,sIU=8MThs(o62m(rg7;c6%9xde]K:B(RfKAFc[9m0Z4&?[z=d3HS55/Mga#G79H~=1KQ9&R.zi9(x9,IIKQUSPtNCzR#wOhUH5q_=:0fRre60;!KyaX!(9jwAy=E.[qo(7J%h(P=2&.Pj-]R%7gJV*$&j*vl8!Uz-VJO@vmq5z+w5*w7oZ,fCLP0I=~nt-.n$P]720dNtSsNtam1bDzwh%]vm]ShF+yr/_UK@~2d.)Nv$iOy~.-sJ1g2%JG/::vjq%Q$F&jB;Y+1XC9Bh#pgv37]H,Mu=_2h4H[-97rDp-Ddy4u-dEk9tZ$.0tI+Q1^bSD=JH:qzj5R@]?P@SU!e]#,:&dTj)Go5+:RiRw*!F)j4gy8%m[~gz~R91-V!yyF?mjo+yX0LJT(3I8_Ymn;m+lyfd%V?$V?HZ.:(LgA*Uz-0b4x)fYtvCNdSK0/kT&rOO42000Ofg!UmEi.AH$?(gA#T$oqxOz_tXA8h^4K&^fZIfLV?MKn=?GK2ij=&%k#g%t]_@0WBH$5.cU9;l]hY]ery!]l?;-Xaqq3^3Y(kA&eWVhBCuYavKhg0S[cC0Ky.85x5$]0IXtP8W0#k7JyKI-k2AL4X6R~IYgYI%MCd_u_M$E34Z@pQ~_;)fbq[j&jf$ok=iD.Ks*5m76I_6059KyemEQfC.T,N8gB$]BtYP.kOcJs#C],Xx:bNHg1@.j?SJKoKmpkS]iaY/$m&mLnL3.DBxwK=bH4*X1WrJxcp?89NE]%MPy/ZSOmWM=iYu[J9Y@7A#t3D;O&lZkr$hyT=?molz#o(ZzwQWuW#.79;!*8VLjYL/9^QpD2OYyf+-0Sm]#Fow@&/_T!5pFe0Pr_+-XI21=Pfo1JV/Ol/?h#P6ahuUEc=TrI0Jt[,az8s/8!xzNx;ubzWfljm,^UG0^B4pX95&CFhW3yt-#=gsQ[%)p+6&?K!8H2-sKap0BOXz5+.r;pqv,&5P^*NMj28NH2]LN1R]nH*bVNyvT)J:9KWPjZg:+3Gfp7gam)Kyg%w6l6L$ek&=]knRrWR0fG&JCJ8/Nn)yl-&x-Ov.Xc7(r&-(/zX!G(CcMyipFfolha,6@El%T=@#0HguKtBKs.%$9P=RhOV7[]ja.lt2n!d?0#K@dtb1.;RKxoGHO5aktU9ylNEhPXZpj68FfTgT,zz7P(/fe],PNRWQe2na6lL2s-E^BuVV8/N=6KOl7-tN%iv6#-_ycOP-i0W.(,]vdI2UvWdL]xYISw-Pe%r$~e)1&js^N8D!Vxs_Bz!0DI]]vIx4W?tL3xc!M9eLo1VKtS+,K#oWYfdH!H2E/YQiUSs;9e&VBfPhpX!pJ]p!k~NJla2T*-74S9764dr@~XD3P!LWVCpZDzpacLo0mG0y=P_F4H9!qA7=EQ^542;eg5*!KIrtAOh%qq$j0rx_32Jmez(jaroCH/tP]7zH4nPSQM:#:sK:-26OZpd!GD/[U0Px-Wh&CU9@mVxw%@HTIUYryc?e=~TP!w3BBx(n;0Ffii4qgMoiBLfh1.p/DbAXD#V28NGgeGKX2N&0z=InjlaNpWk[9h)Li$nnF?BDkLi$n-k/:S?4+Nd_yz^;RrG7u2s$b7ssP):s^9B=J+M3sZ9iX?+GA:cfM0Wl/qxHm!s&%+lnaM_7J0AwN~jv;[C0cb#wA/:_/loJkk;kIn?xbw~fpeP-R@[qtv*gs+vz.B?6#~yS;pbxW/5(1fu5Gx$zfjr~R?=E%=z%mC4-![1FZ5,TM748_a893_jO49-lFNg&~Vg/xDMg$1e%Z7*oE8~I!Sdj6^7)oG*hz/-gKypBF=YY_06NE:G:^&gtFKNXm@?NL!fUc+^8DvR@WD$#ae[tXK34.exp~W2@XlGG;Kn^xw0D8c@G1G/I#$Xu-WdL^i5fPb@FNfu*vY;P6v-m,iTZxX_fLZ&DpiA0v$NNw&w2%hi1@aaG!.uq]1PCD_%0c=;U-si=KWRgSFOc^7ejgIH&?[+RirfE)#w~Er7!i&d06oXt&-Uy#LJN-@f(~o]FAWES#N;:/1ejnYL/,@J0303r[#;Bp!=@nC9N,kV30]B4[hH*9%phnH7/qyf0ZGgckbcw#Fi7BWA.&2GBMO)Mfx#:IN&ft.@zVI*i1!DG^E1D#hsgMEDTg,.Kr8#694n1pMqv.xa-6YAV1?,!fpB0i7$X1]]xDh1.?UwTZzzCi.Nw5Xo%kF%IcNZt3BMpsxM)gjU+p700DArcAYMTc9h5DHR2ZW;xVJ(w1-;Q^V1W^VYkEK,FXUma9$C2sjWhl+$$Fqb#dm?21TJDXJrPLQ8G%$FFN%G$CtTcy8_Y#K5Q@h4e-j5LA]on5fF4[V8i8RE[*bjlsN^2~zC!?9?hA$[0R:]3(gHy$282Hg^NcK=2-5K$!5A#-A2*Yiyq_T!*+1Wq@zVIEK.*C.=MKGj%fJ4D^0R$/e.VXNanx[hea]Ox.A9f_Tf.a!.PJj+!T[[u*pZlFDri-q2t-5Z1?]2M=jHMw00:@L+IQTqCqp5B^M4H%@,*^qE-s?saU;)cALL$F9GC!*A*Tos5C7m+SNG&&@zR:C00LK;K1u&/qkceG0Rep6d0)aDkfan~h(1Cawfq2/$OU8p4h1=ErMUn=#:vwHK&/Q@8,YSV0Hv;_NDvLDx*5$NVg+#B0_ziCj^hTBxd2:d5.j@bCRk@XKJmE%eBku),vC4d%oGJlJsbj87m*5Nc/-F!/Rk$vfG2UnIv;dbd?DH=9$&?G/mq[xXgdk,U9bp$q7Lw=9WUkK=D3Zm3BUKH=o()gJa:Q+c;3l@F/8nLI#FJP3[r1y#$/jtQj9+CFeGSz5+Q+Jhqxo4/&lhB5*5RD3t^0Ae+_h-q)b62V,NTd&Br6db#w631)S8uf[Z5c3*n*=AdL_#s)7p6F=X9AL,i+(pkamxuQ5bP[+?NBY0Vr2$BeM*0EpCGq+ka0vqug6]h^gQf*.Wf0_HtQ5y11_=Z./Pk%m%0UCApV,-OxEI0Tj8JU8/)VF/sw@y7q9.=5eh3rtAg5&!WR0;EMr^KWdRxS#@6?@@tWr~r3ccyYmAaUX&iZwHm3fL1?lf[8:V!Xf*Ff4;9PAOG+cto(jI0T4jn"⟩
attribute [irreducible] source2
def words2 := array source2

def source3 : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨3011, r"3jtF=Eddw92k,_g29O8,2aX1U1=s2-KY%~_2jVdD1(Gj:2-c@ffRGOG?e~VEf(4*2FoFYs2#i1Q=&o@yK-Q$v]sX](k_,e^=&$x10];@Q]u_s$f-aL-4e^rOIPgI3kOIJj1IK@q4G0GW8x^7~c0)!)S9NkA7_y?$M*s],UvvLkfE*R!1mh4F@/W?/1?=H@f5!o2bH?5uaX.zC34Q;MkA]FMhZug~e1FG$5/aRlhy-2-4hDii]Gb5[9wUK9Vz3R!-0IkK/:P(_;mO?8ZNN(,cO2oi]AmD*0PX-Hu:@I#Z,C=WfEPfB/:Qe%Z~[xlGxn;l-h,EeTtp_o=K/cA-sWQq.3I!z0206d]?WmcaNbexH.f#U#k[?%z,JBR6^n#d-13M^=B&Kzy(9sy0F*uQ0QuZ^=C%S4X=FD%fHYP3jX7~:4dpNefE))e!c+$uoWHk*.0#:#kd?@!9097d4hV/CcsPtdAc0s2fGf+rzyL0AcxZz45Ld;:1K^L_7$+/2dvrcO5&yU$0;Bzq2jORMIHi7G1ibU[]yOLY9H5b(1GNM)PF=-t-;NFRE?FaY03p_=uKo#K%FsajF*pH5CLnPD8t?(.jBwEbbSV/=$0-^U0B;=CLe9Sp.Q%sWoHr^GO7IHvL*d*02hHG)A2-CsTi?hRjxYfXap9vF0svm*lW+iQ0[Ub;5dpu16W+gBHGwmhO(1,/3&]h+1blul7xlva#IOCct_yyQfET$Kz!41NKrtVWKNxWQAvgpQ1z,X&^9,px:&XRq[IGPff(38_.o@fWMve]~mHo&NKt.pLgeH!tE#*+-5-$mP9vj0zAwgfz5u?eZsvNf9Zw*l4!$1/bf-vG1h7bl=#Uu_g5Ys-:RWv_ZhNuV?IYW#-HE:QF5C;-j0R]2+1Bd[&=X!N*0E:P/pb$dvkCelD=DN_4pdWw+K:%Ul.q(lPT%c#^y$^4jzobC@3owu*1BUK+-TwQN)d36#GQb2STNa7]lDYr_dALUV[,9huSIGe]ZU9Jr,yxjRT@M*1f(H=*xI?gl6C@OtfKtc?W^,l#aR,@_kVYU5j!@VrZKw.;A1=6NAPFi04NwQ5w,B#C93Z$oZ!Zny$]54(U/$.I0jb0e#i9tYQq3a^0CW:@K@EdmX#+e,r~m_N0l0u3=X?jv@C3e)@*$*r+/#!AY5/pJ-_D1l2v[gwS%ignKC*B,4IOddf$@~e5,.Z0*+?EP2xavN06.nm2b4gJ2Z#g00H2~f[-?5_a[4d*yjnoja?&2w966:53:.+nMu4vYBL^v,5pt*z3%LU:OHa[f$IHrqACwY)Krb+HARcp;RycrEC@sJ;05e7=C!C[d.rtix5Wq2q/y8XLg2L/JI1VL[=$f-SI9PH7B5wu&8Nh+O+yfAW03-js!;?xX5AHlbh58WV4f?i]@~.3%&B):iM_9aE@[/X2EWn1d9S$51HWJ0E0@kAJ0Ttra8h,q4$X*E?ZsZS!IYv2nIWZ@[m!Ln_g&d#.1t^4?16TYkBmw)1pTfyeZ_%a401C(o2pP(luSf(5o1@Bxg?~9Q16Q]IyfpwuTcEXEmjJ4rP/FjjM0_(Pho6A%=tBl9]sLMv0wjIL0o,w&&HDv.0sD;P=X!dt*Zzd&phFlo9SmiL!]jy](^]Vl0HFzpxEaAhq(JEr5Ex+qfKY%MJbX761J%PuJY*V:$@c_FejaF102Tzx@aQIf,D,e4[@LXaZ=J))Ard~wKZpl@=It?ofFK3;Ss(=t=J8Z*4Qk/0O-8d.-s!wgSOUC9]~wISj@$ZC9grV8025RIKz49$KoRB200bsD0z;b4hdb~zh;7JKAU/B*Bv%9+a*@uK=YDd:auiAn3^fMc]J8KnyfhI?4E;g40boyO%(.!21,KNkU,txED)WGd8DannzycOPf&@pPJ@rh18Y3wJ,U%LFtT6w$e@y_+IYayK-Bk+Fa=GU?EI:%&h/+d&-,7QG6eB*7z5Q[O7xV(pyn)5G%?,MblY)R:efS_4zuE_wYh;c.AerGmYD?E1L=#oX+iE__s%THhNFyK+(E!XbfHdMei3HU&pori05P]?_Lb:7)6##-;1R(^y*bWlBvT)J:9KWPj;syXkECDNW5-,[X!:~,]xCxv[f&(g&A(x(kfRrZHDjBN!fE*w(ZsGxOYn6$*AaDQ!P$DD+m.Y%SA;M@k;ja4GU^^^~F=b/5NG8Yuv.?UDG9Vj(6LQ4;85j[3ggj0lKsFE[9pnxeb[r#tqyV=-5C([5zyObD(f^koHPP=[VdI:.u!ku[.-9[@pa4IoXYCB(g6]-0.HfLmeqI~+-l:Akg5j=RQvt~W)nED?7:H~k3%L7]hzVc/U,1J]Li:sx/kb*iAHUp/gvL_5NGxDb5.cTMWfg7#He[dYi.tRrW=LYdVn:-r!Yl4SBp=G8k?-~VD!C9N8-rm_FG31Yp#i[U1&CLYh]OV*@q~Ok=K/RE$oU5wQ?UZHumlBy0R#YpbATPi09XS-961BZ2z8ynQ~/H^L1l7)xM-1sNlsDJ/8s:LAO_AI$BhNb7!x!&IF#stwg_(EDdzzd!~sw..MNS8(aun7U@eKHQvQYF5LTEF;i=Fi;mR)DEa$wDpuTAzyuk$E!AIy]N]~hnFo[G~3.4sQKsk610wqBNVnvd]VmZJ;hy:icMvyZW%Hs2q.5-QyVWWr(0NH:pO#po1JZ:BN9X_]k3$bW[6=FtN3$bW]dO)sIqy-4!LjWKL2gS/rAps1bVUYPkETEGLLjd54##BjJQsJj=A:cg16VU^SxHLip&%+lnCVBcJY5,(K(2ard]h^T[*Z-r?kQ2cUL-bv.sBj,~K.53&T%g8B-n=*J1IPgmZ1bW%0CgOV7tG74aDiCiz&Bf#6eFB9eK/Q~i3),N/Hk~8aL@Qw$6@F:FL2RG;D!_k29o)Jj35&%Dv*SRpb%)l0Ge@TGzcnj9I^4C1$;81z*;z-=PK:[2n^RK,WtnC0&s_%]fr_&Wwkg&xD[$1LIcI30_gS?zAzAk#kk$XK!7R;k-T8XhA-%dn7~NlQ/&95U^S#ui~+71IAajh0dRud2ZZcq[BIKhv/TB81Vxzq2n$paH_,%Sxb[G[rzi!VLCy%K41c$j%Sixk0H8;CVKc[lmIyP#01ugRe-L6,g)]b(D?~druovO+@:E)WPkA7J5Eg^(BLWJCdylv.0G37o6[tjw+*kgD8V(_?IS:wBj&t(hkh~#)HUL2G95k:EC[bLE3S42~C*zKA4gn325rD!4!10J4Ku8Fv2N[GWezk-7f3h72zk)ES%IF*tBjg^Nc#nX.9~h5t^Manskog_C#Ng)P$OV6MxWG)S9E?J(q92feutVkHK)5g$j1hnfe-6$0?8gZFH.Um$=&DpH&ioD:9JByR1mBP)+%zK+FZPjwUK=YmAYMTpm.%h)i0CZv385Td0u+E3q5/SrJqgXl0duP?(g6zuBMkE?&B!T#lktf1t(Wu!!69HADI4OuX#lhL5FCi4*?I!RLl-awcoVK_ulC4bJZ~[w.*C1pE$5LGsEEK1LLUu4a!2t0#v]J-?hA$[0R:;i(E/Z-282Hg^NcK=2-5K$!5A#-A2*Yiyq_T!*+1Wq@zVIEK.*C.g8#RSyZ[7f=:v7;=.dY)2@FIX-b#sy67~.dcLcm_0;*tFByjiwj(0f7K.*j:At7Ug7y*93#O;sx03m!2Y2R^Zn+%2j^HOZ2-kWdcCAER$E4Y#%NDuNa2o6jDD,g(pF?B)~2P?yX&in.?wtxXEEFDPyZb[o&c^:[BFrn-Vh&w@WmH&X3$OU2n!$N~/$O0&tS-PWuy-ms6sR&iZfkIe7rLX,P5DljQ8O.z2NpRh^5RM#T5;]sxTdtr,[9z0qL.tnJgipL~0M$4,KX.;pmGlIGa_P%V0!8FPcpg4RaJkSSPT&dL0S.=xh+hpRen*$@3-F;nIcx$MXoHL=2TS:Qd-?B;0&o54yj%NB&mG@d,a!zJ3-2paOO$wFLi$u7b~7C)0+eC*72]?)Isqam5ZHTyH,3uY)S)3.SOB&k5;Aovff?*lJT===4N%-2I2PzXfG_CjAvh:37y!N+5dsLYFdj#V&ZP02KpiN6q9o8U@Z1hIjsjUgSame!hVJ9W19^]NhW?qp0tcwWA:e,z[FoGp/]VG:9vp!YQZY(M%ef@F8_Y]#/Kzwthlc)e::,.e[AcvhBY&6A#9%7%1N2A#]g4YM3-+Lx1TNx$,EY/*1$v+X2xZ~NR)xfV0Aaiyl,:bZ;h*.AfIkR@z*+wM[22tW1Aepd0DG"⟩
attribute [irreducible] source3
def words3 := array source3

def source4 : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨2181, r"3jtF=GyxHX2k,_g27(5V2jU0*4)6z#2A&Rp2-c@tz.=vg;hoz*js/nkgb0i]]4nw@oCWj.=IQbD=,UDw.PhvPlm(y$]y2axkT8M]:?S_=jwq4^fGG4o-3t%KfDqmf1Avf5H]:yZD1-7.2Lwm%6A%puMKl]01R!/o5RF)ckytE$KwFRi3HL(KOYVQ-jtTJq0FUv!1aJ+-]C]Y6i_)ZD.A4l_$O9t2Ux)x.6UMO/1peTF-BwpvZp08q)PmE,@0j.lQCtWB-^eg~1du*I@kaXkl]~i;;msASJW760iEuen,ULm+IZ&_0fkve8uomPu&/53m:K-KI0B]40kOcX@x8Q,%L-L@UK)@xAzzpuZU.Wq~1ONcLgbDi/^M&#:M&I,gcLlf(BuOpvcozeBLrUO9U%/17KmULwHfH01V0Z&+1IPcwzy%,NxcPV)F#Kno]=]Y5@78%HB]:Kof[R]Vm)X3!01NqBmQXbv.q%D~Zs)gwFfLp&])FU?a,aSeK-n0c#d7y,KtKy_B:CU*^8dL?AMgOk=!w-:zmhQ=.xb=m54TO00-B:X]87jwhXe3@N8(/a0h01a0LRYY1bn#g0SD*+1~0(uD():o3[nh,pZng%!uh~Q-4a]y8,fEPAIes^p^N85+yW-f6NL;c4N;n#@v1h8X6(V#E;bEp03&E410wGoH.I7PKfsM_J]s_Lhr:sZz[ppbzXyPS00c;,o&hm[xDX]NRm);,Tam]Cd,;!m81;~20dOEdk[IG50QSAy,c831FgyU=&-$Gc5Jvn@m3lQG8vJO0x0jZoNgN5F9r&3_zy)t4z!Q[J.OMT,:c8W,nyvr./l~LaaxolXfrsP^o&Z.lKMGG.xB?Au.thOC0Bi?&2!eia0l*PAa3IlKgI]um[0xM[Pw*%Gy#Bm[luwiYo@]RggaB&F6Yu:4AKZX+Jo*4h)5jQM!2o.zn-3Vk$RG-,c^*S&EYBLm6[)v-#BeH!3cQ/ZApzic0R9u@AOJ[B.77F0dw;h(cU%EKA)Fu,05b0Ya@hiA+!O+9JN$:=y*B5Zyo7/Oj]tBaSHBz^Bbw#JJK?4cBkn?@Nc%3[z.u)LFTeB$-wSC^zXyybuaW]ke+Y0qM+pOQcJLrr$]oiQ0??3/Adm49G-#+/J@P?p3mF=LM*I$7#1*f~t?[014%)a7DZxNMaUN1Bhk*+GCwF$!U*a4.3ub@5I*:r+090HF.e]M_5J2iCb8U)%xC#Zt=DKsbNWKIL@@*N!RUCdH,2wkoNN3fzjmQDu+Y^?JA;+XFvjP~vxkA6-2QLBJns?j+5#/,%M7=avSAK0!u,u]u]CR2Ru8z1C./]XtFDQ/?%-~%jY*HWLRPsN.8,X^s3*sjU5D&2j[11$bFH9eDGzkw^idQW9N5NdU%i/RY2;C%7]gYLujtV4JK5j#SXtUt3aio3EFME,:y~iUCw*mGg3eh[i@_l]lX$R09p;cjz-yXm[2MCMZ7^YT;00c20IDkGKpB)5z+uV)-1B=?fFz4KX%P/91gfYW[pZ631MX:~Of?RPZ-CLQg4$JO9,~liR1O9XuY]a3-7#[Dk0l/ZK4Zt,4e&~Fp[0gkQSSRF*4HuGt=&~#6eZV8%#2~,).Hz6y.2MMCjE_e.00(#kKY[?qA=cAf-7zXpl.mmn]6r=2h~Hiq*UP^wwn3mwe]uP1Lq:ixZsXs-jwe8i3[,t6=)[b7BjpO40.HW9d+vuQzv3XPh~WTPEqOu8#1uYTHzHcR5x)Q:&2o[96&FV4z~VfhYJe(luCUF,xn+QShvCqa8=T&oIOPwN8,fP^3WuTgIX5?oAs?,7YJl7K,aEP/+X6v9,iRmj(E9.GH^z,q^NaNW@yAESzz[4hKnDLGfq5Vd0QeW&.A&e;$Q%a:h!MTvMg?~bEk3vsF0LEtBYp%P1PTI3u=YwPLAi0GbxG~0nqT6CM,dzWeh8_okl)ASKPUs]+x~[SVq4Db.PHay@ru@6E#R;_Vu*j,R]^&?-2J^n#L?qG$bvktX%03V3yC2q7w6EtcjXT7NF)u11F,@^kEyX7=Cf,sgZ!Y^lz+bmF%bA1](#?*1%W^cklI*^O77&55j1ED1_qP016io(bdUI^EDG,VoS*:LB2E7dQmxN!W7Tlp]EN9j03zqG21R-/kPXTN1o-,gg#%6dFaLq~kN!U&gr7I%ealEU,~^CdJAwiK8?DEBzZ?#N-yXZtZvrOv-8T!;Xbpf5;7M&]4_XUN-5_9a03Q1Z,^[3-S$PQ[gwdvMfquOL3_!y(6pmSlqo5IpZ~)QB7DH/(Z^SH.YnKr;CB$]=Ko/-V0M~aC6Jh^ipPE!azCHIt+zNx:%]]bBfn;s1UD.&:IDn-r!fepsKs2%k8,X(W27DF^-R0qNR:7n?=DSzTmk0.B6ej/=H-phzmw=0Mx0jXMxDm(PT!pVCzy~$;gYVUU=Wm,8d-Uh_dg47Gn_$c+m(UQ,fg@f;diW9Tl&h3Rmi[?vyCJxl=@[22Fy]a.8*Rh=khl&Y4w-Z3T&zFwp*Mi%xEc?:0w24-6ZvOE+zA@i+xR4FUC]whfj))&q4pQxg_%U%1a;o%0RtNz]mXA8zyb%rBZm.h0k]yQEh4y_zb?ww4JHI[-E+re1JXS-$2d:Qo;FW8K%kG7k?w&OuVi*!9j9X5M]&ookN!LG%DljWQZ]P.1LOD_5HOHesDKjP597+Ta3WP)C9hx$Jlx(^pgseLyBU./Y67&+j5rty5f2L?30/jG63+Yx-6QUMP0/F)o4Ldjj[h6pgbnNv.pRV)DDUx31or]RM?&;bp#Xct=Huf7UJwvF0&s^Ot%7Jbq=pz:2J?r)55tk?-q9jBzj4Zc%~~KJ4gCSnmVt0Qw5x%csnKdW.qlKgcme;R+42YYSLJviVmJUb.I9MXdf+;vYN8blBmwL5B_?W#-1TI9M(#M4o6I?xIAqZUR,plY+pld11B3[GKYk^#BHMfigJLO[gy1kB=I0h(+*q3hz@-fS(^8g97N2ta83Vf9a?Z5mUj$FQO1*wrEy]4(Z&Snv88yK#i*JTND4W?;L[Us7fqvk5D~bRMs-*lg1i:IP4YEXhXQAtE]WU9:%~[mO!UFe[-6(^s03jNi0M+It62=]sAARAFe,DWmd0z![x![.57@[zG3tS(Ej?o=IL-O&.!1B%dMM7oE1?zeWT(=W/@2@_@YH/5FL%0,mz:7_9hcDs./s~o8:;j9P5/g_aVAI?Q:].j97moWpXmMJ!r~wQQ@?nG(wYw*uVy2e[2221uM/PKpBm%Q/]=x]ZBcK3*wH.%IJ@6*QyMxC9(8-*P3_tum[9N20#_5N=0zPQ&AQAD1jk1,mgG7t1hsoGpBOaTQ!.P^p0luh=A1;Tgep!GCDb?:sJ%8~6,+@VrmVOEu0ZWt]u:6hr.)+^aegzMKDE1=q]HFd#f*;T7ZU]SjI9,Jyg;G12&cF:oH(U6I@z,8]fE0d!Jl!YIW^sj2wtz@F!F-#C24D&&e,#d1xGKf=:@7t#IvkAHI6*@NtiSFEu$PFX2Z2N3=FZczn1o08-9*-ez:X:v]^#E=D=AMX2Gpj62yiin2lJab6?OYG=dDSPz#1&Od@(_o03apNGXNvqK^jFb2plv3fMMUhA94Q!up-6K:?S=b,T6Zx4fz7M1/aUM]16fN][[aF5CQvv1W4!j7&b,xF#~XT2h@hFY[*;F1TqKsRC?WR=JJfqrhqo;6GM4O5C;xi0Ut[?NcaoKN6WMM$mQSuKG@=Z0p5TMN(cEnBaWJGI],(xoyBnPYkx;8]tdwe&3.y+eZ,Ky[w@??0FXa1!+r#qo%hNufBpnyJMl#r4v-w;P(F9y7VtCh0z6mv.N=Kx@.lh5%B&kcpn;E?U6Z%t06@VU2Y:[#,@OK-zcz[T1do9lK;3e)FstRn1[rgn^Dxbfe58~$#6*p]uvXgwfdU]A=x6K=yAn.Sr$B&M/Izr)uW~I$L-OI)5%^nHU.[l2F5,YE?SeQt9UKBr?1g%sr92oiHwB~If$ijA5uE_DB:#Z_npb%^3;ScN?ojohActhXF8gvuF9Is.s9X*A,vk2LK:*cvfB;..cqnLnoen^$=D3aY5Xkrei2gJH=HcWt@#Oof0=rYeCZ%o.@s$LUY!CtpKYrtf!Mv?ujsym:8V%;KqCdH41S?H#cH~]rG%cD0]0_Ih%P^C#^Be6/Auua@Bj=D.83K?;C/7r-g%)o(2E/(&U$0;Nf#lxaW8gu]ZOsRP1b]GsTXz04-4b&7AHcWpv?rprD@jmE+M[gMyq16=0zbl[k-11ajz(w_vJQ:luv~ka1Aze/(WvY:xg/y#wgFDNta]]l0w/,G3xM8mp_@Kit+,a,x)Fy4lsLoh0SsLKJOFS2y.]DR%D)Z@a5sRsgkQJ:kO7F@73&VXfe0e7KPdl~2f%W0Z#Lfqd+.0N;jVqS]AXZ5jR1^,pXXu:-ERAq,h?TP;.jKL-xQu)UJoNe]2)LW$,j:+./l/w2;YNFKLkMcjQjvUa0kBt-6MXE56_DY06xHwK-Mtz04/"⟩
attribute [irreducible] source4
def words4 := array source4

def words (f : Family) := #[words0, words1, words2, words3, words4].getD f.val #[]

theorem dictionary : ∀ (f : Family) (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id), accepts f i = true → ∀ s b, present (words f) (digitWord (spun i s b)) = true := by native_decide

end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Domain
