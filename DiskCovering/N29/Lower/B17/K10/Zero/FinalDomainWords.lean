module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
public import DiskCovering.N29.Lower.B17.K10.ShellCluster
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalOriginal
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartExit
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainCycleBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainCycleBlocks.Block001
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitShortWalk
public import DiskCovering.N29.Lower.NativeKernel
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
meta import DiskCovering.N29.Lower.B17.K10.ShellCluster
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalOriginal
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartExit
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainCycleBlocks.Block000
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainCycleBlocks.Block001
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitShortWalk
meta import DiskCovering.N29.Lower.NativeKernel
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

section NativeCycles
open DiskCovering.N29.Lower.NativeKernel.DomainCycles
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits
attribute [local irreducible] WordCycles.reach WordCycles.spread

private def pinStatic (v : Station) : Bool :=
  if v.grade = 0 then decide (v.key = v.reference % 17 ∧ v.allowance = 0)
  else decide (v.path.length - 1 ≤ v.grade) && Ledger.seen tariff 0 v.grade (v.path.length - 1) v.allowance

private def arcStatic (a : Node) (b : Hop) : Bool :=
  if b.anchor then hand a && hand b.target
  else pinStatic a && pinStatic b.target &&
    (if b.path.isEmpty then decide (peak (use a b) ≤ b.price)
     else Ledger.seen tariff a.grade b.target.grade (b.path.length - 1) b.cap &&
       decide (peak (use a b) + b.cap < (b.carry : ℚ) + 1 ∧ min (peak (use a b)) (b.cap + (b.carry : ℚ)) ≤ b.price))

private def recipeStatic (R : Recipe) : Bool :=
  decide (R.sites.Perm (R.path.map Hop.target) ∧ R.sites.length = R.path.length ∧ (R.path.map Hop.price).sum < 0) &&
    (arcs R).all (fun p => arcStatic p.1 p.2)

private theorem paidCycles_static : paidCycles.all recipeStatic = true := by native_decide

def arcPaths (a : Node) (b : Hop) : List (Nat × Nat × List Nat) :=
  if b.anchor then []
  else
    (if a.grade = 0 then [] else [(a.reference % 17, a.key, a.path)]) ++
    (if b.target.grade = 0 then [] else [(b.target.reference % 17, b.target.key, b.target.path)]) ++
    (if b.path.isEmpty then [] else [(a.key, b.target.key, b.path)])

def recipePaths (R : Recipe) : Array (Nat × Nat × List Nat) :=
  ((arcs R).flatMap fun p => arcPaths p.1 p.2).toArray

def recipeAnchors (R : Recipe) : Array (Nat × Nat × Int) :=
  ((arcs R).filterMap fun p =>
    if p.2.anchor then some (p.1.key, p.2.target.key, (1000000000 * p.2.price).floor) else none).toArray

@[noinline] def recipeTable : Array (Array (Nat × Nat × List Nat) × Array (Nat × Nat × Int)) :=
  paidCycles.map fun R => (recipePaths R, recipeAnchors R)
attribute [irreducible] recipeTable

@[noinline] def radialOk : Array Bool :=
  Array.ofFn fun k : Fin 17 =>
    decide (0 < k.val ∧ (k.val : ℚ) * B17Unit22.turnCap < 1 - B17Unit22.RadialChord.tariff)
attribute [irreducible] radialOk

@[noinline] def bankRecipes : Array B17Unit22.Sector.Tariff.Recipe :=
  (WordPatches.bank.map WordPatches.Spec.recipe).toArray

@[noinline] def bankWithIdx : Array (WordPatches.Spec × Nat) :=
  WordPatches.bank.zipIdx.toArray

def checkPlacementAnchor (w : Central.Classification.SeventeenCentral.SourceRods.Word)
    (graph : List (Nat × Nat)) (src dst : Nat) (bound : Int) : Bool :=
  if src < 17 && dst < 17 then
    let span := (dst + 17 - src) % 17
    let wrap : Int := if src + span < 17 then 0 else 1000000000
    let needCap : Int := bound + wrap
    bankWithIdx.any fun (s, id) =>
      if s.recipe.span == span && decide (1000 * (s.cap : Int) ≤ needCap) then
        (List.range 10).any fun first =>
          if WordPatches.mod17 (WordPatches.raw w first - 1) == src then
            [false, true].any fun rev =>
              let m := WordPatches.install w s id first rev
              WordPatches.shape w s first rev && SectorWindow.validOn bankRecipes graph m
          else false
      else false
  else false

private def RodAdjOk (w : Central.Classification.SeventeenCentral.SourceRods.Word) (adj : Array Nat) : Prop :=
  adj.size = 85 ∧ ∀ u v, (adj.getD u 0).testBit v = true →
    u < 85 ∧ v < 85 ∧ ((u, v) ∈ WordPatches.rods w ∨ (v, u) ∈ WordPatches.rods w)

private theorem bit_ne_zero_iff (n k : Nat) : (((n >>> k) &&& 1) != 0) = true ↔ n.testBit k = true := by
  have h : (n >>> k) &&& 1 = (n >>> k) % 2 := Nat.and_one_is_mod (n >>> k)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow] at *
  rw [h]; simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
  omega

private theorem getD_set!_eq (a : Array Nat) (i : Nat) (v : Nat) (hi : i < a.size) (u : Nat) :
    (a.set! i v).getD u 0 = if u = i then v else a.getD u 0 := by
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hu : u = i
  · subst hu; simp [hi]
  · simp [hu, Ne.symm hu, Array.getD_eq_getD_getElem?]

private theorem setBit_RodAdjOk {w : Central.Classification.SeventeenCentral.SourceRods.Word}
    {adj : Array Nat} (hok : RodAdjOk w adj) {u v : Nat} (hu : u < 85) (hv : v < 85)
    (hedge : (u, v) ∈ WordPatches.rods w ∨ (v, u) ∈ WordPatches.rods w) :
    RodAdjOk w (adj.set! u (adj.getD u 0 ||| ((1 : Nat) <<< v))) := by
  have hsz : adj.size = 85 := hok.1
  refine ⟨by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hsz, fun a b hb => ?_⟩
  rw [getD_set!_eq adj u _ (by omega) a] at hb
  split_ifs at hb with ha
  · subst ha
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact hok.2 a b hb
    · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hb
      subst hb
      exact ⟨hu, hv, hedge⟩
  · exact hok.2 a b hb

private theorem testBit_faceBits (f : Finset (Fin 29)) (u : Nat) :
    (ShortWalk.faceBits f).testBit u = true → ∃ x ∈ f, x.val = u := by
  intro h
  have hmem : Exact.Certificate.FiniteBitset.mem (ShortWalk.faceBits f) u = true := h
  obtain ⟨x, hx, hbit⟩ := (Exact.Certificate.FiniteBitset.mem_foldUnion f (fun i => ShortWalk.bit i.val) u).mp hmem
  simp only [Exact.Certificate.FiniteBitset.mem, ShortWalk.bit, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow, decide_eq_true_eq] at hbit
  exact ⟨x, hx, hbit⟩

private theorem list_forIn_inv {α β : Type} (xs : List α) (init : β) (f : α → β → Id (ForInStep β))
    (P : β → Prop) (hinit : P init)
    (hstep : ∀ x ∈ xs, ∀ b, P b → match f x b with | .yield b' => P b' | .done b' => P b') :
    P (forIn (m := Id) xs init f) := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    rw [List.forIn_cons]
    have hs := hstep x (List.mem_cons_self ..) init hinit
    dsimp only [Bind.bind, Pure.pure]
    cases hfx : f x init with
    | done b' => rw [hfx] at hs; exact hs
    | yield b' =>
      rw [hfx] at hs
      exact ih b' hs (fun y hy b hb => hstep y (List.mem_cons_of_mem x hy) b hb)

private theorem list_forIn_early_none {α R : Type} (xs : List α) (pred : α → Bool) (r0 : R) :
    (forIn (m := Id) xs ((none : Option R), ()) fun x _ =>
      if pred x then ForInStep.done (some r0, ()) else ForInStep.yield (none, ())).1 = none →
    ∀ x ∈ xs, pred x = false := by
  induction xs with
  | nil => intro _ _ hx; cases hx
  | cons hd tl ih =>
    intro h x hx
    rw [List.forIn_cons] at h
    dsimp only [Bind.bind, Pure.pure] at h
    cases hp : pred hd with
    | true => simp [hp] at h
    | false =>
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hp
      · exact ih (by simpa [hp] using h) x htl

private theorem list_forIn_early_some {α R : Type} (xs : List α) (pred : α → Bool) (r0 : R) :
    (forIn (m := Id) xs ((none : Option R), ()) fun x _ =>
      if pred x then ForInStep.done (some r0, ()) else ForInStep.yield (none, ())).1 = some r0 →
    ∃ x ∈ xs, pred x = true := by
  induction xs with
  | nil => intro h; cases h
  | cons hd tl ih =>
    intro h
    rw [List.forIn_cons] at h
    dsimp only [Bind.bind, Pure.pure] at h
    cases hp : pred hd with
    | true => exact ⟨hd, List.mem_cons_self .., hp⟩
    | false =>
      obtain ⟨y, hy, hpy⟩ := ih (by simpa [hp] using h)
      exact ⟨y, List.mem_cons_of_mem hd hy, hpy⟩

private theorem list_forIn_early_ne {α R : Type} (xs : List α) (pred : α → Bool) {r0 r1 : R} (hne : r0 ≠ r1) :
    (forIn (m := Id) xs ((none : Option R), ()) fun x _ =>
      if pred x then ForInStep.done (some r0, ()) else ForInStep.yield (none, ())).1 ≠ some r1 := by
  induction xs with
  | nil => intro h; cases h
  | cons hd tl ih =>
    rw [List.forIn_cons]
    dsimp only [Bind.bind, Pure.pure]
    cases hp : pred hd with
    | true => simp [hne]
    | false => simpa [hp] using ih

private theorem buildAdj_sound (w : Central.Classification.SeventeenCentral.SourceRods.Word)
    (hs : w.single = false) (he : w.ear.val = 0) :
    RodAdjOk w (buildAdj (ShortWalk.coreMasksArr.getD w.shape.val #[]) w.cuts) := by
  unfold buildAdj
  have h0 : RodAdjOk w (Array.replicate 85 0) := by
    refine ⟨by simp, fun u v h => ?_⟩
    by_cases hu : u < 85 <;> simp [Array.getD_eq_getD_getElem?, hu] at h
  have hloop1 : ∀ (adj0 : Array Nat), RodAdjOk w adj0 →
      RodAdjOk w (forIn (m := Id) [:17] adj0 fun i __s =>
        ForInStep.yield (((__s.set! i (__s.getD i 0 ||| 1 <<< (17 + i) ||| 1 <<< (17 + (i + 1) % 17))).set!
          (17 + i) ((__s.set! i (__s.getD i 0 ||| 1 <<< (17 + i) ||| 1 <<< (17 + (i + 1) % 17))).getD (17 + i) 0 ||| 1 <<< i)).set!
          (17 + (i + 1) % 17) (((__s.set! i (__s.getD i 0 ||| 1 <<< (17 + i) ||| 1 <<< (17 + (i + 1) % 17))).set!
            (17 + i) ((__s.set! i (__s.getD i 0 ||| 1 <<< (17 + i) ||| 1 <<< (17 + (i + 1) % 17))).getD (17 + i) 0 ||| 1 <<< i)).getD
            (17 + (i + 1) % 17) 0 ||| 1 <<< i))) := by
    intro adj0 hadj0
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    apply list_forIn_inv _ adj0 _ (RodAdjOk w) hadj0
    intro i hi adj hadj
    have hi17 : i < 17 := by
      simp only [List.mem_range'] at hi
      obtain ⟨k, hk, rfl⟩ := hi
      change k < 17 at hk
      omega
    have hsz : adj.size = 85 := hadj.1
    have he1 : (i, 17 + i) ∈ WordPatches.rods w := by
      unfold WordPatches.rods
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi17, by simp⟩)
    have he2 : (i, 17 + (i + 1) % 17) ∈ WordPatches.rods w := by
      unfold WordPatches.rods
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi17, by simp⟩)
    have hset1 : RodAdjOk w (adj.set! i ((adj.getD i 0) ||| ((1 : Nat) <<< (17 + i)) ||| ((1 : Nat) <<< (17 + (i + 1) % 17)))) := by
      refine ⟨by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hsz, fun a b hb => ?_⟩
      rw [getD_set!_eq adj i _ (by omega) a] at hb
      split_ifs at hb with ha
      · subst ha
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hb
        rcases hb with (hb | hb) | hb
        · exact hadj.2 a b hb
        · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hb
          subst hb; exact ⟨by omega, by omega, Or.inl he1⟩
        · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hb
          subst hb; exact ⟨by omega, by omega, Or.inl he2⟩
      · exact hadj.2 a b hb
    have hset2 := setBit_RodAdjOk hset1 (show 17 + i < 85 by omega) (show i < 85 by omega) (Or.inr he1)
    exact setBit_RodAdjOk hset2 (show 17 + (i + 1) % 17 < 85 by omega) (show i < 85 by omega) (Or.inr he2)
  have hfaces : Lower.NativeKernel.Orbit.faceRowsArr false 0 w.cuts (ShortWalk.coreMasksArr.getD w.shape.val #[]) =
      ShortWalk.faceRowsArr w := by
    unfold ShortWalk.faceRowsArr; rw [hs, he]
  have hfaceGet : ∀ (j : Nat) (hj : j < 39),
      (ShortWalk.faceRowsArr w).getD j 0 = ShortWalk.faceBits (Central.Classification.SeventeenCentral.SourceRods.row w ⟨j, hj⟩) := by
    intro j hj
    have hlist := ShortWalk.faceRowsArr_toList w
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hlist]
    simp [hj]
  have hloop2 : ∀ (adj1 : Array Nat), RodAdjOk w adj1 →
      RodAdjOk w (forIn (m := Id) [:39] adj1 fun j __s =>
        ForInStep.yield
          ((forIn (m := Id) [:29] (__s, __s.getD (46 + j) 0) fun u st =>
            if ((ShortWalk.faceRowsArr w).getD j 0 >>> u &&& 1 != 0) = true then
              ForInStep.yield (st.1.set! (17 + u) (st.1.getD (17 + u) 0 ||| 1 <<< (46 + j)), st.2 ||| 1 <<< (17 + u))
            else ForInStep.yield (st.1, st.2)).1.set!
            (46 + j)
            (forIn (m := Id) [:29] (__s, __s.getD (46 + j) 0) fun u st =>
              if ((ShortWalk.faceRowsArr w).getD j 0 >>> u &&& 1 != 0) = true then
                ForInStep.yield (st.1.set! (17 + u) (st.1.getD (17 + u) 0 ||| 1 <<< (46 + j)), st.2 ||| 1 <<< (17 + u))
              else ForInStep.yield (st.1, st.2)).2)) := by
    intro adj1 hadj1
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    apply list_forIn_inv _ adj1 _ (RodAdjOk w) hadj1
    intro j hj adj hadj
    have hj39 : j < 39 := by
      simp only [List.mem_range'] at hj
      obtain ⟨k, hk, rfl⟩ := hj
      change k < 39 at hk
      omega
    have hinner :
        let r := forIn (m := Id) [:29] (adj, adj.getD (46 + j) 0) fun u st =>
          if ((ShortWalk.faceRowsArr w).getD j 0 >>> u &&& 1 != 0) = true then
            ForInStep.yield (st.1.set! (17 + u) (st.1.getD (17 + u) 0 ||| 1 <<< (46 + j)), st.2 ||| 1 <<< (17 + u))
          else ForInStep.yield (st.1, st.2)
        RodAdjOk w r.1 ∧ ∀ b, r.2.testBit b = true → b < 85 ∧ ((46 + j, b) ∈ WordPatches.rods w ∨ (b, 46 + j) ∈ WordPatches.rods w) := by
      dsimp only
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      apply list_forIn_inv _ (adj, adj.getD (46 + j) 0) _
        (fun st => RodAdjOk w st.1 ∧ ∀ b, st.2.testBit b = true → b < 85 ∧ ((46 + j, b) ∈ WordPatches.rods w ∨ (b, 46 + j) ∈ WordPatches.rods w))
        ⟨hadj, fun b hb => let h := hadj.2 (46 + j) b hb; ⟨h.2.1, h.2.2⟩⟩
      intro u hu st hst
      have hu29 : u < 29 := by
        simp only [List.mem_range'] at hu
        obtain ⟨k, hk, rfl⟩ := hu
        change k < 29 at hk
        omega
      split_ifs with hbit
      · have htb : ((ShortWalk.faceRowsArr w).getD j 0).testBit u = true := (bit_ne_zero_iff _ _).mp hbit
        rw [hfaceGet j hj39] at htb
        obtain ⟨x, hx, hxu⟩ := testBit_faceBits _ u htb
        have hrod : (46 + j, 17 + u) ∈ WordPatches.rods w := by
          unfold WordPatches.rods
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨⟨j, hj39⟩, List.mem_finRange _, List.mem_map.mpr ⟨x, ?_, by simp [hxu]⟩⟩
          exact List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩
        refine ⟨setBit_RodAdjOk hst.1 (by omega) (by omega) (Or.inr hrod), fun b hb => ?_⟩
        rw [Nat.testBit_or, Bool.or_eq_true] at hb
        rcases hb with hb | hb
        · exact hst.2 b hb
        · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hb
          subst hb; exact ⟨by omega, Or.inl hrod⟩
      · exact hst
    have hsz : (forIn (m := Id) [:29] (adj, adj.getD (46 + j) 0) fun u st =>
        if ((ShortWalk.faceRowsArr w).getD j 0 >>> u &&& 1 != 0) = true then
          ForInStep.yield (st.1.set! (17 + u) (st.1.getD (17 + u) 0 ||| 1 <<< (46 + j)), st.2 ||| 1 <<< (17 + u))
        else ForInStep.yield (st.1, st.2)).1.size = 85 := hinner.1.1
    refine ⟨by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hsz, fun a b hb => ?_⟩
    rw [getD_set!_eq _ (46 + j) _ (by omega) a] at hb
    split_ifs at hb with ha
    · subst ha
      have h2 := hinner.2 b hb
      exact ⟨by omega, h2.1, h2.2⟩
    · exact hinner.1.2 a b hb
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have h1 := hloop1 _ h0
  rw [hfaces]
  exact hloop2 _ h1

private theorem hasEdge_sound {w : Central.Classification.SeventeenCentral.SourceRods.Word}
    {adj : Array Nat} (hok : RodAdjOk w adj) {u v : Nat} (h : hasEdge adj u v = true) :
    (u, v) ∈ WordPatches.rods w ∨ (v, u) ∈ WordPatches.rods w := by
  unfold hasEdge at h
  obtain ⟨_, hb⟩ := Bool.and_eq_true_iff.mp h
  exact (hok.2 u v ((bit_ne_zero_iff _ _).mp hb)).2.2

private theorem checkPathList_sound {w : Central.Classification.SeventeenCentral.SourceRods.Word}
    {adj : Array Nat} (hok : RodAdjOk w adj) (p : List Nat) (h : checkPathList adj p = true) :
    ∀ e ∈ p.zip p.tail, e ∈ WordPatches.rods w ∨ (e.2, e.1) ∈ WordPatches.rods w := by
  induction p with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v tl =>
      simp only [checkPathList, Bool.and_eq_true] at h
      intro e he
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact hasEdge_sound hok h.1
      · exact ih h.2 e he

private theorem checkPath_sound {w : Central.Classification.SeventeenCentral.SourceRods.Word}
    {adj : Array Nat} (hok : RodAdjOk w adj) {s t : Nat} {p : List Nat}
    (h : checkPath adj s t p = true) :
    B17Unit22.SecondMetric.pathTest (WordPatches.rods w) s t p = true := by
  cases p with
  | nil => simp [checkPath] at h
  | cons hd tl =>
    simp only [checkPath, Bool.and_eq_true, beq_iff_eq] at h
    unfold B17Unit22.SecondMetric.pathTest
    apply decide_eq_true
    exact ⟨by simp [h.1.1], h.1.2, checkPathList_sound hok (hd :: tl) h.2⟩

private theorem checkPaths_sound {w : Central.Classification.SeventeenCentral.SourceRods.Word}
    {adj : Array Nat} (hok : RodAdjOk w adj) (ps : Array (Nat × Nat × List Nat))
    (h : checkPaths adj ps = true) :
    ∀ x ∈ ps.toList, B17Unit22.SecondMetric.pathTest (WordPatches.rods w) x.1 x.2.1 x.2.2 = true := by
  unfold checkPaths at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h
  rw [← Array.forIn_toList] at h
  have hnone : (forIn (m := Id) ps.toList ((none : Option Bool), ()) fun x _ =>
      if (!checkPath adj x.1 x.2.1 x.2.2) = true then ForInStep.done (some false, ())
      else ForInStep.yield (none, ())).1 = none := by
    cases hr : (forIn (m := Id) ps.toList ((none : Option Bool), ()) fun x _ =>
        if (!checkPath adj x.1 x.2.1 x.2.2) = true then ForInStep.done (some false, ())
        else ForInStep.yield (none, ())).1 with
    | none => rfl
    | some b =>
      cases b with
      | false => rw [hr] at h; cases h
      | true => exact (list_forIn_early_ne ps.toList (fun y => !checkPath adj y.1 y.2.1 y.2.2) (by decide : false ≠ true) hr).elim
  intro x hx
  have hfalse := list_forIn_early_none ps.toList (fun y => !checkPath adj y.1 y.2.1 y.2.2) false hnone x hx
  have hcp : checkPath adj x.1 x.2.1 x.2.2 = true := by
    cases h0 : checkPath adj x.1 x.2.1 x.2.2
    · simp [h0] at hfalse
    · rfl
  exact checkPath_sound hok hcp

private theorem spreadMask_sound {w : Central.Classification.SeventeenCentral.SourceRods.Word}
    {adj : Array Nat} (hok : RodAdjOk w adj) {seen : Nat} {S : Finset Nat}
    (hS : ∀ u, seen.testBit u = true → u ∈ S) :
    ∀ v, (spreadMask adj seen).testBit v = true →
      v ∈ WordCycles.spread (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) S := by
  unfold spreadMask
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply list_forIn_inv _ seen _
    (fun out => ∀ v, out.testBit v = true → v ∈ WordCycles.spread (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) S)
    (fun v hv => by unfold WordCycles.spread; exact Finset.mem_union_left _ (Finset.mem_union_left _ (hS v hv)))
  intro u _ out hout
  split_ifs with hbit
  · intro v hv
    rw [Nat.testBit_or, Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · exact hout v hv
    · have hu : u ∈ S := hS u ((bit_ne_zero_iff _ _).mp hbit)
      have hedge := (hok.2 u v hv).2.2
      unfold WordCycles.spread
      rcases hedge with h1 | h2
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩))
        exact Finset.mem_filter.mpr ⟨WordPatches.mem_rods.mp h1, hu⟩
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(v, u), ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨WordPatches.mem_rods.mp h2, hu⟩
  · exact hout

private theorem reachMask_sound {w : Central.Classification.SeventeenCentral.SourceRods.Word}
    {adj : Array Nat} (hok : RodAdjOk w adj) (start : Nat) (n : Nat) :
    ∀ v, (reachMask adj start n).testBit v = true →
      v ∈ WordCycles.reach (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) start n := by
  induction n with
  | zero =>
    intro v hv
    unfold reachMask at hv
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hv
    subst hv; unfold WordCycles.reach; simp
  | succ n ih =>
    intro v hv
    unfold WordCycles.reach
    exact spreadMask_sound hok ih v hv

private theorem caps_ok : ∀ h : Fin 17, ∀ k : Fin 9,
    ShortWalk.caps.getD (9 * h.val + k.val) false = B17Unit22.ChordWalk.admissible h.val k.val := by
  native_decide

private theorem checkRawEdge_sound {w : Central.Classification.SeventeenCentral.SourceRods.Word}
    {adj : Array Nat} (hok : RodAdjOk w adj) {src dst : Nat} {bound : Int}
    (h : checkRawEdge ShortWalk.caps adj src dst bound = true) :
    ∃ e ∈ WordPatches.network w WordPatches.bank, e.source = src ∧ e.target = dst ∧ e.weight ≤ bound := by
  unfold checkRawEdge at h
  by_cases h17 : (decide (src < 17) && decide (dst < 17)) = true
  · rw [ite_eq_left h17] at h
    obtain ⟨hsrc, hdst⟩ := Bool.and_eq_true_iff.mp h17
    have hsrc' : src < 17 := of_decide_eq_true hsrc
    have hdst' : dst < 17 := of_decide_eq_true hdst
    set span := (dst + 17 - src) % 17
    by_cases hspan : (decide (1 ≤ span) && decide (span ≤ 8)) = true
    · rw [ite_eq_left hspan] at h
      obtain ⟨hspLo, hspHi⟩ := Bool.and_eq_true_iff.mp hspan
      have hspLo' : 1 ≤ span := of_decide_eq_true hspLo
      have hspHi' : span ≤ 8 := of_decide_eq_true hspHi
      set wrap : Int := if src + span ≥ 17 then 1000000000 else 0
      by_cases hsp1 : ((span == 1) && decide (71151000 - wrap ≤ bound)) = true
      · obtain ⟨hsp1', hbd⟩ := Bool.and_eq_true_iff.mp hsp1
        have hspEq : span = 1 := beq_iff_eq.mp hsp1'
        have hbd' : 71151000 - wrap ≤ bound := of_decide_eq_true hbd
        let mv : WordCycles.Move := ⟨⟨src, hsrc'⟩, 1, 2⟩
        have hcand : mv ∈ WordCycles.candidates := by
          unfold WordCycles.candidates
          refine List.mem_flatMap.mpr ⟨⟨src, hsrc'⟩, List.mem_finRange _,
            List.mem_flatMap.mpr ⟨0, by decide, List.mem_map.mpr ⟨2, by decide, rfl⟩⟩⟩
        have hval : WordCycles.Move.valid (WordCycles.cache (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))) mv = true := by
          simp [WordCycles.Move.valid, mv]
        have hmem : mv.edge ∈ WordCycles.edges (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) :=
          List.mem_map.mpr ⟨mv, List.mem_filter.mpr ⟨hcand, hval⟩, rfl⟩
        refine ⟨⟨mv.edge.source, mv.edge.target, 1000 * mv.edge.weight⟩, ?_, rfl, ?_, ?_⟩
        · unfold WordPatches.network WordPatches.rawEdges
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨mv.edge, hmem, rfl⟩)))
        · simp only [WordCycles.Move.edge, WordCycles.Move.stop, mv]; omega
        · simp only [WordCycles.Move.edge, WordCycles.numerator, mv]
          dsimp only [wrap] at hbd'
          rw [hspEq] at hbd'
          split_ifs at hbd' <;> omega
      · rw [ite_eq_right hsp1] at h
        set ok4 := ShortWalk.caps.getD (9 * span + 4) false && decide (146205000 - wrap ≤ bound)
        set ok6 := ShortWalk.caps.getD (9 * span + 6) false && decide (231570000 - wrap ≤ bound)
        set ok8 := ShortWalk.caps.getD (9 * span + 8) false && decide (346988000 - wrap ≤ bound)
        by_cases hnone : (!ok4 && !ok6 && !ok8) = true
        · rw [ite_eq_left hnone] at h; cases h
        · rw [ite_eq_right hnone] at h
          set r4 := reachMask adj src 4
          by_cases hr4 : (ok4 && (((r4 >>> dst) &&& 1) != 0)) = true
          · obtain ⟨hok4, hbit⟩ := Bool.and_eq_true_iff.mp hr4
            obtain ⟨hcap, hbd⟩ := Bool.and_eq_true_iff.mp hok4
            have hadm : B17Unit22.ChordWalk.admissible span 4 = true := by
              have hlt : span < 17 := by omega
              have := caps_ok ⟨span, hlt⟩ ⟨4, by decide⟩
              simpa [this] using hcap
            have hreach : dst ∈ WordCycles.reach (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) src 4 :=
              reachMask_sound hok src 4 dst ((bit_ne_zero_iff _ _).mp hbit)
            let mv : WordCycles.Move := ⟨⟨src, hsrc'⟩, span, 4⟩
            have hcand : mv ∈ WordCycles.candidates := by
              unfold WordCycles.candidates
              refine List.mem_flatMap.mpr ⟨⟨src, hsrc'⟩, List.mem_finRange _,
                List.mem_flatMap.mpr ⟨span - 1, List.mem_range.mpr (by omega),
                  List.mem_map.mpr ⟨4, by decide, by simp [mv]; omega⟩⟩⟩
            have hstop : mv.stop = dst := by simp only [WordCycles.Move.stop, mv, span]; omega
            have hval : WordCycles.Move.valid (WordCycles.cache (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))) mv = true := by
              unfold WordCycles.Move.valid WordCycles.cache
              simp only [mv, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hsrc', ↓reduceDIte, Option.getD_some, hstop, hadm]
              change (true && decide (dst ∈ WordCycles.reach _ src 4)) = true
              simp [hreach]
            have hmem : mv.edge ∈ WordCycles.edges (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) :=
              List.mem_map.mpr ⟨mv, List.mem_filter.mpr ⟨hcand, hval⟩, rfl⟩
            have hbd' : 146205000 - wrap ≤ bound := of_decide_eq_true hbd
            refine ⟨⟨mv.edge.source, mv.edge.target, 1000 * mv.edge.weight⟩, ?_, rfl, hstop, ?_⟩
            · unfold WordPatches.network WordPatches.rawEdges
              exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨mv.edge, hmem, rfl⟩)))
            · simp only [WordCycles.Move.edge, WordCycles.numerator, mv]
              dsimp only [wrap] at hbd'
              split_ifs at hbd' <;> omega
          · rw [ite_eq_right hr4] at h
            by_cases hnone2 : (!ok6 && !ok8) = true
            · rw [ite_eq_left hnone2] at h; cases h
            · rw [ite_eq_right hnone2] at h
              set r6 := spreadMask adj (spreadMask adj r4)
              by_cases hr6 : (ok6 && (((r6 >>> dst) &&& 1) != 0)) = true
              · obtain ⟨hok6, hbit⟩ := Bool.and_eq_true_iff.mp hr6
                obtain ⟨hcap, hbd⟩ := Bool.and_eq_true_iff.mp hok6
                have hadm : B17Unit22.ChordWalk.admissible span 6 = true := by
                  have hlt : span < 17 := by omega
                  have := caps_ok ⟨span, hlt⟩ ⟨6, by decide⟩
                  simpa [this] using hcap
                have hreach : dst ∈ WordCycles.spread (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))
                    (WordCycles.spread (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))
                      (WordCycles.reach (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) src 4)) :=
                  spreadMask_sound hok (spreadMask_sound hok (reachMask_sound hok src 4)) dst ((bit_ne_zero_iff _ _).mp hbit)
                let mv : WordCycles.Move := ⟨⟨src, hsrc'⟩, span, 6⟩
                have hcand : mv ∈ WordCycles.candidates := by
                  unfold WordCycles.candidates
                  refine List.mem_flatMap.mpr ⟨⟨src, hsrc'⟩, List.mem_finRange _,
                    List.mem_flatMap.mpr ⟨span - 1, List.mem_range.mpr (by omega),
                      List.mem_map.mpr ⟨6, by decide, by simp [mv]; omega⟩⟩⟩
                have hstop : mv.stop = dst := by simp only [WordCycles.Move.stop, mv, span]; omega
                have hval : WordCycles.Move.valid (WordCycles.cache (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))) mv = true := by
                  unfold WordCycles.Move.valid WordCycles.cache
                  simp only [mv, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hsrc', ↓reduceDIte, Option.getD_some, hstop, hadm]
                  change (true && decide (dst ∈ WordCycles.spread _ (WordCycles.spread _ (WordCycles.reach _ src 4)))) = true
                  simp [hreach]
                have hmem : mv.edge ∈ WordCycles.edges (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) :=
                  List.mem_map.mpr ⟨mv, List.mem_filter.mpr ⟨hcand, hval⟩, rfl⟩
                have hbd' : 231570000 - wrap ≤ bound := of_decide_eq_true hbd
                refine ⟨⟨mv.edge.source, mv.edge.target, 1000 * mv.edge.weight⟩, ?_, rfl, hstop, ?_⟩
                · unfold WordPatches.network WordPatches.rawEdges
                  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨mv.edge, hmem, rfl⟩)))
                · simp only [WordCycles.Move.edge, WordCycles.numerator, mv]
                  dsimp only [wrap] at hbd'
                  split_ifs at hbd' <;> omega
              · rw [ite_eq_right hr6] at h
                by_cases hnone3 : (!ok8) = true
                · rw [ite_eq_left hnone3] at h; cases h
                · rw [ite_eq_right hnone3] at h
                  have hok8 : ok8 = true := by cases hx : ok8 <;> simp [hx] at hnone3 ⊢
                  obtain ⟨hcap, hbd⟩ := Bool.and_eq_true_iff.mp hok8
                  have hadm : B17Unit22.ChordWalk.admissible span 8 = true := by
                    have hlt : span < 17 := by omega
                    have := caps_ok ⟨span, hlt⟩ ⟨8, by decide⟩
                    simpa [this] using hcap
                  have hreach : dst ∈ WordCycles.spread (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))
                      (WordCycles.spread (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))
                        (WordCycles.spread (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))
                          (WordCycles.spread (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))
                            (WordCycles.reach (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) src 4)))) :=
                    spreadMask_sound hok (spreadMask_sound hok (spreadMask_sound hok (spreadMask_sound hok (reachMask_sound hok src 4)))) dst ((bit_ne_zero_iff _ _).mp h)
                  let mv : WordCycles.Move := ⟨⟨src, hsrc'⟩, span, 8⟩
                  have hcand : mv ∈ WordCycles.candidates := by
                    unfold WordCycles.candidates
                    refine List.mem_flatMap.mpr ⟨⟨src, hsrc'⟩, List.mem_finRange _,
                      List.mem_flatMap.mpr ⟨span - 1, List.mem_range.mpr (by omega),
                        List.mem_map.mpr ⟨8, by decide, by simp [mv]; omega⟩⟩⟩
                  have hstop : mv.stop = dst := by simp only [WordCycles.Move.stop, mv, span]; omega
                  have hval : WordCycles.Move.valid (WordCycles.cache (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))) mv = true := by
                    unfold WordCycles.Move.valid WordCycles.cache
                    simp only [mv, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hsrc', ↓reduceDIte, Option.getD_some, hstop, hadm]
                    change (true && decide (dst ∈ WordCycles.spread _ (WordCycles.spread _ (WordCycles.spread _ (WordCycles.spread _ (WordCycles.reach _ src 4)))))) = true
                    simp [hreach]
                  have hmem : mv.edge ∈ WordCycles.edges (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) :=
                    List.mem_map.mpr ⟨mv, List.mem_filter.mpr ⟨hcand, hval⟩, rfl⟩
                  have hbd' : 346988000 - wrap ≤ bound := of_decide_eq_true hbd
                  refine ⟨⟨mv.edge.source, mv.edge.target, 1000 * mv.edge.weight⟩, ?_, rfl, hstop, ?_⟩
                  · unfold WordPatches.network WordPatches.rawEdges
                    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨mv.edge, hmem, rfl⟩)))
                  · simp only [WordCycles.Move.edge, WordCycles.numerator, mv]
                    dsimp only [wrap] at hbd'
                    split_ifs at hbd' <;> omega
    · rw [ite_eq_right hspan] at h; cases h
  · rw [ite_eq_right h17] at h; cases h

private theorem exists_testBit_of_ne_zero {n : Nat} (hn : n ≠ 0) : ∃ k, n.testBit k = true := by
  by_contra h
  push Not at h
  apply hn
  apply Nat.eq_of_testBit_eq
  intro k
  simp [Bool.eq_false_iff.mpr (h k)]

private theorem checkRadialEdge_sound {w : Central.Classification.SeventeenCentral.SourceRods.Word}
    {adj : Array Nat} (hok : RodAdjOk w adj) {src dst : Nat} {bound : Int}
    (h : checkRadialEdge radialOk adj src dst bound = true) :
    ∃ e ∈ WordPatches.network w WordPatches.bank, e.source = src ∧ e.target = dst ∧ e.weight ≤ bound := by
  unfold checkRadialEdge at h
  by_cases h17 : (decide (src < 17) && decide (dst < 17)) = true
  · rw [ite_eq_left h17] at h
    obtain ⟨hsrc, hdst⟩ := Bool.and_eq_true_iff.mp h17
    have hsrc' : src < 17 := of_decide_eq_true hsrc
    have hdst' : dst < 17 := of_decide_eq_true hdst
    set span := (dst + 17 - src) % 17
    set wrap : Int := if dst < src then 1000000000 else 0
    by_cases hcond : (radialOk.getD span false && decide (344117000 - wrap ≤ bound)) = true
    · rw [ite_eq_left hcond] at h
      obtain ⟨hrad, hbd⟩ := Bool.and_eq_true_iff.mp hcond
      have hsp17 : span < 17 := Nat.mod_lt _ (by decide)
      have hrad' : 0 < span ∧ (span : ℚ) * B17Unit22.turnCap < 1 - B17Unit22.RadialChord.tariff := by
        have hget : radialOk.getD span false = decide (0 < span ∧ (span : ℚ) * B17Unit22.turnCap < 1 - B17Unit22.RadialChord.tariff) := by
          simp only [radialOk, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hsp17, ↓reduceDIte, Option.getD_some]
        rw [hget] at hrad
        exact of_decide_eq_true hrad
      have hbd' : 344117000 - wrap ≤ bound := of_decide_eq_true hbd
      set ab := reachMask adj src 4 &&& reachMask adj dst 4
      by_cases hab0 : (ab == 0) = true
      · rw [ite_eq_left hab0] at h; cases h
      · rw [ite_eq_right hab0] at h
        dsimp only [Id.run, Bind.bind, Pure.pure] at h
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
        have hsome : (forIn (m := Id) (List.range' [:17].start [:17].size [:17].step) ((none : Option Bool), ()) fun i _ =>
            if ((reachMask adj i 2 &&& ab) != 0) = true then ForInStep.done (some true, ())
            else ForInStep.yield (none, ())).1 = some true := by
          cases hr : (forIn (m := Id) (List.range' [:17].start [:17].size [:17].step) ((none : Option Bool), ()) fun i _ =>
              if ((reachMask adj i 2 &&& ab) != 0) = true then ForInStep.done (some true, ())
              else ForInStep.yield (none, ())).1 with
          | none => rw [hr] at h; cases h
          | some b =>
            cases b with
            | false => rw [hr] at h; cases h
            | true => rfl
        obtain ⟨i, hi, hhit⟩ := list_forIn_early_some _ (fun i => (reachMask adj i 2 &&& ab) != 0) true hsome
        have hi17 : i < 17 := by
          simp only [List.mem_range'] at hi
          obtain ⟨k, hk, rfl⟩ := hi
          change k < 17 at hk; omega
        have hne : (reachMask adj i 2 &&& ab) ≠ 0 := bne_iff_ne.mp hhit
        obtain ⟨m, hm⟩ := exists_testBit_of_ne_zero hne
        rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hm
        let es := Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)
        have hmi : m ∈ WordCycles.reach es i 2 := reachMask_sound hok i 2 m hm.1
        have hms : m ∈ WordCycles.reach es src 4 := reachMask_sound hok src 4 m hm.2.1
        have hmd : m ∈ WordCycles.reach es dst 4 := reachMask_sound hok dst 4 m hm.2.2
        have hmemMoves : (⟨src, hsrc'⟩, ⟨dst, hdst'⟩) ∈ WordCycles.Radial.moves es := by
          unfold WordCycles.Radial.moves
          refine List.mem_flatMap.mpr ⟨⟨src, hsrc'⟩, List.mem_finRange _,
            List.mem_filterMap.mpr ⟨⟨dst, hdst'⟩, List.mem_finRange _, ?_⟩⟩
          dsimp only
          have hgetArr : ∀ (j : Fin 17), (Array.ofFn (fun a : Fin 17 => WordCycles.reach es a.val 4)).getD j.val ∅ = WordCycles.reach es j.val 4 := by
            intro j; rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some]
          have hneSet : (((Array.ofFn (fun a : Fin 17 => WordCycles.reach es a.val 4)).getD src ∅ ∩
              (Array.ofFn (fun a : Fin 17 => WordCycles.reach es a.val 4)).getD dst ∅) ∩ WordCycles.Radial.middle es).Nonempty := by
            rw [hgetArr ⟨src, hsrc'⟩, hgetArr ⟨dst, hdst'⟩]
            exact ⟨m, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hms, hmd⟩,
              Finset.mem_biUnion.mpr ⟨⟨i, hi17⟩, Finset.mem_univ _, hmi⟩⟩⟩
          have hif : (dst + 17 - src) % 17 > 0 ∧ (((dst + 17 - src) % 17 : Nat) : ℚ) * B17Unit22.turnCap < 1 - B17Unit22.RadialChord.tariff ∧
              (((Array.ofFn (fun a : Fin 17 => WordCycles.reach es a.val 4)).getD src ∅ ∩
                (Array.ofFn (fun a : Fin 17 => WordCycles.reach es a.val 4)).getD dst ∅) ∩ WordCycles.Radial.middle es).Nonempty :=
            ⟨hrad'.1, hrad'.2, hneSet⟩
          rw [ite_eq_left hif]
        refine ⟨WordCycles.Radial.edge (⟨src, hsrc'⟩, ⟨dst, hdst'⟩), ?_, rfl, rfl, hbd'⟩
        unfold WordPatches.network WordCycles.Radial.edges
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hmemMoves, rfl⟩)))
    · rw [ite_eq_right hcond] at h; cases h
  · rw [ite_eq_right h17] at h; cases h

private theorem checkAnchorFast_sound {w : Central.Classification.SeventeenCentral.SourceRods.Word}
    {adj : Array Nat} (hok : RodAdjOk w adj) {src dst : Nat} {bound : Int}
    (h : checkAnchorFast ShortWalk.caps radialOk adj src dst bound = true) :
    ∃ e ∈ WordPatches.network w WordPatches.bank, e.source = src ∧ e.target = dst ∧ e.weight ≤ bound := by
  unfold checkAnchorFast at h
  by_cases h17 : (decide (src < 17) && decide (dst < 17)) = true
  · rw [ite_eq_left h17] at h
    obtain ⟨hsrc, hdst⟩ := Bool.and_eq_true_iff.mp h17
    have hsrc' : src < 17 := of_decide_eq_true hsrc
    have hdst' : dst < 17 := of_decide_eq_true hdst
    by_cases hbase : (((src + 1) % 17 == dst) && decide (71150021 - (if src == 16 then 1000000000 else 0) ≤ bound)) = true
    · obtain ⟨hdstEq, hbd⟩ := Bool.and_eq_true_iff.mp hbase
      have hdstEq' : (src + 1) % 17 = dst := beq_iff_eq.mp hdstEq
      have hbd' : 71150021 - (if src == 16 then 1000000000 else 0) ≤ bound := of_decide_eq_true hbd
      let i : Fin 17 := ⟨src, hsrc'⟩
      refine ⟨WordPatches.baseline i, ?_, rfl, ?_, ?_⟩
      · unfold WordPatches.network
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)))
      · change (i + 1).val = dst
        simpa [Fin.val_add, i] using hdstEq'
      · unfold WordPatches.baseline Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale
          Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.den
        dsimp only [i]
        by_cases h16 : src = 16 <;> simp [h16] at hbd' ⊢ <;> omega
    · rw [ite_eq_right hbase] at h
      by_cases hback : (((dst + 1) % 17 == src) && decide ((if dst == 16 then 1000000000 else 0) ≤ bound)) = true
      · obtain ⟨hsrcEq, hbd⟩ := Bool.and_eq_true_iff.mp hback
        have hsrcEq' : (dst + 1) % 17 = src := beq_iff_eq.mp hsrcEq
        have hbd' : (if dst == 16 then 1000000000 else 0) ≤ bound := of_decide_eq_true hbd
        let i : Fin 17 := ⟨dst, hdst'⟩
        refine ⟨WordPatches.backwards i, ?_, ?_, rfl, ?_⟩
        · unfold WordPatches.network
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)))
        · change (i + 1).val = src
          simpa [Fin.val_add, i] using hsrcEq'
        · unfold WordPatches.backwards Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale
            Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.den
          dsimp only [i]
          by_cases h16 : dst = 16 <;> simp [h16] at hbd' ⊢ <;> omega
      · rw [ite_eq_right hback] at h
        rcases Bool.or_eq_true_iff.mp h with hraw | hrad
        · exact checkRawEdge_sound hok hraw
        · exact checkRadialEdge_sound hok hrad
  · rw [ite_eq_right h17] at h; cases h

private theorem checkPlacementAnchor_sound {w : Central.Classification.SeventeenCentral.SourceRods.Word}
    {src dst : Nat} {bound : Int}
    (h : checkPlacementAnchor w (WordPatches.rods w) src dst bound = true) :
    ∃ e ∈ WordPatches.network w WordPatches.bank, e.source = src ∧ e.target = dst ∧ e.weight ≤ bound := by
  unfold checkPlacementAnchor at h
  by_cases h17 : (decide (src < 17) && decide (dst < 17)) = true
  · rw [ite_eq_left h17] at h
    obtain ⟨hsrc, hdst⟩ := Bool.and_eq_true_iff.mp h17
    have hsrc' : src < 17 := of_decide_eq_true hsrc
    have hdst' : dst < 17 := of_decide_eq_true hdst
    rw [Array.any_eq_true] at h
    obtain ⟨idx, hidx, hspec⟩ := h
    have hmemIdx : bankWithIdx[idx] ∈ WordPatches.bank.zipIdx := by
      have : bankWithIdx[idx] ∈ bankWithIdx.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hidx)
      simpa [bankWithIdx] using this
    set p := bankWithIdx[idx]
    dsimp only at hspec
    set span := (dst + 17 - src) % 17
    set wrap : Int := if src + span < 17 then 0 else 1000000000
    by_cases hsp : ((p.1.recipe.span == span) && decide (1000 * (p.1.cap : Int) ≤ bound + wrap)) = true
    · rw [ite_eq_left hsp] at hspec
      obtain ⟨hspan, hcap⟩ := Bool.and_eq_true_iff.mp hsp
      have hspan' : p.1.recipe.span = span := beq_iff_eq.mp hspan
      have hcap' : 1000 * (p.1.cap : Int) ≤ bound + wrap := of_decide_eq_true hcap
      obtain ⟨first, hfirst, h1⟩ := List.any_eq_true.mp hspec
      by_cases hmod : (WordPatches.mod17 (WordPatches.raw w first - 1) == src) = true
      · rw [ite_eq_left hmod] at h1
        have hmod' : WordPatches.mod17 (WordPatches.raw w first - 1) = src := beq_iff_eq.mp hmod
        obtain ⟨rev, hrev, hok⟩ := List.any_eq_true.mp h1
        let m := WordPatches.install w p.1 p.2 first rev
        have hmMem : m ∈ WordPatches.placements w WordPatches.bank := by
          unfold WordPatches.placements
          refine List.mem_flatMap.mpr ⟨p, hmemIdx, List.mem_flatMap.mpr ⟨first, hfirst, List.mem_filterMap.mpr ⟨rev, hrev, ?_⟩⟩⟩
          change (if WordPatches.shape w p.1 first rev && SectorWindow.validOn bankRecipes (WordPatches.rods w) m then some m else none) = some m
          rw [ite_eq_left hok]
        refine ⟨SectorWindow.edge m, ?_, ?_, ?_, ?_⟩
        · unfold WordPatches.network
          exact List.mem_append_right _ (List.mem_map.mpr ⟨m, hmMem, rfl⟩)
        · simp [SectorWindow.edge, m, WordPatches.install, hmod', Nat.mod_eq_of_lt hsrc']
        · have hstepVal : m.steps.val = span := by
            simp only [m, WordPatches.install, Fin.val_natCast, hspan']
            exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
          have hstartVal : m.start.val = src := by
            simp [m, WordPatches.install, hmod', Nat.mod_eq_of_lt hsrc']
          simp only [SectorWindow.edge, SectorWindow.stop, Fin.val_add, hstartVal, hstepVal, span]
          omega
        · have hstepVal : m.steps.val = span := by
            simp only [m, WordPatches.install, Fin.val_natCast, hspan']
            exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
          have hstartVal : m.start.val = src := by
            simp [m, WordPatches.install, hmod', Nat.mod_eq_of_lt hsrc']
          unfold SectorWindow.edge SectorWindow.wrapping Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale
            Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.den
          dsimp only
          rw [hstartVal, hstepVal]
          change 1000 * (p.1.cap : Int) - 1000000000 * (if src + span < 17 then 0 else 1) ≤ bound
          dsimp only [wrap] at hcap'
          split_ifs at hcap' ⊢ <;> omega
      · rw [ite_eq_right hmod] at h1; cases h1
    · rw [ite_eq_right hsp] at hspec; cases hspec
  · rw [ite_eq_right h17] at h; cases h

private theorem checkRecipeCore_sound (w : Central.Classification.SeventeenCentral.SourceRods.Word)
    (hs : w.single = false) (he : w.ear.val = 0)
    (paths : Array (Nat × Nat × List Nat)) (anchors : Array (Nat × Nat × Int)) :
    let coreFaces := ShortWalk.coreMasksArr.getD w.shape.val #[]
    let adj := buildAdj coreFaces w.cuts
    let res := checkRecipeCore ShortWalk.caps radialOk coreFaces w.cuts paths anchors
    (res = 1 → ∀ x ∈ paths.toList, B17Unit22.SecondMetric.pathTest (WordPatches.rods w) x.1 x.2.1 x.2.2 = true) ∧
    (res = 2 → (∀ x ∈ paths.toList, B17Unit22.SecondMetric.pathTest (WordPatches.rods w) x.1 x.2.1 x.2.2 = true) ∧
      ∀ a ∈ anchors.toList, checkAnchorFast ShortWalk.caps radialOk adj a.1 a.2.1 a.2.2 = true) := by
  dsimp only
  have hadj := buildAdj_sound w hs he
  set coreFaces := ShortWalk.coreMasksArr.getD w.shape.val #[]
  set adj := buildAdj coreFaces w.cuts
  unfold checkRecipeCore
  dsimp only [Id.run, Bind.bind, Pure.pure]
  cases hcp : checkPaths adj paths with
  | false =>
    simp
  | true =>
    have hpaths := checkPaths_sound hadj paths hcp
    refine ⟨fun _ => hpaths, fun h2 => ⟨hpaths, ?_⟩⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
    rw [← Array.forIn_toList] at h2
    have hnone : (forIn (m := Id) anchors.toList ((none : Option Nat), ()) fun a _ =>
        if (!checkAnchorFast ShortWalk.caps radialOk adj a.1 a.2.1 a.2.2) = true then ForInStep.done (some 1, ())
        else ForInStep.yield (none, ())).1 = none := by
      cases hr : (forIn (m := Id) anchors.toList ((none : Option Nat), ()) fun a _ =>
          if (!checkAnchorFast ShortWalk.caps radialOk adj a.1 a.2.1 a.2.2) = true then ForInStep.done (some 1, ())
          else ForInStep.yield (none, ())).1 with
      | none => rfl
      | some r =>
        rw [hr] at h2
        subst h2
        exact (list_forIn_early_ne anchors.toList (fun y => !checkAnchorFast ShortWalk.caps radialOk adj y.1 y.2.1 y.2.2) (by decide : 1 ≠ 2) hr).elim
    intro a ha
    have hfalse := list_forIn_early_none anchors.toList (fun y => !checkAnchorFast ShortWalk.caps radialOk adj y.1 y.2.1 y.2.2) 1 hnone a ha
    cases h0 : checkAnchorFast ShortWalk.caps radialOk adj a.1 a.2.1 a.2.2
    · simp [h0] at hfalse
    · rfl

private theorem check_of_static_dynamic (w : Central.Classification.SeventeenCentral.SourceRods.Word)
    (R : Recipe) (hstat : recipeStatic R = true)
    (hpaths : ∀ x ∈ (recipePaths R).toList, B17Unit22.SecondMetric.pathTest (WordPatches.rods w) x.1 x.2.1 x.2.2 = true)
    (hanchors : ∀ a ∈ (recipeAnchors R).toList, ∃ e ∈ WordPatches.network w WordPatches.bank, e.source = a.1 ∧ e.target = a.2.1 ∧ e.weight ≤ a.2.2) :
    check w tariff R = true := by
  unfold recipeStatic at hstat
  obtain ⟨htop, harcs⟩ := Bool.and_eq_true_iff.mp hstat
  unfold check
  apply Bool.and_eq_true_iff.mpr
  refine ⟨htop, List.all_eq_true.mpr fun p hp => ?_⟩
  have hst := List.all_eq_true.mp harcs p hp
  unfold arcStatic at hst
  dsimp only
  by_cases hanc : p.2.anchor = true
  · rw [ite_eq_left hanc] at hst ⊢
    unfold outer
    apply Bool.and_eq_true_iff.mpr
    refine ⟨hst, ?_⟩
    have haMem : (p.1.key, p.2.target.key, (1000000000 * p.2.price).floor) ∈ (recipeAnchors R).toList := by
      unfold recipeAnchors
      exact List.mem_filterMap.mpr ⟨p, hp, by simp [hanc]⟩
    obtain ⟨e, heMem, hsrc, hdst, hwt⟩ := hanchors _ haMem
    refine List.any_eq_true.mpr ⟨e, heMem, decide_eq_true ⟨hsrc, hdst, ?_⟩⟩
    exact Int.le_floor.mp hwt
  · rw [ite_eq_right hanc] at hst ⊢
    obtain ⟨hpins, hrest⟩ := Bool.and_eq_true_iff.mp hst
    obtain ⟨hpa, hpb⟩ := Bool.and_eq_true_iff.mp hpins
    have hpinOk : ∀ (v : Station), pinStatic v = true →
        (v.grade ≠ 0 → B17Unit22.SecondMetric.pathTest (WordPatches.rods w) (v.reference % 17) v.key v.path = true) →
        Ledger.pin tariff (WordPatches.rods w) v = true := by
      intro v hvs hvp
      unfold Ledger.pin
      unfold pinStatic at hvs
      by_cases hg : v.grade = 0
      · rw [ite_eq_left hg] at hvs ⊢; exact hvs
      · rw [ite_eq_right hg] at hvs ⊢
        obtain ⟨hl, hs⟩ := Bool.and_eq_true_iff.mp hvs
        rw [hvp hg, hl, hs]; rfl
    have hpathA : p.1.grade ≠ 0 → B17Unit22.SecondMetric.pathTest (WordPatches.rods w) (p.1.reference % 17) p.1.key p.1.path = true := by
      intro hg
      apply hpaths (p.1.reference % 17, p.1.key, p.1.path)
      unfold recipePaths
      exact List.mem_flatMap.mpr ⟨p, hp, by simp [arcPaths, hanc, hg]⟩
    have hpathB : p.2.target.grade ≠ 0 → B17Unit22.SecondMetric.pathTest (WordPatches.rods w) (p.2.target.reference % 17) p.2.target.key p.2.target.path = true := by
      intro hg
      apply hpaths (p.2.target.reference % 17, p.2.target.key, p.2.target.path)
      unfold recipePaths
      exact List.mem_flatMap.mpr ⟨p, hp, by simp [arcPaths, hanc, hg]⟩
    unfold Ledger.edge
    rw [show (use p.1 p.2).start = p.1 from rfl, show (use p.1 p.2).stop = p.2.target from rfl,
        hpinOk p.1 hpa hpathA, hpinOk p.2.target hpb hpathB]
    simp only [Bool.true_and]
    by_cases hemp : p.2.path.isEmpty = true
    · rw [ite_eq_left hemp] at hrest
      change (if p.2.path.isEmpty = true then decide (peak (use p.1 p.2) ≤ p.2.price) else _) = true
      rw [ite_eq_left hemp]; exact hrest
    · rw [ite_eq_right hemp] at hrest
      obtain ⟨hseen, hbd⟩ := Bool.and_eq_true_iff.mp hrest
      have hpathE : B17Unit22.SecondMetric.pathTest (WordPatches.rods w) p.1.key p.2.target.key p.2.path = true := by
        apply hpaths (p.1.key, p.2.target.key, p.2.path)
        unfold recipePaths
        exact List.mem_flatMap.mpr ⟨p, hp, by simp [arcPaths, hanc, hemp]⟩
      change (if p.2.path.isEmpty = true then _ else
        B17Unit22.SecondMetric.pathTest (WordPatches.rods w) p.1.key p.2.target.key p.2.path &&
        Ledger.seen tariff p.1.grade p.2.target.grade (p.2.path.length - 1) p.2.cap &&
        decide (peak (use p.1 p.2) + p.2.cap < (p.2.carry : ℚ) + 1 ∧ min (peak (use p.1 p.2)) (p.2.cap + (p.2.carry : ℚ)) ≤ p.2.price)) = true
      rw [ite_eq_right hemp, hpathE, hseen, hbd]; rfl

end NativeCycles

def verified (w : Central.Classification.SeventeenCentral.SourceRods.Word) (i : Nat) : Bool :=
  if _h : i < paidCycles.size then
    if !w.single && w.ear.val == 0 then
      let (paths, anchors) := recipeTable.getD i (#[], #[])
      let coreFaces := Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.coreMasksArr.getD w.shape.val #[]
      let res := Lower.NativeKernel.DomainCycles.checkRecipeCore
        Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.caps
        radialOk coreFaces w.cuts paths anchors
      if res == 2 then true
      else if res == 1 then
        let graph := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods w
        let adj := Lower.NativeKernel.DomainCycles.buildAdj coreFaces w.cuts
        anchors.all fun (src, dst, bound) =>
          Lower.NativeKernel.DomainCycles.checkAnchorFast
            Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.caps
            radialOk adj src dst bound ||
          checkPlacementAnchor w graph src dst bound
      else false
    else (paidCycles[i]?).any (fun r => check w tariff r)
  else false

theorem cannot {w : Central.Classification.SeventeenCentral.SourceRods.Word} (M : Realization w) (i : Nat) : verified w i = false := by
  apply Bool.eq_false_iff.mpr
  intro hv
  unfold verified at hv
  by_cases hi : i < paidCycles.size
  · rw [dite_eq_left hi] at hv
    by_cases hse : (!w.single && w.ear.val == 0) = true
    · rw [ite_eq_left hse] at hv
      obtain ⟨hs, he⟩ := Bool.and_eq_true_iff.mp hse
      have hs' : w.single = false := by cases h : w.single <;> simp [h] at hs ⊢
      have he' : w.ear.val = 0 := beq_iff_eq.mp he
      have htab : recipeTable.getD i (#[], #[]) = (recipePaths paidCycles[i], recipeAnchors paidCycles[i]) := by
        simp [recipeTable, Array.getD_eq_getD_getElem?, hi]
      rw [htab] at hv
      dsimp only at hv
      set coreFaces := Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.coreMasksArr.getD w.shape.val #[]
      set res := Lower.NativeKernel.DomainCycles.checkRecipeCore
        Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.caps
        radialOk coreFaces w.cuts (recipePaths paidCycles[i]) (recipeAnchors paidCycles[i])
      have hstat : recipeStatic paidCycles[i] = true := Array.all_eq_true.mp paidCycles_static i hi
      have hadj := buildAdj_sound w hs' he'
      by_cases h2 : (res == 2) = true
      · obtain ⟨hpaths, hancs⟩ := (checkRecipeCore_sound w hs' he' (recipePaths paidCycles[i]) (recipeAnchors paidCycles[i])).2 (beq_iff_eq.mp h2)
        have hok := check_of_static_dynamic w paidCycles[i] hstat hpaths
          (fun a ha => checkAnchorFast_sound hadj (hancs a ha))
        exact excluded M tariff tariff_ok paidCycles[i] hok
      · rw [ite_eq_right h2] at hv
        by_cases h1 : (res == 1) = true
        · rw [ite_eq_left h1] at hv
          have hpaths := (checkRecipeCore_sound w hs' he' (recipePaths paidCycles[i]) (recipeAnchors paidCycles[i])).1 (beq_iff_eq.mp h1)
          have hancs : ∀ a ∈ (recipeAnchors paidCycles[i]).toList,
              ∃ e ∈ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network w
                DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank,
                e.source = a.1 ∧ e.target = a.2.1 ∧ e.weight ≤ a.2.2 := by
            intro a ha
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
            have hidx' : idx < (recipeAnchors paidCycles[i]).size := by simpa using hidx
            have hall := Array.all_eq_true.mp hv idx hidx'
            rcases Bool.or_eq_true_iff.mp hall with hfast | hplc
            · exact checkAnchorFast_sound hadj hfast
            · exact checkPlacementAnchor_sound hplc
          have hok := check_of_static_dynamic w paidCycles[i] hstat hpaths hancs
          exact excluded M tariff tariff_ok paidCycles[i] hok
        · rw [ite_eq_right h1] at hv; cases hv
    · rw [ite_eq_right hse] at hv
      cases found : paidCycles[i]? with
      | none => simp [found] at hv
      | some R =>
        simp only [found, Option.any_some] at hv
        exact excluded M tariff tariff_ok R hv
  · rw [dite_eq_right hi] at hv; cases hv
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

section FastAtRow
open scoped Fin.NatCast

private theorem octal_digit (word m : Nat) : (word >>> (3 * m)) &&& 7 = word / 8 ^ m % 8 := by
  rw [Nat.shiftRight_eq_div_pow, show 2 ^ (3 * m) = 8 ^ m by rw [pow_mul]; rfl]
  change (word / 8 ^ m) &&& (2 ^ 3 - 1) = word / 8 ^ m % 2 ^ 3
  exact Nat.and_two_pow_sub_one_eq_mod (word / 8 ^ m) 3

private theorem wireCuts_eq (word : Nat) :
    Lower.NativeKernel.DomainCycles.wireCuts word =
      (List.ofFn (fun j : Fin 11 => ((∑ v ∈ Finset.range j.val, decoded word (v : Central.Classification.SeventeenCentral.Annular.ShellSlot)) : Int))).toArray := by
  unfold Lower.NativeKernel.DomainCycles.wireCuts
  have hd : ∀ m < 10, (word >>> (3 * m)) &&& 7 = decoded word (m : Central.Classification.SeventeenCentral.Annular.ShellSlot) := by
    intro m hm
    rw [octal_digit, decoded]
    congr 3
    simp [Nat.mod_eq_of_lt hm]
  have d0 : word &&& 7 = decoded word (0 : Central.Classification.SeventeenCentral.Annular.ShellSlot) := by
    simpa using hd 0 (by decide)
  have d1 := hd 1 (by decide)
  have d2 := hd 2 (by decide)
  have d3 := hd 3 (by decide)
  have d4 := hd 4 (by decide)
  have d5 := hd 5 (by decide)
  have d6 := hd 6 (by decide)
  have d7 := hd 7 (by decide)
  have d8 := hd 8 (by decide)
  have d9 := hd 9 (by decide)
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Finset.sum_range_zero,
    Finset.sum_range_succ, Nat.cast_add, zero_add]
  rw [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9]
  rfl

private def wireWord (k : Fin 471) (word : Nat) : Central.Classification.SeventeenCentral.SourceRods.Word :=
  ⟨k, false, 0, Lower.NativeKernel.DomainCycles.wireCuts word⟩

private theorem wireWord_eq (k : Fin 471) (word : Nat) : wireWord k word = wire k (decoded word) := by
  unfold wireWord wire
  rw [wireCuts_eq]

@[noinline] private def groupMask : Array Nat :=
  #[1, 1, 1, 1, 1, 5, 1, 5, 5, 1, 1, 1, 1, 9, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 17179869185, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 67108865, 1,
    1, 1, 1, 1, 134217729, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 2097153, 1, 1, 1, 1, 1, 1, 34359738369, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2097153, 1, 1, 1, 1, 1,
    1, 1, 17179869185, 1, 1, 1, 1, 1, 1, 1, 1, 274877906945, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 17179869185, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 67108865, 67108865, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1073741825, 2097153, 1, 1, 1, 1, 1, 17179869185, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1073741825, 1,
    262145, 1025, 1, 1, 1, 1, 1025, 1, 1025, 1025, 1, 524289, 1, 1, 1, 1,
    5, 1, 1, 1, 1, 1, 1, 1, 5, 2097153, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 5, 1, 1, 5, 1, 1, 5, 1, 1, 5,
    5, 6291465, 1, 1, 1, 1, 1, 1, 1, 1, 9, 1, 1, 4194305, 4194305, 1,
    1, 1025, 1, 1, 1, 1, 1, 1, 1, 1025, 1, 1, 1, 67108865, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1025, 1, 1,
    1025, 2097153, 34359738369, 1025, 1, 1025, 1, 67108865, 1, 1, 1073741825, 2097153, 1, 17179869185, 1, 274877906945,
    1, 1, 1, 16385, 4194305, 262145, 34361851905]
attribute [irreducible] groupMask

private theorem groupMask_ok :
    ∀ k : Fin 471, ∀ i : Fin 40,
      (((groupMask.getD k.val 0 >>> i.val) &&& 1) != 0) =
        decide (poseOf i.val ∈ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.group k) := by
  native_decide

@[noinline] private def actTable : Array (Array Nat) :=
  Array.ofFn fun i : Fin 40 =>
    Array.ofFn fun j : Fin 10 =>
      (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act (poseOf i.val) j).val
attribute [irreducible] actTable

private theorem actTable_ok (i : Fin 40) (j : Fin 10) :
    (actTable.getD i.val #[]).getD j.val 0 =
      (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act (poseOf i.val) j).val := by
  simp [actTable, Array.getD_eq_getD_getElem?, i.isLt, j.isLt]

private def wireActCuts (idx word : Nat) : Array Int :=
  let tbl := actTable.getD idx #[]
  let d0 := (word >>> (3 * tbl.getD 0 0)) &&& 7
  let d1 := (word >>> (3 * tbl.getD 1 0)) &&& 7
  let d2 := (word >>> (3 * tbl.getD 2 0)) &&& 7
  let d3 := (word >>> (3 * tbl.getD 3 0)) &&& 7
  let d4 := (word >>> (3 * tbl.getD 4 0)) &&& 7
  let d5 := (word >>> (3 * tbl.getD 5 0)) &&& 7
  let d6 := (word >>> (3 * tbl.getD 6 0)) &&& 7
  let d7 := (word >>> (3 * tbl.getD 7 0)) &&& 7
  let d8 := (word >>> (3 * tbl.getD 8 0)) &&& 7
  let d9 := (word >>> (3 * tbl.getD 9 0)) &&& 7
  let s1 := d0
  let s2 := s1 + d1
  let s3 := s2 + d2
  let s4 := s3 + d3
  let s5 := s4 + d4
  let s6 := s5 + d5
  let s7 := s6 + d6
  let s8 := s7 + d7
  let s9 := s8 + d8
  let s10 := s9 + d9
  #[0, (s1 : Int), (s2 : Int), (s3 : Int), (s4 : Int), (s5 : Int),
    (s6 : Int), (s7 : Int), (s8 : Int), (s9 : Int), (s10 : Int)]

private theorem wireActCuts_eq (i : Fin 40) (word : Nat) :
    wireActCuts i.val word =
      (List.ofFn (fun j : Fin 11 => ((∑ v ∈ Finset.range j.val,
        decoded word (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act (poseOf i.val)
          (v : Central.Classification.SeventeenCentral.Annular.ShellSlot))) : Int))).toArray := by
  unfold wireActCuts
  have hd : ∀ (j : Fin 10),
      (word >>> (3 * (actTable.getD i.val #[]).getD j.val 0)) &&& 7 =
        decoded word (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act (poseOf i.val)
          ((j.val : Nat) : Central.Classification.SeventeenCentral.Annular.ShellSlot)) := by
    intro j
    rw [octal_digit, actTable_ok i j, decoded]
    congr 2
    have hj : ((j.val : Nat) : Central.Classification.SeventeenCentral.Annular.ShellSlot) = j := by
      apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt
    rw [hj]
  have d0 := hd ⟨0, by decide⟩
  have d1 := hd ⟨1, by decide⟩
  have d2 := hd ⟨2, by decide⟩
  have d3 := hd ⟨3, by decide⟩
  have d4 := hd ⟨4, by decide⟩
  have d5 := hd ⟨5, by decide⟩
  have d6 := hd ⟨6, by decide⟩
  have d7 := hd ⟨7, by decide⟩
  have d8 := hd ⟨8, by decide⟩
  have d9 := hd ⟨9, by decide⟩
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Finset.sum_range_zero,
    Finset.sum_range_succ, Nat.cast_add, zero_add]
  rw [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9]
  rfl

private def compactBoxesPayload : DiskCovering.Exact.Certificate.CompactStream.Payload :=
  ⟨41983, r"2mw./Kmy1Azzm;@se%lk4yfS]rwpLt-0M~-sNxKu3Yg&z2in=G2b$Wa$O=RCpa.OIn7]~,4yl0(pbV(upuh-244_ad2i)4H$PS=@s0Z5G-Rl,9(uWMF(uN0?-:ZV:p=Ik64yeEkzzV41-:il2-:ZWwsNe]k3Yg#y2i)T62i)Sv2i)4I-tHVQpy3LboZ[s]2%x^S2ioGNf(oeMpy3dy2%y0ZrV6Qozz5peseufb45=+)2in=l2i)SP$q1Oh-Ro8](uWGDse/dD5UGI.2bkKY2=0U%78DZ@M-aLzG&D752Ouy22HubP14?o,AZV.qBn1V9K@F@V5FQCZ0U#/;DzO7VRY4$V,~c2I2dY3pAU;qXARP1rs-WTL?-Jj-RaGIjMP*2Os4OWD4?/=S=Jb2?4OKvfh.X4C2=gS40U@$DQW@5c@6TS@Z:p&cXFUN3s*v:vRZ.$NstS/c(N#hwegG-&U[l]QMG!;IB5D96Ax]B8Bm]@ZK#1=t0ErP*zyL??A7F=sB5JCU5g!Fr0Eqga?+F,QMARZ2oMM0o#=;huGfJwYCTOgwB*g[VK@+Ub6CMdc0VXP@DzP&@RY4^b,~c4e2dYd#CO*M2Au-t-p)lv5RaH[EZmOzGP1QkCNxCYi39rBfq_&Nm1e&4.C;wrLPE9G[1q6VTNvde:O~8,=)E)o/lTLdC1yv?M[T!GO*VO/-6HWjGp)_]J?Z,I[AgZY~)j;8r+5jp_&%?_=3CB.gDLV#H0VgPe3JE(..CBVbfk7Z75?^h7ldvQKIR_6Mq~o5!!Bt7xK7a)0IrTs%gyVn#s7?WReE.,h$SSH%s-XgaiprRDP*@tA4yuA,-FJ?,3aWvH7.2#/6Apr@3Sre$rW78i:/-mb&s9;krX52GRKlvNf~HMXRZz*QfC[y35_+9$L/jAwnt%zBQ=~J60WuuOLEH)nAPAWjKm?Hw@6&$UWYsbpGCm5b0g;0o:V[wA$*5#GWPJb,E5^CThFw5YRLi2O0LuITie.o+CR3gu)BsGXo&thp36$nij?I#807S~N047[suw@BuE~%8~mGD(l46mR80A+npcp-SFz*,qjzJLg2#FbSt+N!E%&&6d,rfpCR6wRQh0GX5k1q98g3e3elCS]m+Rx=Y,Y!DFzLEr!-nFoqyremJL?Z+wH&#D2L#ytTHLov;[s(?,V4?:pmt,Vt+;v+(febHG]PpS(Ff@:FcKD,iw0)16hRb%des)BvczyMFW4?-YteSL%KeL3g^RQ,,9svosb0aNyhR0H$yf+@m~Pys(EcnS&oC*z,rJApwU0Tc540H3fV!TAS(+Na~5/fPD?KR$p50r~Yn:WAZi]iuF9etiHC0f-K9pfylcL.WEg1OxE@ltcm4Ac_y&)BsQlo&th?3ION/5a3Wq0Ez)X08khbVE_[[YO0@g9^cuF0Q#UHL-/77)Ic2dVt=#M,lzkdN~)+vXsV(UO$9^lDc_I8P*945f[WwARzf=ys,lF^K~.2NdY~#3LF%Cp5a+OjL^QnaDx&oi6-W=1=G39,v!aSEQGetploVc+s)CEv2dbjZv:qxgBHMbXBHt:25Jl,Ks-IR9R76GUFF@G!i#mV-s*8T0(L@fq;J_dkbKnZ7qn[y,LXJ8pR!~veI-sjg.Q_SyqmX#00FG@ysE&N906[t3:Hs5=M[(gL5yw.SfC4)~%Ak%q.[n/=dBqfSN1*gXsPh8VR6!r0)KTa:&VVA1DD#k[7LO@Fs,UCrJm=I%qtJMY:W;^%eu9rdkJSJK=*b)H[lydM@rL=Z?PU0,01=g4?g$kV?Qs~v0Uw_.Ku4VbI)EtkkAA9-L[$fmGNu2~:I$iS/S38^3SUT4K_+h&)l%nG4-3zh;Y&gG=0CCjCG;dNRJwo&A^:=zpow#-oj;IEzEMz1OdL?53aO1m1ysY_V;k2~OlYWrQwKm1D5gKiYN#oV?-E%ugT+iB!*2yJVC7H*5KL-K2qqr=C;*bg!PEduh;vm;f+h~AbN~d#rWFA&ht4VhiIa*c0aY[obyFxjCUg_tWe19g1XDVSaumtXB^SwlstRXQPJ):@We13+sgs?6/qZ#QZ%@bC.xm96OzNU!CSL#$CQf(/)BsGVnb8EvCQhh[00hp0RRJ.^Wa.E:ie:t$MG-V.:I$lj4_n!5R2:vmqNx8Nte~nibyO8b2t8F$R3PzH0Z[l3QBe6*0D@_QRaI0dI,(+=6&eVrRS(rvQ59#E@yVf0S-19SAgj.,1XX$_aur$7Wj#e!stT[FMOI*1=l^L%p!HRp0.S;-:d1PiRqCRwD&GJQD$aNa)BshetI,8nD$b~g00mxx)d5y;tm*)&imm#pY9g=W9]?QWtT,yGL/~C_0E)9k]z9xeR%u093/363u;L8&s:7ZtXez[W4?-qGR8_2f,~tNG&jAHv3dIFsAgnro)e#k%tk6YaD,M7FKow%3KUG#8D?yWdRln$:1yydDqKdWkTcj$_t94_ss;(~VimgHF,m0^+%Ag9;x/M/IwLk.FD?8#SL[80hbP,y0)2IL^1zM?KR/#0SDl_A4Nl~MrvZ_Ona1mCHDnV7F(a~jE(S9HxMQG=#Mv4zrqN22PbOBb5Dpdueqj6AL(S8v=G)]P-@@R)VqoWH&w02bmM5n4MRRL)06-@GQMf!j((Lv&;1y+u#B^)QbG=vw2?+g7bMN^fh8Y,d#sL^0GR2nLRprb^bbOahNj*5yjw)Rm*I#pF=M?+VDXzCyXi4RyniU2fr)j(E[I,&y6Q)E;IYHJdstxaWBt5V/1%C![NKtZXZ(NU/U9-%AeYG]o@txZKm3sUF-T7?8QE,DLAkHRQ5q0barsx3@hj4em%*-E#$f~cz0).jyEkJYGitxXkLgHq=UKx!OHKx#f&svtELO%ai(sHiH9H6H~*6l!V-qK!/zs;/=lwK1fs2BxSgYBuyh8k$%=D?o/P0cvWXDy:aX2~n!DqDqZjb&*x8TY!qS)lv$r2Cj/LMyv4w5vqg5sHm,7T=Vqfs-C03YQI4RptV&%5kab/a4xA2Iq0/eR]:zvYO1J.s)NB%YQ9-8Dz$V~t5m0-0#N~K9,s;VP.Sm/V_WY516B2?RR*f6zd&l7s]H@Jz?f1eSfJHGs-D(zp7jtK2CLv^0u5CGKmcm0$O5BR=dCpNSI[lv-9:v[MMWC8:ZqevZvYT#B~=0d1xBmopbD*Bbr1ooEUF+ibpcwhu7Coy)zuId8:/F!sNK+&1zWl#tgClXAgbNG@@D3lyP~6Ys6AB[irvv01zWm[DlOO0aZp:Tei1:tPI#i,w=!FBqYHKTbyWqsr:ZKq0dDJbR@V[G[T)0IyP~UgH+2D3;kvQp,PLAB,F~Q[0lNBt3WIe_?b~Hshk%21MH].xD5G~ps.&Hvt/w=c0lTUSAUAao2JRfJ3f.8@KwG+~imP]2Koz;B+7hFAdqkBRZ)+l_Th]:.RlKAX3a#xGijC*$?i)Rndqi&@Z)hqjE#*KJL2oDkB7/EFdV/15,a+;:=y,RJqAl$P1x387wifaapQxy_TiPnOyi;E:=CCg63e^5Qy]mY~H.eWZ19-,7/zvs-c^,:D.KChJ,gsmULA-.KDvj+x5mCIThyV=cP!YWH01fAYKouL:XsDxmKV/keBg9Z^q5wCx&m:GBx3vLV7WRMwfZo**L0j4a0IlcL+KuC$+tdIX/@F~s]Sg#zeCP?^P-cskstx=:RYAY1=BzO3eL!!Z,+qDv+i,]^]S1pYzo;2WH[NdU5x%GZs.+/j)CO-/js3nuRlcgCpsoD;L/nHN$?y6aP*(m#JXOAQH[N:G2K(Ru0uA*5MFDT9IsgNI6!L)I5F6]bQ~+/3?avO!Z^bNG8^P6#fFplZ[ZvsYe?~$.Z:WF+BY#8$1aGJ)qs.CHl?%K$Dyz:#0Tp=cq!nIwJr,5wH]t:hSDuQGd7$,FDl5,KKoxoFrBGgXH5CQs$asnmiZ3@(/Y!1Wyx)t/P+od4qN~qUp1jI:ob?x@0[paQD!kvQ:aR2&H2@t4?Ej#x-1u$Jswh11YM;yd?HmTY9&d/qsyy[o6$hH2/qU4iJpl)s/c1yIZM~FHo^RQz?VNn^Hr^K-&r1jodFY=6uRT!#SDWf8N];j#L/_5z-3BVWYpC[;@EHM3SGJ2PN3,.:iX+/aMMQgOv[4ZJwtynN+4KQdy[O=M6duZ-dlcZ2dmph6QF_iDJRZk9$UI)h0[?#51Q)V?sw%y-p9CNzWF7#$AmCcB:^=1ys(^*=W2ilj2~#K!R36W$dWa8Y+3,D&2eN:J06mofQSFBypgoiU5mD=*5O69PlmvS[fCJg!qu9qNv]X?-wyKIfv+w~2UeCn[4]hlc8VV;YP!-WqsDQn,=DvBO&xixr$2.XE06n!H07tf]8hf@%MIQP^0-AtVRZx4X:H:q[/T%U91K(60J.xc7K:@ZdL//0!ii.t)@C/oWzM;3,@f$X!N4lT=13lFMc/s]t@c]H=09Ed&/%BBCeLzRM=1h[&;)?]^yW$W51Km+q03Pb7hzs5D03Po!pa;zGeG~/mL;]3c0q(nrKnK2&K!Jl5=2Y@JJ=il:z7U8Y5D==J$N/_jK@2;=03+RH&]ZD@8px]ngTO?!Ul&pERq&)03a?b7ijRltQ4~kU#()U-AoWyNE8^3b6;^$c0563/#X):1@(ccBIpT_qMe(5csJ.3d!uUbp]R9[n@^aAHUmAd@=Ke,4ssO$.R-%F$g.l3Z@&F*M4_u.ms)OP5;=.Bpd@D)kAox%a6,UOPh?Y8feE_a2=t?;sJ~RPQN5+bZ2gCMJkB72F6.,.(AOqt,VuS:W[BVjbpePTFeMA,UIp7NT0r9B#Dn+$GRamyMD/QY(NGipzek[n6i)g79vJX]7qQ$gG0a&)8ih~wZ=QM*=bHy05j9Wr13^acBRR%4isw%~]i):h=vCml%Sh5dTRf_M)R3g??N(5NqRb,1_l^YL:ETS;+MV^#i6pLyKqLFPCs_?nSGR3s2KnS+1K#Ml;03zC0hzwgrQB]j,C.4WwdqPx;k7$ylvF&74ta])gs:hUqK~@DY=lrhfdqj?Qk0/5xtb0TR0goyGP$SR4c&IVu/jca_k3Xm_z+/W03r0MH+7aWNgVjW1G3^ytJ&r0W#XV70fHCLeda:jlfnvvydG.VG5#y/?[UH6D/ja4?B~XA7P:(*K:L5pz/fNI5Bgz61sUFk:P$SBMh?Zb:L-wi#/m]Qq;Enb#G2jZ39:7?1Bibq]JloktdHGdVJ,H&RN3];F@9&@#9=RitW7;tvvFFr5k:j2KBT?RLh=?)_Kva.E:Z%eI9Y9c!FXE~apb]741ce6#?bjN_1VKp)@?7mphg4QVkm=3g5*0)M1dyr#pfrV0Fp;7.?,)O.3V?JI$aDc&Brl;Zf/G1%NM9I-A$&pr0FbIHATk%gA$Sy0LPDScpfVKzKmd?Ficlmc1ci432ofD4!2.-/UsMSTkm#UDDKQX0A?;&cLze-_NOe#GNe+kr2@acfB_o#1i7H66)InJmt?z9_iAXBQWLhk&Bu~?8NfHkgfFj7Wv@MG[PoN6OMEn$F858vaB7_)l=*.oP42a_UXvmOw!bEd]gT@R2G9[vYL6Il[qO6Nh21N3TWKV)b84;cw=nlFmAT5y;5!FDE0z[EQlmbNkC)EV12=-4BBuBkOLPYS$fP]%a5C9_f0I4FxkWeH@KnWA~1RMg0Bmg8&Bt^$O5)a4[fT(3j6%:(Ws,luD[~X5l6Y)Ysk^)Jk5hPj)AOwp*0z~tQizWh5MEC$Kivmy.k!pwxNS??f7DV[fQbcpWYJdcbH9!QBk;2a2vON,1R!6L/Rgv5TSy:v8%BslpdMZfYgVj,FvON+-R!69)pvct#B7~0O=kU1cBhZnYBYvu*L6PXgin2YGdm_08bJj#-WN+3+SsD)&fGWuKoRtY0BY!_VK#]&@svt.!JrR-dMyM*1NZ$oQ6p[u*qLMuoiV[:M1z8;Ehyf$j2og5lpahRgR0Waf:L4-bqJtxCsDjA!JON~HOO+&NW#8zc1zC2Pf~:jl9Ta8HGVLLk23=NtRhJ!AJXvxNHuYu5K2,phF49z&Wy$~]i7wSuf/iC5bpQ!/T:U~?5;*-$fGW%NoE2s768#02Mqi;$A(x#1?rJ8T1*)LSgT!U#dCwMJ8F~*]s(;%MCGVHN2ut*pguLf~oj;hClKl]uB)sZ~RX~?M[hYU?#PY1Y%usqHS&4ya#q$?N#Rs5,1ZFynav6!xB^S!B8IA(x24Zzo4,uH1Cp/k,W+**opaC(?RX[::)k%q,z5pRHobV8s0WnaRq7xISolz2F6CDJY1jOh7)B%]Pi_hKFB+*3~6/s=:R%nC3d.!)HLFl72Gee??lxCmgb(9&VFf0aWL:;nF%;?080GeP*38QaNq^oJ101%pLcnD1&CW/iALTGgWsv/D?$sm(Mnkt0QS)tScMH!:=x)P,^H$-?wrt2!LX_6V;R+?+0RHnZcs,n^$x+OISH&Ib(rm6s~3T;$fjWzg1-Y~T:*W*n&8g7g.t4,BZw9/laJyZsp(?YAwwAbnY1zK*35_]4hSt+/)qJ/kAss%OrUlEd-rm6r@l,I#f5T;F=Dk)9S*+nV3RaTnYSY=W?/ztX6uz?i&iU3n^)estPzM[v5PEZA/N@K:)D?AfRMQPfI1zL5$MU^&1[hu,HLE=!3T6T#_2~JQ]0a^v5f]i)!%Aix9bMa7VY0t$93r:GfS~TPw(5D:W9-zcwrz^w&4LLvo6/~XnmYh=7!6.-!4;r4oaIIQ$DazA~3Ul:P?a?p+s89,Xau[qw$Gt/fLY(+1fQ30g&-TjQ$?fZOPEb%O5GaVL0V&S_AOTK&R8pOXvWio*s-xP.MOt(6AO$-aAXA%qfVAx=L.XIzsDjhAJOOFX)HNx[N[[/nsZh_oR4NL9P?cjFYJi19KNV1=R5bvos6U@r3W5#//pa,S2!fRd=lk4qhRC%+P_D?lDhh_J2~bo3Kx%=ZVJZeat0J[wH4s*z52Aw9R5bxAT84-%3WN1PY7dA&02KvAL.XSv02K$8Py]LphKd7FgY*Cj3W3yGs4n9a0,:ZpAYi3Xs,RR59Yq46l;@y/0,:S+08_,QP)de~fC*4p?c6~)p0X-[pzsk^TAkFXRjH]3fQ3&*qNPpv)I_1fLEr*ZTAqnh2~$u60a~7jpo3FX[~Vu7Q&j;]3Yv.82B!Q)rgb-.a3~_O!B^wz9-zc#!%Q@aYShqk)_~W^rl?3@JP[pF#VUX[K+97xRRX5)&MJjXRNtUf0aJc_px],/U-=yoY9LhKp7jtao5LWf6*U10sqKma6*WOrgUv[N&/RKeA?-UPDpc;kB_~VFR8psovWisns-y18#af&4dJ2?]Pe2uF+j._cJt[nnr:cOp)b&ILYHz5jDpnK$Nm8+)vZ~fJa1mO=3PDz_SkYB$SbiWOMXYG4O2Q9SqN3I[bOBn%o:T@02C%h)s5ONE2%%WGJW-Ga),):z)*q?.P,@_66:AUGC.;WWWJa,yg/+?rs8%q5O2#b23d8kQBPC%_Q~.0#4_zgsRy74HO2&$ctTy&hYZ@Hm1!GnjRvUUC6?$$)2C.=ms=63[0c#Jail^sLG(ap528e)IfUpHyGzC@]$ABtW7Qv,_g4i[s09yvCpd(.?Q~)d*3V-QHVAVh=V16nA1%ddX2El@O0N7LzqhUel]6Gr^VbxN;EIKLywim.!0I=zQAoeHqp90mfY+8U/5(3Z@NIV5wsbbVDidc:St%%12v-,E#7N[Q)V%1O!ELtLg1&cwD0I=2900oIqK:#dTDu9KHi&jvviTJ98M#Z9qh_g9NsMw!;K?d%CBB%^C7AD,mPnb#oSl.O~dmH+Ifoj-$2^z4wND8(zv7q2kOCAEyQpRuvY,TtlL2P&n01b?mKmlxe[ltnuk3j-)vFIuV7Bx?nK(Xoo02Va:1OTz.pokVdd-mhn#,IUXvA.OU@[pR@z@CKc$Dw06v77[(jMhC,R0hVN02VySV]OwYIb=&#8_KY:EU&:?qPA64MH0&RdZ3M$l.;V51(o@OP+KeFpaQmCJU~].1(j?2h*;eml.JmK5VEL??$RJ]/ZcM$Um%5)EV/+$1(#JoTPygeL9(FW8p@*(1+wWB0JdFL6dKE,s-b#@01GY%qN[/l@?V_p+r(DN/vW5IRYd[?#Rvd4KnBY3swfqeW!02yR?FnaEy=5E%K4yM4VO:;vg;T[Szi%VvZ=HEl_JEPkWv7J=l,6USHTM@PLhfimA8OdWl(;xEU%ye=T~*=DZ~QGODph8hy^5kRBXAz6fCdMq?LGsU7!le%c@93*-El)mjP%h%KEA[t(R0*6^(3cYbp-w0$FjS7z,+Z0W7V&L[y1?fLU@o3od,Bp/DK7R0_GqDuHEw0;LOqT/5_M0wEw4A@bPk/pb2C2ZEMYEV[wYC6[nMQq20G!pw8U+K85CztK/EY]wv3Rcz1DYN$44PY;jJvmE-^fU9Oz+8^k.n=^*NvuLOd7HwGoM$Mw23t6:QMGG:ZBC6Sxqh:kNZ2%I;%&MX[*[F0g4Vn6&0S3*Ys(]&*Z3PO.&8R5W*@9O*7R-a?0Jd#K0cLIDgxQpWR3?///?$B=Z3GK5&7c4@W@&-r3p45iz%0iQEYI1W2o@_kSXHxXv^BO]2ZDfEbRH#]S.ZTv#6+]G4+74EXMGzw0;(+UAX)VlP#Zp;fB^Pz)D-UloZzV0L9?%$0JFap:VR3)Le8x3APNaYJN9y&Z0A*5prxNdK;$;yA?^pi5nDUOiU:A!1XZ)(sEW3IeN+a^oalpRMYHOSh@,zZPzKMS,~idxv+HLuJ8u96&!rFx+4V$1i#n2uLeBkA1)RXO&-ri*:WUV3o$wTF3p#:=C^T81Le8Tgf-M#!070^rp-0XNd-nI=oZu?Gv#bcMcb,%Le]w7q&iKJ+C7(bB-m/5=$prwj2mo2$XGZ]4I@$86+0]fFM$e!iM$Y@]TFzn,TF&=It!F[zt(?yeN-Y&JV@DE_f,Ro~0A#c3stOi$InY$I63/x=K[i/ND5afM)mSX*=_Qw,O9I*L3a^yAv!LKxhy^ZO006V,)m5].&!8&Vxx^D5i9jstL(2+@o%-Y#3@OAbTRILEW9-QT31[yI5iI%uQqqIeCksi:Eich6ooRmom+F8Pr3a[M5wyOoRkWP,N_vO2IOPx.+Ei?P7MI[(0ZUGzfT3wnPNk&hY1LpGoT2~/X)*Saz5![FrSJr@6*zzebOp4&Uw]DGLGp?)&/GAZI)W2vr%(_X.OqOGl:rH~q6z]wFTeq[Hk^,%(t-/eI12#/gTw)Cj#(Dc1*J.#X;/nU3ACsws0F840JNvd04*/T-,D6t5fBSYfEJucfoVbD5l~A[f[XPD(u=S4ww*x&R;;t~P2dYbPC%eq#*@pLI,mh*gTX*8TAvcqt7.xc[nIGVfhYy32;18rq#Pg$RJCdrMJ,1Fw$x*S1QykR0j*8EPzzR+B7thvK~ODPDuM-8sZap5Em]Bt1*.?,5VdF[s1~JA6-QQmEKs#S2,/%)A~vlksy3(KP)2K3P?trJ3fiAA?,#6G1+DhC5DQ+20IO=!z!WWdYt-)[vmOAcKwDmxpbKl&PyuavSO5*Lpd)L*Q~)h]YJdf-Yt/w4EqW:eEpNd9K()UV0NU@[s$1WJz83SIZ@z_z?d6[qi*GzO@.;VJzf:09x2OQEt,nP9+sb%/oB#[YE$0xo(HnWy&Y~f2ZSSaC=d6_NezJgD@wi5*LARjx8s6K21,I!G0Ji-BR?NgmTku6$TYi85TYL2tR?D?P/%=^9?+f=.#E1YkKnC9N[ic#[+tgGoxj+Km,z*Dn0*U_zR?Ii;Di,&@6fNpv0IP4%1TE;?BCBuER4wb0!3%rweu=@NQ%C[CyaL[_ga9q/eE.u3L;8igAQtzDf;LcI:jGQfZ&W_n8,Ah#Z?=Pwt;EjH3vbo]6^MTHf~~zlqg(J6MQ!h=f(qO9?Z]Fbzecy9x9W@A7WDuGTibXrmh~tC0JrLh7X1NLLf)#Xs225ARY13@q6NKlkpL~~0dLNd;l2+_y+R-cZ+;OWThMqZKvLhTssdZ_(FGfZ3ZNr!gYW/ug~3q?h+GaLPz4KyhM*yEz@0~d4_cd3+%ym@TZV!H3vkp#0d5+KC.Vb$?#Hg&gV4AjiO*8vh;f,$-9O96FQaimxSbSk9dUm?.EV%iTvZeXLgJtRDmN7cIs.Vy$3-+Xxa%kdfJsph-(Lis3S4v+t-ENQ9Rw!gg(3krB~=1AD%?7bP#cbds,tmL(F9wLDyRc,1[q&l4ROGP7Th8LFiId7sVJ;,FVzURxW7a$0Jxn]dH[HsDlptz[T!RdLP0]_5(0(ATu^T;M&hCfxW4I7-[pUR3ybj*R?r:xxZub]3JC,Nr~z;&oKyg~Dl8Wli^^,(CC5e!0Jx~AjvNBO#qdxIE,$DB+)-!82I8zBHx)Ti5xDA#3yIGViN&rbYm4.8iVy.EC@DulLBO;cYmSX?$#K-L6)q^ORZ[+~.Dj5iTvY%9g5#:N0?C)VSOVj#Ty&*]j(CWGPmll$bfN)q-vg3jimJC4TyzCniX4!DCOuFKitk_Apb_6Ezd#UUpzuJr0)]_iLEx7Y#HWjK1i0gkOOg)&lrBd,LE.7=$p;XQQMo:i]Q~54AY8S]P#cz@fB^w-lobn,$l$2lLAhuRpcgFxK;3EhsEAy&$fraoS@?VLW5oq76LMDM0GpPAt8&7TS&$N.%Rv/x.oE)ujmcC75pG(lA_z~APzL1q-s6cFKmo2-0@5A4xn:DO7bOK1g~^G%3z30npaseBqYcTopaF7HBor/BAShgvLga/4f-S_);*LHBPt-43Knp,FZcVrp3zmdMz=ZR8l7JT]vIRg3PlyOyxg1n3V7Wg~ih?9UEC36V0J&lST%QpI0@6ID8.Ctqu!C^[g+v:YARye65k_-!-sQ4.C*g8AT%U?9Zb%^Cxg78mazVhgt-q+YSl1*TppA0CKp8GtRZEe^$Et~P66K_Hs9cp)K^.xKmIb+86.[aNT:!Qkhy_^5006mYxj6wbXbKl3i6H:F3zF_EfshhVA)pixfpULfi9,_1-E+p?gT/WZkxvHX33AjME@hM?EzeO!+^GCiP*u6/,wT.~/K2C$Zg0g@NN#6EYN8Fzpz#nc4bMQiQMu=X02e(~L.Z)f%^tF^E@wp33z?guijB;n%-!V^1RI[:C-=ZTpf=(&=C%vD%^W=KE?43+4bAWXHO-qx3v.#4w:I9aEzd_x2D#]fDz[NyQB_F;:Zsh[H5C/Px$3I7w:.y:R@36JfZX2%)d9JxbI=CvI2Hf@h0ktf3v-*vsuw*hQ9^dUgDBke?+Yajo[MKmbI.@[xxN4?p:t4GTb]I@h0X8.MGKySA#:G[1#W60iXn4UqL(xUMF6:~02epf5[yObL@jWha?@/,=GKJMi6^w@HBb[fxvC%+1.z3d/JH4/E?p8RDmOI%qJ@/-VPQt*-HWn_)TkBC/c.8RT/YQ(+~2H8QEqCY#.[&MJr;GJ/AZ(XG@eLk/Lo8o2:/ASC:J~kQ4-2-/m3]B*-N3!:Z%ts:19y4[k,9i/c)zG-srng1.mm,6el;%/dcL[fJ7t$K)Ki-E?i2gAY9ZCP*&!ss)]!;3RDrfngXTGp~Mg@33SmLM7q8pRl1.^x_vSsSJ4G7Zn@AU:T^@ZfeqI_P*A$+/#V#6e;:vM%,3CY1s3b5f~wtg)Dau5t0*gVb/6RA,EIPd4b=5j*H+%3sshLW,E-sO)wh6vb.(PZF1m@/CD&9;0J?9$00q_jegSnjy6A~=y1xVfsNHn]Wm~SG03mhIK#]Jx0@xj=bwF7JF3*C2Zpb~6sH/8W?g&Cuwt?+u9Pw2fLw3,+6fWAJBn]bA(NJ#ME!$n6Rl8~,sJCrJinnLz)DauD%P1:$cGXaB,L3+I4cSTn*Jj;JvI58e,LwE3w,_--(yE2oeu]y1yK1R+mu*o%0@:p302ggQ@yySDXW_K.*^&lhcG3!sF4@#MHQPW0n]bE]3m^_9L6k1oc#5sxyXxK0w],.uUCerdkp(X5Dx,J6[WJJa,Bbi@Zt8,C*LU$C5(0sDkN@?^01J1(z)?1cPZe(OD^g$uL~i.sppD-9K^#B!s0t0/0=MM!)Bqd4:VOM(chCTC++qR)NGcb0[YHw8CP7dx[YNU0=2aKUyPZV:h!/f86%y~D0A29J01LW+0K1qa?hCSA,+_-LcYX+6yXwjT7kvg*2JfH(BVF^bCEd4yt9Q_:cH9yQ,$)/A-7A~)eFjjw;x,La!Vd)kE#dqN006vT-s_;W4[fTz,j!R=dTr@^dVGp0M)jbHFGoC8s1V+;RRs&y)[.gpdel=KZ(5Aat;N,y5xr.Cg14.fRR-8[:aaJhl%NgjZR!BtEPxGqzyZA/6bkg)s9u^Ss28m&MFRDxgCbtFumB6zh;l3p3XSQv46Az5Km-#Zh!QpHfL=z$BDcLDt9wD.g158.YF?BGz:x(n9x4HQ@WC!p@H)1jfQ^1$px)4WwLwDm+xU.,0YJU$02j0g1,-,%D7U/-7keq,q6*&d)DaurYN#W7d(cpCZ)yUA@kgtk,qipG2KJx/pf^k$LiUCzP%mc%Dh2H%K~OJxDy8oPs,?Av.wXMbf*=Y,&Z1u5,W-M]dr$xi3.RJ7x8N7EUf+n9FL*L2FK=vBx4nr3LieD8fZp=~R9oJl1dV&p0GGDjDy]EGUfXa-m%Si:@kkdSUi2A43),N7ir+L8t;:td3f~YGDSR:N0z;$Pc&G*Q.LKWI-m,gI0vE*#-NK8:#RUuF.M=y@fqcMQ5EK#ufgk]1GyoR)r+_j0e864sZ.+urjq?_MLB1,W3Jvo;Q~^yy01fdBkO6Os0t0,&R4.5PMFRM6-,Fs//BO9Pp@Bj%6-k.t%~ZY_i7F=-]1F2A@-nKaUohno-sk&IKt%ux2:[wrJVd=e!4xlu5(oi&LiqR-Pz&Smt=CzZ5WZ+2AUDkb6&CrZfg=iu044FaRa=ioMQ=LS5DVjP5K]T1C^=un5DVsmf[NQg)n!ZWx(tbZgVaGU:u*B([lSV17u?v-2K%TWpx./:09):YfB_6[??]xgQ[KARD&KbcD&Jp#KySD*01fp~!BKCz)j)5rzUlxsx77d=TX9IBkstuy]87HXeb5H@FRG%USJ(AWub/?aUsM1u3+v#3fEV3VcqR1UC.5PGilCR(R8YR54fjqmLB6VjHTNc20KVu*su$Ho:V=@Cpb33#R4/W(3+fP,[uT,WseaH@34VU6Q3StgpbD4mJP]K8HuNvZ%1~9me$f-!Z[y(Z4f]^41-1!202k#DSw+8SJypLyt?04qRljHgH^!Zz2K/a;sJHC?pf~5:wE!FP=@,88xTH]9kN^JZ+5q35/fG4iFWLYX1?HD@FUTT*1?MtmKnwP&v/aPq&wv8oUz7oF]D&%nFu@qmst7mjDP-!yp&,_o;LZRz]HUN8zduz%FU[GB[L~n,LK4b@pQ,@Vetv*o[[_nBFYmxhf;wZ_9tnRqzrUCB3b*@PiiP~=K:)v;iU1A&PzArBh/48s5J11+L@xp5tfJrWo[T/sxA*t*8~QAYfZy~002_&(.!^Rb=PNR8,+%z$e^[YpP[~OU0AJq$6+pk_g+RZ*)i3Be[XUK[]ZK$JAaZ~O3ITt91OUI]@zQ4J@rL*fe^[YBqQOcD=4x[R7xe%yh5h/9s.,#x-)VSO@E2x:jDijQP:?f:],6ne[_9x;w*u7*Qh+7:])hp8e?mtw3-wd93-XpD1?+%#0Kcjr1#j/vRWKL_fS3o;(FHIHegdO@z$zht0CT~SqJ]xOa2o*rxCg_n0?lxy04=VSKmougiV98x5JA9USR&vbqK*OJRa?ons?BmsRh$B#r~[m~9Z;4XxD8Rj2LY.6px[wD0bBy0fM7BNKnw./0,/D@PyjFr2db%nass9S7z7+ZQBwf/D4,4l0#pIO[U,]v+re7?DF71y165GKV2G,QF%SU2%&RyAK:)yKcq,r=!0O,*-9nI~Qv&(^h/vD2L;yuL-4,)!4yYIxf!0Y_a4M*)tAW%Z6:vHtmjc[26~O6H1h?GN5k.i3r~tSfZ)K^j.xva?(.6aZDk[Ia7xh3e9l(@M1FDKRV0Bej4hX6!L/-F^4xj?pflvS(1,GCh3,F;=t@4C^QE)l]%Pt2%)mH,gU];a$Nx.WXuqX:afx(hhusVnn1@xC^U^V.qxD@m[R^5Jfq?.]1RluRjs*VLz.wS5gDxf$QfzSc4ZZaqXf/B=1QCM&.:k7CO9S_vp0-q@%37G%~-s7[t4x%@0fzS]f7TyA(2TH0K0]Ex~4hKX7h6Vbl5kms16$_Z@0]Q^N1@wYx0Klq:1@eq]05CcL02mj+44[06a8(QrI#NRe2vk5YsG?Ps2UV89z?W:)Yz?5~-81y4%C,jJiU]CzRcsDesw-ueRZ(y]h?@_n7Y%@pg2P~N9u==$z*yK6I-xF.1y)rs6Q0VZ1u#08ASMS-0$?KuU~CH=h6hTpV8H6CtQZ];fo-PwV0ALV3/XJ:R^9#Km/=k-+muL%/=1hFZxlel.bX?I-8/zP0;[Z$ItB#;2UKJ*!0M]56~Raq0]RFTFfY&pFelLfD5eKM/q3gD$BThM2LWaT!Dy%?-GY##Qv~@~h/vP6L;yv$-4,)?PpB9t-ItKRToS4(s?GN.MO+ey!Ybgk)ka(vN]TCjg4PLea9SdZt@fvTRB&3tLj:E?-FWn)sNl4yZV0D_EtFBgZR)DHw5p;m5~;WR1pEYC1A.To02~sa/m@AHD64]PP;rS!7Jw?)1aK5wtAczND_rt6vf#8ZKwK88Nx;SsSSH:-t@etqWpG+51ly/(jCl^zMQ_:s00Dy4s=NvpimnMtWhHQ0a8K4qsyHPDnNh)NDuCdh3qS@Jxrm;+2@OT4WnsZSBH*!NL^hh#fDQ=tQ~+ES7J;&!g3u5g!9FSh1A=?2p=M#=K~TXeo+5;[kQNvt6X*zF7$pG/0KqCC02n90!9N840^anDtf*j:TopqF5^og?V6@Ac92Tg6TLp1Nuu0,pg25J5a7wE!BZAdcuvt.l4hun50Kq7Lh?[A%7Y%^qg2Q029u?4)z*yKMN~(:5f:2d3Oct[K!5sBffGL91(E%[8022h-g9Tt&STI?v%LWNmMOZLe466nURZziUrdTjnwM0V&E3BwsHuEaD!bC*D)BwReN+?MXHt^$2GDrl$h+vOkT8LnugVjVZ7%c+;R^TpvieR)/fm]_#djg~s00s#G7Jy)mAn-L41Y?a)69s?;RKc87eN=4_2cW5g-Pn7QOdg?VD_&G!frEYnzyk*QJy!-U4B]%d::Kz7H53%V!RU&(xIF+:xHsyI1Tb%+fWqMR(G*,BYJdxagHZu693HT%ql3?DHC)mn8BZ!WsH212)DgkHYO1S)LlqP,9)OF38_U?f4h/vYaCnk]4h/v6aA+a[!M5,OgMJiM6~U,W3N8-oz6*mmw)IuPdKeYK4?aVdKw1J$GpGZDTpQ_RfjB)8tAjD.4OJDv,69^sN~*XvdZexo2dLoC-MGxAM+c&y1A~2302:CV-($0kD2TW:k?ne6Rva7PdZMlk4MY)ezEU7AgHQp%v.QF-=c.ki4N)8$aC!)i7&pK[7&hJl1[SH8RWN!Yilz=m(E!1yet-M?!K$Hyh7CbbRKdO;P]Ew:FrXoW6%,5_CJo]P3;49^3:)wO00s:_Fnb367&pNHpkU4j8W.2*VD*&=7(0Tf34@v,fMCvu7&H^a!Qe?/c)3vkqKY?;cV$_!LFHwz93F#%qk~aF-NKjmMR010oJR(6xIGoY2DvJz8P8AyBDg(VR^bJ1-jm]wSZp2w!oi?M3mXQ5zyPp#!m5_zdYChx4NwIz&T??,Odf(=!M5~Jcoske2cQXqVAWMag9fUos9=h?kzm2.rD!mBJynAS2coJN!QDhd4Y!q5gVG[.+^sfk$bgtOYJeCwgVX?qFls1)w(XHrdPoGpj6;u1762GGC;H@aScVM4Q4Aa4dZ:mEg.xRN1[S__7&D%zs9?9GRa@pZf+:U1k@2#SB*B:IfK:n_zziGeGzCBcP)Gn6ECU8$1r)*Hodm(Z8V;k~34;rG4+&Eu!RP/cs0$SY74_syOe&xzsNr,$h+$uVsu)wAg,]f5!oR4Y=jx6dTc9o#h0p,FaH-;c2MTZiAmMPu5pb[FM+)#P&^E3eVkirRQB/abuZRnUg;$xp2MeeJQNo:3A~-+L1qTbLAOhi300#;,qJUv?)j$j[PAaK^3=)l+0fo:N05Ga3f]BIDub?R0s60;GOe?&-s0I~8FsN^irWN%894e=yVQ;it3=V@gt%ZG6359LoVQ=r%E(nUKg-4+uoGOB$VQ;l=Tq:Y^tA%_4tA#n:d^6Ws4X6u,-k86VTsD9b3?VW*B(57&P/&)QXo]]IZ,rIE.yKrXHlny?hS3yUX5N4c&&r_0IAu^ARl]hCpcrKpihMKria2ZGD1nC3x42?,(yERb+A5/l89)JW-jVxVjvGJ#!(vDRIAsw*2E!,,3Wgh0RZzodgU~R;F?:_rkcJsdxMtnbE*nAufPjh%#NnHCoHK7AhHd0nhJ1:v3?VAfpg3g?08qnfpaK^eZ4pBZ4YIPhVYO9*G6-e&!yQ!&q8MdR3x/_FAQ)]RBZh6@aLv2[7-BLcsfJR=rWv/W!#45&Fxo=_8xmqc!z]9fh8bE@p=x2lqJ^m#wNyt9x2THYQlPFGtg0i144=ceVV;j40K+H%0tOpU0Yt,S:Zq7)9r~smOgrkP0vLS,5SI@AfTCgbcj~xvFz/[saOgY$BCChhzkp%R1u*Z!!YbkP=B~agchOusaQgxnE+0T)1-glyfS7eaSXINQ$Or_:&U8dV1^9g_[,dsu9aR);aQdK*h8.N?AW)K[=DXt6KB$Hr-*bCw9Y7pAKyrW%5CCxKfFp,NqOKjcLR:rW[T(vSIlxhHt]w1PaPMe_7Y@UtfRl&N0C4ECR_OlWq6Fdegf1M%eGm%]LGqHg96qCmgNIZ:P#ivrsEdcuQ~^=jK7b8_hfzQrdqk*.-F171,/K~if.mz2P!VwYsDdsZP(%g8062G$PyulI4j&K(jve=bsE!/yA3+hr(0B+ALl3B7sA1Fvss.eD[b0p(MGQUyDxrtfMOiTVsEVc?9Z(d*hkl3#P]XRBB8DA7z!Wh0o+@AkFzOg]h8?;,6bwFq1^8#,Fz*zAVbP=#0_rAA0AbVsPy,I2@#k25,5=3%I*ErtVe~~zAb5%=?@2[ddxEH8htiT5Va^vN$Tb*%iU/5VQ2=i:ia31XthOHFs-c4iL])4$2-uNR6mai~i(&Bv031Go4ju6k5nMiqwZok8Ts9oQ3k[;Bcvy5E0b?m%cmNh3aO&aArXBDAsA1o#[j~T[9Z&==&XTGI3@5~gFzvihC.TxKxB@9]eJeqS4yvpeVc%tg!/TEj1^3mgR51Fhh/w0U)lkE#5fcvE6%fPeOgnCI0_rG;0f&4*9RYbLF#3Qdh8-x?cHQzS5J:/,Is%Rmn1uuk!=m&2Ve(_V9S4GlFzPY_htw57hkl_/6vOJPf-e;SND-%TlMZ8?0HB2c9RXDWVa=-sQA^F7P)s_U=k_^4cg4e;RPrF0ih?PAA]dMXP(u,*qJfBgH35SWM#v~)A=K!F#6PNr=IeelBS6F-5c&cJ9^F^@-1&R4s32l6]Xj7fh^mTj7(%F@Yrz095r[)cc!W@[IqD&Zh+W_[E+a~@#32YGAp$[JaT@8oCLvT2iE$brqBw[p05KR+AQ*;yF$gj81^jeOP+UTQa9a=l5d8xXE+Oy,5OEKnf+*rO0SrcPTtnrQBLoISj)-J+3Sta,81MmcBH^Uqffo?/qKk,pG(ZOtMyLYfrW6Gn1PnvOprSa983Y3mG+aUs2!NpCMy4R/h)@XHOh%w9QxI=P#2~1oAy7~NaT.W85ZllJ#3)fGrXf%SK*T,*A&A5kRB-LjmBbwNP]cOj0C5UXh+Y8=/Lo0)-va;_fZ[5,AqOA~h.FwTM,iX]h.K%dhx#Z1AO(P!A~/QU0YJoP:Vg/J4tNG2-tF[-&-VRU9)JOe5Gc5V5L8S;C/rOqm-l5+fT4)TKvXdrXrQJejRXY55v&RrDTG8r8i9x~57iWL#6J)*5cq[=5MdBQ5QBtMK[01f5QC,xpqPzA08.g5-Gkj?U!a(mF*@n+xR/xb6:%!6s)i,,&-.,mIszeygTO#BIGtA#M,r%=97+!XfT&[1bO13gPKu~v/Mhj0Cs4$oPI!W*h9&r70~3cL0K_bCr~nw9zd/J1Vsrq+w?V]C(tsu.DvAk,OZ8Q8Ck9nq#HxaZ65G%KCHVjY6OAf]a3ld&R)T@JQ_sYhCM#r2VvKr,q#qRiVvu;[0~CTN0647#DFH$#aaw:bD+ELVDfog06=nrT-.Z5+xTC6~e~KyK#b~RFIHg4a0mWzl0647$KnE16KU[7Iprr,H0OGKM0OFs3Y9oq%p8,(C6!,vQF-CS4915]e#cG(O7?M*e[9aD6h$sdr1P_ui3k1a(zyWbsegL;q!Ac2/zyQS_82~X)[idB&8z6/$2Na(.AmX282E_Oz0GOo,MF7QW[l/YE6];0Qu!TSqQlJ20v89y?pQwOhS[vt2DNz71ihiI5PXJgeZ;dV2V$_gLjx6E^/!Px&7NLtdV&4Hr-:vm[9A3r0E,mpu0JyuL01J!IkN^ONB;lH@h#/zdED::U(MJ~Wi@lzI6k-d~-sWB(y+9mW)GCNLUWhoiN0bp9Ab.-t=BkcM1X0DH:L:--y-K0jEaHHe#o,F3#lHbi0Aln201R4+#o#D_F/s(UF:eCUF/#wcL[+,ts0J+zF/((7#h~:8ikP;10C8(Fp?MTL02G3PAPtLp35#vQsAANB7lIoqV$;tbLl&T=NRSDYs2~[-wFOre-8,Xa2a2vO#l8kD#hma_pe[,,8LlkH82ki7A&gZ+05OlKpeSP%HBbW;$D)X1v5)RBKM;~MV:AH9Fz12*1Po$?pkolFWdj+aC_S^CPz++KfB.7Pa)vPnkr8o,7a4$]82ZIXfsD]sF?EEngrJZB2~Zap2~1(mNDAW~KuN^Rih!mu81w,##vm,lhA~i802Fe9isLXPTxO)83_f?Vt_zBs1-#!KW5A/8V-/wv0mf(uKyimcjx%Zq0~q*#W&(y#jL-Drz!m=lP%(%-2!M%.Pz++c#vm&MAOgVvL-(z9,~wY1hY$:77]^adsf:Q0R8Yn!H~?+IF_kUZnAgQs1Tne@Aucyieu0fT8v22a8iT+Cs?ec*]sE0R6vn;Ah?viI&-;v:egKJ$8u__ZE-nF96B@sm&[fE-s(/fPjZpzH9B#0yiH49B=y49#Q=]*sDC2h-1aYsbs*2,vJrpsof].~jfdT,fUjY]y#@EV-z8L=k.5U602m&Yo00$a]3~A080yxwm6~?GmMaI7X)p4dg#?;gLr%@Y^#%e)vehRqPQ%DPq#.u1H6cPjlssQ6q,4F]JLF$UQ9B!kHYvhzcE-mpd2O9b!05&yHMF4TSVxlfJNC4w(aj)@M0yy1RLGUXeUImMd2goAh2O9E:04@B?0dcr8Hx?.+HTZxIjx?^wK=rBN/m,usUjb0Y#?;xR7_XI#fsHz.5fCw^LmPmmsAF^eRZMP*#+:1ipec/1]SXXlja5S$H3x#B6fwGn0)]m_=l;jXjZns%Zd9Nl.P]VQ*T4*G6#=Vl6B@vd0gXtJ01R%3fB_tAP(TcBET]pEF^Q-f6B@&wbjFzQpnwQtswOoDfRPn30S?GA3WNbcV@yVJ6fvp=G]B)1Ku_7C(_)R-0YV=c#2SJ[MFb3Li~#@s!B9&85~2Z(z$oBUpiIEbZPixBP.d5sM-oByDC1O6M-nPMR~q~fjXA/!5eFNis*8.$R6qwCYw7=Fai.U*R~mE0H~@9UV=]2Y6kKk=!p5NR3mY1PzyPthjnHgq(-f-7IMfBWQyTaHR57pB,ArlE8mI!8nB7$aCN$[P#Q;?r023P9Km?9/hya+;Koc7Jx~hgXHBnSC#/a@sp?a5g1~mtw)mSmAsw$z4gcJlZfQgMr8/x4^A^ymZV]jm%F^UXK0gZhCCN%+I5HY%d3~8K2kOd8uhzX5A1uQTy$@N.LU.NhtBm$TLhBW6KbU,n$6o3F=fnpfb3q&!mMMN:U$S8(4jYWf73~H(YFe)Ta#/e1#A&pg4K?$s/A?:Am$&E4D0HJ@VOilr23~B.5s6b/=0RYC_z%ix;QA_.E&[fLaDL?r/2~26u]Ao=Il10X#j_T008,$:nV][x$Om2drbHK4sat~xoD&v)05K^qhpoxxsJXJ::.Fqly405OtK-xAK9kI]iW0VC09fBYL.Fyc%Ty~.WTyyXg2#z~NR29c+Xec/4*8xGt9HjtpIPFje7agbo0OOSa1P2^UpkuJa6%2NWl:-1f9ipIP[h*n&j=45f*ixc@&%qEeF~;Cc00uizPyoj$3~[bIL[,w/@#g&5/ir7pcC4Tnj;h6^aoPYOE-~:@M#pF:OmlAnR~=7P&A22Lc91^Zz:q-q+6.wNIZ!^[G5QJyG4It;02uv2RaYOXf+Az_&/m_R[k.qaKR[e+J=@ClM-=pS9C]A]sHkK0=l*@c(L~3XjVK~x[~(*tkJVQmG3ubJ414iF0.J$$08z*2/pY#Veu0lck5m8*41S/YE054b0CD-N01iDtKr!he1jn_Z05R%NQ4D+Z:L:.3VFgjgnEVKcQz4+Bs?l~T0bGWHfGd#Icqx#68+v389^#I$$ZD$OgKuC_A*N9bkbV@c6CtVzD&#apMO/oeqbrcm(Lpi@8X&8XLr4)a$Y/ltf)4:jD&#awpt%FfH9!^3f[S5MLH$Gw,~eP62!W76q7Ff~B7u.5XaSIZZ&p#rqE#G&Tm%Opf]+2o1v~&8s5uAn)l@l]3Q7ZzkWoN#42Gx-kVq9o42GZqfsj-H4@H8e$Q=KNgKh~xge6rBIaEU+5nO^ARhJ-50bGM[%aCp14Y(wt;3Gn/=l]NQhKnvikkAzjG774L1CUWb1Tqh*t19F)RaIPuhM*&mHuP0o=&HxHKol^;7OI9pq5xzN6aYsdA)o=_kbD#aAcP.bxeWvZ7a*V=fH;&~&-ua)Ht,CA8X[r/LsU@6?9TY4LqG:0U[l[v4NwKhAgCZY83kEG6v!y50H#AgQ9#IOpbD7]A3-MP?hhdXK~zH?G73tD41=6m#$+GXnO7jY2xK3;6hJZx)C[0120-e[L~.Bnh?^9aP!,5(cmf#(=[&UYApFP_0g%uG05S=opaGCjOojvmkjsz&8qx_ZLqJh7$Y;4i868DHOq1XUT#?rD:MG/wiYbz9RdP+dRUDR-(8(O_N_xlMlF/Y;GD,r0OOnt4RdQO03NA_g1y#vts3JKnl~7kDC90t0$y=~o9Fmj)vQ51_Bn6NGn^J?=F(QFvsHhn%v/sv,mZ+d)lF(#KGD,jeBw&-P6D0ft2mzAODmf.JGOkNV01(M&AV_FQ0g[RPC_gyP6.nT!)ybgo]tCG@nKK@IBtcA;im2r9nubj0WYqx,2PUW_oS9D&0)dmnWY826CxIXU.n.7j.llgza(I%ej!#fTLCL593Jy-_Q~_AT01i(IKn2O@/m0r2F#!R^6%3nh6$2)upr]!/WdH*wqN,%@da7jKnbc4+fs=n:iIaW?YKfCN#1sHB5&!]]%pf2zWZ!?f05W.aKr(N?g1J3[07ECBpn&A[&]SNW,UN,4NC25ONHVTZfMnZnGI$Fh22VkhK*@2Iimp:ZYUL1kW91)#Or!HCj#C0b.q&wPp@Do3ML.I+$^;#OC]x6Npk*-fL/?-pU[PNNO#lVTN8l*ArYMTJl+-07a+,o84pBe?P-#0Ipbk+$0CJdO04[HdKmp1shzJf,K~TzJQBX36GMXv^22(*$lr:5Ksg!/HQ9#OSh#5:dsF@FLD5#l3OhG?c0U!VwP]INOhEezih;z&^=IVZvkHHM1u~^Sepn^zgGyp::rl5f3l+aXMM&1OCQ%C=ra7ZeyAb=2XAcC1q8AB.7pnzpGd/w0#LF^c=T&k--3T1Ug5i+l$im2suu7*@Sl~n-89IBw9c2)dH1frnj)IwaYx]9lnufS1qsZSMhf+LmOWd(A&x~dLUt.@+1%Besc4p&qGWm^dxIaMG70m^qAC?/mLMFT6Kpr~bZE2tS$D*Y7$ftA%$kutiX00vh.q9#=N]15]xtMEfAD%-Qu%IO718C;cd8!Mm!GOfG[w+xU0vIquM8AB@8t14x*&_2,u9,-_Bka[(pLoBG_DmiTt00%9qf_rKKwE$eQvWNoZ.+K0].)5sg[C?[[psSW[kykAIiUXFx&-WAEehLGY%W4CbIb~1*70YS:pt)rLS=gk(IcMUIR1C6!WtLg_472C_AQ=!.RRb*eI3NaFxE2YPlmT+h.xotrDkx/-2Q8/:pyic88!eM8sAaSyRSdGK0W!@KhFQ0i0hZFrKr+gTT(jkspeA2I=+MvS/MYT0E=QzmfT5SudO36+FQ]eE.=E#u%fFxi?#EMD2#5mZ=dOOM1VkLW:Vhs[eN+X=ci?BoT&JM9ppISs)f5LWg&+Xs)j$U;FQ=;Jp#%U^.;w/@.//n+BbR-v0Z@~8@yA;!0cr+aT;Y!TK]EQLfCgPeKr,lpPz.~9AO:F&TuZ@TpaGY@0J(PFK]D?k02y:ypaxy^zfnUjF8mP7m)sRsa@XRimr-_uY[&.20hiE@p@hJ&%eLTJGU[wSp@kDBR5I$Iq5+rIiXoSNL-%a=[hXdAcj5+Jj0J+Z!]Vx$W*.OY5X=*Qf^,p[1y;bs)dMj6KC3I3m]3*BT*jdbtC&$0MO;.H0Ew8[)(LY88X_9BVP#cwhTg)itIDDoF]Vc@W-9htV5h2pR8h/s:Y_,gs,u[~swid=rC~/gqC(~]Pyigp1fT.$yZ][+g%xuR3KHfYn9v1ta~h_%Fx$XU8+m1yjSLFrZR)JKynvOMkrJ~FgjHO?0&=+!u3*QJHB;(M#()53m]nC/a_T1cF#81+9QBk_qnJ@5Q5;pqR2wmMQ9*MW2%rvQAOo1PHDSy=z?tm~=dRAPL[KXu&-fHAjYM+~F[ythW-6vu492P[24V3~P#ngHRSd)R4hn]0xr2yip@n/9A3#Ge%xDN?gc(sl%qk!mVN65,%sv1H0hrJL05b]*!_*8x8Hd0O37CEe3T6y/nATJ;W,hX!j$/wlmdt3Pve^[I)mF;Z$yIE]R;J^4f-o*=6.aZ)s*2@[=c.mg#)uAKFmVxF%wR4X!Vd+8vj]va8!::fs%AA+l_y5]H8Tf2#,IvjHuOMD7C-2dV9Z.KS[5aOvcZ?D)s@s#Ln?@T/2$ZrX@gGd7nxAZF]V]:W)x8am~G-y^KyMffV4v_HAX[*.fIDb2pNP0Py-afD5hh4/muf.#*3IiGI3B$GblY%)Xbdq](vEwQ8PO,3a)2B:IP,@UjPit%-*AU$[4dk6Egi/h$dz5iXa)2oe=@uGN1~%nVk;5S2LgpA(;#;1]X81h=$3nQ~+Gg&akVQ.&Y2z2~o@dU*._6b2/zy8JE/rIg_oXfTRFeK~Y08/#aUboly+S#UKDV%78hSP]jZo1Rwxr00%OLcmg;.04nBNMO=2ogt;dCbOBt,&Z+^Dna~tm%)YA2%(nGab2/CmPG:.t%%lneu4PmKlN/%]QEbk+pzMJaGIP.)M:2E6eku,S%.2P~/3i7r2F$7epblq1A_(e4f)5[H[~gQZ2o-AifQy,5(F9!1l86hLkO6Zjnb(1UnSLMx0nF+n49X7yfT(75omC9VoH-.uGpdRiW?[3UOwNiRshQDLKr.:Lpay01f~aO+P*gK0&WNFzW$*.I6ts$@eE^&0GoT=vW@3VAFC;g,D8v9W6EgBZWhewuGdds!24@(K24(mF00T0hAPQhHK:#y2BA?Ck=IcJGW57(yshQI.P!zH.Gpwj)W:ghJ6EmtvW:G~DGmt1CcEv-k%8DrFW:i&NnL*-KK?)G5sH2%tQC!N9f]NyJbVYM7FRF?:/5.kXb1#Sh70jGKq9VDSCqP#+&H~_Hpzv61GK0d*vp5SI&A31SGWk?uGIP~a0H$YC1kC7)Ov[Ucmw]veGdcj7hGkV$STicBD#4l7?i(q]XF$xLnY@ye8J#l0u4d]YGcCNz49._ew&t0UIz$A@WknD(+~O*R$pD#@I)E9M=I(MJz@AR-1):;3Gbk#UfV:qzbwxun%Brg7Ii!IclnFB;09ptczzoak49d&[s6gZZRsoqXf]JEveu8FSnK_WPxs)C$L/!UjOwJmr37OCUX0R42W_kqF1T#vgpayC6[~;isn$QC=Gg/=4G,J@3npvm!w,kthQXqzD(x8EwX0%ic4A!cEftt[jntXzw&1486(hmRt0A[g87c@++SSkq,vQ$BHKU8y1X0#Q_EEJ,kxug]Yj&MqVS2X%&45n*9KuOIj9)KokT+*4NC_x!fX#q$ub4sWNIl!.57d4=pg65S31y;kxg65tfnm^%YGf$^CA)0&u2nRKwDFMwLstP%*lt4!]HK2fI/ClMyXs3VxkbOW,8Yv)V4gnbm07Eo_0GXs2)B[m5MNHNLsG*usA0p/-&MLXYu5(mXoWNSDoPMgK/MH%zkRi=!@?3I:aX^+,bDD^]4s%ctLCz_:06E9x1lh*ki!O6aQd!O@ni9=&b5T[u&T0y,In9+3Dbgw-WOIw0f]UEcRRMFFng9,Qb4dVm&TOC#bC,^:M:wSbESb%Osu]/VIIJ1NnZ*SIK+Y%.02#,[(nQWa,hhFeLI4=Yng9lI$Iw7CGm4,Y0i4kQfM*UOybuiHgg[TmQBWM@--Jp2jlBU_1egW0HWh5*/Af%*oY6oW!/B0[4V,/%,i4evN/P_zXo]^L#bs5@&MHh9XFtMVs2Rl^0%sd~Oyh3~kK86eKm$3mGmX1MakrFMoYNu(GnycQINQ*a&S]lH.8LGYqa@gx6cqzG$LT6(T-hls0A~~-Igbz@/N3g*7dfaRA!3CE-DF~4&S(yB-@p&K+(Jc6N/TW-coMFAJgVoA=sChf6*JGwB01y.&@g[:;MFO/LFfWG9QJ]pp[O[7LC,#=LC+xc[T[Dn?Xdk9IpqZ$T/V.=3Im;Nd,xO*6[s(JRdd:c)vWQr$?xyPo/[w=c&CCRR1wc?sGvFRlm!.(0cZf]Xn+oT;L,03?WX;M/bsc=26@4d1Oq&%IIJ1vGs/OU4D-]+0)__&K~OW/q6T;1$]FLHz;1^t%Ay0FAoNf(8Rx]$05i$_R9y4%luYrc0M9nzGuUDjq9]NB?YC2p276FU1kWgd0*V4eT/E1kis!WvCV0o7rh5TeV#bV$nNR=F/z?K,J*l2KXS4tlJZP$dkOfTkpoyMTA0p[A(W.&Mu8&kzqrh6KqkgKR/+1c~P$ALi@?3KHk3k1U(d!frIz2!?2S%U(0O-S56KLCbZ5wYeXGWzKs/7T%1!qR6s4F=:?-Abk8pw#~ZM-.,r.DbCk.qS.5,yKHBmvRufI2)GKo:[.lmXG*@7NQ#,/MN+XwIl-6b%_%ph]=eZxI7V-Q$RA8h]!%X!HOLG-g4Q0i%6D0TV[[fEqLj5dhKXjX*SKHr=yZk3t^C(Ws~nwvSa7Xxn-#x-,%~2S/&[faugvfZ8^ejNm#m/,YZ0x-,f*Lq;:kOd2&+LSWJC:aZF-C.&u&0W=vA4IXfr(YEmbG.sw_hL1!L0MY8IZxAUYB=qo9l;O+j/@+W^8i*P.Xw)KIjtC(DeMMJCMxYC$x--S[G-ioC2S$wsO&ae6nl^1/bdSnNT@O*WstV~96-)SBG3qL55z/X,9U:1?pa^(TCXSHjq*VePbdQRIpy;D40S8H@/]Ax59VUPPgQQj.0CbPYuoG!C)fHVPiXw_oq*PUOT@%F7q])-OM&BYMQ@6xm$mthIi5E$rk?t#7giswKssQOQRRCQkB7g&//]6A?4JN3d4I_kc00xmnd:TX?z*uPxih[,6q).:a4I+UlG:yDOX&-0DG;.bA8b]DT0Mb67K++)aA@69nlmOB?A@1hpB7kWQjl2*ICWJsV$[Mc.,k:d]N&;zOih!.=K~~Z$Y6[ZKKNJDd5d]I#!5^1_Lx9:x2S_hgNIFePgQP*/Q59V#9I7FtRU]22x2l1p(4Z!fil@-sq*MVkKb(LG01YP6(l+oBM&40SlT3&j(rAJPNMT_7q9Phi1VsZ$ponQV)f5dTiVA@GQIrrgAEK$Gbc!Hp0i-k!cu,V;Gyz:AkEp8Y/=bEU7fGlhfUAWCRRz)@D2N7/VnG4YCX)-ZX%~8u(l+uUw7OD6R+UvoHKl&4tm#mC&j2e*rGHH+RShZ+E8,-S:0dyNHkJCSS4)K-18GzNKnF]x(x510E^*jmX-69qbgzMG02*CDL/#J:gay*vnE*]LfeEEV5CB~+pedz6bOAK4E]F(eEARnL4Jpt~pe~j1bOBu^Dxd-s:2wuc4JxV#0i_EabAe4DUjoBQG?&7U(v.K,hy*%S6G~uF(x8AWJOacJgar*M]B),^rO,!8G[a$VE^*XQf:MZ_0,:eF(MHm~9snh!(&!pg8eIes8du,~5e+V)L8Ziy05qzAl*FMB/Kx3sZxw*jArK8K14?F*2pU~Lrj)_XerZg4(x]82N=Kx93#G!B0Mfpwpzi;=N[uMLY$@QCf/B=AK_]+OPy.T*E[SN8mGl5jO)i24L,UkCuA?jKmDFmas/AF-RYy?((nnDJ3m[+Nq47^49YTT*AnG*~ARR[a$b+a:ya06%m.hEFi#DOR%B!f,R8=5fMuMxTsMHmmbsDN8+oDuNc~DnS9YX2~qUtmmKpjSar~^0d)B$xGDL==X58)BiH3w8R00yC0P*pV/9tsAb)GC?U:L0]FJ?&hrsM18#H5!0]hM@/F8iw8gqZUE]Q2Gc4gOF4MnuP-U)L=7R8if%6Y8!YUI*kZ[TTrT~0=]sKKwD6%0c_HXKvz+uu&ZhnH3eHyMv4IH9QIKiL+cRKEkVF,LDV+%RdpIts)nINRG2jiMuNepHuNS9,c?9q!ho8FkP_eb5CGI?cmx[SG9YRj-s@dz%Au%jk?pKnh/!rJgQ(CFP&FFLA]vLmP)KzOw1feuT^#U$s@HZX0d)@k/pyPAMv16FM,&uYgMtI76H%Z#H4D8,Y8!bK)jugBbx1x%s4J:fJwZ)U81Xeoi0YKpK=C&rwH-Cq/b#Ac4OWh*gQ[?mhN%aNP(jr[R)T_7r_P9J4yeGo0o7ngKsv1ekq1.)2mtDzPzKdusw%pzltmX++$gH*wOgtwge+JE0z*[DJ[9ejAn?g!4yi=e0CidbC/RJf1FC#t7gYHOKpj/U)oO,[KRHoB)g4gPNDARVs#Q/mYM+3q05wV/0IZh~Q&orqplXx:sj5NXghUNe161&+NSdd:P!Kg*@zEVgsZaw]6k,5^05wgx0BWCvKs8w+PXdTgpd~-xI3ge*s!%mZ3:1Kg8mt8r2B@j7)hU4pRNKJ,=d!i%RHzQAQO]Ic0ve=VKo,;%D!QZ*TC1u$0#H=8D4,6j9#sL/wNHXjz-#CfNe5Kh-OdZhPof&9K*SYwbpurUO_ztDR)qmIs#QQuO-Vr.0BW/V1t6fPA?-k!L.3ZT4O4F+168FK)gUbq2CG0o)h&pEhO1IgK,DS/s)nmo5kS:yXeb([tw0dfRG@FDP:DeUd@dJdRH7lO8l;n7friLHPD%hq&/u7nJ^G&Ws!#:hsRy8oQFU4,04A$YP(y,:A@1zvMmUrbAUdTrzyZ_Lg?(Rlq/~A+K,E10Hva*XB2q,vT8iq,R]d11)u8li09LI)]+hF%RW*B7B2KMA?a$0y,:R-yXi=[etJDFtt9~E=7S*UL04_do:T1w:)v2p7R&&8sKy[1&r~n$h)I.^kSE2&y(ZxU$SD,:@&@n.iTj&aE8odBbQ&*w@)tTe~g1WsB09RJ3Xo?UYt;&dj1qgr!dJ1aZfLLnIf+4Fx!XO&6b!)3Bz=ZQXphzaH0:lv203BLHB7o_Df-zYE&/ehBl7JzrogrY.YTr/R64mIV0M)+$kTqyL2qCM(Km-].2!?jjAl2ar02-MG2CeXjfdK(1y#Yg3SE8?Qpkzb;r~qovWI+R0YRqt[sEez9W5Gn#tHKvntA3~p16KNpR)dB@:[Dm,f/B=BK__i[0&3NS025cBpn.D:1rQTg7g+r!Rn]Q+nxL++u~k)d!yclhRUKxU$sJ;$vqxBS)+&JxI:*I9pmmxE0uHlS00Gu&]D;Zmvp=$_)=pz=y3J8luCU=L:k4$r)&Xs1n.?u$v1CMb#=-H9u_XqEb(##04zpO1);x[D:mO7B1/eV&0Cks8M@835C@2qVRYO:+u~0RKtbPKf0M-mhLs)~r%;)ACSg0zRn#BbJK,MS]16bR]2C;[+16hb50jzxlWA%?fVh-cfB5M:4vjIXNtT:1Ui6C+THt-^,LJ.JgML:0!ny9w1+tdZMX+T;8#ZVR2)+#ExwzEN20oG~;fa=O/5Y]6~wU2?8Ky[,!nu,pwgTRn/I:iTARn_;.q8h~!K,OXks2a?u39N1EHI2L^W~7+[;hybDQBc,4(GWG7Q3F[p5J1*xYDyZ##X(TkSo)^MhO.xuK,Or88qL[eLs@T,pldY*R2?oh3W2QF?i;&Au^y4HHHrv?iwh8dfGey]?$/ZVVt@8O:oo*jO/h5;0KXIgL.3ohpn&TXi2w&!n#;dE16islHH*CfYa4kHy4=)vms@&Rs@S$p1^4pw2*It=RY*0euYduq:vaHi4Q@_4*0%8gYfc#fKy^Nxes!k2*60DPYi^h#Yv5E(*1tuaEo*fI1zm1_fTOL^(M5HtswxAmg0KK_R8$*VLE;jJ4h5?NTKpYqgRRgPR5iK)iiWpUpleWi)le5&*6515YhO@y0M=F2sD[&tL.3s,A@lig7h3rW0X47G;1JlG,BbkDA0mJnqpdm6rv*n?n%BiOn%3T?Cbdcmn%3T?rnf?V1lH)PWY)hBf,,A#?-Au6R0P(xWtDZ:XfZCk;NL;Ny6CJL:$C!n9d=X&1Fp~j0/3Hu02Qv,Kmaw]+66Ybxj+$hu70966RtXob-h@BK=~OHYJ#=A.yBSJx%jI(S6!-Eg6p(FQEhUHs7mX#?+jEFRaMtEQB,x:03CI#0Abf=q(#;1h$!o?Sp*$+cAx]Uu2mHc4R(M5A+FR;P_e:R0M^C~HQEvoO:w~hAPKJ37hL/!r~qq@;NLKq-wTEbd-+$*U8.^DYm?mNEpzG+4RQ^wYm9KM)C9H5$[UKCAoWDGO:xH8RM$4~Q8mgHqKU56&@vfh+W[r#xm8g$HQI.KHP667O:vI@$?a(0uFyd:/H4g;+rkVQXhMTr;Nw0MbLy,b8tqmMgIuDlh#Kt[ZN=h$w7:zbw_/31lz=i0Q4MqZXriXO3lUY.=mY1q/ha.v*pjN6xl]l(A98:Wc5u4mLlp&G&!7peYqS70xd(y(I)D_i?N=AO/f&3[e9]2A*D52fy63.JuoPk,,,Lo^b?3y9y7$3_s@V[w)C66Aet-vd*XpCM8udU;Vb^!49eNK=&?72h[Tzs3zhOXi*Qo#w2E9N505$pm1vb4vc,r(H?rGw4?NOo$Yk?=pQ(vcEEbH@URb6@h?-cf_*T2[4S6/,Vs3Wh=K_2/:4!.fS7hd?*9et2NYtVTB0Eb@xfGF$q=*;ZseyHoruT/$IYu_&)R5kjEy7$6VNHzKjD2BgL!9!m7=55emdv8/VUZDUDuYW)T0Bhb!ufR_.uYL#tYs[2d:YDT(]XhWM1~LGe6a@&E4SEWKp^5:FS6@lKD]IvO0ast3&~=lM:H=2-p!Ebb#^qHbU3:Pt0$TM=TI.ewppL!Z9t!K.bV%CtYtHM-6%BrhiLY0YqHEux=I/;XkVMzERZunh[iLgI=4!Jd?/Sb$*QfxRzaBvZUihFUhQCll5Z9:6EE=O4=mMwL+tv+x/^F:C]Zv5LU#hCQYxO[?elV~AfUy7#82^%bd-r(JZQy~gya/JM9z,;j*QgrwzYIV;*XRNU]1FiVU!sbdUi_0^z3G)#U3!9sfv.c.sjork0Zn:PAOP#tUW6$%8vQ?MRuCY7?8&m9Q(vGOnCHX*4jB~JIV2r/z43ME987:N0J[)AmTSy,go11EHBgOuhRZ7Ku+U-%Y!0HU39W]pq9L%?QB*b:XaEkw1%(0F*lYn;8x4R8utDGe1YL%WsEx2t4x-QIt@6hbO=?I-t+3EVI^Lq_RaV$&s-fH.KNVMC:=[)[ZGwm=i).7HRaarE!*&HdVEQVK4#7kh:=AW2VB5$5!TCXpVTd9w:/i)/Lt&==*dQ%M2E#xA5ZG!dz%~a3w*u=R(0~TP9tZ)jn**BzKoeoAU-(gw0+0#-HAM_AhR7:yVRe-l*ggSUL9kU-1hx-Tv?EGlKuchPp(5K2*-Gql+r:5qC].Hn!&OAsKw7FMhN20ugYXbd!8$,qHVObH39!&Xpx8brAwjUv)o3-vRfAyLRfAypD60m-!$n_&ZHl4:Az%R5-s6?BpdqkrDr@($uEDp8tFY3lRdxy=)m;+_9*7$UVal5X1yBIkb4ma?8N%!g3](Mj17L&lWF3MJb@h5[fG)xDy95O&1/uR0K]hYI-J~]bCly@bF2@_N5!mViQP]sgpeXEhd[1n57vdqY#RsB08x$T600G$OI190V$6,Kr*r=-x2E],D05&/R8)AdNyA=mus/FO1SWd*?:DZd!9RyU?k_3-3zZF+vB^Qb$0/C6/:MgN-9aL4/W2%BXQiK#oW1=iUv3$S:#:pUyC@I1-*tYbxv3?uxuEqF?7h.X?06P?x[s@_6i^Cfc6-Txp[br8L0zd-^3cDB3Q9w32@$Y;QbHPJmhQ~u.hQ.0I0kLiBfNXRi01b+QY-j:@Y+r%?n,d,gj-6%tf^LLafF]M[2oMNZ2yhh$P_sZ*u^Wu!U5.dO*r4zQDz3*tKo![i9,#)s09qRqe%P4gi^PxpU.&~)?by#.gTY-kjzJq=69V0dLt~.wY*s[;n,_P!5jHQV5jHKnP&O_/sDf,&[~(wY7;2ZU6Jmg-Ae$8c5CquhfSVi]K=E%I.0/~+9Tg3WVyL1UHYXK:#kT?~vC=GCb~:nmuE$kX0NCn)8ysn1#Q^afv3:vsV(^z8+k!y=co9QlJcw*np?!Ex0Rv)y2pb#-L.3[:Y.0jy8xx8uLt~a8DC^?0tFb_iJrFi8:/iaBihu?iDTDwWp?Q(!$4~?/*y-cdD%k[8a28-YXn+cAg(k$ugalJ#5Oydy*r4Tt0J^5(Q6Lp!2Ot9M#^1$e*r,S*uFF*j71;S~3hbXi#U$A%T8bMd%SDBDllo8wP)6BpASfFxqq0H5egJHr*($5D4$Dba0of=40*(qq5)R1+)DU(?o(hAqcorKYWuPIlu*3udmXHW+!4N.VG9Zbvl=xYKpV.[Qz*qomS?xpE1VjKfa1D[+utfu8mY=J?-S:c83c%SQ1Oy$D*&wK*TmnD.fEy/*STfQ/$y5Y3z#.=qc32::7Ryio;2dQ.80vsnHcGtN6gEm#6xkf]fUe2%6a,C]prNwHR1h]/L3U4s3IQ7:kN]A@paHT#]S,D&vQR?0Hcx.o;3YCa1xG3.I)X0C6e0t%=F*eRP(cS^O@l.Lz=U&&EdULZf*@z9d-^k!XQ~0Rvwcukvu)_V;DUGO%;F4GTQpv@il)u-?eG*lZ:X,#;Di0LZJLUpwr#u+&9]X;vrqt5*_s4R(ok)ldLRL@&s7z6+3FKE+dV~QvoYeVRTpOa$@h5mKt^c+qMeyfQCnt!qY67c?#xaFZ:p-7;DY@K9h!isu.Y~zc5e[Zwr#ycc5jeWpltO8KwX,sva---)m0sy0tl(Io[P)7&F_yXkPL@hXQCT3;Da(p9h!-&D(v(WWnG=3Dy@58$U8J11]K,l:WJGlIY5TlU7K%E7iXjd0@?lu0CsPx?jl]A%^Tt86cQk^f(vZ$?#L842Z#%7*_gW,*@!Z1(o.&o787RM7Esyg6iu6NQA1~@s-F%B=m39.2&%5lhRwI22F:yas2ekY?pOK+GlD2/LBk*$Z+wBXzJvjGkQH[q)G*M]=IhUkW5n5=W[MJ13JCyH(Lpw7KF_+)wABgPwu*/-+9L3krqQ:WBec;z71_.9!Vb~((NrC#J_M2gHuVPDng9ygAIU+sqOQ^zvh5ps0@[6vKn2.-YRWFtnL$R]s0iCk6$MvmX[,s@hCEOgirYnY7*X148EvC)in~YXH4t[:r-4iW0orcRBJCeQ&-]Bm07q!s;HhH-8%,,JmuaY^18Dt~fC02o2GIu-K_0s1LuiA9n;oE6)l=B_iYNoLw9rs;wwi:iuG3XjRoZB:3hf@N1]K.BYKYrKhd@qfF4I+Z1/;x;c9-tlJ4e7lEwp_spsvyS2=qFk1$LMUfR52Y#09pR9~);c4R^AMDYSiU6%%Qxizsb18~]zC8%+e,gK4UYHjTXr4W?Y;qrkCN8%.SRv~BAuZ4[nbv~A$1Z8U.R4W?PH0J#uF09~Wtpa2@9MF10N18DFs5e/ch!P+43(GzHc1vZE)3A8^vKuw~GfC6na?;@ZkuBcAcwbVgPR2~2$ZBcp~)lI3*zJQ~()%5^^;O(zUyHcK=R0IcWYoLQ^t,MqRs(/Ev)%*YrA@KL4lpAY,0Bvw20ownFuY&DP;Q]Wlovxq)F4goDcCQ;YBJFh%6.w~NimSC$Zq&zEqOR2eL/.+qehRMDYWgF!9jVa/+MwhW01nkf&-WM29w56].-Xi!sX!6h2@31.eO--!Yp5%/s69mkA+?vp0d_f@s42Bo(LhbEeh8tp+UNnbn@Wdf8&_^n8&fohYl1W;C;r$?vH[U)ZA~yBA]$eJ18as30kwPp1xNuRf&;Z8D;=679vf4f9jcpC2WtEjpbpjWsO;@_cDQp/uGc^D0otetlwGOBpa#^d-JZ@J+N,rOF4sW;1/?;xYIC4O9jY4F3hi^P5w=:=wx+towRn[[18b/%0Bv-=5Dl(~qK4J/Ra7:wYoG#cYWx%f6Kiw:Q8u~&O]wNUsG+scRa7:*@=IW=0#HM0qPtgy&/5Adx*![=*HC0O+Uf]~8&wfN)!.kF2S9)Z+P-R:p^#LZplwdbbPzVLu96?aYH&pjfNgXG1sEivEDfp,P)BO-0uI*#Kt$T/[U34/7(f;l/l_,S$v@0!5HKomLDUi85fIv%J5!trKm:NW0H)UjBJEIkQ-^a-pnxxGW57h(DYa8,z6At-ZBzu:Yk;wyZFB$/wkU[Kw$&9~cFLryLu@.ZfU0e=91$I^ZJ$)zh1)8q04CW*+dpjn0k%*8uGv;Bw$Fx2U9t_mf_,uTQEj#i%8j.wR(8lDs-joq)d6.O+5[/=*-GMxW1a]uQQJP7q=_je=kMsZwtx/VwpB!3UAC$N+cxw:cG:^?cF(~S;VdSADYiIDP*rx;YO03YWd&8++bDvYF4-j9V-w;(;VoVF8)P1WL[2&t+6so**+f(_wtfhP0NW=5&[q(@A@xJtKn1qgXp#/w4,x?_ZM6,uZMK4^t+v$@Rkqp!=Ex($pNOv6cG:]#j=v]9McZho0K07gP#bKbAPBo]pgU*Z?#NVBpMoyg;T*83L3Yog/&Eg%vZ=.rZM0Sm4Yr?F3AR*JRSmYNqM?3XRaiFKqDI;hNl=D/C.fUCRT6gE+8[#[vA^R^4YTkKsLt6=+8bk=+e8F5n^lfdWdf=0&kCp-729Oa0Gn+^18jpLP&UT?K]n5xXb3xHPXGkl+Zg;?wlKgfQ8wC.uIU-.Rd,sFBChLIqNeHkwGl&g)@]m?x/-~aZl8#WH&@w;2I)Z&Rd,4XfF^kih@30kC=H$yL.KimN~)&my3hf4cUm9[4bj0thzq*V)&@T4y44,gbpEOXsP3:ARSnjNszbWeDm$j$st)N&aZq.kbo~c(1G,QL01eWB(E-5YfF07V=DLr/r/kYw0NrlrsJpEIh[XoYS[zM[:re%EFv[NN;v8/F0A1FCh%36(P!)Gt$SAJsNhRGaXsI?qZxvPD.yD:2rA1xS,D&]4yRA;KZOAB+1gfpNpLa$(y1I()JFO_$9n.Qf0o?^a]C7t?y3tp3F!HFQQ~_*Q)[^nV:G4o)*1U)gx:QhI(nzR@x@tm02X&wWu.o.~KzC1ql:yyd1s&4p6n9O%RUOiVqJz49WkCmZM^A%Il;QZmbgGE%8:J9~K-3AlsvD&M!2=*q2J3F0K-3GptedS/MN=U6umWzhd-vF4)9N9*;w::rk9SBaA,d3R,8:SAA,d2^6gNr&l~Z(Zr]V~14c3Ai0lLryiMoCQ&]K5y!2mZ-$^7!@/mzQh,6^&N8:i3!x@oi~fWXLs0lGj?qo5e5x,sCJx.FA$P1b+[0lHFE5DnIXAm-_WhU,w:19bYL2I&$+qn#2Upl*&E)m2?A5~!/X(N%X;S@(U,/_]DSrrrRq/^HNxw?_H!cTd(uqT8)S@?#-S:r=AH,Dsc/3W,z!!9cfITB-kT+t2[aDNze@/^BP9J.?~yx/]h$UDluj:E]$d).meTx//w~r)Z!nHtGK86m8S&:tVM;,6#w-HtR%63v~D*u,m7:z!A4vpBHq4ka#0*3w5Jz1,g6yP+imF:s[?0:HR7Ox.TtM8Fx:qkwD#C)=4oBej/f^n^i6bttiUwb*hS+m4!f4r]cJ74c5pTDY]ezR1MOqpdfCQwUrZfPpE/!:HGmVqyp_;wFoy))~c]:)Adyi2I)c#R5w~Hiw5aMXd9#+rDb5.V#/x-Z$uE;.UtM7iov:VsEBT~pa$u-Royo7JEq/M/[c#GH(DwN2J2N25Z!2sq8p[UP*B_!/ztro=_as@5RlzA8:Zco8:h&sh-EJ[5ZyinLv,*hp8~j4H(H/:4(mVw72Rs8KsQH0pc^)(#1J/H2mlS$-D+h:eJi:,iiYb2094&,DvIu(:p/zG,Dn?#8:LiL1:I,:P0?1)@#lq!b)W^6Zj/NQ2XvqcARDDbTJDT?/_-ASH(G!u/[cY672+TUB0,:FAOX5~0#*S-P0^X~6LkHNQ*:gK6y0E~0,LP@x.TR~H6V10gTZ%3H%C)+fE%a8c=)4Rb)pfvZj/,gb+sabv&2*rkB9.p;,UhxS9zc+M^k_a6,Rh.c%X:y8@f^z2Y8;/D7(c4ngP5x=mN52H.^zj?8!Q?5O?Z47kQ%ZcZfU;=!lNu?FUqW,Y6(8;-q3?hX-6rF7Z[&ExdjR&-i~mnkqZT1VIsZYJd*&5kUdoXaMgXF-zm^1s&sVR0nvV$]-(%Kn31qASye_6jykt6-R$kd7/t$Z#7XvHE4pMJyhO4yihlYP3DM+3B1u205?&vEkk&5Kv3QwYM:7DNdZ9KDk5(l$J9XHi1Gj%0F;kY6L=2v?aFVOZ#3Q*/75SKgAhOs0lY.o0d3_hpe;,6L@l^%cnA*jd7$qQhdotSE4+L+fIG+H(E(lNnkpl@=jwxGcZ#4k3%t_pcZf0oA,q%p;-i^+hTcAa*lpwW.MbWjhVeiRR5zN6D+cjZK=:Ndil7Gb0R,M=C;Ffns3RjQHAO:t-((_cynPl8LwTy93hy-gQ4QvT2#LJaFcgsT-(#b[Zxm1s6L@G28@a1C)D$29-,VYJHbqfg/CGh^g?:ge$HJqM2sEf076$PLsP7aY09SdUf]O1onuzZo=l@EwH/2MZ77#%IvH%A0c/%uyE4.Vb5O.0Issp=G,fr,x-g1jjP39WSBY1ECs-cj[RZ(5[pMt5rH[*$1F8fgwCEsWZh=0gBAO[vP5fgoZu%d62;FCnS?XQ.P:~R21eX1h6Z;sTTP4b8e0[HYoKofnSiz4r^)Bs)f+K3Cj/hg-yciI3u2KhliRCn3]s*d^asPCJ4s/MtdRR;?a@?3POe4q~b$Uy)HfF1I#(NL_S+8[mm&%sf5,#,y^3h%TfR$ca:1Q&d9q6+V[)CFDkLJBLsYAe2e;F1FyZQ[WcysEdpl~#AnBF@1DtRTDXwGvl,x3Hq[vZ_WE6.2+L.#)zCeE1,]ZS~Yw5#MQ1Fz/sL/nnb#)FZw*/cB$sch83S=35r+ch8C.=3mw/ch9P#cf~ys+JFxE+rR*KXhDa3p8!GM,ztFbeA~eR[T0:t9rNmr5#K)).w4&a,)f:e8^76XK-I~Y0tWj.RZ!n(XdrK&pA.mf,)I1DZ/V%ZQQv3+Aa9/)vu~GrW#2CHLB2iU[XGk-[$bcH,zW%%hWS8HA,-Yf0RZ1.d@:.r&*&+:2KfPZL3i2$KsV3P/g~LEH@Ct-?XwD/H@yNg.QN$c,)evx=sAWxkWKN-1AKs^s+-WqP!03sq97aXeNsbxeWC%rZ.G)N@^@r,U@wd-;NycEfoiJTo(enXM_52Es@(TCuKBmBSA1^FBfc/K0pC0lC.DIL)B)c.jw%hlyW?-D2YsI;x6Qo~9rBeB18.Z79rNib06XOnL:1p?;OpNDeWD[UkVFtye5eZVKIs5gzI_$=Hu&O/0fygfXox%Ip9DtVeEP+2Hv3i?;~r%[1a0%-v~BVa&wv4M=3cU,UGky/H?=F#f(H5Z(kL72%BlgrHuP0Deie_4n^i6f;I@Cc?XdYd8^48F2Ko4[0YiPVs,kbTwNwrA&!~cLmIMJeeV@twZ;sVZUG_m92Kn=WRSou[8^T2a4fZ?Q!M-&dRt=%^%E7+X)mS&m,iRT,$gCUY5e=bNr~$s!JLcUo8^TWaP&dk[sDZxG@MmT$zR;s7uolW8pQtEr/H94p/fV-jjKUxrJ@U$x=GTJEgVaNO$O]8_zR&.S*#ZCo[%p!9n^J~SVMw5F@yBL8IpBu*zB%i=hWiC!6yIu!qPy)0qC4l]v/CkL@JRWM4Uh#*3%.aL1$WwjAg/pGpa%K+.p5KB,zp$Gd_F_;3%*1b08R3Mf&g!^8][!X09nX=1w]a,7y?PY378cGfNzWn6yH7,=Kb#KW6(^W,yHLNEK@[R6yIS$/rAD!Bwg^j/zwpPnGj9$e0_jw0B=8RslGw#?Wq!hXc0gS0XNu607m&hK^wd#+9)RZ[#;cAr?u)#]X$URH^nUSiNDoU6gT/JLw.wMRSo*=K;FDY[U(dB]Zs:fH^l~02L1I:5jXFu-v#R.[hc7FZ_n6Szc7%f8~g:^4g26A4f)Ses,au[L-(YTr~+?CA_0N_f(gG+?,x].[l14FZ_k-jH_9(gpsB/Af:i+D^5JW*]rDn/ZTsMc]D~Prf1rvx=6_Kjeu*dm,=il$-HX4I]SXD-f2aT(e*6Uk,.b4MqyTUA?-S*(W7OZEet=%nNHI@w,~ikFZv.WY,~/7_,]:y.yY(PNMc;WOUHfklj1;smL.ARqA?[8uf-tUB9sVE![]58&2LDkl=6dP%3J(0=pqBmdeMMJ)exR$r&*2nTyY*f972oPAqPz7[QL5jn[U0l;]Xi8rH^n6y3%_JxK]xu!fSdQ#[l9d7)WsxS@uv9/P5OwN6Mp-.gcE*nC-)HJf*beB=Bv,?,:Bc3F8xpxQFrPffD6CWKmm99sHiUg]ZIwp:QVx()Q^u,z6c;^-S~@y],O?3]qR*CUH*a&Bfro?H~3NjckjRyqC52wz(aoe05^UfPXOPY0l![O01f@v,.-(TC.DLI[UAgzkWdGHNdPzRN_%uF0pFrPckhHi06YBv9s9%_FbW^66R-4@Z@E%,5gq/BfCl~Wjs*_9gMv,=JN,j[[^BVm]Lxiif2aZ*Z[A_tmwuwKsJs0I=ALs-8_$Kq=6dPv2LAzQ,]uGifSEu5Y(aPD0EYi)-l^5I?-K2he)tF*2LC[q72l^U1Ac;Rcqnh*D5~$./pb+3]REKT[^6?*8~ssD]::sF=6,S$7%;CsKn;rB8~l0cLw_$uh-Q?zP+Smz]kIU=]ql$g4f:)60B[hE]!_/kesMqz0B[jJF8#N%i=(x]Q8)S$7k,1()J?&iG2o!=hW,1$7k-%O019bfZ_31B9sYs.BfroP?PDmOd6W@xG2kP/KtPGVP~YH)]YVKwf2t=uZ_pW^,w:z:loA4OQ,1qEr~$vw8aMmG2pjj+H~4d6CjC[GH^XM?!i?9;5]d!8D)2B/CU@6DqKa=eJr#Hl9QAkzsld@ToCF;#]tLi55O=oK3&22;Zvdx&7XSd=ge3uZBv1!^h$!$dJQR2jz*IO0UIKtE2Lt@80-^B#(MjMw-)0XFP!f0-0XPqWs,nCNG+@sU2C5+N0q@A1UIwBsfS]2C-XoIF9s@Q-fq=@d20a1-P&gMj1A&1dqVN.!0Rw=e0&p~;I1dDhI0!rdDha?Qu.$T4MO1hi00#jCif^9YGA]uKcm@CCs35!zH53Pd2CN[(z_1mXI2x,drvpGh0N[i_02~ci1A&4lDsXiarv+E23a.r1=D+F_1yJCixH?KTa9[C09,s#WPI^l)!7#]h0601UQ8+Ka2Tlo(!AhzR0R,UVI4FP%!NZgV6CMByRGtpJ1:y)0FEF4lK^_yJ=B=PQ4uB5=p!EPAQ-0y^i=^;@kqrVURRBYSgP-g,a8v~Y%LXcnUjz-d-VOb~=Snf]T7VoU5ye$@P80P[0w)PoK=d1v$fyqs#Q=.U&p~)kMi~wfbAmuPQ,WuNaInXO9u^P3hY9fnMimsGV_e0/0m9RS061D8A_.R.Qt*s-kO4SIz?lT*=DzAT1%L+$0O39$f&lQeaGwkWAQhs3,~+-Z41:Z!1Oa$Yct^=T6XAf71T-ZTARH&u1mQg5DZ^1L3V3RYvLVA&?+KK/9-$~8!@,j=IC[)laNooP:Z;x/,vt2S-pif8oHZ0xRpIIYpd38[MFWPa4;s9)hWet1rw;EQP~qyRDx5t8fE+jK0Ztk[prY]fln[DX5yQoS0XTY!h@4S&L:1wx[T&m)4L_2ic!CIrH?2lq!+wCgLE)+?2rms-6nJ/2pf3+WVFlsp3ZT3,0mHyi6nJ@7cyEMN3cNiPRab^ig0gV*/Z6gEP9CoeBg0izRbC#5j_7FIaNY%oaLjn3g7D2!hM/4;ygfw+6NjQGhWKR:gr*n+JyaWpH]vKf1q@HhB^+i76Nd39s3#9l6Nd1LIB$YLAPNZq5CJ%7!@^clczUQ4IB&&5fV;#Ttnk_.%nDH[IB$S(K:(_,.?fPb9)J%G!@fd9oFV[NUK])_-l2q#Lx%kU-h5zVfC6y!ULF@,py3oz0)jx]8V(hh0C4n995WQ4N&!JA6dWJ^H~.F?pkg7z$ce*z#S=0_iU1rp#88wt5x1%,#L_v#IEo?Pp~TV?97W!M2yry36b:eWs0R[BeFP37BjAa^JWW+joJZg*R1PA5h$wM2=I;+LhY^co0Zt~Usujf4KoB?ZdVnVr0wQr6C;K3g6IBJ[-wm7/ClgUs1Bm*tA@AC2@$5#d/=3(hN5Kvw0pft%RRMUJihvIhBlJLcoJYh;c$l()2NOgAK-miu-yxJxE5v-iAOnf0s0wj49-XopL.O8f40;dvxR^2xyhp$RJVxFKULn8-P2v:riJ~aH#C/5.3/$#(1Q&?cH8@VnBA^%zsDwZs1Bmy4APR&*iE$qUKscBZ3J()N#KBOA-y$9Q-x@PAiDE;+#MD)Ic#5JcE5ubrRZb;Lh$+O;RR(y9CaNjK#MV$/57Md$ULvCLaTMhwoJZgy2yq]X?g%d?A-3,_3B*uN01hI6zo5ZoIEpxi7m0KQQFw^FfD6Rbg7GjG0A3/Bpeped8~@)I97R:)Lx_hQh&)HsK~#8_Xo8Ou&j1nPO;e(6N8kz?UM7gV1H=1S1UQe14sn1i2NC#jo5U&L6F:ks?GYC(j!*_P5kPp45.obHs60oK0C.QJKprFThyV]0KnIBOf)oS@6$BItHbi)a0s-&K5XTCF69fTg-%cgwOyLDqiKqe[aTNqZ2Z*AmP&kJK@?K_xkHH6s+(l7%0OBfu2nQ2Dy=FGS5WyM%#65~HpP)huIGVge7-HcU6Al7E-wq_I97n)F063Zg0Iv~5@#8wY+rdMK[9)WV6F~!r-%Fj/aUWF[0OD$jIF[W;7l=z%0C67y=Px+5kI(~%Oo0G6MIb61kq#k&K=KD2vN#A1O+$!,#2@LZq5-HhqM&gUMGymt1Bm#7C-[OOCZKT+HugXcno$Mf+rm+Jc^]k9h=x:2A&&(IpeGYvhY^Nk7l;r(=M;KrK:#;J$OsP-01=I~5e?~GloFsy-3LF%K#9aL-$VpY5n([3swg~6]S]Y.#MM[bd@tfhP)G?Hr~$-n1vs1X2pmVmFcedQBC3LMaTP;4oJZ-c5KbbXqJVKUIEED%N~ae.6-$HtRh_zv1x@pFvW&c4bY&,tDzqeV=pM(5IIn/J%JFto8RGxK)QRH0x&RBs7e!XM-@3h^-/ff=DDibwRUR&/5#qM,P.Xmg0K8Y#(M96Ex~hxC6+]4dc&duG3&qeu5O_Jp00)bCRRMUq3aYmk5K,dfD-@D&/&8kgRRt8]N@wKaRh_-KqKn1VJX9PK1md9xD6bb(RTkpvJY4A?2aBwT0P$8q00)YyA@5#-Kwc_tB:-H003IvNq6oZQyZ]G@mQi=E1RgG+KnII,RS^f):VPj7T^gD$i:RPHR76G,i:Lx^adi+A4laTK+*kEbejuU6[p6?2h(r?LEA$R2hZjT+-84h,Tc9Tu#nJ#AIH~]v-,K&V7mC_!K-r3D3P3SL:Vd@4!4(AJx(FOpT@@91%qWPwRZtEq--Mo;rxidEDaC#O#TSbD76[mo/%VpZ2aCl)I94YWyj3[+U]FY;r#(Z8itsEr2NzL80OINhfE,-/1B#z2RN_t]IIXxvPAZjEbKpfm2&#&4(LfF?LZT@fqMTOTQ-OTl0OF@+qNf*7P*aNfPA&qFsm0ZmKsdSz3a1x9L]#GHq*UU+1mfT.pqyPn0mW@TfN=j[$h:FbRY@hpHmE7a#=SU~#(t[!=s4:TP$A/JXsA48ZDN7rji;Ab=st1u9y9VFZ?nNBrUGs/l^=&LZRsrWw1l(9HnOVm#=SIGc,o:Pc+b=ZGCXBOK_F+eXaGEAPb2~31IFGl0eIUeKpr*ZVG,jgDvA#q8&yE#8Ttz+2N:#yC~/N?89@kfILZX42O04YkvPwQpdfLyfCm_3Kn?qT5&#Do&@Foa+Mpa~8AL!hX5I(~8$uu)WC*AaWl$F5n^cD/pCAiy#yAS[Rk+%#4-und5#wl_2ID@v-sM5dn^c/*Z7Cq_jG[*M9A#BQVB-!G69*eYz-T--PBU*R#%.w1akR(=8MlZ4Hu8#x+GIfE+r$t!X@Z5aZzKTYB=qrYMFWkXvY@#[P*e?!pQNeAc*,Dg0me]BGCZ(?ag+jHSB-/5BJq^*1y@xzDuVHq83A+-INAsgjJwp4PBM]GIL*8OUOtqOOUKz^RpY)Cf~&@,)dn6u[YOT4chyKZc/~[m2OmTL=!NQSao,Gp=y&dN&-ySA,VzPRz?I&dev3SJ.LU]/ynO?($8GWo.vf7Hs1F_@MFr!i761.&ii2@RJWy?rfVFt&?,&j(K7b(c$JJF1bRMFiRpY1_BCj1(R7g1bARKqT&-U5.zKDUxJM](Q2OmIARpaQOJak!5DaSY_)loS5K~s*~qH)[Ks&U?83CF,%$-W-m1Z3mrPCITnoQLH/VqQj^h$kWNk*d6d=,+b$9!9FD.RJ6~h/(IkVDb/p1CWD(pa49LHWUYuLXZIRaufg@xewp~Bme[EvAGC1i?x?L#U4ZQz@6Y]$kWI*c?U^*6eLs=ek!ja3VN%?1#Uv_?jnbp$k5~*31SK($k9M~c;uu]WPp;r9zX^;AqTvJ2zeTp$B/Wti4l1ZYN+xag,_)GA?HG3Ly=SLay5lT52UClax=ir4o0GY0IZNv5JQonLy,6,r~$~-033$i033(HK^nbg-(!MsFcg3/1cCr?8VGV9W5iTBQ-:6zpa60-6#z~~0Z0I)LIQ#o$bCQ#g+ef)4+oHg=,.#U/Lmo*4nnUWIS4!f$T7mSA=xs97m/th333z!K?]ZsZbA,OFsTAWkm4!G)KNJbA5l3E8+amejVK~/kgTYjoQ*?ioQL2bPC~$d0&+AE01ifoCn4z(avlYsP~:U^sB#^/RYQ:Y[Y4AZAw[3b$bKsaavOTV9E~UtSCOiS3i35o2O+npfT$AyKL7)e$b10g$Zg.(3cLuRgdRjWK-$SKhzBD-VF^[a2SE^!uOU=/6;qzfB99;N@$kPKBUMw7#K-0C1mrD+AqX5mIU0Z[3ZOv%1O#](pd5n)WB?l.fG2/sIR[j?ka,9@#pEF8q5!-yAgLe~K0pQJPDToz5y()GfnHXs&^Xvd](@vRa.CVa9#)]R2PyFu01j5DkORulR1kSua,t6=kOAd9fCI[xpbsgx1Ij[W01i=!/#9#Jfn&,!J^H_&Df9v5PEv;Zl/):9PE+s~KzUEp@zJwGD?y36.!Yi2Jgq;iyr.wQMg/5=l!MiI3f!$1Q5Th]s0#A60Wbw./qenoQh~_r%6$+HSCyi(IRK;#VH7z;a.oH~RuG@~0FeL/s0+$f=jy-iQi2C5!X*G+3(9y#5EGT4KsimlIZrH*1C-y$)a4,bApki~-4~bp.!C1-9IaGD6O?E+0CJx^zy#$e%F~o%q#g(fMdfImPE&706P2J.s&ceI6-4)&%f$tdwO*j9%YO/,cnZ9/LMU;3pa(4h0eN?5SC)gtwGLU&.;0^DoV==50Y)IG2q!NL1D0S^/n8Vw.:^]YS&sk(Cod3Q-X_wE,xWpWE%*R(9JlHZ03KR?AOp*M%R$Nkr!41z.,P;7sPgmy0[lLWTl_(~9JK=.K-[HHYCuT/kU,@USDApIs&f=o5m%X=(NmcHnuwvyGeAT+.^qiSIgi9doXiOT1DK$QD!j!7MFi$(cmi[DsEYF&qJo?w6hKp%n5!c5oXu5J7nz~_0OlMNsDQl99bjjf?B+-:0p=4[035]ynEqq.k26t6QRZlh9%FA+2biT5(0PYd#Q/GaGDrYCU9tnr%:X:bW8fe:9L+/y1DT/%BJ(r/BJ&=BI7[fad76vNVTMoztIX66g7Xfl)InZmehMqh/4va.+^2^P%x&VNjl8P2ca:Io%@7e+ZR]YtG:I$Bx3Hq~(yF&H63VO0MF4r2J@s)]nRONBd74yPJjc~UJj0$0Jj5PCQCFDyfIP:B(Li~cnjk#KTtq-5[l:H8Q@&Zg0P[1?%giz800HK2pa;w8U6cozW^aZvWA#NInA@DJG5A48n7/5G9L,cmgP5wKs2s%*R#4@:XdrVR%~U^.kK(GFMN?r%pb5,-G,Z:SkCLkM%zYWT%st;%hcgaAnDB_qhciJ#Q06EIQ.#Imf*iy#pocN^[~gFm-t:-/VxlK8?E3nwb04DuqH@*@eE.$(#~/aB42T=Z3Lpgxl:j,2q0G~Of?!ZiHAN0$W^FFN%+U_I/02$*:V%O1VZi1f0nAhmF$V-IRe72ZqK[9CL]a8ycmlk^Fz53M.~]^ld51j@%rGcK1bK/psw:RU#Q/GlP)nHG07d3$G+ts4kBWnH?EFgCF_I:1%u/EkF_J7.kB_fQhz~LEH2=xBkD;0mfF(eAf(r98yu.^rG587su4C*sVY!DGC/53.Gek._nD[.$+]eKS5xJVM+]d?-+]7LT00QP]YK3zjKcztC/3QmxPGXTjsB.+Hs&gNRYMjI#%~Vk4IqCwO[H$huX2/_J%v1#qPG+hp3(VD2Q8_8Uh$k~y1q9_5NCI-oWCZ47/:WXV%^Z=ifoiH8#Rxf%/4h%M9K]t,a_atem4lg_8*:0HZz2eDq*V=My+lKql:j,7s;RaEQ06xBP&t_qD2Fpd4rAb3F-=cAnA?&S?+,ZPVZ-NN$H1[-9tENtRmzBS1DIxlpa63fGynscW~!j[m~-@db29[39LuU84rA~DSD16b4rUVgsm#;CL?+xOqCCgJnY@ZD?EDV3US@H)E6mgY0nC0VVO8d6Dj+.;Gf)KP.^rTsjBZ2#5ETdlm^zMCgh4;$06C8WOM$2)pqBtpkA+1B/08O@6PWxItW%hD6y]+70,VhRi@Agbn6EI$9(hCqa7co4IUsWosmwvb!6F:P#97QS0sslj(Lp(jngR*TIz:S@sDLLkU%&w7fE;HJbWrBLP,Rn?o1h^db94~]?Iw1fIjBN@HQ.pz4r++6/9olPY0e1%]%KF145*Ja=dO=j2%v]GL3ySX)0$&~x*!3~H$nh8/I96qywwCnKv9SS9Dt+EQ~)[z*XRIq9&UgfA.fW0A.cdW2b%W;2bzPx0[p#3?H6mNn_h)(fFuxC-sMQkG?x!&Q~?1!Mj#+@5]Eefc7k([IrJqCPIih1/OFPE0vzYi!2~(lK7gF(&Q$:CInSVhiOzjc5fhxC@yC-c&&3m*/RXiRfzEscg+raF/O8IWhdV$30Ox2T0Ovmep$c/fwM043c7lTQ#t-:b,k/H2K!_];+Ndu%/g^f?IocvT9Ou+Q0eQ+uoP6i:a3~_L?$K&2bKr+L,0eVaUUTwDiahNp03LJTY5+Xt.xv6WIr..xjV:Z5v@Kb~cAx,r&d;MN/RT?bsm^0D06E$MfTufB6,DQ2djQ.!+/BCrNQk[V@y9LMJ3$wmn^LU%pD,fx/V+qyb8itvouw3B#6$!a0q0-U0p~wND)X:J9(HJ^E@3iy4;BKQIq[=J2RPuDL06pm0syZ$V!Y#:kQC/USDb*L1m]0M;G)!6ovfg^#zj-Uisv9G04F&;K];BU6P#rfocSPx/Qi*I/H3()Yrq1$Q/Frm0eROzMHif*/m5O!pbO4zD)W]EMOU4msG#$-Vu16X2y;I%L?-obuqL2I1c)f_kO3Zck:;!X2b@SQMdv;MfFkp:?,&&n6o7^0-5@4m6f=2#;EvQ(ZQuYLJcuLC&d=o;QR65B5x_6Z/R6:/1J2L?6z4t)0wd1URC(B94::;VggM#(4:/T4pmUB0wM1=qMF*XLRTrH62dE9sIogjo4spOhK?_AQL!5J#lwNUygcqD^2b_OKoO6s&0EatQbBu6?Ra80J0tY!1ln?._K^BDWIRXv/IobfP/kh?N/ROJ;tIp5:K.7RH2@eqV6cKQOh/6mj5CEL(7o32h3TO!dNIBRb037GQXaUZD;FCThf+B((JV8U9&eS/[/H3D!/gJ=)Im(C_0nX7,KzYiDpa(hh1ON@l2RZO6Py;N)&M+uM06EHm/QiOLdD:A0Cp$t:?N=OqiOxadlu.d)G2o!]1m^ncQ0G4s3(kI^Kwfj/0eRR9fG0UYuobZac7gzN&d;AZ.DLK[@!MFs9Pm;^Q/D^;-3Lj@fLYElfT7ONR8V/?fQLI0Iq,oB5dk14Py;NhprOuvL@kxWs)BR2l^+tmoT:tI9PLySILj!Y/io:Oy![+GSD&CF6Q2E1f_@t+?#C4v?RTG%4twG_sPo;y(E#VF:WDn^LzF-yr+=:[;tA^]]SZOtZR!FX?avx*6ru;8[VTz?KR[fv/ctMgJoms+RC($Ei@bumw;G7d=*odA?Y!PL9)5rTgU[=KQF,bBFFopz0lDvh/r_;p&&3gW?Ui.)01keFqJhs.?WFt0&~Qko9QWw+.?:3Xy!XI4coZTCK@UUq2nRg=r~_V@hExFO0CV30&whXs?UipQbIyGTbIf-0yz[uL&v,x.&qe5q037uJ2R,n_l^mLM9sr#8=QR%DgVYnA?sy73/7=kC?#D_or3wffCQtz9ASXWr008Igocvf:6Q7@cbJK(XCp@SS#1o$Qz5pEepz%/W9QVNIm/%%-5QzZi9R/7x3D7u7(Lm=v8X_3%gU_Q=g6~71IvQ0Dod:_LP&yibpdAO$?bk4.52?/2bQBRfPJ[ki0G$O=peI524OIi6NhB&AB8Ni(0RZS^/t7+h4N(q*p[f6:bTk12LAR&?&]9GtLAR.4LGmEiKX]0by#xj5/pae_LjqL*LHMGlZiC:5NZk!U5l5l2ssi*h6#yQBps0ZK3Q18Dz)(6EA4NJ3/xPe^y$u0W1EH!a3Un19Y0xp~1r.f-40;dw2Hc^bLrAc@p!fhcod:_eg7gk30xv.g4;*b=QF-%GQF-x$r$FbF/spz;U;;O34OCU/p]M]Ip!?j_(B2eFd_0EF&?RT~Rp:r_fGf~YuR!NS1v(EH/pZO0IuFnlMLGuoYA7#5A5]eCQHla^3D8#n1Wtm0Q4?s2ETRd_1t6UR510W+gKq#jZQ(&)yZ^fE?e#FEFF[?A0eTvWUWNkD3(!yy1zv)nsH*fd[~VJur.4bv5JRDWDk0E(L:@~_syz$^K_VsW2/p*Sk3i:uk3qKx4;*w(Kza]^fb.Y$0S.%W1Dr4moFXzE1E9SE7zz-tf.OQ^5[aAifOHN3?dBfJdI(Yg(7@M=/so_g1JKX[6zDz*Q4WLjhzO5EVu/aD2TBm/4;$EqpmYuh]1AE%gY@4nD0DzxNC*c*gWy=f1O[DK1Be2G0aYNq7ocO(03p!BodX-aL/J^0fzU-e1P+3LpztWgK:^QSIvN6p5(Gp50Ixv-@#Ffu2f-(2JVF2+(9l5W3;d03h6IZApm7imAt*%[55Ps_3UNU;/sjRS4ukjrLw+nk/xCsa3;Ts!f+7kX6aWLE%qReK1w--m=yGxjp]NHz?b[-S4uj_[N.b+.RC*YIWD0~-ML,UMq6yG/6eSm,LFk_#K;jS@A7D_?SO~oXK*yj2gTnzQy#)^n1;X!4fE?7Kp[!#M?fUwqK.9u63Md7K1d4PF1gAjfWCVH,M4%u,peS=OKn]ikp=5*2s3k/Q-7~$.0zgiK1v(G394Z,E/xQAVodpmS1n6i0F.G$ys,T;/1yLiQ/qiAn4~SI+/sy5DF(?d.C/vnC(NvXsUXGHfq0!VuNqRbn2(L###1o;U6#zOf/-(,=ofQN[Rp@iJC;[ijKog;+dn&I,sEYJkqJo@rR6tXsqN?hGogGzE7o(y84D=tasy!2^R1?oJqo4qE?mIi:MYpP[(b9?KdMXO52cmUQPzR#=Ab.nW4=Fm82oFa.5D=6,-HbSFUx:XIdO8yHx&%,K(a:IrdO8ZruSHf:1$sItsW(SKRaxlh:Z,jR6,Azl/-]Ey/)X@_x,Gm@90iqCG3ctj1;a2MqP,Wv%8PVv7ssM/(S8g)/,[S2y%iNzQRwQ52/rf62cq![C/W+aRU4xE$cPU^7ozwISE5tVi^7FKJskiZ2cn.^KzcV+ZO_C(bO58#6M!i62cxPzN22]fsw2=.)Ibi7DykvT(NPFG4vva_q0vwT5IQfabazGkPL8S^(ZLZ[Iw~Tmheh_S5IQfYpsUe+yZ]HI/-%5pUI^1H/-$bP9Tfo(5a@511UfIoARrwbh=BVD0CZmj/$#ZEzeWY.bX5T84vXjjK.K]!Q2-.hODX@#0)hqsMGlUboamVGC.z4UNB^ua0O+PghzCbO!NkPKkm%$/bY2lu0O-s^fE?VCQb7iYkm#J;1EOLIs-hK$9*PbHswnhy/.h@Qy%j[JMev9My%*;=k3]F9qN2SMUWoul/.0y.JrxuIP.0A[8:6E1q0xL)1s9?KsE9osRZ$D07wQ9a$B/,%$N@IeDj+/.(bNEXIU.NFbJ0b5uSZv+73io4Ag=PJ=PJUr7uar#6dowOhUn.sh&:en1V,rS@#t#(M=1W/@y@@w5J4NF@y8A2iNp(]FGcWfgLGf0=Bn%$gV9cl?j_k/1ETmc6b@BSRRHMe-wl],*s7fu0Zxt@fQLo(bYBqI6goQ~(N2lbDyoUm(bZ5obWWlPP);453DHCl6b@DnD1p(]06I7@Krcs8P/liS:Z*rFzg1x9bW^YdL!+XosB~0SqlN=1xrLR3kytt]Du+e4q9M[JRRB6VSEAd9bX$2.6yYkU/-)]&9UW9aL!+W7h-(&S1rCm~hyl=67NB%r?+Tfg5K!p00O,6zL!xLAMg0IQ7lCMp6ds_,qGDJb0CZIY00X0,fb;)gARQBc01k[L:L=)G[2axZN+5Jz0nxERz8Kj6Cp,_7Iww7P-Y2@z2:;]+N]aMeiu6iwbW]*t7o(s8DD+eiiP1smUW$MibO0-:P!=DdqoN4(qWlm;M1+t7ilPJ2COi,h6ks8G/-]ESAu$91a1psM(R?wMz(I,u0nx)ya1-?%1b~2az&a)c3UprzN(s;?7Aes&bZ_sR1-Bs[UWyM8P/LjRi^BxK7#R:wAP5~C!X63&/%@D5qJz[[L?:x?fE?czaFoC=1b@l[d-pG$qoNVfbW][*6QiPnf?:8QPL8CCE7j2ey-j~Ts=uS#:gf.;on0X%7ptOzI-K5Tt0P=qRS-]dtE!?)b#z1%:c5Br&/Fp)z5)x;w(unCx)2oVS5ZYeRrm.EQ:&mas&!QmKn^.oqMcMZ##ZX8RX_:LRr-zuSF50hQ:y(zsx8&hKoEMmzKAzftMLZv*HuLxMS7~jsE1YYPbXCe9-%9UD)n;gCAzPOfFkvDbU-q3s,yySb#y?)y05AU2/#VE1um^NA^ch#1UkBcL#lJc$SAK=:JL=$uAm)PtMLFH&sRVWqt!a9=DMtxufz@k07(UUfSp@ktJQ7jt95jWB3[bdfGgEieNtYkROpM.7pnRP2daa;A_ZZoOVu&URTrx8x&SX#S5QHE:Z:T1,B-BX3w3S+TLO+?M3M;UuA&3g)ldZv?.SVPdbnbW4@8r82desr01sC]-15-!RRkWZ:Z*tx4@81z0P5,:Ua3z&FscjHh+SL,83(JVprZA4ReG,sM0%~gKwheq-sMou:gWel9bHuw1FN8,dZ#/=&-zRd-(#mFQ3ZOs[k*gYtK!F1T!8:ytE(VA?:q^SUapD/:bCI_)qVs3RdI+R@#?-zppgTrRKXJf:Yz%eR]_s4:gu4Uy-Vg_QR;c.ti4=ARHv(^GWBr9RR==-JyV]KL/.^u00&hH5I]PrLBOGd2/t,VBm=qs/p)s52ZFs.oH7Sha26d;5Qrf4/L8H84z8zE)j.:$dasHh3Dtc8f_L0BQULW^NIg?:KmqEY4@5:.1FHG_k#4EQ4?+mXOF)WB)d1;Cz5*Rrw((HvssRA%LXiM?uA+(6:kt$URYdBbdb+45s=uds:ZwIXs=uR(Qb_1;0)y4S$h_k?LF(Yk!Fs0/h1-sz:hFunRjEJ[TY3ULT~M.1SL~^2s*tEXs]BwMYzGhnC[4DPQAX.EAd1~xL^3bVq@x$3bVY,!uc[ob)qMmyL#v.xDs?-3Uala5A/Op_08Xy5Dgo8hRO,A!RO+@%MLN1cf_K~?PysrsuYiHob#zcVs?p:^b#w&^4z7ZfA/S@U6*]X3fCJT4LMU_#@#=SP1XY8oA]^$(kN[TW1FC;lstyT2I-K1hpb8ybhEx,)0P5hV03BUL2UOl5L]qBzPObuqqt(;@LF&E-)zblx?,hYRRSvGmz)q^7i.Dle1FC^f3Y_F^Q32^zUakU$q1Dv?1$w$FJy(WAFycapL/bwoUa_H[GuD1#RA-TMpflEfZA4eBt*E0Nto:9^iPl&n5Kgk9-);Z=wt~H9S=_^4S+_Z(tZ)#Iy3M?uS+^u^*3z/q:prRh4zu+D0[-H3t)iV]$UG1iPP6qoA_3iz#T7c*j,b6~wjhFa*3bYRddeaz3D(g7Lb_;5z&Be_P!#KEDuBIZTT~V6:nf,xSsG9T*fOXGTR]Xm:uLZGkud~7DgwQ108?_i5l*qsB@6U4gn)Ih2!~kbJON&?ooD*RfOU/l+9GwITU1p#!N[bDzy#^f+M+#Y0:A[1v-ZEm9H6Lm9c=;z1FfP6sDh*b/r39E+=Kw2=emHSwtxp&z:owEJ_80KS=i(xI;tfT%e!O+*0/(C?[A,u2U+,]6RnUS2z9gs08X_uE7n1f;?ws641qmoSm#*BEP#p!TU0?o:nI;H9cRS:A/ZAPASYS+2U!6_h-=zt1,O@fEe?5]v*1zy=&ZsEVE_s1s,0_mg+:%AppZ@n6V=rhpdg?sf+_?hwx;L.q7+aLooB,UKswK-ARu*/t$[?7)@fHgjY1$P6ho_r5m4)CWDc;qz?0WbwU^JFI#B;;EM?Q~rVwB,ltC~puNn@VAOTMRKtKYXcz?]w7).~QKtx1;3.[h+28p5wrYK:AU.&yHT*VL#P*6_.6/IS:5Gump6#%P.Bqjk/P?bc/kf?8y01AkZMMXdrKq@K^l;wn[6&3)h)&Xi2$OT]mlE4bUD;k-IR))sF8vv~UHUU~20...Z3eW]-U/?XTg_?Igz,oY1Kq[b7YXDV60wfs108@v!36+(W0crrL0-pChs8CQ-pbJn1KoxO.MnEeCKsH83AQh4bMuvbZ4GjQRSpck!!2+_azzW#lLtquL$%qgek&%!J8$eZo3fV^76[[=fj4+!(kSfU0D&rs(3_7^Dg1]A0M1;:qU]iy]9c2(eh:;a6fEKU]04imIT13RfR]*qt0.bUv3dqQTV@+4aR)8x*tqqNU+Z!7IhR895jR00gS]eYXfdQ,m0ar6PuwwzN0aX;N%pf8x1A.u!4A9W/a0R3o9OMfS3[Yhr1xOIWfR!T:LSkZqRD]4P5]Zd[z?RG~RZ2n#D*~y2U?szRunPIKh!vr+t??kW(1Bh8fPjF2[2Yocz*XQ1BSS,=Rfa$,3JQw/QUIxn&.dgf%v8)!1yopAU.#.P!v(+.D+41X09H$YS]eeZwl+2aY-bUV1.+yzS3oPF4,XFj0IrV=xB*/rY-be_WN2t;3b=DxQBh%VRS@XUh5_+:qNW0Zi~uTvtASNTFc~la0a@XwYy!Ao/-,Jb-Na,!!N3aGD@~Wj2L_fL09MBbS?%w%GBh:;U-;l*sIUcCps1**6+uu6Kx9)$ATTWu5Exbv3&F]VSU?kUfWWZ-4=k&Cfp8*OV8#.nxB_V.01J2pF)hdE6C)U6E#TI_7y(-/0dO,o0?nj^iHHTj-0tkyt%cwg7JyqoZ7l$]v.lV%MWnQ_7QhQ/aYzst-45Kq04=Ml0/R)(ax*hCn4.xSK;K6Oy&eNv?a@wbL.]&8#Cj1gG!U#96;lbz0?.xu-%NvY1O[Pkuz:-5JV1cLEoKNnfWa=2V.1:DaDxGXfsG)*oF0K+H8%pg,eduE1,QTh?6*P&EnpV%w_4y%-AU^GpcTjpS3oP7F)l]HS7Q[l3rHZCAQyw6fL]SGfqw^S/mq;s#u$uC(hx/kqzj1x[A9*YFe)Ug2o4Y+2nGeDE5QQ6K0qyG02T-A0A7Kw1i(6,lz_)x09?.cpmqYf0I,A+0?S8~328@(f&(Jl3g!W59B~2z3i$%w1~3:TFf3#X7!D9%OVBZ,Aea^$laLEYUqT3%=BwEa.N4$QNI=7;7Vrznh:$K_0QCa7fn5k8cQ?#P.O/QqCD[QT=;wkz/q2b1SFj7wU%]@]36Xjs7]qwPe:4!RMkRQGgc0Km0?&fl(hz5.O*Et#G(iECI6#2W7#5Hq1S.p_fOU^sK^4(,TnH8jF=)13LcRc4aD)kf5G?SJ1$hFx2qQrD3hD)6cQJ_1%mVNMkPE-;Ft0!t#%B-9!7q;5Ay@ehg8@wO652*IeKAG=l!6I;kU+m5L.:m=0A9eac!hsH-^xY6K(vGrXQ/^:8uC&Q&/uhDlaLF+F2EOaf)HRZz;V~lT_?-4a3;u^*j]1*1+1@N7O-yjATTXJhGxQ$1Y5x?a]#%T65whDb1@B(w1NqRfq6R!E9ey.VKJ]nF&GyZ%:)Yug.c;E1bD*]AY4r$11g$z0,^VwfZ+lIfM8lcyb!Dqq5-,I5Q2UbgkJ!xM7o@FaD)kf5G?SJg;0eC&=h7$f:/TbVu,=JR*,[]3razlFJTv8eE;p7$0i??Mz4[Buwwy&0_94KL4e=~g:54mK)9m-1QQD26HJY1Ac0[U$kvi2oq8czLb$?TuwxPE75vabGzit/7#A2~BnwDE26~V#N.p0/5E&HH2n,8E1O?p?=&&Bo1~3:UFf3#X7!D9%R;-z~f;!+,VKmJkT1Zw50e2=L%mVCi3z3)/PGA/xW@Ti00;0~C*ac]a!VE?xpaonIVPq.RPsIa=fK:%W0-,E0W,w=1UNAB-WD2e@*w@@hpcV4iKr4fzt??lHJ?=^/K0ZD?fPezN5Gwcu.KPwYFdL(z-0o!66~W/*VK6Iz(b3ZwpcTQ.rjRRxIv]^?7*,G.3kir2SpZAqfWWeVNl8dSrf;xy1h8WX0c$KR[LF[kvcM_*0xaMbz@ox^J4!%+meL47jKMAd0/WQOax?qF7?4A+K;K6Pyq*GD@yu^ZYti=-1%nuj5HIF_VTi!5CXj+WO*)V+G(iECfdPq8Eg(Q_RtP]a:mgnUKFU!5Ko$r/4vxYv1i&F(lz_)xT_/p92+%u$xqw(gT0#uKEhz;Iy98W7:H%~B0t3@n$jqE?NR]#:7]Fmr#IcYpU?qd5k%$(MQGmd.g:WHUNVI^puwx0PNg9wq5G::;VT8uL7]q!Ue:4y*Mg=3.gc0KmG/Xt6(F6uXVFCjJIDr9$Spw!xFiYeM$QBG:Ai!Z*V=NO=m/G.bIs(2P0dF=r3ff#;5CycjMnZ6@kYG1Tp?+#DpggKTa4IkbL=Iz3E]@0Lyp:TROAr,YF$4ZkTtcB31&~s,qF=UsA/VOeT7s.QwU(BG0h(@H0MRr,cpz9I#4?;az*X[kfN2pfUqG%XF=WPCAi!Z.Vk1$Fcwz~GAe^tBnbd/d.ZFg7ZzfO,Dj8sbr--v&69W1[]Lp!b7!*PU6$8jITp&=%iV=U_-9m]IG]J~JqG*BxRN?JzK@FMj1]Fw&1&rc^3epS)-*16]ObZbbL/&VC1)PC#P]=?n&oIJcLzrSQ7#BlBKnnyQkuBgCas-?.*b3+kmx0n1UqP/RdH_tEoPr6a386;m7]YjCKp.Jqf)%[x.xt3#3Bg7mszAKMd59BA=)e+oU]MGc5HBFa0**qcxOs*nc;cr]A@dfe%t0E^=bZ*L?AKhQXo3SYOTjFnxss]G2?zjcFsek#NY=lVj6kuMaYh3Y]soAEAe.Cnm]l[KmUD@ASR+sfCZ!C8fza~^F&N_Z%2eab0YM-KGSF-(q)QQbALo%OaR^YP0uajCQH&x+hakXUR^ml:%[FW8Xqq5?5G)XY9ajLn3i%Sg9KcpUkSmHHU?vKDFc;/1L~D6SCx#%Lq6yLn38hFl&PKRn.q81[K&%igi/hIBzK^*89%2N*5P?R*$Q1$wiCiF26e0!Gz[h%a8G]giFW^%rx&dE,W&v]oe1s9WGfyc,Dkg]?76;EvP9a@h3i,?5sSzk7Tu_hRg/[%m0.;nxqXCI/j32.bX#?93e1Zw4F9s,r!eL*-B3aKE6_+85P]=?nPcXt[F#:8-K(r7qMj,.JfdcXjR^w/PFCheGghaZK5Jz!JJf#uy12lnr0,^VwfnbCKl-RcOLa&@2Dv/U[6~zz;F)U=$h;bCGD8OJ*qX+OVnn48MpCE#16oZN&3x+V7IpY]il&Azt60k(K7)+[el~NVvE6hNezmP2iBLav(K!JG%7!,09gbU0ukb*I*AYDio1,Q9F5%Um6@&~g+c_g.?f&&toSpuSH-L!*M$kgH[7/UA3K@gesxS^1t0_8rC0:)s*g:c3Lh$clCc%lj65Ud!&F=(~j7]X#)ZzfO/G6i6fh(MWCQ?;mtFEIjO]zSA8j7lK@3W4Mpt[Ml;5gO[F.tU8m6r%nGUm#x$1w[,+!w3wr=L:W27PFZ+X%I.(kS!:H9vHxJ3.n4:X#%KH0?*DZ5KjXU26IWIdN+@LgbBnj3FuWgpk6%01*Gg8QBhG)3rSH;7NVk]%D?o?T8hfb0JRl:4q.=nltDWS7Q)ifg]7sSg=uKMz%7M?0Jeczj6i@yTT6;JZveLd0?VQ+I&nk-WMpJy#K-2Tk&%!Enq&)+sj0]yz!zW(PEJ8CI^CqIcpiH=74!o5E~E;aL[-nUK&X(!cwqsS9t.Er0=iaU3-2-J.KyGtr=$A_4?MzET=B6-n3$RXmY0^q0c8TQ7/Z!I0cQZSqzcYZ&=0FV#Sjj]?6_CI7UJ?qz%9k#1DIetkggyXpCE#13$aQduK,tYK)#oe2onmhdC-nH.](T8sssx0:OiBAWGaaQ3;MKm!Ndp-kSW9qe1&T]h;Ei)4wOJN(gnp3hA.pu0m2LifkrfgaYh5Qh69L!69V9QOoeF#=(3msX*8k.0u[Kry&K6C85*!c#2[!xDd$3^$C!aIM5que3#kH*rx2,RMFi$RFc@867_R5i)+5L-Fj0f_8ukTKz$MuH1N/*^BV33v*tms4pbN+~F5wqb16@[RI0CyJ8t4Uf$Tig9Q-.usfUf_-#JhlAUW[D161$!O@I;3/HSqWnEEHh/f=5F6pb#%883Nu+D8u~9jZZ3/a^R%PQH%N1xP;M67!.Mvl-egFRG?&5iZL3x5#$&QPzV(:d.4IP:=w~RRMXf63q%kYrID&6Trhyb93Vho1Ph1^LZ/Wf?H~b!CQwKfq5+9gQ2=ZSAKf5aYZ,!w1-ZE&0m2Lhkw!FwZ9IbkxT67ue+tAv0saaw2thb8WKs;WkS,X)/#4,$m_Dx!5GTwqYN-aPev]6GF^IKJ2p5/vfqx)c3[S)T3h=H+.B/)?62V3.xN(Lfbv%R,-w1/y%t07d5BL^ug,tMGK(s*tN;97B1-Ypo0m1^Z0Km9[K)e@svK7pnppYx(0~(_E0fA]mx.I(13Lt+9U=.IaFc;/1D8vg0r-uPW6ksr^2l$8/5Fg-9Ov*un0tLeutR9He69R=pRFQEANEGrV*BF663(P:6zmTm2BRYscc!hZe$khS[Mlaz_h9e5Wgb_!T0@s4#EyQXOhnRve#2=f40_7g8M1g368C0=03/4)31@gu&0_A2.-DKO,$d=t&f.UjD3[&tw1@h,M/:p/2D1rPcfX1.y5MVqpF]Bs].QNR97z@((mLe6!uu+5fgAgCU-Bdqf[2,UJq#RKMTrq?ooPlW^iBtjwjaVRFVg6+d%rKl365.di&V-I^iG3hb#.-[=AYNhw75sr]F&dOY3&bnPl_9I3O9dFe1-!YR0[m+-AdE[kS5gJ!ZYofS]KOHB=WF?L7/!*bz=;BZryMYVr3B@g5v!#l3dBgG5KIc0lmZ3iPa]ytB4r$rrkjXVS^EVHEQwJd-e,YiKyZNpAzlt31.Zv[kSpf00:(t3j9~=;V1yF@1QP.@69T4b36XgO1i,YSNFZKOIAaN&6#&j=S@/m93W$Fo$?-7WAp~GiLb]NzXW-?bX$tcYq6iEs$kh=B7(irF5Fjuvh!7YS5U&I)66QjuNR](hjZ!R7fOMh(u8?)M0_]qUL4fea7LZ?#z,3X0wvewNTv33+KZ#,=]3[@*K]zo1TnH8jtssJ7AcAR,^B4[/QVbM9E*QdP&Oo$~.ca^bSR!7H]*;=kK%5j^Dx[~u[a,9XaflNNyu/BOgAhN!$QFVHtwbSTLcD@!a,~4LQH%LhVTi/Ag.K$BK)i$z$[KOkf,$YcF$Mpaf5N?P(glMML/YKNk*XvMFo4pfAV6YV2S?Yc0~+E4-Dum:$duwGzH1-])gm.n2TC9q/;dbAD1rPc7YtxHkYF*05ycn_tQ27X7noo$aAE[aFf0&)5Kf3eaKsa%G/d4:f(eCFQ3Sxe7]X#)!ekJvpb-(=8DQR2.[@&$(vT*pm(m41uwn/JgA@l&$rS;eMlaz_w1g4C1/P4eTZj_QFDXP~^CpjMz8En=gAjkfjQL74Mx~x&6PW?:AyJ4Ff(eyVyqQ2eE1,4E7*/Ay3qgnwO4fpq7]FjxU==+y=vKLX0brvCL/z(RD)a$)sALOyV51N7]xv+RQOp:D!A39WR?k-1KwwhHB2$hSkz#?#QHYh&KZ#,@6*C4H3(6pv7$_4MDuz?[1N?FaM.7=+-$-Y(STP0u0gX)]qC&Jm49ZzD0t3ScLIHtsBJe/45Kgjjh$a.+G6lfV$RL?(#Slyj=[xq]3LyUiL4z1h8@E-]0;.z?$khY+FvMU]Q%FG]z7U9)0_7f#M1g368C0;*3/4)31@gu&0_^o]0[Opju4F24XN*8FK@yqs1~o]=/;dbAF)U.i7!M3!X$Av;22~h/X%g_b#TX1r[4%E2!mv;-6N3-RF$Ca*1jM)-(-,;xK^VnQ.q%I41@~hm3_G[VAX,Qlg#eLfUWium482$)6k,3B7,29h73LUE3gQqZE[,Xd[a,9WaflNNyu/BOgAhN!$QFV%u^y$XLcD@!a[iyGQH%VPVTj1EFvMb9#-y/AAYMWU.p@-+K?fNK?AJajD+VCH-pHfd.],:#77RiE%OF%pAUrUDlaB=ve1U5=h!he9D1cy8z-Tc*2rwQP7_5*_7!J^_4k87[D_m,11*8y6r4UUrtmF$x,bA1fWD3FPQ-0yAU]lV8SC26Q9EDIIz!y:l0AInc1#$qrL/z&?I;=Gs7zMb*D8:9sf5xF0%4vfT6[_^XuHe,Y4iF$Q0t2K768-5oE95I#fX1MZ5MVelK[?MsAea[6m/?.vWNSzukU/pj1~8e^G$]lN%@j@DnLr?~1Pjr-LZOhW=&%xtVo;ZJ5icOb0,!:#7:o)z5Jm-&2qSRP71W7&UkKD9FEIvTfl)7!=WKNuJQzTLB&@C67!=K3WD80l2Zk?lg8]+_w1Gx6fpJCy[Gy0CAX,5L6#&j=HV-Pf3a1c($C!aVw1boj*a2$,78rp60Jatu65a)E1@i*xWMpE90?($3kOjoZ7b63af;!n0N+6#gSAYw,kAklNpMjr[floi5UOdDJas=zvAYDil1uTV80pWxOfp^E97PFZ+K@OSjL.2~Tq5*+v0mfZ8Ai#KIV=NO=U?@;=IEWV%E(e%k7LY+Of;!n0N+6#gS-!WXyp/#9D+i(l1i+z;bSj)eh!X-yfdagFkSOFT0,[]/-e,ZRcrbwh3t7yZAdoBMq5*+YQ2=ZS7]GCy2M9181sKu]#TX9K7!D!=Oe/xrL/&VC/$z7NxCPwcskyniBQOi0fUV#cwU:Zfyb[)f3.gE8e,hquDrO2WZzEek$P(ZI1N/&PB3wu=*tms4Vgv:y(C7m47r[Qx0j~$3zJp#*36*?SfIz&WWJ[G_qYv?ZH9V;d%ou@GMla=3-w1:dVN*yJkS!2E5^&1&fbhZt5Fj[_AYKR-1.Zj;tnr8js3c1H0K%ygfM8ltu8/M$f[_i$7z^4p3.f2[G/l,cg8@^30flWmAL2NpK!1Xaf)Gv&kZA,HaK-ld139FDAX~~5gb9UM8mdURpQH+TOlyolf(7OvAYaH9gAt)b0/z)H@~Z(KLa.SbA@dgAU^Wck5C1U)flV,CLbO2v%2@I+1-Ypo0:T6afpG!=Wa1UzUp0[fBJ~87N+1_O3gU.df&2:T!m*erU^cbPFdQJjsKg6Mr-uPX6kste.5,9nKfy*12qy+03xNW[1*8y6Aea;0-)o~6j3#v-#uEzRIResnmM8:?VDvz=nA9:g5GTwqs-Ls.AXCnS#0iCcVg$yxg/ipNR6+&(E66b#B~%N.7]7=_7:r8/mBJOqQ?,LWD?Q46#1WBh!H6&XgZ=SErjRTcS^EVNERj(n-e,a2!nlC_Ay?:*6ReSV34vgQfp9cp2qslbL/y@~q6vX.h(Ex*V8#/I$?o2?A(jo~fdbG?F(~8-Adi=0L=TMJQ6OIk!UHUUNI,z@W/.ep68Q=FU]r[yF)b*7EM?Q~4,8-11@Oi[X$p*K0?*DZ!Hg#n7Lq]%Kq6VlD#5&kfiNg!5,O(.37$f@h[@wWe-[-fMl_$L=dEM-QOX2L93cc;gbPSPLb#DDh$9Mw#SwvV4JihECzyjjz=;BXAUZ&R5U&RitmZ(cNLBI[fl;$-LbRd*Fk/C@JTZXdh!&7wg:4~GVmPA#Fk%UTT0sQxF=)11(n6#d1Zz18dN,0NGBsd=j4+rKF&Gy?D2MX~phT^]WD1GI2Zj(C1:nL2TFzwR3W8rD5DW?Dj0Pp81@g_4g8^[-L4d%p+CZZkK)9m-uwx0t1*DKbkthaoV1ar!m/rQ4l~ag7&mdh0fjnXaF&Gz?ujC5[yhNf9.SKy*5P~o$1*9O3Tu7C^2!VAX4DpB~n1eb_WsoW,5FQvn-sgf:6ygQoLbaU8A~giQN+1]&gBT1--fx0vz@5b:qZ&bgqXF7N0mMMKgz!AWM5Guo133!Py&K4s85*!c#2[!xu7s+oF#:0iE6hNi1%nuj5HIF_L5Rwtg.c;DjB+(V2qWeggb]&ZBDg_dE~HC^2*9Bc1Yula%uydP8Pbqvkx=Lv1O?2xIDrAu1$/:PREU%kQGnecm2fc_2qr~LL/yt;V+nzIyqQ2S$kl/cAp&AhD=Z@[N.f-VQ?/P;8i-5jpm@!(5JovF2qOx=CB%toP:2?&FEIpSj+CM:Mm5DKgc.UbQVhVfjQk-5K&YHjFo6M.S.HcWP)p/10fAB:fW)+,z@FMyU@3E?Fc/mP9i(GOL.=:Ag9b31AzDZjB:.6U5U)n?0)]_Ws%Z!l.V&F]3(P:71%nujQ3#jvK!si+AdCt*Rl)?;!XsQsU^eDdL7y:1?AKlB46+480t3Sc96*5K0,Qp-$d.F2kwGF;hz12nL.0)aV*$ExF=WPR77$/O3rH]+wvi~rTv33)VSwTx2Mj;zkU/mmK]Ut~gBVVftt3i8fK0QISEG4CLnc,UID[p:HPD;?#vn_cfq94%K(J#GFoO_$l=Nh]0[d$,ssyU:77&6lD=Z]Yf-20Hk*+6=DuhD1jd6%0M0~?%N.p77FfW7)D9=OKWQvK!kRUKAS-PnqP)p.s0fkZ@fZa5r6ks;pC0q.gf(emRQ3Sxe&PKGJ7V;z.Ln2lPe8UNaK%5~0nxrd8mqSWG#A8#)Vmb?MF]p+RDhH5aAp~QRkb*F*BV0(9B;y6a5%Um6h[@X?L_Of1V+-N.Eg/SQR+NJ.n1eqEiNz;,5E*0&!UP9~csPLpvza)7pqI#20^KN%0flKqfZaHvz@FMyU@3E?q!.nmEu-!DR_?3]m^!=FK[.=]gBVVftt2Wzi9j/u1WVDp!l9BYs+:Xuc?c;S3F8nZh]U^aXdqZIN+AON1:@ivR0!4LVTi]h77&6y3rIm2xRNV[5fbV^65^j;i1~-k#TWi!I#LYasb[pj/0K+ql@Et1V.J~bIAZ~Ug8[970fB8i1mZZOkU/~#6U7itAc1*As0MNshCsKG3NZf;znTf/BNB)_c!7Bah*YvUeKR0a1^:+HHFVO5%oITW7]FjyZ6Z-QIHLi9f(e0Q3XoGY-rJE!#2[$I&V?Dng;%DZXgI@PLM8lx$T1pJ5G%w:zlldEjl%?P5+&pyf-K2e.]*z47/r!.r5ErlgA[xj@!q(jOE6*&G/Tw$[OJw.6euJLQ2=lLAHuGh2N]BhWf.X%0[d$7tV9cG-G+ldX@[R.QV%GCyrDoMC_n~LPncmfQZ:XNzLBZrJYodK1OJ$Tz@b[Kznn3MBT9%wc#U_msO16$-G,Awf.9r0F]@4.NY]]pu^gnR5Jok)yu/aXgAiZ97?40qKjL2uSpva[kSW9_I)Yz05DZF=aYO?9]xx)gILs74D8~$7#6Y%?=Wc_WDVjk9H2]G~P].bYE+GPCo?&daOe?UM3qi&pq7X0SUO^Y[9D!aUAdSK[7ZN4p1ZYr*%t0P8F$Mf9N,yD91_MM55EzuR$duzqf.mvH3[&twL.6M^e,gTJ9A*k2lw*c4)5tIx-aG;k0:MTP1n^TYQy?MFJfaDS0i20Q5G~_&f3ZU:ObZ1VQYFM7BU8u~#0iak!H6IDj0,?uOZmeXVm7FRSBTe-LXJ/%jtVh.F=NS5K?PVc85P4wBx_e)UZD?!h$AB0USbIG!H6&63]ig)AMvk,EP,Ie-e,Y;RU#z:Mj%&6Jc9v&7(bC:s$:fVPmn.^CPBpz0i5BCP^F4C!A2kE0(684AXQEw74(r$3:bm@7]p:)M4_(gF=HLaq#%w8E+i[9gh0BGlt*zIe5DcMQ64cw7?45oKjB]tr5VA9!HPfpvj#B#h7cGOm&nxP8l+C3foVhoT]xlv1@g^b6&T=+i1G]u-fN*[(/:t!BpyKo!MuS$=F,*o1mL3&5P::EU]y&MT=5J$?o36%-_9lgd59AN3L*T?733I.ln52#VTiz?7LbBILLpZOW(ByFHSpq)%ov0I7(ifBUm]bEN^7pp1*H%SbmE8x7#1/[RAYuPBgilqVT1Tq%=~4k2arKDLpPBqe8UNaK%F51Dx[~uhLnLYM5mChh!ZmU#0i0M5dLU9=(e_/.O/a3kb*F%AXf+$1,O+$8S=ZEjeIzyD+VC]ATTLpk*UWFNU/dL(uf8naYO;G3mG!HF]Bs@.QNQU#BoLg3?0Eh6QdALK;Lx[1j4DBltDg0AX&)/1,z^5P]=?n!A2kH0([::h(Mho5UQkWGM+,ZAWW.25GDo21^Wa)AI$@yL5R;zpk5;ijOsZOMg[?/-R4bS.RFZyh!.0dnQk*s1bD-^VhjH.6ko[&5M~8~IHVckApePcD9mdH#0pu(K)I1AB6S45N+1]&3gU.df&5D8z@FMpBOEb+e,gxPm/+2!Oe-npG9^+h$RL/N0?*1#C.H1&fkQWtCj_UPgbC6R5~=hJDdY:G1i,$L0$?NXVh8?*5QS(k$@3(8Mla,12qO_~BO17A8iaWW-_A!2]]^qxUkn(cFEIvTV8kErf&&@wMMQyU!w3wr!UP5tz@ft=Vq8FgQ-ZORtci0WNY(Ncl~O8D2Lup50_9fJbcJz56hQtZ3_7%UVpzx)FfJIt7!D9%r3x]mONuZZ2l1:#VSwPH-G@rsxEwJAnn47@K;K05PZU8uCI#gXK;/c)!x&7-$QF@nu^OhOm!bu]LnKxR1sH#c3G)mmszSJg.ZGcq%D$7SXk20h=h:p~g.!,FMzCWM#v:BYgAs]v3jRQ@7:#NnRpM3TM/4YY1sK19#u$uig;WY_1aO2At[IFDUP1[c)P,:%jT9m?F$8E?3(P;tSTP0s]wYLa25=4F$U&YV=ZykX7/!**LZy.d?O+KyCs0Tgq5+9gKe^G/7BdA9V=NO.U^UGkSdJ*b!A1^[aKsY/G/d3%q6w8#Q3S%c&P1dh.f-J=SUnJ_F#j5cK$sQ?Dx?z=o.O/05GUy:h!X.iBNEVgQiyQIg;R/e.Vt~fqZjh1gb]?cO1MC=iFpVk#L5xG7/kb=STRNa8IgP-kxe^rQ8YmT1]Exk0_A1UK!D)@AV6SRLZ/Zf3t1B8pph%&e/;*=5Do^+hz1p.is/I4SSW$~EEvFGfW)zo5MVqp1*8_bJ4w[Hh*uO~-G+ll2mWDzF$CbGiEtoX2qpzge4+]R5iA(OF=(mXfoULIlmaE3dLUcMG8JHn%rKag#2[#73KdcnrB5MU5GGahh!aBNAb*K=7:o,B)[BI2D~2%[1%w!kHz.eli5HM!p,:=LV*UjjVlk[~F&GyZAdCylX$T]P2qQwc6~u*kP:EMk5v?[JF$8$T#24@dr4fN(^0zUx25=4Fh(Vnp8S)Tkk$gC$Km5cQX&S+Zq6iGCsbs2&7YraW2M7/t0_^2%0flh@iFhzVS26[Sv&JA8D?N=3q5+LkQ2=ZSkzFKQ3k48AF~b,P#TX1K[4%Dt!mv;--9g-XKf#6%2qy&~gcB-kVhMq0F$BP]g:WETMzn$n1QQ~rq6w9GQ3S,emJDG&!emkiGmtJAWxS.8P]~z,!A2kJz[Vl/U^2!~K%F51Dx;dDR+ND-Pa.6iCKdFNAb-_?7:o,BR)Q6S3x+WnVlk+Mk*Wufj9.v3VF)9Fw1g3XBLcWY8sd2fs6-EN2*^e.#25Zzr4fN(Qi#B[DMVphn4&PRSTRNatsw;u&k%z!NHgRhGYa=/5P$iIlx7u!N-3,L1uTJiIN?i@OXo5rfl=6]z@g+PuAET,f[_i&foTQ.;L314u?dr/gA5.YrfCEdaYPdmO2Gim5A&#GVT9nLmzZHZ=L[Aec)?GtsN=QPV8a*j6PY5G091$+h#$ni6X5)UnRF.[ejI[c2mdI7O1@X$(a]3l5GmwK/ODy%w*eeZ3g$jap[azuz?KFvV50~91]gnqWEg.^4h]k;0Z1TTCHz^G$k*^L7]p*xO*oOxv@S!lSsJ27!w3xO(gX$tM!10i3ULDPKrk+3SIuXPNS#3,(ufAdK)9j,Ab%RVgBT797z@$A]7VtVU^1,=ga0tVAHc9,#1n%M6B?)XOo3;x=(3n1#JHjfAYM=fWdMO[P^1~oFEGMt7L.W8Pas@gyu/BGgAhN!7:sfS5JolT230ikMMTjA5EzuQ2n-KRX#xX-xPbwM7$E;]0,Qp-5DY7sCG%P1$f*/4U^LZCk_fEKh#$zVj0Pow1@c/5Rfyt=EEHh/^CnGg-8,xh3BiaD1jw*Lf;!%9Mj)IR0?x[!5KJq9RWdcCtH:akCB+a,0[iC?fndfHj3y,=3ponmx0NUa85*!kD8v2gFv4J15P:kSh(MSYK$w+Nu7oQ_[c$Wod59Ad1^WZdgBXk_8CHT7gbRi,kYX]YBUA@%7]8%M?9)A;1aO2At[RLEo.a!1BI,oAt-MPl^CoX=U^2B)FfA!W7#9;xjBCnKQGezrL73JI-t*#=27H7WVqXm==Gmh2fndZRz@@Iu-9gRUG]KBN(F6u16tX2m2Zj(BfdRq.t]?~k/1x2i.V#rsOrVe_L.1tEq5+9%Ke^A-3=Zf;Vilwq$S=cb#TX9L[4%EY5Aacg6TrcUQ3UBk7nDIfXCYchf-H%Y:rlzn0:MTfjd6w(%Dlq~x*AdhAb*_fE5r*1j#Q[-=rENh7ye.0zlC7K6%z&?2Zj(B1:nL2TFzwR5[teK5DW?Dj0P2=#siGOg8@kXjUd2qfbAhs-vig6X[W$#5G)wN0=6UFs02$nhFCX^aR;Iv3!yTqfiNlLF&Gz?FXRgbh]B/~La!b]Mg.(8gc0)$LI_XHja(pFaXf;(MkNS?#S!BW4JihEXPAROK&KHYA^(XoB3DS2V*!C.0g*-HfbBekf?i&CNFbgV3F3$+kU+em.VpboPa#mvLIwQL$T1j]!OO%8AV6YWp8&5#seA&jhz2D]xS^2le,gSt7!C:[4GJ-C(goxg-aG;k3Bg7WAcA-ef=zQ~Vp0z%S.V:3ys.zasAYl$-G+,pfj(h[RY-c*?qEf_-_9klAN.4#K;/c$!x)SUsDw,T*N^d1P#],[F=GwK.[^9&xM:I=c;csCBdNrZW;PHYK?[##1?f%lFXUJ-CGf$DEEt3SfWW1YM5i1uN(lnKKrt#skt;SZL4d%qfXJg7z-:QNVpxtSkgXtsQ3SxL&P1dh.thOJLo5(23qd=MCQ%RM6&!(3Qpgp-NQprt7*)~*P9w,Lb?N0c3GxUgD1vyRU&Aja!3H1TQ_6]~d8HstFf9ZM7:?8MDF[FvBM9Pk8k%[ZfoOsQ6tYD[D~1pl1%wC-0n!8p0K~X~MyD7d3t0-0ppmQOe.Gw*5Do^+hz1p.is/I4SSW$~EEvFGfWonmz+hZ4NH82AJ4#ez@;Hx5z-IE6QUm[mE*OGvrb4(7f@#DrK[.?TgBVYgnUsPhBuj/cKp^Ppq6NIUp?z&FUSWj9P9XwejdUwj*V2VN:x=8^CFUSZ92kNA1S.wH3_P[Y2r(F!5U/D5L5SL,fnFqD]Bm@bV?_D~F)lE~7;+r05Jw0:3gH6MCFCHDT_T%axcx#Q?AJX*3@*VaicuJr0[inc4Dkpv%)TB%MS~E3m&sJJ5~N0-6hQvz-vrFt1%iwp]1]-VQ!ru!e1Zv-Af70KC.KGbutK+#6!Iku3_QM6NI=9q#PSeF2n:p8)e-4wKxb0PATTZ%qzDcW-sgdIV1xq#N?t[4KrpUkSIuXPNTop@(uf8%NVuW@Ab%RVFc/mJ-fx0cRw5M[uu+5f]$YT;AK/3WgcE^0LJ65*F$BQ0jc@1bLbQSj1QQ~rq6w9GQ3S%c77SrN!emkjVKA-3S.NSmysbbW5MlmBLm?fSaD)kkK%F51m]n7VgiA@5PN$Hrh!Z0EgAhOYnPA2vj7F89:LC*0f#evB=hIdf2-id?1YlS~t[e-wUP1[Q)RA!=ixeU;F$7]-aAFJpQ5[8n=]~u4[HCYF1%nh]3epf_4Dkpvz[h.r-9g/38NrA=F=^[huwxJZ0^J&nIDv5j$QLptl^dj?hz12n3h4skU=)v;QHU0hQGo3wAIPyBFn=xKq!3OFDFh0c/L_&nUZ4:y3(+Fpp?&Qtf]Z[Xfq8_#j7LE]sv,R0=#GkcQOFentsw+s2*$1u%BG$^sG1-v11gqI0fBJBAV6;^5FjwE1Rxj_Q-1iC0fBQNzH2-U6(VH:3rZjvMa2*d1Nl^b7]G8*3_7%Uu=ET7f]Y)-?9%+B]]^R8Ae.C]5KPMih$aQ1Yk:mcC8Q8cAeogi5KN26h$bb)uwx1G6Dp8Mq/j(C%Txjt1^Q:FGBseq2tb&W3DOWJg-h9&K(wR=DtQv.fif;pF$4dY-KdL4Cs-9vV,cljN]B+Zpm@!(]7N^zVmK(pgdmTY(hx/?jEdnx5(VTSCS6HaHMprlzw-1Aj0*,JMg?rPBO2nA5si6DU%.S=W(9*3GaAwm8G&&KDF%Fm!oCo#-9g/38NrA=jK-X7n8Q9&STTqH0f^i=qCm7k3=TY71]K2y0^LSXK!E825P)D=b0AZU=&&AkCQwL~5I:Pp(ufBHaYO;O]xx)kFf0?6$QBG:7]Fs#5MVGaF]Bs]Fdd_o]6ve25AacgLJ7f0E*OGv1jM)yf=zvTiXfjL.q%8=g.!=Lj3!keD=g+3pb)I&(F)#NlPd&Ej6ckw=rDzEU^wN@kgg#DQUuVdo.@PFOzY[dCWXcz]_S?M7_g9x1ZxH]3_P]=2r(F!5HI8lL5Sj@iC!dLRC1+2uu+TnTw#dFFEGSmju3(^!ZoBI$Uz#@k**^*[h,%tAdM;/d59y%1^YwQr6[PxfpJPBz[UgqGlLXgLJa8$&ya&WNHe7%Ga~qL^ABdk466np1~q~J0_]~yG:K=y(F6uH4a!*x1]K2yfdSG4Appv@oIt!73/5e85(VQB/2VIl0l=;hx..I73Lt+91~3:@!x#)J(hLR@3.eb#D[?7qCB+yFgZS1WfW)v,!w3FhAU_m*!2~A-LUch1Auy~M5SZ4C2uv%6[2rKfK]z1.!w?mks%HWPPmn.^CMCrX6AJQ(AdO(g-fy8~6azUDALLuirC[AZhx!yUgvhW@m^-9&VTbsaLIlFFiF7KQ*U~jSa#9EQFs;BI@_7;$#IRxq1(Ogz92^lEh(^-rv^.s#TtNuJuONhB7ZgG-^H:g4=GKNUh~UB(/p$G$AzU$t6%c[cc/8NJsO0K@-G,AuU^eB]=UJk$g.!)MM.*D+6:!235H6.=5!?tbF$8$Tuwo1UlMr9T?N:ab3kM*,IXMOVMgJJ0lw&wC^K/dihyDyf2mm/bL-x7pqW_yG7;jc#WJ?R43;MM6NDvqo#0U(F=&pEjcr,!*G6gt+[Qs1^5,21JBDzYcRtg_0z+zE^-#iL$8o=:n]tPgGAviGs5SUho2uy261SSQ-gcAzlIxz&[DrS&DSCBz6OUfXa#xR)#Tg#LK!3H1XWD3CoqYwBf!wHRG3@rrWOfdh05AdnxkU!wWXoMq!bYc-KF%BSvDCdx3&lqAdq6Ow4JmsY66y!oTCpAbiszH#T2]4p::@A~d8bPZ[AOsX33IZSwARrbX3JxL+h9Vpyh&5.6MFBzr0^pY2iUNTMQVneZaG/r+%Sr5TFeDg35Gn)[R0-wd3=R2FR0.9zR0bj(C.+i13:ZEN1SA9o2sQ#L5*Qv:C:&S_5HvOhHVhUD3:*p$1S^vw2sQ#X5*QvfC:%BnE(8/b3IZAs![h=7U_0det4ZuY1^S+i3N]j07(5ClA@N8uGy*6D5EfPlLK-*G2r:vVXace@95?=@2vi6R5NHHwEHFT53~(GMFl/yCBxn#22nY_;5C~Kt6bNt@AQWtDYSMcY4GMvfgbV/)210-@EHL(^5Ew]QtOz@XNE93(7%b!z2wVsZ5M%?QBrrUva;*Pkfr.wZf[knXgN/g)0fPqu4S=:*hYbyZjRS,Qgp7%X7z6-JQVfs?IA_TTR2VR=OrK(qF!rej$1x[^iaAg~l0pVKttTo1J*q)g7BqH6v:5?hK*2,WFkwMZ6(C;iV4[ARfFgk+5rCi^3cagBbQ$ehp?s^NFmn/e8WIK/2naST4gv%Q20T(a5,bcL0t?Bs8bBfn4r~krq6!8y6kK2e3=A[M&[c,.&/i0WSRe/_1yl$eXeh9,aA3e7C.rhJDA3Swk803#!vn?F#]@~vK!Cu&hlhiJ1@48WL4ZU-r,T7O3VRfSn3I@XQJ?4m02Lr0q5z[.L6Bi$0x:.S2r&g86%Y]u1@J]K7a^q[83hmr1@2QWFc1X+1[Guq2m%Wo6aohv92=_!1rG,t0T2il5Cs7Sh5[*7Im_7Sh$tAyQE[9=5m1ouz)%oC%P~..LK;K3Vdg0(&uWr&a_t9jL)x;*ib.1X%vub+&tlSb6oRC^w3#e(Ajm@QEe2fGXgV173BZT3ttPQUWZ*FdgD+~%L[ZuQX^YhCFKUowRC897n6w/*L90pc7!WEDU^/R3U/UzdU@uCB5Mp9JR+E(m5J546-4osd-6m?)(emQr($Ydu!lK5~VFEzqt3gqrE,o%TEeS3uPM-V9aB/KXz(^:Kv4]~Ma3DaCV$x,p7K5Ts3:pf1+LRdx!Gm*i0Y/4f#%G6t*Jc2~%sr^:j2g6@h7rNfw.L,Oh0R(@$IoiePh_LrK%x#:sdEsp/3dpHNix,:OAe:8a_t9hGupHrpvc1z1D:44.^zeMG7v~y$0s#Nfxv-li9t^+FghAN6*2)0FfcI~S[L:mpi%M6fEaK]10tz[#U$#(F$D!4VgX@^5+D*bla)^3$q]2#10Kbs0f;Ih21SAeYux4~2=q/123!J_G[#jD*]m2C5K-r.m0?TpkUgqF(d_9g:@DP[Ktan%w3!qXaT2qdK~;_1JY-:Uw4F9&#T=IL4O&lr%t[J7M/FHDL6iouiv:Nb-p^Dupynv^k.C%cYEV;D!wC,0tp:UV$+Bq%Gakhtl?6phVeL]5WI!p.g?yy/OoBm)pvy~u6;+tdoXgs=jRl&t@NgaDVo+pBC4mCY8G96yr0bZp1P7kQ.^zeLF/-Zm#%BPBJ&QrmiWpA:$Tev,C&CK=8GBZ9VuRR_kRdW))ga4I/B*_PXSHZTIg3Hl0tyBPE-ADiQckZlS/kBfGE-IeoYkPnQa&Xba8MXZ3K9$;CJr)k5Kvf%/P=WUp[hnrhk)i]-Gm]Q&WA.ittYci82K:.!eAI!P_32:)u9P.3M,MG9JHRqNs&b)5+?yUl[a8BAgflB/R+RV6!i8ea;*7vC%H(DsuKq:.yyrYGK_?pfXB6nxvD]t@v_&(0wCrnNy;TJYEV@^dlrK)l]?^uL9g1Qq!mG]%t?19AZj2%b@PCHq#ZIk#:Dg5i%F3nRsmW)bQUfSq!nfYw4BS:tp[M!Iw),RqEE3&6nj:JbC]GFkQIPnPPvOguu1G%V$x,(K^w;ggQ3WRScr2LYy1!tk[QXr@N;YXPq8R63Jn1U4_iePdsKri+O#1UM9=(~mXp^@GAL^/1jjXLg+M66dlZu^bQWw@a#99#avBU~83,maV,uRBFw!6_sAF(a8/l0VlMx3QN^/+F80IYps0bt&XSHZ5smjcaIC~V6cv#%l=o-zrVv&GQ.w2yUNs=+u419fy5(Fx0lo/E#gHi+9ad45r%b.~QnjXZU8W=6t0^pF+85s-C;NSVtE?5+c3VT+B(t9YP1QHN(SPh4XnD(g!XR$]*Im/1bp4$gL+r%2Q34=rEtzwQ.5PKAIW7=.SAj]y-Vvl~s)f_o0@9,S=Cn]i6sX.q.4kSN48nhbMxr#wl*X&^U5g@IyN==[=9Wpuw$m80i0,n]N@AMqvyaeQAIxt)yM[y8Uia_Oj;OF/G&00/nlcL80IwboP&Cj)HKvo6.I@9kgAxE)kiG.:U#LR_pgCT,_4l-981]Me[*pwMAt4XYL91t//G9/ipNhh?ufq]X:RD&![n6#ODp4A_hT2E(^up$x,(!j#d$cRaW$O(YJ2u~Z793b^speRv%Amya;jsXn;nax?E5DG]+)u5[PCqtE.GLYsek:]~VHaUqwS[4EEfH85*&00/WgCPz@v:9@$z%XOjNvuKu3@d_t%i6P.J3hpqDh3ZAI5,G7%vuhYm@VR8fKVV^kaSUa5@2zVqm:GC-9x@TK~-bh9^b+CfddK;Rqa]~fX[~s5?^vgBm=$3C.G2FL=WXdFbEDV3IZMu1Tr!RW7=PGvC[n+Ai-n=FhD[k-BXKi05Rb4Fp+R!P!M1d)u9Ox5Q2uDgols.0HF;n0Rj~R0v#R/2p0tn0R]mbogEMbW$juDlPy^Kq=8-dk:!V&BRPpdv:7%,#iZ+)1xSM)GEn9zkcTm847sX7bTRB&K=Vckf_sHenKFA4h6CEOO?6_FdsKreW16&;#h~e81p=.^i53.CCsY-~uyFP%aQMNwq7v]5#IYj~X*p1$4t!EIw3%oOK~Qtp$U#uB242LV(rfmuhKvwu9Rrz)f[XX=bQzqN!VOwagn)qINs%I9S[fLbqKN73!2og)#GI+1@NfJ2Vvco=dsLIJoV1,Pw4lgy@9Z4,dw6i*p)hk2Rjg6URv%)H81_ISNHY8+n4]mZHAgCgxoJU]RjWzLg0Esuv:AI+fYL+QL90Qnub8A2o.Yn:AgDZSbhz0m!4GPXlOh66SYCS-VghUs%h-q9Lz/XlT/uO8R7vDKf]$v=N[V[Z1okN:F/#SeJ&Q=#P9qi#1O#3z7CJ6)q!^hdu[+^29L1pML.9i/GWMkglV7oDgm8maARy#uwP!LceThMrkPuihX)==9szKK/w4TpB0N~?rz(WcGRD&i!nzWgFp4FiX3M&JG5flgr;OF.#9a:IhPOLo]WKr!:2=YaV6q7B%83b5+r0bZpLIj=0WYwhQG9VCGL6.d11P48f3WEa#sqySeI0$JGp=D&cj$+Vspn?ex5@1xAgPNq7)u[&/4wn_?h55_/Q4VU.4O&rPL90;O2b]Gbz/8?l6qBNZw4EM%tq7Bx1x+61NHX=RL6e8EOdLI]kzCl6ArVM]YLs+P5CM]&k7o,IsOk+[fsh:KBLRg58nm9w$Vq^32*_9DQXQDaNcO2Gl$11,9AMm(N-)@g-A4liBV@;ZNW_;6BLfo:3=8d_8d;$vp%yA!s[K2%2VT[2Xe#!tX*rj*QVORvYLIp8%uJ1sM@85.GF.kt&_X$t5[D]2v:h5~z[!G#&^@tgkh#oB5lPKr(qt$QR)jBN+@fQloYkPqkgGl;Nny/epw/Yz5zSgmYLH^Qb5w([:)f-*ot)JuPacz#d*,o6NKkVWREzgDsVXpYb;sUVD86#iE=K9*AwkPhQZL=cwV?=m2=@,7L7wI.O7_HrgU7jvxd:!^nFldxVCAUy+^]K(.^yg&0FQ-7Xhi~#dj$8jR*,WN;Ds84dyqhYbP#INQVm*:L9J3QcmnE1wMa53RC1wDR+E)[KE)ub;P3g;uWFKIzH/0lwTe32L/BQp1m:v+4:d@Lu_86s2~ar(I7oPa4r:&ITNgnADdw$6YSLse2C*o.E?[uvoqH66U_M-%3L?t:k$mPUC?8OeO[hf=*yk_PM/Ds*t3g+:S[3~&:65wb6[aMOL.JfTI[*jt1jn?#rJ*1tgO-P()O5Ls2T2ZUdlr+S+O#1Si$Rjdj)WRLby:^~&W~cy0A7U#4PudG-,cfSLCZnx+NB+IL99]lJ&HxL[.kREIcYkm%SsTZ9JHeO]me/f3:;)Wmb4+r+^]9bKISDW&SH*~Al0cC0~QVk;@!Xq.^Q@9(vLJC7cuT;#31G+L:$$kX_JjkltBkEX_?0[ut5j4@sBSKEg.Ej8nqtLIm/QM8nm9,z=X!#(kA5u5@zjp90nv%9(G(B)gc&KFTqpXdO?%uFW%Lmgu(4vOsE8u/e0-Oy]kb~RqavAb1!0$#2ISR)gbHI.^O4@*R?OmPPvLni3#jd70yMoDJDUSfKbWyz+*.kJ*r93@XY+(#2m#Q&5R&Hb6BJ.3;2puwIKo/A:ebGb5NilEFhv%nL(?d:GRs83m(/eQ4yY!Eat5U7deSS4L!@S;plzzpw/lDh0bD,q%V6Eszv*nl%fbZn~;jMj_UVf2Y[qY/P=TnF()dJy]bW1W$aQ6ET3x74Ini-G%hnaT8?wJbZ9Bf$xdpN2CXQtpw+1t1I_8It5NL&oV6W6-DtmpK-VIagruQ[y]bW!Da_$$kiiil9%@(v0D_;:ARqvvIssP[qm/]_ps54eq~:1LNGjOXszKMW4x1i5P?s,&DCy$Ek[?A-@bo;35-3Al!)E_Xxy(t;5zS(dWDpP#gfC*!8G3tG#N(Q=,Nr=dGJ]y7*/IFrGJ]x;(.ik?nLW!v@w7/SB@P$PpA!uw@swFCkf7!$sTb~Q@dg)!gc[J,y]kc$7tUHvOkmZeFWj]uAwkPhQZL=cwV?=m$0P?b]mfbtq#VVfgP4=qYZ8l)F)37#EjJ.e9]3:UQN$dzqdm/9S.YgPNe~GbPkUB[2QeqGa=2K+Nkfm%NV,bN7bym.A^TeO7CHfV:zJgSE1cCNAzW?3B.q~Ttw:(gHHt#!s![C#L.B88OajsYPqj!gdlYh?N7_R%y]kc!Wz0#+Or2U#NaigEwTe1mLD3-+QcSt3fRZuIU[C],XTw8bt3naQ:].,H&~!Ml3mMO1NC^[(1;H@L)+rWn:]1M%ba@Exldf]mJ=R[Nx5zb$kq5Czb5w+Qk9L(GFj5X-.)sM]4O);W9@6VDYLRA(5rhT~(7nrA5^!;1n4@.A4i,:z=0@%q20@bFIf+e_D7%9Q$*Bh^pysU:f$wV2T5du:)ulnq;OJc#8VC;UAyRT&N$-G+GBQD]J*q]%R,:v2d;bi,i$Z^B4a?6*!NI~s#RUa~d)TBP.J]FD%vvv;t3~!f5SvInwP[;/wMa7eiaAv$;OF/G)u73v.^O4@POT@1?A:_q6m@w%qC(GWopV%!B+Hnjmjj&D0vA3C&0:&=?0TnRKGmTJ2pAd[;OG164r.helOzPfI0ExlP,@&6wDu@mXgWAJi%Hix;NW_tAl4_N9:pTx%~BD:J&sg-yT~.Zfd;?1geWM0q%LyOoGyEo7&)p%Xj2Cet3vlJ%t_^eBIq$a(F7W[;s:~e2svs!+O#8qIf+gCX-Kr&i@rHqDUfp##^RP(1RTYtgPOG2,=U6!AcNYpIyf9$LXW+wmZUBQ#UWgCt5NTqszu5]m.kv=T8?P7VqlZaVNha1At6x?%StU]+]B;l@9+Qt@ccgfxobi/gP62mU%9J7.b#?D5PMdOij9^nS]VTuD%GUr7LPSZB-]F^wP,5#J*qiZI@$DsRtL3cOu1._(sj&Ik9!^tAR,N7UgfCh)b@DQIy@KhfTuM[ib:F5PPY.0h1t$xu+D1~bq6gcgD!Ivq#biq%Th1ev:]4C#X*Oft5OocVvvnFB/$khQVgKhYLI2DdzOPQ:)50jtUl%,b;-(MiVtd(tw?(oa=2(eSfiy*HEBij[.kREh&if7R)ZtTX+7;HB#Q@&p:vj$(Zk%uQWT]#j6i+ts5y&8,1C,[YeG-^%t_^e9K=#m3l7H2uz[$1AqOo,DE7etVveBZ*kFP06m&2NX_1n=5@JbP+O#fnMZ8pdgor(gNL[DWs66*AVp&lfLgL@3uu#DOL9J3OFWl835.$yaRstS6N+hyYL02@topybyp$nFisRvxuF()eas!7o2La:2(l-5;97zBe:kGY9LA[KIa%u*1U6@5+*IjTXB:]1Mt#UTrG0freK6$$]MhztQ~YSN1Wl;]~-h;NxyC=KK7Vp4%BSg1MeSRq(:kPA?+3kV1m2QetNNof&j5^kKm#e&asq5?.gQVN9tX-9(K)u9Mei5CwZ@NgaUJVb/JBn,s7$P@$GOc/-icm+Jjq]^/*2aX)o@OU5Kuo%;TIcYi/PEJJ+PJn=hi2]KDLPo$uKth24tthZUln[kKl&=-i6$Eou:jT/P2wb$BNIK=Ni8)ubQcj9FWrPdOg#kb:ijRX&09VhCQVf8rImoHaI1z!dKnr+~)u5.Atp[gSgejEvh7W4cRD&uBKu$z?liH,6u=NESL90q[1R=j$957xA9$qXA0Ro-9)uh%=EFlIU;P5_fAm$^(&00*hbif&TE].~2c6$@r1Q0S9#H9)(&@Gk%fFMCoP*4!CED)d&6+x:;:l2!?/U&yIpt$9vF()d@y]bXi!R/BE&uWr%3YHK~N&yWNoA$9N0uXA@K%ohS3;MXQ0+1Lmq5/g7L90ou1XxBYiAscyL69f4T1:r)B?SxfPMIL)g(/Qjgf3![Jed0wBq%?^I2afRXSs./AfZM8fI!26gP4/q7#KtZiv%nL.xpzUXe#C-iAk3/q=iqi)k4RZN@mP&nzbP[p4F).q(1^JqwQJ=2ypR]i/4$Ntw~0KHET,deau:yr5!9nN$g^VI#9u=qu-SgYC;mS+F_Pec!O4:5Ng(&lW7[@0Wu9*oYko61C9m+4T1s!@N=h6&~(Y*j)](H!p;_yz^M(Aj)ulTfy2p-!$8MQtwje1aC20naBy%0R0.*,a&mGyK00zD929CG2nY~3l]?].v$NWx9=Qkv.^O4@7qv(,Dm]uyLV9Fz1DK;t2=,PxNnX]hu~@!4&uY+gpM(O!5r%-TSqGLD-O4C+CpAhsJ.C!O&RWv5bUCR3vCm;Z[3EsaAmynR2pa;yBI!K@+C&.)?n+HkfPe&OC%I_$QPTrN5E4173JMPpF$WI[&ae?&kaf#RR)jBVbz%7XFHd6BBzqW;FPy_oAwkSa3PYH+Xk5lA(wp^NU?y?qIjc;7?H[Lqs5OaArE]2+tt*.vDF^NHu_DJZQWAnkYS6ulYSfj=R)i@fta/J@s5Pra4trLVHH%H)[.SID$T@Q3w57$xr3!mkKtr0e)+s2k4~CB%4q_yIUgj,IGWMwDmxnPYEP1L)ub8x%ok6Qf4(FDWa_tvy3)r+FCS1lPGW@:3N!K+.)h7ANX*pCH;P3hIE=DnqDEm~CVw8j@dseir3!0:zNnGY7LS*K(QWr5vV$iwE5^vr*X-mL]i8_YSn4]l0HHkuldCN*ynzbPkUe:8Apyw=V2f3;CIgClu;qX1iFJhF1A$t?)Lr2/ALJ/S!MlN_ZZ/A&-9YM=WN,vzn#UVkg6mWx=t6Eb)nKDRuBEy/r9=QYp4q?]sUIfPGGJ__35HGPv4O&rZUgfC=B/=mMP,=hRoA.RziBM^R/:hk(pyj1EH@l:G1^Zg]8pNL5qXQ4bdUIN^+_0&X-YCE@gPOG5y]k$n[OHbzWE]kv8URsF4O&xr9Ob1dCryb81dQgfEG#s1Y,^Xea~7LyO$Gsw+2/7R&vO/pdzO=;gWA.49@Fbi0s^o;;NQ3Bu3_DQnR[=&lE.2)n)!/Kp3EAwB@:&$EhjqWy?BH=W$a:5D8F+OkYxukNwZFBR0#&PgDqN4la+f^DGRfht!Z4vN_L$:D,X4+A#)UzVxySFp5[Sh@qAzS.^y^m&0.iXu5!^qd~-f)Gn%y@oYk!:HHkr-bWz0jBTi!!nR?tZAq&[~F(@WukYv&KB0x[KCUX:ooW&tbLCi]TFPz04AwjH4EQ6ZGkU[8?$T@P[RD&ahh&^$a7;Y;u!b#lwEs(.yAwjE3sSDo4WQU&SDh+Cr(^,1-D54EoexCNRf(/;ztten~Vo!YK!BgT5)~zeB)L/axBwUn[C%vmmgP4/s3Ms(I)u]?*jSUSPCr%2AkZ^U)G&~3hs!F89-9zI9.OBpI%t@J1&1%xQo?uj~Vv%JHS_d]-8X!T-C*0K~qyWGym2(nuAnV$rmM.RFW$juDCca^Qld_e[T*RcwI[*k17iTReOnr+&%h.%BQGVtmlSU3/PPwW.B/?o*3cDcYl4Z.N(t^E)+Qb/Zic%1#TGEs[YLa#BTC_H6La:s1N*6InT9CcWV,$tXbC]$qnzW==KISDW;[qPj%u()Bn#7;&Jl3fz&03I&m?rYq&vRIndlr+Rn8h75e#I#Z:JMU(R,VNq$=VEGVvvM5[&NW5n^!ETQE+n,DGCi=V-CIP!VY55)~PAM/B-U7/B+m&Vvw64D^4amX.X%]NHXUwgWD&ui8@OrCIH8/J.M7XT1.!(B;&]!K:;oTi_tAqrZ8&K$;jT?a_-!Vtw@60)~PoJ;[o2uAl0omFe(QGYLb]Edsvn3QlKUuU_;/,YZ8Tcl%dX!rF;ssT5sOfa$rI2L)z7)UgohVtM^2PDG+-DCqED:Vor$/@9XZ3J&I%;z(@TTb6BIPnzbQN.)th04q8)u;NV++7)&,n.DA5uB.Ua[hX)+iNm+,Rs!H~;QV@;zBE~ta2jm]bgI1K-tgNi8/&%e7a1an+HLFT?eauQ1oW&tFQBhG,.)tZ6F,cdRy?2cbW.*3s%~DcgLRlR:4h]k;,qocHoaho$sRvxNwP,?2i8ddPh3s08E:B^-Me~=Hq$oLwwIOpB#wiQjIWiKQ)uz=Kl%.RuicRxaw4n$!)v0=0#UTsa@9+NlLR;f#Qdc#rwI/.mtXfnW%~_w,a_ty:j_sbB@OWP9U%9J7N[soTN:]aM#HRhMt5Q=N8pWphgIcuQ5OY;mX,EQ(QhfHYN:]mx1qC?)&0:-@@&](u.^$SP;qbxSFKUienR60z%R[!?O;.@qoazl)OpH9V(1pxO7;dw!+]Br4T,6_UD(5XHL6)s2m2Q2kB+HnS3Q9iJ:)53sEIidDp;p:~sSB8,DJNXT1V^^6moZ2_2^24t;P89ea~6bgbC]E@3!23tnjY4zAueP&Eeo2pHELYuwMa7eMutoWdlZBz4oE-+Ar/BMEen]Xv1we?5@?Q?p$3p?&0.i1pyn+XG0kF5dsc,QdziH?#HBn/)+Gy;/P?iLi%O?*n6%%uvI1d)T*REJI[*jLipRA[dsc#@!.e+0Ns(t~&ZjwvB/?fnS[eV,B+0YvVo[qPL6b%fT28sDsWv&zQVO8fT2N)odsu=l:)NE9IG)9%(v:&[=G.RLV,kgMds;)w6cqTh7cogfkiE/G6ot,OP=PU/O6IL8s*kyel:6GW5OWlJ4r0,BKIW+?(wj927(wo8pL1B0DM(U[dlZZIPniJ@9QH9tF,SsyeX2qip*~zLN?jc4)ulnqsS87zu_ECiizEo.5D-=zwMjz(HET,tX_C!b*a,(U4r.b52CXKyDCxs.F(@WvHAyn^xywpdrOsN;gD,Pfh&_rh7;Y;ucoGzQ+]K_Cq]xB8DJNXT5[:_lz[+l52CXQt4r3IBa+FHQVhv(Zt5PlVHL6X)[[V.a2sLX:NWKC/gh:Xmq%V6E#i4tesVU:ywTWKl(v)HMttq~0fQfMiYZ8Tk2QetV)^9Y8TC_ceIjl^ldz!;kuin+EfWhrzttvxNMin0B1?2aSp!YFW@wQm(CLs1C8pNLQQPm(MAufHaE~A:YMnTM4s!hg5w5bR?of:.VBIBII=bED(QZJ*xByvIQ+SMg)fPj+&V1R&t(*pw&;OJaFI8ZV]n$=LNL99wIXWYc0SfpKpR8$0m$GNIPQp3W+7d@2VC@+?hJPZy3n3I(bJj9?O:].=8j#?T6dzPc8$DFjCy]kb^W$aoECca^Qj&%mDRC2Fkl$jcP#iYxa4q8oqT(q3(LiZ?r#V56By]k%8@wHg$qTuEzwA:uTh&qFqlUzr+LSTcKQWvpE#HRU*ia_Hyw3#%0w4BS@@N=k5PE/7ORD!NrIch!o2enAJdsKv:b5w&b6pIw*wMkHWdsLhDMGTyfO7?Wur,!+!n6zBMYZjY:@bq5pP-%6pQuj59QWv;bh!H)D7tLzY5g@KN9Mz[NJ.VE@J~_[]!C]orpw*.,b;-)1lrMVH#UXPP.*6&0@qmE*a~6cTgCc~@v:9s=%R#T4,o%^jL90pcFPOBUp+U[BB.tSQDJNXTHAy/5H!2d3%vz9_S_iccZ1O=4B;t:KVo[qP4q^Q&.^PtBY:;C3sKL%+xy(^8#aKkgItYXulwUb%i9&-xQvwG$ygjU1h3-CA1W$8Rn4~E~B;vNeQg7VVt5w0xuz,j;HwQ6k(xCRO5P]BW1P~w!nzY!&wMQz0y]kc2b.9dkug+pnT/Nogmo-iSkh!Z#-iJx4(u6/!j/8E)pds#Bj&jzNdsc(5n57*Kib=oxC1etLAyb-Qt5NI[j35v_s5NR$baPg-1@mkyWYknjr;p5jSsBHOSmr4w3S#N8I2@ff;OM:GuWHnlI(t?M8Xi@0*rcHv9K^UM5eI:bQHYTf.mRm/N3_]iRfhp0p83mK(BvAl$32QsBpk&agO-RRAaD:/7g)I%ks#HnH^_E47+_;]LP7#IBiywmsOgcST916yEfGQu6hW&:AQTW3CNNSClbs4/)gbGZ@N=qB53y,F7NjrB+QgxIoW,RJ/P=WsP-(NCpyn+^7cq)L:OG87Od7PN(]&ckQpOHyCi$#Nq_&;Ct4f2Kib5B):]1Z9gut+wq?=gLrB,[ZtxKB4VwHa8)u9Rw@Aw_2Cpn2qea:Q)zC-L2C?d:jp;g_Stqa/4HE3Seb5=J=@N?&USG9:srunN%QdAnm#iseITD066xr$PQgPOHpiAorltXfyOYSO1YbC]Lx1IR)Tq=)M_BouR4#U&CJKtj[-&0/kUsbUO4!6V$oT*REIGWM+nLD#V-Qck@AYS4A.45d3Bpx4YwQO/-%V$gN$(vzYNHEBKa21kvUCpzXWR)gOyF?W2a]i]M36dJ[MOufxg(sk_)6r,+k*rXM6Uge.6GS#Hz&d-=op$b0~qs:wbQPxBew3@^wlda4eVNm,NFKZNap:q@JB=5W3u_EIlxywrCz3p0-rOjH9AWwUkF#Fo1SGkKq486=,5@POn6qB!enxvg[T*avC//Uv0kFjY&9FqizW]CluG7oCeR,]/ZizwuSVUTlFk@_;f-X/nT%Tg2IN~pknIafKWQOdcAYLIp9lOn:-;DlgOF)1/My]bu.@sdDn5TNEHDM9R7zjG30qX#i4r05X/lVqIbAgT:&r3PHZwTLp+y]bvqbL;79ic%1#TGE#_l5]ccFrOb]r7&1jVe]J6B;wSpu@#/]xrsvdxyw/)h0J1*BF^$Kg!7oBSGB4@QoXB6-o.FKdsdXuVvlm4S_d],)g;j9hv6sON:CsqYSOu?b6Az[NLP%X6pQvL20-*e=sZ_KkcBunRD::KjNn_Ra_t_V/B,Ik/QXQJWCJ5,nxt7?LKuvL*ylBBN[qFUT35BI#z/XqNI9!bb5=fe6W+xke$?z(.@%g+tWne?:^#*8u4.BHp:vj$Nb_y+243c^5PSA1F(*)SDJU%VAm%9d;qblM(qu?qldX.oq=8-dt4Z(Li9%4pV4&x=gI1JS7rAOekhzRfRE6zoR,~@UWNuV=vzoM_tV%7RJg6^i7wIuPk^5Qoh0S7+1dekQ[.RreNI7dww55-CFd%!]JY1^SYZQw,u_DY^i$X-AQc@2;)h7MT;NU=68nveV[O8]VWE$0[gW9y(aC4TMDh@KCYF@rSt5Wwd;OK.)#ir~%5GW)ZT2pZl3Sklso1E4q/CLV5RGVnDDNB%hYf9#/t6EpN;P_7wVyp@u.^#q#MMXp0!bc*)U@hY3gWSbj,=S/CQG;i%tV!%rI?2RmCC]~rMe^mqq$o9Ni$(L8l&Z)%s!j8lNXbYwn3JQ8s02iFh&5;FbC]!~HEBhpq$I=1#UXQ8:]2h=+]K^mT5oY.Qd~jH7#JEL7#J8BHEB(ldzO=@E85j1NnYluYfAUER.z$WSernDwTV!3qXF:u10]rp*r1=HVS_2qAoi?[;P89xF*YbU(z784B?T]#Vo-#gDG9UgfRUW$lYx@yF,cRCy?2cbTBO_4i%O(_:];ej87C(@C;YW,s:dQHOvE15dz!;k,sUM99OkVnl;I1[K?y=F+4iXgE;Q1;9dlNMoU7WTPKi9kl6B2e3N]~V;P5=v5^jyX9:Py+L:efWn4_:xRmc;6sRmI1HEA-DgI1GY/e1_-n3Pz,u_Ct50L]q9DF]jzxKT0o5^kJ;fdEf)fkcAAKthLrLV!U*2CXQtYS2~La_tv-:zI=sM@kpQh#cmvr#Wgu(13ylN@nbL+O-Jx9=VWYtw_,#Xfnj+)8)stY.Y=NqnM.jJk@ZRTGEyUsP;hVCf6X.$qX8[kQBtk.yC=&C?F[#gRG9Nv:kg;$gu.32VT[AYC7hri9uJfNzS%CV$gNVa;+EoGnSK-#whEvj*lBW:67eI2wdf)P*movWMN=pfevbrdl-jkN.#RCj8Ydd&SH;c$gm0@2wc?mXgcO8g9,-VC$t3s@hAODj,ci!kcIDJSd/bm.)wCe)u[*,@bo;US2b!%(z(l0)^Jg#TC_cmoYkd!UiPsoGS(:uL6?B[S[594Vv/;2C5g.Ap;emDsSBL622,5n*(CO=C1&MAy?2B-h3sNb4G(h;kry1D6Bj:#T2g=lsP-L])gs]K!AS%hCXPUc5PO)kZ[#!*B^)uHN$/j(3Oqr~.J]FDL90qHt4ffBqY5Xvp;g=PDnr@_2A.ZfNKpm=YD(s=t5R1r&05mEzH;TUl;OFxL(h9wqQwOQ;E6%L7cD0[47sa9PF2lPldeu-G@dnjFSUt6dsvj9+]B:@28qT-DF]rFxCQLy!C_A(KE)u&q#,DGfyBqyfgxZ(0RccOb5w$%+N2#eLJ+32EFC;o;NUyW5K@.!0T2,qL90q]A_SUF3S.Ig0,6:aWsn63hfZqJl%YX[iADQZLCwfHs^SF~cypGM)0m@op[i1lpkNd*N:ZVq83H_b0Yw1[X+;q(RD!5Av:h?Yw4CeOSd.wYI@4zh(#N$(fqkk-Tud0SLV!pFl-5;9FcgDUkrYg10AZpLKos!NCQuM4(rf0eh!Bu!QDXxGAj%G6nuH$3Cs+,EgrVmxgf3![9!Pr:If+fSl%WF1r2:1HfMeRkAYp+3P!O=e5TFoHL90qE)7qpJT(q3&I@9kiIajqvPLw%[l6B2eNERPzoA$9NfRJj?MJWUhv_mGa3Tc4Jm*5q!]yC~agc[J(ib0p,0W:N,4FM^wCINIA7y?nAHE1fZd5KAvWLV5:Pccb4a_.-*nzbP&9=VKUtw_=z&_AX!1.TKB6qF&vn57^mDBwYpYFyQ/bqV(^u=7pLLk6uUe#I#13JzM21)SxnT90XnT5aMDVl+XkHEK.^M?F?VXe8#XKnx5RXe![nNtXw-Rx*96baY~LOg3~nwV=tFtt,:oijW=F@N=m,=HnJIKn#TNNT]fcAn.HFwMs%r%Tf@XTGF#U)ui]%QjUlqDE2^=BI6+DflM5/$H=Uhtw@5-tu~1UHW*-lLPA0UwH,1Hz~KX$kdTn#VqkFKLCjjLqm?PL#GK38@NfP4k2Og$?A;jOC?cy];E9FLF)1/AxoJ7qv+P.BLCi[m!.wWSL9J43%T^+:.zChx*bwF.r!h)Gj7kt=&SFr#YgClEDJWkaIch=Yxr^a5mCagG6(4gF@qAz87deSKQn]:3d8y7;4]KDFn#7/u+^]Lf7vVuio-^8kh3#UF9;xo!@9,S!v1u]]If@CT#HQyHlv%@aib8[_2*O7,R+A,(85~=5;.3lzok7e&;St6FB*CmvU%87yGJ__3MGvt?dlZwPHEBhJdlaN7qujM2UdAa4oA$LxH4t,F8r3G&]q0gzR2sFW]5h*iq#U%S%UV!;8pNLYtV$I[YSM~1YSxv@2Q[VlA9GlhE,orC)uk9$N$k@!xNbqrYC@_!DYnlw*x;4Pbm*wCM?0,Jq?W:FG#q.cIg3rSd)maPBb:yc!R%5k2sw*InxvwIl!TCbmoX.Q4!x:D[5En6FKW.LHS,peU6;g#x%R0CYK~QTa_tv-:)NE52wb$B7curNn-@Mx7w%$AG+?c::zbq)Se)ggGUh1,L6)s3Qck@Bgwf&cpw4p;opThEh6C87J&Z~c&1#Z^gk$2,xr#~?h3-Zdq%LCAwIO:J#wiP&ttna=HHk]*eauQ%+O;%rUiPgkd*;AHC]S_0lOg7=sVhNni9sILt4jAZT-nIX1cTV5g?^qI44,2Z.^zn7&$Vbmb5?7!wIyaC%t~*XiA9[2q#-N(6c_;=O?Oygw5T-^JV.j?nzWfRt4XiJ#Gx2L)g-T./BY;rS2._)47tl%@X+G$PN3!:5@RlaM@Zp[VC43(xr-(vgP62mhqY=-xr.4Wb;j13C%.Zv2_1@0g&yW5LWzR^i_tAqrZ8&Kh0Icrq%UHWwIO:]#wiQj@N]1KkaJd:F(*fy)Qi-TYLjqk@Ngij4qDTGZX;qIB^)oNR0rPHrunN%-Y1w7[K(G83:w6udzh4;)ukRD.*h54/B-U7P-*$DO82#C#b3FsQAC5.b5=jjLIcRp2C*l(4^=[ICqPihsEp:ZP-(ZGo98Vl5Rh[xV$*F7u.()&-6VTqsVeZ[ViX;Mf(/;zQc@cbFfcJ9U]En2T-;R]+4nIhzH/0Wg$J/n36FCYdzO=;oW&(hEh%xcv1wf9dlsAb4r3E/sVQ+XYYZOdCJ$/U0RSTeT2SEOYSO*!PE,l*R)Vf#*pwN2Ue%!M1oo*Xk2z?NB;eNRYS3%u@9*92*D+]1EIDaO%vubNu3_PUj&jm,s5NLkA#)g[N,x?9ibcVznxrT,+]BrCQPQI)QVO^:&_8ZC(sHkI+Qb/ZAB)Fl/BWln6m$sD6q7G^bfMh)lrL)(q=i-Z)+r0v@N@=/q!6*tq%V7zLNN1I$Pc,TYZQYa![]T5T*V~lI@9Y,QP(kQP[W+Ka%1dTDj??jwP:;I)u^T-*8w#kj2gwFNDD:EmZTwroW&)3:w~a!2wb$BXfpOKi8)uX;NQFTpv%ycHancf;NW_X4q]M+dsL(-AbtpJR+E)NUd5!#DdwpNj$)EzdlrMMn4_:n9L1pPDJVe!u_CWReXBW@n6#NRUd1Hqc/jmgX*yh7R+L]kwTVK5y]bYN3G7l3V$y?eR)ipqw4o;@r7CmSsYzbNYZROIAu.Ax87z1YAj@DPY:b=MA[W7YszK8y7abNk.@0@rgc[*jkpUvY5-//O1@%/nBGNVnfFv5lgI1K,m-]uBXetO~bFR,d+!XTCu@!8dxrsTKqwP[,Krh6xDJM-txrsvNy]b^dh0ID&CeLEhG.#T,0+cX1R1hd(rp]uJ$om$PNkU8zs!A6zSX[8S/e0:Xi%F3K8nl_I2MY[&6mus;7G@*~%h-q9N1VkZEcPiU5QI/D7ddG.k3EV;7wlqCtRUtk8SPRG/=.xMa=2$wLWsl.7Lz2vofZOfN$-AZ*p=,7HAylcgO,!u1wafC4]Fd.a;*3F%h.Fb.zB@0M:?&tlg1~tpE,*[x$RPpVo,(nq=)W=9t;X]HHt-7YSMD33)r,o2VT]oNHXRvib.C:QV=wbAW;J7#U%(a@9+EkkF]qq6qBsR*rT0$T-,(ei_tAqC]SwBj0pCzC$)+;J&HmQT2O[_sOS-Q4[R_Udlr.c*aDmepvhtdtp-4g6nmKVnK+PZnaxrTgwPn6gidOZ!NJDJNkfCpjDdlKu_HH6Fmdq)R0$aPU7u:uMCGLCr;F=]xrsSbqwP[,L6JtmY*aam:zJgSK0ehP%t]cT)RpM5RFp4jd~Ae!maQi$4!w&:WogV:Lr!9ndsc)k1SSkl6WFAoUd5ovGWM+I)TgmXqdluZ!R%5BuVRvQoqH5:vqPM-qM##@9=Z%86pD/j._D~hLKu7qrH[:[C3@Z:,zVCo7/u[(3CtKE7$FF[FKW[18FLbYpr@ijJ&QsU%~B4mVAZ7eI#4)RP7rV&quQk%Ud15?Aoi&!r;H7bi$Rej6eeVOiaqQuLd8fm7LzMNMYJe$l*l!T44(uGh8LHCK$[)PD%GUrIajeKQO:/qpzE]jq~~7MwP,=+i8-@[QVfVW.].aYlbuRn#H9.?4O&xtLCi]SYEo:pn5AE_a_tY#.^!#rhqWjweTzw!n53ODNzq2.p/?DN!(*DHpb_z2#h~k/5V_4*$my#_a_tHI4Z/c;CKbU1#G/G1mXzEYYZRM]@NfL;&_0bFldF$vAp&!jCG*&%Qc;n:1r^N37#I?AP@F;U7h&vLqTtn~-shMTi$Rls&00*k)u79:N)EC,V$g,[6c!MVlprk*7w%e+F(B3]PL__$3**dEksQS(4wnF_QZemXB=0r(tp#4jEhjqmi$Rlz%t?^.k7^x_HYypy;NW_G&SFr7dsL(=*rXw1szb0NCR((dNJ924i$T]l%~A_x&SH]fg=FeFdlZx)N7_QQy?2ATW$aQ4ldfXYqn&$H#U$(4M?2BPAYt~g&T[Updsvh%5Ks@gw4qJ_qfir/p2ejJEh$ixwMt6%gIJ]BFtMl=$S](a23*9TSbX,aP,@%:$:uEx&T5c!j)9z&0_ly?._C(a7(6?YwQ5QjVaH*^]mW7o.Ql~y07y&VR)U~OCpzr/LDr[&3Z6ZyPG#&$RD,T!QM@pT=o,Y[T*V~mVfHO2)g0;%5T[yqHtEbt8X(oB;NU&uA8M3?3W6IZ3ZcwW#U#sc5(hFo;OG7Opi*&jN).#.rxrbm*X:#iBp_tK%)c_wkY(*z#0[&PdlZ7K%T^+@CSKJbNjl~&iaFP]:]3p:)ui=$Ix-yR2L_!-&RR_~ziN.$g$AuCmXB)?7mWfOHZh2W1qB5XoE_VXF/-_8N5FuGrUi^MC3]wsY@r-:7(uL3Y:+w,AZQs0YS3h0[x1k%NU?yTYLInM3QA25dlr,?B1A,N+O-Jn#h~cJMwpo%,1ezQu_DIQj7kxwS[4W=Lq]XbJ&QsU#U9HGgF^E*!J[8~10lnv]mW7j#2UpSih]+.l%T[GX,)eUSd?$WY=l]~5X4mMwMarh-DDfKxrsSZRqRR1bFXU7I@&!tIoGvlS[fKuPIMXVgCY)Mh&_UE5@70In3SP/LCi]TvzVkIe$_Z,ZVqCP6+x@0N,vnCq=@j7)S#/F._C(ZPqAq,?AwY&X*w^6lr4^3w4rlUl2S96)u^]F)uiTLUpZ+qz/N2RLJ:(_X+jjG%t]coN)*L&7*9RSE&;KS41l~0aBC8aaxPj?KE)u&;NSVyk803m6oe(sgr,P)N(cy8(Z]t)h&[)80nADa@^VX;(uKeXQDmQDN,hmrO~OIUgD5qMw3%_jt4Xh#nzR[~i9yy!:]._La;*4W2g/WmBt,*.Mf-YdH5fIDQcjmQB=5%sB#^7&SawYXc3cP!*u.d:9=U@$.)r6Cv1mGg5?^.b+M_Iw4WUN?dsL&Plp!WI#U#g/J*r9.AqW@MoU7WUEhbvDwP,?2xr-&9fy[1&kU;@*3s6BYNuI;eYxXS$U65+hGWM+IWXG]cy?29rb.A2!bFX5Ow4HktN,txa#Gyf_z=Q[AtWnm+EEWPi;plzD#ia=Zl!5]r@AMw,v1v,ceX3GdHHuC0frWvH2@cZ4T2g_qYSg9ea_t9ur[og[i$W9tQVyg&XyD.?&~z!#qpA*KG*)^53)rL~MIO~9g!VBgNHQ:(i$Rw)%oYnd#2UpOkzoO1)j5kvTpF~Z=q.]T6TpFU!t*lVDM&(4K?vadD&;f*NtZQfkdHZu(q+wBCB)BSA#)UzsSB93CJ7wn7(i4EVg;K_N7%I;7X/oMF,S,VNQgN0._DT_0^+x9:^&CSYLaAma_.,W%b28=Pkz,Pg=z4UgO-RQtgJ]Zxr-(*BqKy-YC(]q%~_k,&vMdb[.Rp;$T?8c(sHB0nzR*iT*Rcy$mT6a$2Dm(y?K,Nh0ID&%uizyR.y3kIg3sE9VI&$%u,OdPhymHmZYIWoVBHU#U%)]@9-kS$1!L!ic%2+;OKw#uWHbBrE;UcQp1^HT,7M(DE2LAwMsg;Im/1c;plzrAm%9dwIbyxn6z9RF,l5.gI2WP,!*DVtb.mhN4aZCy?C5?lkHMa!ov#0AruuCN([PdT2N)ndlHkc%h.G[O;/fLD9R05EeBrav1vNysLV;bc5@su*rgple&wj?at:OL*5:0RD0zxWn6)8tvv5*lL6oGhPKrIMr1#BIFB%_#AxvWpDGQjTEl6I)wQEA:gP62m$SKHtOokINM;is&dsK3,%bK(mCS1g%Dya6UIae(wAuf4_q^4Z~DJNXjgX6LGT*Rdc!1l2yv5HE3w513S-uLe1NkV*Vpn.0[J*,+(:].;iP-pVClX2sbp4F)+@N=n2(u4(6tbxvAp:tHDsVmsE21y:_N-:APgCbA0w4HlYt4c4NLa:-=QWvpGwIcnh%Tg2;QVLf+iao;AB0^VH6nhq/Ici1n[&P6ls5y&8P4g6@sfamh.nvaf7Mqa#Eoo45!r9:V.*g]NM4FABQueKCAcwh&O$::mdeVa;*p![U)ga5m4O&fnUgjvuI@510s_HehP.t4o+NC9C#i-624qA@XN#vwra_/Yd:zJgWPkhBBLWT[mIg3&kwW81v24-jD[Dsbkj2NUIw4zCZEHHCcFW9u9AwkPhAj]ar7X;1mQc#!ygvj~rq%LBVibeC5Xub%!sW%5PwWi;Jn8e%~Yf5l~n6%%u7OM.]2@cYkO~Pj)inzIpGm]rFL8OGxX*p4V%~_e%9%52u@9,Y?*EMM_e0hse3)saSC^ty)NRak1V2E)634yb;8XUzX@9-hSYDyeDj8a#*NCgc&BxK06F,l7Gy]kdjh0Icp!46]5b5x@K![QW.T,Bh+I[*vwli#svX*z:e+J_cZOoN!CF2Z7/MZwEbX_CFyHn^3?q9E0&mF[-7lrLh^z$E)rYSffr0TmS/r3O!wttc^([Km#elp3?_4!z7#!wJk.Z/w;dHbKi$+@fEILCaC?IuK,zCC4#IT2)6S3I-i/q!~&^/(AJW1]~ESC[OhI.T&-%%q+0r6R8,nIaefNS@,^YVp3(zdsLGymXno8JjEQV:]?hQYS3lj[xKL_u%q$V#H9*i@OU2j$1!R[RTv7RFy_34LU;$*#HTSyQdGd9V$!]gVw8pL[xb+*Tp(m.N.xg@Qc))]S[N92-0m$rgomJGs!^Z8kg6&=)[iVlmZYy=v:7gY)hO$l24039X*%^)lw5~7sWF3AuX5CdSbJ8aolG)bU@-onLCjI=!.e+8#i.Fv4O);YeC4SME)H6eO~K4s1]gVN)KqyW$T?Em[xdmNz)0Cxk8-+PwJ%En#i=H%=PI;yDC=BBt!P_-ttc^~iAmPyn)M@,QIs0AS[NL-(4%S0j8WBwx+?U[QSDNaV$?i-oDz_GQjVD?Vv:c,?AwY/h&5;F7NjHuMff0dv;w[iwIzF)!(*eGw503u3]nq#LE@R9Jk@l$:];K?V,$pef_8?njt&5g@NgdRN.w?-i&7Uc&RUSY&uZ3%2Qg?3)u_fD8nve2t6Ee.i%rOVF?RZ2._FtT5:?BttZd:[F:=B15CH,;jsg!4Rm(_rg05nYq#1iu)hP;uNz9r).^Nn4%u.q^k8:E6uLOn*p;eslsSB8t2SS^1)]FM7(RPq:lF_^:._paItw&TIwTe3CIjTw*T9B&?Vop[fr$[8nopThEB.t9us7gH5xoSGtOPNXMLiVvJ3Ma8=dziE%MUGB#a~L&g3JqG3gdXLo@bo^TA!*4WpJNu3EgLb60#r#7quRzPUc]WsGWDqDQJ1wzTF^^#D9a/5n+~4lDM(cfiwu0[a1e6TZVqD6LP4uimXw@/T32P[kdi%%kY(&r&xwy_v%^x~g$FTdlrCbD1r+-ON$mmxX+6QKlpx4CrCfVdoa==PsRvxNHE2Tid5THbSW+xl+M_He#w7^P/P=W/7ddJ^khzRf7KQ9$C^sX&i$dlxty&i~&SFxzgn.Yl08eU/2C+%8pysJJb;s[=q%LBPq#/72r3sUoQ)HaQC@)ZmNnX^?IyC03+lR4/2!mL(Uol8Rv4d8WYZinka~Pzrv)IKY.^PP#V$our/B)_1l7kYQ7LA#d(]Bw8TCNRhN?HT+QkS)/YLvaKb5y162Q?B+ziU]fl;OG7q^a*9UVB/!Cz[Y&xoc7rmCRyL#Li.9YnXt~(hXvhT*RR0VdgCeVCJnCq=ik5r7J@)8X6qcVwG)%vS8v4e%380ZVqD8LP5/1BbJk$#w6+=Vve:xbScTqDi3OoMe~=Hq$oLw#i4VSt4eR&fY;w$yfh3]HH$(7y]%doH@l:G)S%^6j&.#7gf7lvUM@o9n$=Ln)g:s;/B,Iyo0NpKV,RZ/#tm9g]i]k-WE]k%z06XVA;]+,a_tGk[&hIuxHXGKg$A[~Dh@j2p;g=AB=3F:gcBadX,N^dR-%YRlAADd6s7HITBR:*+^;.2LCsRHuiDlrB^*(%S0~!FFFmbVB+N2rr!k2@!otIcS]ERt4xK%%(1pxOsxTg6h0IbAq%UfcP3m(PNw@s:DK[eKD%:E_#];Y3QK6*+rv0p1gk&7WX*t#f]AMOO6m@w%p?uMiT6.J-gV:~.UdAN^Lgz6k6bCtKLVb).3).Bo5uWBPA0HMkz5?2-8SP;Fcv-E#pysJJb;s[=q%LBTv:kgEr3wSu4i[Md&1%w(&uWr^dsLL5Z.=6wB0-NC9Ry-2p$pi:bq5~RDh+DW/UnC[98~5g7codei9M/97wlS4OkmZeIf+H?2CYcAsTaAqT2i3q-,j(cEeT?FDL^gqX,ej-tV&n89K=#mxr^a&H^/VYl%Uov7NzcDHEO;e0FgNdk8/[*oU^kcLTrqCT30ozVo.rwP$)6%QUU@[9Of,4v1v,1wW~@=ty+?O;rPM%ziU]fc;UI$q!2hbNe?ojdsKs;:zcG75*)/O@9+NkP,=bPoaZqp$1Q3;gPNpUV,kc(a~PDaqnyO06##?XtT~HPbIn;kt4eGkHEK/42C+%FBIYSK9K^Z$J*,,kN)DzYV$g,mk#UwDS_qM=t3^/gFAoSgA$wSqaf8~[)g/m]@AMx0S22o0nmMaVmF-3uNsn@9b6BLOoW&(P)~PA-@ccjgaC20fZZ2ZeMn%n9XWG=Ny]l4FN$p~k._Fq!9M!7egPg=&wP]Kitx_Q);rN01Am*u8T,B/b#UWv2wBF?WR,1#EX+jWlP+0c0kaJk8.^QXu*2P2dN@nhN+@fD9sSDDxEl6I)sTT;7TF]]8h617O+O*x^F,k&%w4*~0r6F?c)+r0v/PgNGm$^G-96hXJ0aO@roW&s-9M&xhHEBv6wMshoJ*,jJ&RUM2b5w-ndls_Wibbv%3mHf;DJMgZIcYlf%Tf~u9JM0,wA(-LI]br]QP(v^G%h)+&0:.Ml$H5uShTNdr6Fp2),4N~DM:(]wQEY^#aQAeYf6LKK%hstmZPNz+^;a:T*V~ofaftsJYZyGxvENxi&7RR+Ajk+3:;,b[.k;/NI8sEa;+EgW17UB!K+d&xH*eWl;Sznq%Lz*wV[tq%vx]SIgCxk!?6YK1[8hpN[sXeD&;f*L6.RTQVg^eYS4A.u_51Tu_3QQgI0rIV$gNj2CXN)#H8v^/Pf2&k2PpQdlrMKduaR+eUNh$stszBY8/HNE)Hr:nL*21sOy=vEk^6%F?W3pi8)i_oibZJ2glf;syWr.N)UrRQZ5tBw537p)+H.2@c1A6@Ng~fCq6SE#iHK]n3UWcs!D[^QP-/0BHcZzNz=#*T2Q=.V,l6=YY^A!Dh*.jX.pT:Co1,_ib:Y3;OG1GG5~O+L90;MBbuZcT*aX1Am$^_7qN-uE[6&)3z(%LQ5=x^I@9,W/O;vDy?2ayb.JARN55i_(uD?tq=vDZY,W2@+^;mKJjI~P:].=8t4Zxcn57*,T,BiqO6M&p,6uI~DubHDIhV00N:071VvuF*Sc9g^9e#Fu+?5:bSc90Oa~7M3@NfI:wMa6YJ&HNk;plzT4@c6AC&2@kA$t?rN,x=?r6ED9)hP;u4qB0ZT*fI1O7?u#osYF?SWF5n:zuV60iMMq(^v~:EJ6,iNI^PoLztwcLCsojn6-&D.^ylfDOL/eiAwe=n3Uf&HL6O3gPNq=r=g95ib54(%~BA#.:Vz_J&RHnT*V?ks!~%V9M&fNi[vB85NlMM@qAzPb5yGk4]H?0#qMIRwP]Kueali-s!FKxQG/(o9zDxi;plzWI9Q4CYLH^wa~6Xx:)5oJPkzLpD9R05sYhJqxoSG*xr^ZQ7tLA@(4f@&WV!8HRv&86d*!7DmXLDP4O&fTe8i-cE)80dr9sV7r7PN[T2p,G)+H(qYLj?$:Ecokhn(f8Eh$BlF?Nj%gWAO3*EL8wUpb0VXgch&Lq!j.dlr,.,qj=.eATTh:JD1d6MV&_j0O&C([?zOBr*.a]i]k-gdWwVJ*,KUAt,EBsSDbrB$?zxkPr.ymG5g3Nxy2-3nLe[NM6-U(u;OUu@#b#a=33Velm-=HEBJHsVG($l!UqVNV5)NRD_nzR.tj3Ig3U62CXT$-N@(?++4*bn_b=UdJt-XZZ2ZeO~LG1iMY9^A+ZNB&udhbX_rmeu]RgB#j4[/oW)!m6o[0(kZTs3YZYgRK=wsvszMZ_cor-uE,o+(6WX..9=ecW@qAz8b6BfX.^QXkhp^aIB=NFa9eWm_QiqzwhCR(%h0ID&kIrJ$b6Aw7tWB~sq?JlvXa-+lN.3@aT35NOQck@BYLtb]b6BJ/w4o:j#VHGzLja1L2.EYAXR%5[xy([!vF%#WRE0p8lcEoEwIOp=tWq!BAxsiMQZL=cBrw6vS2/4+PPxlc$&u@=(sclVSfj3Tq=5spQZ2*SYDK_TheZfEjST^Jd)lO[+]K]+%UW-Ky]k:Z2Q[Ygp!Ts:bInqYQN!mY(mkqD6du*4f-p-EmCRC,q@1++wWV[dZ,Eoq4nfUY6Wq0:r3j:89dnkWsSDiI8W.ea._D~#/e0?gnxtLjL^F8LibAkhU;c_M6DDQgkhzOeRE6wXX_?ziu]Q?;YZ9R5u3^&)ok7fEB.q%xOm]rhbcDD#SGkKqz.sMyxH*eWbqBSHq%UIB)g?P73E]JxfSkoC/P?k^adQ=%!VY5,(Xqk7n#EWZdswT32NpRn9Mz[Rt6Elst4a#JE=IGC8FJEdpzGSCu_56hj#aVttp:khpzE?+T2Fk%(PX9#9]Gt$Nt7J5S[fL*&~:TJN)nG?d*&qudysPystszBD-&g_&00*Xu40sRMspaWtCo^MnLfmv.LpvS)g0:cDP9hqiAwgZ%t_^awWU-j1STV#gP62i5OWfn@ccjP5PMXck!*~dDPj&.CtSuQ6cpwu,#LmpN[qLWT35NOYSO)]T258%R)eAqN-)X_*rZ:vkYp);sR2%E4s#Nd3)saSmp-]=5zJDMu4:km9dlZ/D1+LhNnFJx)O+=^FeET;&RUL^FLP9d$nzG153y)E?Hzi.IcZ9mgPO$Om$4[+&b@KRQg!S_2TY%0I!yMlNl&$k2Q?5vPil_/[&5G[$Tev@7qw[#4@c6Afs6xzdlZBrFWRIbI6.pQZ.xg)@CgI:VI-iRHW+zXfgt6r=y/S1AA3_k@cduyP-*wBo8~QPX-5m[)QjgWrwlN1mF!Yd5]@#UwP]5adsdtGDF]/LfMks3YC-Uyq+G^bNlJ?Dty)(x9M&fNi[vB85Nj5jYL#J#@N@@^4]H?E#qMIRwP]Kueali-)g;G[%~EgL+O;%Ye&wwz#tvfBeali3O@n4!gD5qsw3%^!)g.fK4O&lrT-,t3I[/U~QP(v_VvfDb)uk8A87fR*,G^z/%!8JrP,=a?QRXElYS4rz?O&SAs5z/drF&GAN?hLB#HB&YQf-%?O~?s*qo@G+6e4q$E10yU6MV)cAnFfmT2Fk]%O&CtdlrMPG&E4KSFveA(!K3cu]X@HYZ9R54Mqd+HEF*^lprAoX_=b$l4S;ASd%Vlr5z=FD]]k=IX/~-lnx6EmCb6BNxpMb3nLe[NM6-U7P-pwjv&:g7wuwDJ^N^(X+4T@C][FXNhtQIj$)LA*rXyuJ&Hy9dzz#uFWkkUr9sSEN?jh:#HB&Y%t~+EoW&(UMa)ufZ]EcvO~LF?Nw@ttH^Ym8rr[FewA:!WmYa*37Z(wG@O(e=54oyJX_;TKu]RgBYLue(._Fw59=VPg$V]aqds=VyObqz/2en8#RD:x;Y%Ey&t4eGfty)*T9L1*n0D)j6xoJ64W$a1HlP@Y=v:kJn)g.fK@bo;Wv1lqtxrsrSW$a2!Cca^Qq_K+mQO/-]YK~Rxa;*n=3!J2xQGV5,N,hmrdu+kWQE+n.pvn$n9=##]RHPiln*GgMQWPA,#HRg.K~v,$S@,vkYS4A.2QeqV-O3.F1RS*.gV:~6$GxgTIjTXC%t@9Rw4n%7@9ZA.QF][Li]:dvk#TbrS_reQX,&cGNnDsUj7s,4ib5B-T*W5&j9O4+;OK$%4[PsI[.Rp@h&hWz2Qg[_qUNnP7w:A)(4f]SEf;,uYZ9X7dsvn32Qf-&;OJS-HEKn]a~7m1FWl83MaAt_MhH2oRFt5MHEK/!7qv-aDno#&As*(f;ON2TT2NH!dlGXkli0JFT*aWvGWI1VATP0L,20fLRDjsoa--iUDrEZ,P)98%p8cvpq+DFY!l8=W#ia,[@AMw_7d47PkiDxym0[@VNxyQ[u]Rera_/WX31hMERUYOoD&]FkgI_:oXflIVmV-k8a_axj4O&ldeC4R:3JqFOk$mPUS_qS@As9i-Aj]aaDJNdFHAy./J*r99;P5=@zhcydHwZOoz+(0#xH+p$g%[0$9gk]^@N@=q,;fWMn~RvV7ZHP2qR/KcjpSU!0_u.E@c16#aB~uiE)80dC@&3oZ[#G7O~uPfNw@s;$Y_:HYLI03b5xTr%a)WG2VBIUNJ924T34qra_vFba_-&%?H[)VNJ1EdCqc)t+MvS(n_eLhV,bUxt[2I^ib4)zXfgyOYC+dI9JHSO]fR,8#2mz)j8YZn9JQkPgW9xQr;E-xgO,zBQEJkQi],6I(Q$KBEwT[5;m?2+xH+mtl;OFRq%U(-2n:6cqujM6LCjijn6#M-Uc]j5GUhD;,zTwX5QCbNP/lD8Am%M-7ddG.BKe9?q+A,cNHT+1Qd1^fe/0rA3?ood+^;lxhbJbpnzdWRdseH1(@w,TT5b+%DF]LBpflRWlwRbJbMb:#LCi[mW0.8SoaU[64G^zF9L1[[RD,U_B=AeLAq$+vp2a=Z-UpZiBLhGyp:q@JQZLxVq=hLZ)+Gzt.)r6c7qv+[&b?C5Cd2Jfd5cmJ+Ql6.ib4..p&m;msSDi1F,TnHv5G;GTBIWn*r;;D,;fWMv4dK)K^!)Yttb!;wP]_FF,JP~ty)s&G7%&:;NU-LziQN#l;JUzO1?6r)P)Bz%Lxu=fkZ=yv;+vz#HD*!FfcRPT,Bv0o98hpNl.eVic03K%u.&zQmh.37_=Pwga]y=q)uZJp:r6Ng6EjD(E/l2&beth6m])U7?ALZ+O#2iN?JoXiA_+)Nko[66r1,oYLjql#w]ui@cdu-kaJk8PPROohvUprJ*r9,(6^~K6/UvlgPOG1*SXA6ian_Hh3#UFq%U(4#i4Up$s[Aw[&g7Flne^4bC]F[dl,^i+Qp#;X,UvmQcjgQYLtcUdzz#!3*5z@RvzZ9i]:RL(QtbdP*M(J!R/aas5y*HDSMj4lT+Hp#jOb74r3L3e&#JoN)Kxlh=RE0C^4d9X+q^ytYzmhdsd]Nq=5B*%7#-#CM%N7T9AuAl$9aw3@PD^#w9:PDJ%2ZElFI(7MmRRYSVCQ2$141(^*-hDGCl?q~%[4u@r3ky==%Ob;jOWg0FJav:kI6.s^Ev1w=b:(rfmuVh;a~#U$zuB-[yTEh#eQy]bu.@sdDn9?loWLKGaew4(j1%~BK[;qW:6-N~qCTpZORI)j*#qu)7cR*Qp_45~155M_I2(sHk3+N2e7@N=qGQVgL!Vvc3adzz%L:z0$5g+A3Bg]w*sq%UGpibeAjwMn;Wa~PEd?Av.HxIL-x7Z.firr@nRQdAtYCeJ-qT2x,u]789:s6DGqP5au!2ME2au_HYetv68yYZ9X7b5y176oRUci$&&hgP/&cp*DL~N,x=?#wkI_;P9OoRopH;w5U0Xqm@G@#GI:[)uiTJP,=a?x#lS+uWF7_oqO1$6?GumP[Qgr6ou@#2umJoLIn0Hs1LoWC36&]q^4sLVoiMIB.T@ksV82/wMjbWO9~NBnD-G5.)s%fT9B0:a=2**2Q5gyk8:7.n3N$wj5G]-v5P[5wBA7nn463m8iJ66l(cFwNJ1C]kcQ8,D#.4tprjz;%~Da^#iqtRIZ[AXNy=otV$x-o6mzYP*t8vcpsGUyB;ex@u@,d.gO,zDkaEy@@Ne7a*DWYA5V?[p5=qdLF,O01.^P*g:].+.ttqjSVoiSL#VHC74q]V&w4kZ7@N=h4,;eBudxM&jXApAK3J+qDMxOSmDCVgK7cnO~P@/17l!fd]F,X2*@9+(?8nmY3VpeA)w4VLUib50[T(qY7j9O5H;OK$%k7AHz[.Rp?h&hWzHEF+rdsdYf2C+!LqV_y9mF]a2iNAYTDOVS=MUr6VX_CG77?Mfb7Njq0n6)8$e&(qQ-tpz&%UUcFxr-=;[&5*uxHW1[c?9/w2l0^at6GqR%)bLY&SmULlP*qTw3&MnDM%OCJ=b_:#)vtHYSMC^C)ksfIcYgl;NSPY@Nf+8VNi,.qUI#[h0Iz^q%UI9v:^g;R^3b]CjHA&mjqnZ2tDp%;qbk_YSe]Udsd]buh?s&J-BRCqo@4$X+[svu_HWztrkfK5Q,q;6ou;s)PpW@n53P0T,7A&I[*k26lbw%qW!E&l,wZIoBV?A(]Y1VQSJ@Mq#-G=!wYBH[&hK5NV$tmQD+ky._xl~5TK*tqW#QDq+A=t)Qf]wNQjVfoc6J3,!V![n_b%Q(]OUsVy+EhsQg9D%aaKt23)kDXgcPpib5B$V$zK]bC]Lvu_D&%IMFEP&ti~,v4lp*kr%N==.O;^!OmiA$id7@2Q@N2zk8UaK;pgDa3GV/T-,t1d,bUY22gU+5@^R~sR&SWibCx6mb70ndsd5s@9-kEa;)$y@c2CLUoC1vi-J415)gw]4q8!s!OK!ExH+mtl;OFRq%U(-kO+I0h&75uF/(-Na=3Uv2Q5jzAm%MMT1:PGV$fyGdlrK(=7S~*89~iSpzD~Fa_$2V#jPq3Ehj[AF,k([ib0ZxVvv^UsVW1[2wNWJ7P00jAt2SMke~^)37PI]t[f78Rl&@#l?8v%YSUr_;OJXQ#wiLxps+LAR+L[kB?U97B:[aOEi0I%wP];&Ijc(c!bG9Rn6+48N)X(GLKiuUJ&Jv*C%8FjU@l2l2+#[%k$%P]B;:QMu@#]EwQEZDwP[t5W$jVQgRW^lr6GG%#T/]H.)r6awTe2Ji$W4,;qW:6pK6YET27iQ5M/qzqyi6Xm2()QAj@7MCPAFlNjmnalc?6e#T^PX#GwnE._FBEa_t#a2QewW7Rtwytw_/$I=C1w.)?WVq*(xDi%N=@ty)*L9=VP,QWC;&Qck&wEhwYyfT0_L7tB%+qTuGK+hiQYI)j;DN!Kxn8ZLRvnxv&Jp4KT#@N4@%P-(NCIQKDVP-,[:D%GUr)~B&ZGJT3Uv)ZH;lr7DLP/.4u$FWF4y~^P(mCRz0w6ALti%s(wLP.zD2Qf#ol,Nl=q?=F/#U*/IT5hA5t4+b_w5y1]QGol_A8QtswpJ-UwP]K)N#SAV5TPWQR%z]04xsk2r1#BIVospt.^Oy*#T]&5)gbGbT2FHx.^OJ3C]u!*(u;M)NLmnTN~q?8W/AoJj7io(T2PERsR;t-keZyuSdWqqD)zNWIoGvlS[fKuV$fyma_si^v)ZGb#h_ST@Nhl)k1.I)?AdzFYSNpS@NhoviaH$Rib5B)t4YeeuVT@/A$t~sB+J?g4jVkhS[MTzgcupj#1CSUdlZ7FN7_QQi%FB;:]3p,k7AB:lcq*Zq#.*bt4c50#Gyn%&:%C~331:P6rRPU@N?&UYZROO5QiWzlyS]c7Y_Nb.^PJ8XSHZDSfkrxF/#=ARD,5Z23Rh0JR~4Wq!^nh#h_ZYh;=u-kc0#Xk$9X0VFC;ee#NCIA[MzoL1f;,xoJ62WzAX&lP+RXLR^Y4LMJt9xr#~=h0I!z9L]po3OgYtp$0Zrq=&oh3ON:tVvvt0-)rqVLCjh&As84kDJ$5uCPyB^NHXRrR+HbgsTW~[BnTko;qblBkYvD@gCP!Dw3%~O%So=;#Gy(,%t^lZl]O^pqodlRKGh[4EO9:::zcHgCtSrOVX?ipFJlyRp:q.Hf^J@B)vXI6)O^TVvneo-#U%=o2#XdRX.PvVm:Bl4LS!6dhDWtYIf@ygT9S$jYSxwQdsc(5+NB*b-oyLi)hP&4@AO]!$GK[sIjcdEcq9=.+N2o*Ud5p6NarmlYSN3CDM(z9wMs(vgI1(pN4aW3%UV.C#UAWA4WpzSEl5)pYC.gbmZV/fa~6w(.^#/~aB^d_-tg8UFdj%25^u3~vmxwbVIiS~n6%jeYf:bG%vzVV(uM*(I63WN%A/DaUmmoeLiQymL6.RUw3@*.%u$pY%vuh-uVT[5T6,9y)0(9rDJs*FX-vQ9)^:Y&Ek]sta=2eFQza#kn57*uT*V~^q2;(kV$@6;Eoih(YSfhnldVn-r5$q8vf,1Or3o/oNKT%[GR*cdT35A53RO9)![h?wL90qFn57]woaLzt@c3T(5OWrb4O)^Je&wku-tg8ULCj)q+O;%VTcm^kQiGVa#b3FMNf;8eC9[Qji.q;Ba~P]UBmsFb90VXB:z0$92wv5oX*%^-qpJ@G#T^1N*ThrWfjNpf(acg16oq+#n4~UaHEB)rwMn(e2=tUcA8OQ.WE&HZDh@Isiyr2!EeAk?F,bb+Ijm9F%vw-P9%^Hutw_?1NlJL-T2co!qzyf+Va,~OPIa*-%t20KY=C3D-tg6+e%2)lE)80dUO_u.quR8kAVLL3Qc**IhcP+K3GQN)U/iR@oYkQTNJ^TgC^LI[X,XVKmZaagC/5)4*DWVHj/icm6m[sEz6@6JHwLXKlAzWllM(J_tWs.sn8l;*UgoVUo94A;T##zi/-kRWwMjzs7NjN5nzbQwT,GTIvG+M;B.SD=C[BICAQ1O47qyE*IytRcYZRRXYZ8U+#GpZsN?JX@&@_h4kiCpaR+a5)q$3Y&.)M2RP!zM/3camjPG!tm(t^Eq+N2q39Mz!f@OVA+U$I9j*=IStzGBdIQwFUk#H8rL/Pf2&k2PpQdlGV~huE^oF,NwF/BXD48r3G;xr#wlvCK)z/A[$i9JM0gxvNQ(b.9$Za-];(WVmwDkFiNQnzX1,+M_I&#Gwc;/PgKFP.s=MO7?WON:]asT9UoY+/ip/dxMz7l#p[N4q]Vpe&(qvZVzgcHbL!Lr7_J;B.q-OM;##%n-7RUiBNM;YfASuty)*Lt4Yee-H08K]i]LKlp3[nf-p,^LCi[]V,$2j[&NW6F,k&QXuCy?R+R=aRD,T,q=]9m)~PGl/B-U7glxdLm$^A!47rOz2_A5!DO_Z^lws#BiN12yj#URW5[wR4*pr/m9:k:Uu;JBKv1vN;y]b]yQ^)4oTBIZ.n_eF92T*esLJ-.-v^qVuNHUAsszH~nw4TvDquZn!NJ4]]R+L_0l!Y-aRHQFrIci1wa~Py3E84Z8(^*-h,o@AWyn^Y#a=LzTDJejZy]by)gPOHpb5=lB2Q@KGa_-&ql&J)cAmsZN7L-L8vdWKZl;SzHO&;.zLgpz5T30nlED.=Y:]?hs5^rU7RHUwJ+SR3d!OdcC$i1vhv1z)/dsdYO2Q?B+zk61tR^hqUD&Y39N:pCvT9Uo1l;f5.Nxy4UlxYVw7^(Ln@bo@EWH5,;gDz?2X+856n4:5)nx!3ke&wj?3JqeBQGC?*tqKiV22q~XWnuQMN4]E66m.tJCbQ0C&~*l@5^gfCHEKok?O&S4s5z/drF&GAN?hLB#HB&YQg0L5Mn*yH6P&dj#ic4y._oQ-P.vRLSmvn*kdZ:k/BX.]@q9o0,!*GWn_e3LATV/SO]z$I0SGy(l%T,=#N@)]kb72_@OT]b*Rg0ix-;5.Ny_Q0n0R.ddsvisdsd]cZ.?I5rA6&hpv&CVEl6I~wTVLKgO-RUHAy.~gI1H=$1zGm]moJkR2sCVrv1xGN:m)Q#HRhs%u,YwT*W5&]p;ay+#bayN[qRYq~AHJRGWjETGMcQ.*h0WF/.:La~7ND@pxbFaC-V-DlTf%6Mp6~DM_7wVwHa8._FGN4r0_QLCspOC0.=$sVmym]Uko,++NkDQj6NeS!cPb34=%)Ygm*i2Q[Vm/CN1N;PAiRtu[nrSju4LU^;V=a~7Le@qAzIwW~=5S:R!3I)j;UN!KkYQck@9YLtcUdzz##3*5z@X.p]7DMI%(ib=wT9:pU0gP62j5Qt&ib6AzodsxLU+]B;2e8sH[-tpdKLG5C%Bigm8qpgjFq=jCQ#ia^H/B,Fv/QWB#R,~XUq=56Z)g.efN-fkcN_QOkM=O^vtYT0/r6o3f.*6%_YSUvL/y5@YXkNsm7Mu31X.iU:N.#K6X*pN1;NSQ4A7ao^/Pf2#xoSFai8)cn%t]QszhY8l*9NU7&Y.O@=8j%IFu_[72en5kxynhAWz1SkCJ$oLNPAX.uiVukJ-BULgD5$QduaPsp)hk03GQmrpynkvRm=4sf~]ImJ.5AlN4PnutrrKeBF,S;QWPG/42;bQa6!#d#H9#R@9ZA:7qMwVBKe9?q+DFZ7K=A6lDRN=7;tj76ofBxxoJ)Fdsd]Vn8l;CLCi@,FWkhT2tmwRZ]F1.O~K4slqk8YwV[[h%TjOL+_0&Qe)h2^N)Kw&CtlVu)QjdRr3g=JF/^59mXu#7b5x6icO)l_+O;=b#UQC-@9W(92Q4Tvxr-%TW$aoESs!9jDfY2PdsdanYSMDAC)ksfMopc^5@^VCYLRhs%L-_sa~6~!E1Jb22wvwcYC[6z+O%IaxoS#@i.+e0QF~aMB/=.Bl$AKK5[wN[+OwH?dc[2i$@,i#4SeOGLGBJ(i9Ny0*psL/HEBir2C+!E-PxpO6dJUiqW#QT/Oi4_y?BH:WzJ%dldf8jq=8nAQP8K@Vo.%yV$@B0Xtzku5^s!wX_8aFDE9^77.D4]E84Xs(^*/1u_Ust4JJO-V$gyI)u_h@%~A_Y#h~e..^znXSG9~vN[1~?FW96ZAwkSaaD$q~iXtQg#HYpzO[3ZciMTn-C=~m0pysVsrR[%Biobi9l355jT-,t1I[%ClN!P7Np7/e9liV7#WnqJsqc3Wb#GQLq%t[OqoV6W69=QZW4PudZeAcN7E)H7JMZxV@v;w)dwWWJj)~zer4q8oqT(zkRxb[hbk#kgw5NgqVKGi8Iw4(1hnxtGDxvENoJ.C!T;pl(9pyn+%W$tRygRWxIv:AI6#h_ZW@bnz~*Rg0ip807:QWPB2N(]Y:mV[mfSj4Y$LCj72dls~)?P1JAT-,(bpynw?NHT/9mZV:;If@DqFG&l:p:q@3B=5c5h6WziHAqDgo47dl)o?oETCNUi)&xQAC@Sr9P5W5Ik%&2~Qj)$qV,_UnbDFfSliJoLn6+F4kagLEqzw-h6!Vz03sE2,UdAN^O7?vB0^&KheXLQ=oia8-N]86AK:$IC7Nj6V*tH:Z#wiOkLyH)m+4nU[u@zG2Y:FP]5)N9Ap2ejI._D~d7K.cEX,E)ri%]mZf]/4m/CNo.t4g$B&03eaj,mlQDHrTw:-fRxWE#aDlh_dfM8Jbq(t8XHQDP8sB;/8%NLZf6NOa~g7qzNF(7mi$sOj!vQDMSEprE8C0w99mVt@&d]jFLMR2s!5rv1%QwA:oStV)Agty,74HxM&D:^)Y?)~zU0@AMw_h0$?Gq%LC8)gf_$3L-~g4II[f0*(NV@OWSLh$xs*lCX*Jw4A7b@NfJ2a;)jydlrMP:)NE9mOkaERqRR1gD+yxl$mo9t4XieIcYV)[xJAi2svmydsK3&%a)WGCS2ttX)=+5t3nsC#G2wgn4]brwP,SfNl/zgN.#NF%t_^W%t?^.FKW.L9ct2p;lao7J-BXMBS.,F7..?HW16HHw4n.y@9ZA.UolETn~RvFlW/O%F)9seDF^NXa;+dT@N@=#N4aWBxr^y.@v_&(P=v[]Ef;,$l7%4VEjRCK)u!O)s!9_G8pR@0y~^n=mF!~DiNAALSd^AgSj8[Un4_eZe8nW^3JqG3NL.CKi:&uGk#KU,g%S:Gea%[@+O;=boXF9Gr3PNaXfnX%i$Rw$:[F^%)+p-EYLKNqdsdb2YSMDAC)ksf1x/mH5@^Tkkz^o[3WhIg7L*^i*tDT=Ue+ZGO6IXhLKnHqT9CP@@N?DqT,7Gxi[vB8C%w#4n6xE]r6p8*#UQJg@N;Y!Ua;3rGJ]rwgI@sl5PO4[T2F9u@9W?J/PgHGaB9+vE)8Olo.ZzV2sx[oR)a0X*u.H8UbP@0I@4/SN!K+/T28&HanMujp2evO)uPNYX_(M#EjJi7#U9_2P]%_G(!HxvSf%Y?lO4_%frJMK@OWO^P,=hh(dMZJFJjPiC36&nF)P__LS-VZq#+6n5fJm(%8Ui=7]si[%uSqoIf/MARwywT6rkp.n5FJ:If_n~Fp?maT-,t1I[%ClN!P7Np8P$DliV7#b76y)Uc]iwGWMw?N!PV%#Gd@(szMYT#Uk/Otx?-k9JQkTgW9xQP,=hRO7?X2lV7!~iZX+ii&7W4VvwypYgC2J7d1$_2CWzQ;NXAVr5B,*)gs]Knxxzub5=&!@bo@JYDy3k&01HvHP!)rgQzuWGWh!vL6=--S[4^Xa;)k(dlrMQ=0OIEAwkVaDGS)NF,Ts.F(=+Ui$T?$%UY1RzjKy@l;XYBw69]-I:@=]QWrUCHZeVlwIb:?!wuvdv1w2m@aPzn5TNCxl7,AtBa2UJ9DACi+^;x(&04QhJ*!p02Qg]5@N@O-V,$lRKtLJot4c3&i(KwONKkVUO2p/?T30bjYSOukdzO]Xds=V/qDmw]wMaVby]kdj@v~6uG9cBY&SKJrAqY~bk$^4n0ct0Q3z(##C^.=T5]ve+Vv%rbttcWdt!ZA;Cn~V?iaA#-t4a*L9%^5a@OVA:U$tl^go9Rt/P@tH7J]iun3SD!LCaC?3!Jo:raaZ5b;iyXN*[j,o8~131yE~LVNm8Nu4:X]9di@-(xaHgNz)~f(z88?j&.&8q#%!Kw54-F)+H.2@c1A62.airAm$_E;rM?lAoi&=:]5/tzhe_2bq6g,lrLh?Iv#r#oW&hFL99_5?W4=Y9=ecZ.^!vskF]tz6r;4:J&Hy9tw?y5YLI0H5[&.QToO!k/i0O(If@ye&1%xC4]DHg2Q?5&uVRvwrE?xa38R^D7#zi/._C(67ddJ/LOsn/*t8vFR+HL;HE2SEdCN*yoVBGGUd1HqGWI0_N!PVUQVhL[5Om4xqppu=l*oHjNGg0#X*rj*&X*)LWSQ(ygD+Z-HZpruFWRIbn8B+[7rAOekhzRfDHrTwYLKATYZis/dziE=Z[!q[6v7Q!2_QH93Pp!Ya_/Z]Gn_-]T5drx9QeV=NlFkHj8a!I;P[*@VAd=+)ukeG&025VIcZJ72CZqh%Tg]wrECmAD5Kc4lYaK8Eh,OciAA2)1/#j6j$)96Oq+?LsP;G[r;F~6tV&bl;NXAxttpZNYZHFf;P6]YHL6X-w5fxLiVAz$C?=QCRr_htM3@CSO7?WOjEA]uHA%e6)^7DvF/=YYsR;5Ti4mUVZiEGe$[5lDCS1j!C@45ns!7+e8nmAMxywP6b.I+aqpxz*ibea]tthxPtqNlX234Nbqha/~LCaC;HEA]edzhmrN0@u7j8V^x%~_w,pw+1t7tUgkQlRFk(v^H_Eh)ZoYZ8;QwMoAZtv6]0T8?OQm3X1fl&)gZtWEP6RD,BJIcYufa_/Yfb/hR9iXURoEht8YxvE0-y]%GLmF]Yiw6A+qO?9./#Hcx_QGol_A8OW:4r0=CLCsojFoXsQtvA[pnPg!0:9gF#CtS3oiaO=0QP)SYS[fXe6vcDxk2z~nmF]xTgimVHIf/DJsVTDvlVTp#ttu~SHECSdkzru:zhe_Hp$4%;pw*/o7wuwDkf7EjsTb~AVvwNaE)v1c+Cj_yYSMcYsVGPggh=E^q%LBV8YXj/3*6NqQ,0.xr78@tF)3c.HHu32gIJ]BS2:DGlD+IwsW.IvYLcMV/BYRC&05l+uX5IvrE]3HT5sOPt4+b^n8c]L,qt01UgjxF//U*dD1lMb@N@OuUe%[Hy]%G^SMF,mYar(@4q]LN)+H7-sYz4XH,(.&;PAit&U03kRD,5LIjc;k2t$&Xn6dV$l:k8yppSc2rF&YmT5sC590WnktW~=W6mqCJnzR*jTC^^cI@4/RNtZE4S[N9YV,j[kdsc)lLza_8#h~fn.^O4=XEjJFd8$d!*tD5gIaEgHQOdb#VvuF+2C)XezFN]]bq6gbbFNxWq=8-dt4Z&ioWz^$eC4R;:J4I#DPHC*s!H~-tVx%(9K=degP62j5OWlJ/BY;fP-*v[oA#^KlW/nq%R&um.zCgGbjkK8N4]cCgkcA.5TAP%@NeDXadQ%T3J+pWQGCRur7ACCtw~z6a_/BQ4]DQfib52I)gszCtx]AT%wp2Hu5%WZP5au!wJ5!-)g?mc%~EgNxvNdV7qw_)zH;ZWHy5:ND&W:BwA:uUs_zHp.xqQ8NHW!/ib:Zs%UY1R-MJ)YTpq.DsEe4i7cnV1gE[GoW$jW=gRf$cMc!)Cv;w]MiB0:MwMn;S#FH=:R-1X%F,b~-t5TNd9=Z,Ti&^A/TGXLAYgU!+dsLIItJ.U)1zy!0XgcPlsX::u;NQFX-MJt_)EdN^P[#:Al!eS.n3S$+wWVNtwH&M3Vvwvndsdb2?Hzf^wMjx0eTzyLy]bj7q$!EWO@F/sXt/%1ZUYy!nL*BCL9g1Ql$k,y#w5$w/P=T.U$KfhLW9@(6eqo@Ons@C*rT0zKE)*K:];E~T2O=Hdsvh$FWkhTAw^qesSDV(u_EI!Y]J:*B_ME;2PfLKj2g7w6pI][Nkb8P6r1KTa;?2h#UTnW@9+NlTztrQqj.4gLCjiinzbDy9K=ju4O&rU#mh//sJV$vP5YLlYPdOSF-?G4(u?YJTBXfuHLAaJdzz&O7rAS]Vw9BWb6BLWNlK8A9K~NTj7lJctzuWP5.+r06WYb4.*g]PFmn=pp7ym$5Ng$UT*fg.tM^Ezt5JiPt4jB?&RSQ!a!3h1Ijc:adsxJ%ubj0hsYUHlEo.7/tx8@jwX9n9iAmKb;NSc8uVRjMJ=Zt9x5zz-r5Cwrl&?bOi%t6!nzX1nJ&Hy1wI]@0t5x$@wQ9IIT99/I7L%k85@;elEk]suYSN4M@AN+Ia_.mGFKW;oUe+ZFsP;fbb5x6=4N?~VKE.U99JHe5q__0Ul@7(gl&*7=YEA0YElIdFRHQKnJ&L^,V,_SN2svrLq*$0;wXR~6tzG+/+Qq0js!HtpT2-q2lBGTEZUgOFCPA!Hn$=LZe%7&TVh&o:eAcl[;htbqWx=;wO1M4DmbC]hjI^GYB]v7PTGpWEYSyLh?H!xVxVej6RR/Xna-]/dv/w@2#H7pE.^!s#*D+[+%DIa]Qf2K;RFf[Rq#Xo%#h~lj@bo;WmpN%Nj/juD6m[r_(sM3jHE2EZ[.kRExH*YMWd^]62ft#FDE9^3MZ#d@F9.oRHTzU?Oqe,^I@E7XLKihkkc~a7vy-nGUe&EDD&;f*N!G0/#2WdEmZRJpFqtWXAoeL19:kvB[DscN+#0l^n~RvFPjPcrStboyQG;o~zjIWTHwU$8qT/;kq_*QBRGWiVYLjqt#jPqY@ce)JP-*v[tM-*q22gWY$js)cHLFT2J*z;2UezM-gO-:hEjJLk)u!O)+O/F9F/-_Bz0F!zW$jW7qc3XElo=,NsOmG;NKzi..QVrYV,kcZqD/%3J?NI0qo_!wq=i.IZNWpDSjFvH5D2sgadVcNA_=0jwIIntS[3-#l67J1Y$@jWyp+OhYZ8Sq[.Rq3D7lG6J=Zzinn/BhE=G2yMh#kSOWMXI6=J#Sq]/UIr6*qHa;*SDT2W-YN,Yu%YDK_!NWI847I@CPm^)f?2sw*I7r9Bhu45LJP5W51inuk4)[b@bwP;R$R;s0Aj,vLlDEIABV,%p~wRY+46gwd19Ob6=y~^pZWy=L&lP+RX%SHQCEhe_*/B+me,wGchTpZORn_eFPPjGWqsOk+-tx8.g2y"⟩
attribute [irreducible] compactBoxesPayload

@[noinline] private def compactBoxes : Array Nat :=
  (DiskCovering.Exact.Certificate.CompactStream.parse compactBoxesPayload
    (DiskCovering.Exact.Certificate.CompactStream.readArray DiskCovering.Exact.Certificate.CompactStream.readNat)).getD #[]
attribute [irreducible] compactBoxes

private def validBox (b : BoxLabel) : Bool :=
  let lo := b.box.lo
  let hi := b.box.hi
  (lo.get ⟨0, by decide⟩ == 0) && (hi.get ⟨0, by decide⟩ == 0) &&
  (lo.get ⟨10, by decide⟩ == 17) && (hi.get ⟨10, by decide⟩ == 17) &&
  decide (0 ≤ lo.get ⟨1, by decide⟩ ∧ lo.get ⟨1, by decide⟩ ≤ 17 ∧ lo.get ⟨1, by decide⟩ ≤ hi.get ⟨1, by decide⟩ ∧ hi.get ⟨1, by decide⟩ - lo.get ⟨1, by decide⟩ ≤ 3) &&
  decide (0 ≤ lo.get ⟨2, by decide⟩ ∧ lo.get ⟨2, by decide⟩ ≤ 17 ∧ lo.get ⟨2, by decide⟩ ≤ hi.get ⟨2, by decide⟩ ∧ hi.get ⟨2, by decide⟩ - lo.get ⟨2, by decide⟩ ≤ 3) &&
  decide (0 ≤ lo.get ⟨3, by decide⟩ ∧ lo.get ⟨3, by decide⟩ ≤ 17 ∧ lo.get ⟨3, by decide⟩ ≤ hi.get ⟨3, by decide⟩ ∧ hi.get ⟨3, by decide⟩ - lo.get ⟨3, by decide⟩ ≤ 3) &&
  decide (0 ≤ lo.get ⟨4, by decide⟩ ∧ lo.get ⟨4, by decide⟩ ≤ 17 ∧ lo.get ⟨4, by decide⟩ ≤ hi.get ⟨4, by decide⟩ ∧ hi.get ⟨4, by decide⟩ - lo.get ⟨4, by decide⟩ ≤ 3) &&
  decide (0 ≤ lo.get ⟨5, by decide⟩ ∧ lo.get ⟨5, by decide⟩ ≤ 17 ∧ lo.get ⟨5, by decide⟩ ≤ hi.get ⟨5, by decide⟩ ∧ hi.get ⟨5, by decide⟩ - lo.get ⟨5, by decide⟩ ≤ 3) &&
  decide (0 ≤ lo.get ⟨6, by decide⟩ ∧ lo.get ⟨6, by decide⟩ ≤ 17 ∧ lo.get ⟨6, by decide⟩ ≤ hi.get ⟨6, by decide⟩ ∧ hi.get ⟨6, by decide⟩ - lo.get ⟨6, by decide⟩ ≤ 3) &&
  decide (0 ≤ lo.get ⟨7, by decide⟩ ∧ lo.get ⟨7, by decide⟩ ≤ 17 ∧ lo.get ⟨7, by decide⟩ ≤ hi.get ⟨7, by decide⟩ ∧ hi.get ⟨7, by decide⟩ - lo.get ⟨7, by decide⟩ ≤ 3) &&
  decide (0 ≤ lo.get ⟨8, by decide⟩ ∧ lo.get ⟨8, by decide⟩ ≤ 17 ∧ lo.get ⟨8, by decide⟩ ≤ hi.get ⟨8, by decide⟩ ∧ hi.get ⟨8, by decide⟩ - lo.get ⟨8, by decide⟩ ≤ 3) &&
  decide (0 ≤ lo.get ⟨9, by decide⟩ ∧ lo.get ⟨9, by decide⟩ ≤ 17 ∧ lo.get ⟨9, by decide⟩ ≤ hi.get ⟨9, by decide⟩ ∧ hi.get ⟨9, by decide⟩ - lo.get ⟨9, by decide⟩ ≤ 3)

private def packKeyW (b : BoxLabel) : Nat :=
  let lo := b.box.lo; let hi := b.box.hi
  b.key.val +
    512 * (hi.get ⟨1, by decide⟩ - lo.get ⟨1, by decide⟩).toNat +
    2048 * (hi.get ⟨2, by decide⟩ - lo.get ⟨2, by decide⟩).toNat +
    8192 * (hi.get ⟨3, by decide⟩ - lo.get ⟨3, by decide⟩).toNat +
    32768 * (hi.get ⟨4, by decide⟩ - lo.get ⟨4, by decide⟩).toNat +
    131072 * (hi.get ⟨5, by decide⟩ - lo.get ⟨5, by decide⟩).toNat +
    524288 * (hi.get ⟨6, by decide⟩ - lo.get ⟨6, by decide⟩).toNat +
    2097152 * (hi.get ⟨7, by decide⟩ - lo.get ⟨7, by decide⟩).toNat +
    8388608 * (hi.get ⟨8, by decide⟩ - lo.get ⟨8, by decide⟩).toNat +
    33554432 * (hi.get ⟨9, by decide⟩ - lo.get ⟨9, by decide⟩).toNat

private def packLo14 (b : BoxLabel) : Nat :=
  let lo := b.box.lo
  (lo.get ⟨1, by decide⟩).toNat +
    32 * (lo.get ⟨2, by decide⟩).toNat +
    1024 * (lo.get ⟨3, by decide⟩).toNat +
    32768 * (lo.get ⟨4, by decide⟩).toNat

private def packLo59 (b : BoxLabel) : Nat :=
  let lo := b.box.lo
  (lo.get ⟨5, by decide⟩).toNat +
    32 * (lo.get ⟨6, by decide⟩).toNat +
    1024 * (lo.get ⟨7, by decide⟩).toNat +
    32768 * (lo.get ⟨8, by decide⟩).toNat +
    1048576 * (lo.get ⟨9, by decide⟩).toNat

private theorem compactBoxes_ok :
    firstPages.length = 76 ∧ allPages.length = 222 ∧ compactBoxes.size = 41982 ∧
    (List.range 146).all (fun p =>
      let expected := if p == 145 then 74 else 96
      let page := boxes.getD (76 + p) #[]
      page.size == expected &&
      (List.range expected).all (fun r =>
        match page[r]? with
        | none => false
        | some b =>
          let idx := p * 96 + r
          validBox b &&
          (compactBoxes.getD idx 0 == packKeyW b) &&
          (compactBoxes.getD (13994 + idx) 0 == packLo14 b) &&
          (compactBoxes.getD (27988 + idx) 0 == packLo59 b))) = true := by
  native_decide

@[inline] private def slotOk (cuts : Array Int) (j loBits kw sLo sW : Nat) : Bool :=
  let c := cuts.getD j 0
  let l : Int := Int.ofNat ((loBits >>> sLo) &&& 31)
  let w : Int := Int.ofNat ((kw >>> sW) &&& 3)
  decide (l ≤ c ∧ c ≤ l + w)

private def inBoxFast (k : Fin 471) (cuts : Array Int) (a : Nat) : Bool :=
  let p := a / 100
  let r := a % 100
  let expected := if p == 145 then 74 else 96
  if p < 146 && r < expected then
    let idx := p * 96 + r
    let kw := compactBoxes.getD idx 0
    if k.val == (kw &&& 511) then
      let l14 := compactBoxes.getD (13994 + idx) 0
      let l59 := compactBoxes.getD (27988 + idx) 0
      let c0 := cuts.getD 0 0
      let c10 := cuts.getD 10 0
      decide (0 ≤ c0 ∧ c0 ≤ 0 ∧ 17 ≤ c10 ∧ c10 ≤ 17) &&
      slotOk cuts 1 l14 kw 0 9 && slotOk cuts 2 l14 kw 5 11 &&
      slotOk cuts 3 l14 kw 10 13 && slotOk cuts 4 l14 kw 15 15 &&
      slotOk cuts 5 l59 kw 0 17 && slotOk cuts 6 l59 kw 5 19 &&
      slotOk cuts 7 l59 kw 10 21 && slotOk cuts 8 l59 kw 15 23 &&
      slotOk cuts 9 l59 kw 20 25
    else false
  else false

private theorem and_mask_eq_mod (n k : Nat) : n &&& (2 ^ k - 1) = n % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod n k

private theorem key_of_kw (k w1 w2 w3 w4 w5 w6 w7 w8 w9 : Nat) (hk : k < 512) :
    (k + 512 * w1 + 2048 * w2 + 8192 * w3 + 32768 * w4 +
      131072 * w5 + 524288 * w6 + 2097152 * w7 + 8388608 * w8 + 33554432 * w9) &&& 511 = k := by
  change (_ &&& (2 ^ 9 - 1)) = k
  rw [and_mask_eq_mod]; omega

private theorem lo14_fields (l1 l2 l3 l4 : Nat) (h1 : l1 < 32) (h2 : l2 < 32) (h3 : l3 < 32) (h4 : l4 < 32) :
    let v := l1 + 32 * l2 + 1024 * l3 + 32768 * l4
    (v >>> 0) &&& 31 = l1 ∧ (v >>> 5) &&& 31 = l2 ∧ (v >>> 10) &&& 31 = l3 ∧ (v >>> 15) &&& 31 = l4 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · change (_ >>> _) &&& (2 ^ 5 - 1) = _
    rw [Nat.shiftRight_eq_div_pow, and_mask_eq_mod]; norm_num; omega

private theorem lo59_fields (l5 l6 l7 l8 l9 : Nat) (h5 : l5 < 32) (h6 : l6 < 32) (h7 : l7 < 32) (h8 : l8 < 32) (h9 : l9 < 32) :
    let v := l5 + 32 * l6 + 1024 * l7 + 32768 * l8 + 1048576 * l9
    (v >>> 0) &&& 31 = l5 ∧ (v >>> 5) &&& 31 = l6 ∧ (v >>> 10) &&& 31 = l7 ∧ (v >>> 15) &&& 31 = l8 ∧ (v >>> 20) &&& 31 = l9 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · change (_ >>> _) &&& (2 ^ 5 - 1) = _
    rw [Nat.shiftRight_eq_div_pow, and_mask_eq_mod]; norm_num; omega

private theorem kw_fields (k w1 w2 w3 w4 w5 w6 w7 w8 w9 : Nat)
    (hk : k < 512) (h1 : w1 < 4) (h2 : w2 < 4) (h3 : w3 < 4) (h4 : w4 < 4)
    (h5 : w5 < 4) (h6 : w6 < 4) (h7 : w7 < 4) (h8 : w8 < 4) (h9 : w9 < 4) :
    let v := k + 512 * w1 + 2048 * w2 + 8192 * w3 + 32768 * w4 +
      131072 * w5 + 524288 * w6 + 2097152 * w7 + 8388608 * w8 + 33554432 * w9
    (v >>> 9) &&& 3 = w1 ∧ (v >>> 11) &&& 3 = w2 ∧ (v >>> 13) &&& 3 = w3 ∧
    (v >>> 15) &&& 3 = w4 ∧ (v >>> 17) &&& 3 = w5 ∧ (v >>> 19) &&& 3 = w6 ∧
    (v >>> 21) &&& 3 = w7 ∧ (v >>> 23) &&& 3 = w8 ∧ (v >>> 25) &&& 3 = w9 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · change (_ >>> _) &&& (2 ^ 2 - 1) = _
    rw [Nat.shiftRight_eq_div_pow, and_mask_eq_mod]; norm_num; omega

private theorem boxes_size_eq : boxes.size = allPages.length := by
  unfold boxes
  rw [Array.size_map, List.size_toArray]

private theorem inBoxFast_eq (k : Fin 471) (cuts : Array Int) (a : Nat) :
    inBoxFast k cuts a = inBox ⟨k, false, 0, cuts⟩ a := by
  have hfirst : firstPages.length = 76 := compactBoxes_ok.1
  have hall : allPages.length = 222 := compactBoxes_ok.2.1
  have hboxes_sz : boxes.size = 222 := boxes_size_eq.trans hall
  have hp_all := List.all_eq_true.mp compactBoxes_ok.2.2.2
  unfold inBoxFast inBox rectangle
  rw [hfirst]
  set p := a / 100
  set r := a % 100
  set expected := if p == 145 then 74 else 96
  by_cases hp : p < 146
  · have hpage_ok := hp_all p (List.mem_range.mpr hp)
    dsimp only at hpage_ok
    obtain ⟨hpsz, hr_all⟩ := Bool.and_eq_true_iff.mp hpage_ok
    have hlt_boxes : 76 + p < boxes.size := by omega
    have hpage_get : boxes[76 + p]? = some (boxes.getD (76 + p) #[]) := by
      simp [Array.getD_eq_getD_getElem?, hlt_boxes]
    rw [hpage_get, Option.bind_some]
    set page := boxes.getD (76 + p) #[]
    have hpsz' : page.size = expected := beq_iff_eq.mp hpsz
    by_cases hr : r < expected
    · have hcond : (decide (p < 146) && decide (r < expected)) = true := by
        simp [hp, hr]
      rw [ite_eq_left hcond]
      have hrow_ok := List.all_eq_true.mp hr_all r (List.mem_range.mpr hr)
      have hlt_page : r < page.size := by omega
      have hrow_get : page[r]? = some page[r] := Array.getElem?_eq_getElem hlt_page
      rw [hrow_get] at hrow_ok ⊢
      set b := page[r]
      dsimp only at hrow_ok ⊢
      obtain ⟨⟨⟨hv, hkw⟩, hl14⟩, hl59⟩ := by
        simpa only [Bool.and_eq_true] using hrow_ok
      have hkw' : compactBoxes.getD (p * 96 + r) 0 = packKeyW b := beq_iff_eq.mp hkw
      have hl14' : compactBoxes.getD (13994 + (p * 96 + r)) 0 = packLo14 b := beq_iff_eq.mp hl14
      have hl59' : compactBoxes.getD (27988 + (p * 96 + r)) 0 = packLo59 b := beq_iff_eq.mp hl59
      rw [hkw', hl14', hl59']
      simp only [validBox, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hh0⟩, hl10⟩, hh10⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hv
      have hk_lt : b.key.val < 512 := by have := b.key.isLt; omega
      have hk_eq : packKeyW b &&& 511 = b.key.val :=
        key_of_kw _ _ _ _ _ _ _ _ _ _ hk_lt
      have hl14_ex := lo14_fields
        (b.box.lo.get ⟨1, by decide⟩).toNat (b.box.lo.get ⟨2, by decide⟩).toNat
        (b.box.lo.get ⟨3, by decide⟩).toNat (b.box.lo.get ⟨4, by decide⟩).toNat
        (by omega) (by omega) (by omega) (by omega)
      have hl59_ex := lo59_fields
        (b.box.lo.get ⟨5, by decide⟩).toNat (b.box.lo.get ⟨6, by decide⟩).toNat
        (b.box.lo.get ⟨7, by decide⟩).toNat (b.box.lo.get ⟨8, by decide⟩).toNat
        (b.box.lo.get ⟨9, by decide⟩).toNat
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have hkw_ex := kw_fields b.key.val
        (b.box.hi.get ⟨1, by decide⟩ - b.box.lo.get ⟨1, by decide⟩).toNat
        (b.box.hi.get ⟨2, by decide⟩ - b.box.lo.get ⟨2, by decide⟩).toNat
        (b.box.hi.get ⟨3, by decide⟩ - b.box.lo.get ⟨3, by decide⟩).toNat
        (b.box.hi.get ⟨4, by decide⟩ - b.box.lo.get ⟨4, by decide⟩).toNat
        (b.box.hi.get ⟨5, by decide⟩ - b.box.lo.get ⟨5, by decide⟩).toNat
        (b.box.hi.get ⟨6, by decide⟩ - b.box.lo.get ⟨6, by decide⟩).toNat
        (b.box.hi.get ⟨7, by decide⟩ - b.box.lo.get ⟨7, by decide⟩).toNat
        (b.box.hi.get ⟨8, by decide⟩ - b.box.lo.get ⟨8, by decide⟩).toNat
        (b.box.hi.get ⟨9, by decide⟩ - b.box.lo.get ⟨9, by decide⟩).toNat
        hk_lt (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      change (packLo14 b >>> 0) &&& 31 = _ ∧ (packLo14 b >>> 5) &&& 31 = _ ∧
        (packLo14 b >>> 10) &&& 31 = _ ∧ (packLo14 b >>> 15) &&& 31 = _ at hl14_ex
      change (packLo59 b >>> 0) &&& 31 = _ ∧ (packLo59 b >>> 5) &&& 31 = _ ∧
        (packLo59 b >>> 10) &&& 31 = _ ∧ (packLo59 b >>> 15) &&& 31 = _ ∧
        (packLo59 b >>> 20) &&& 31 = _ at hl59_ex
      change (packKeyW b >>> 9) &&& 3 = _ ∧ (packKeyW b >>> 11) &&& 3 = _ ∧
        (packKeyW b >>> 13) &&& 3 = _ ∧ (packKeyW b >>> 15) &&& 3 = _ ∧
        (packKeyW b >>> 17) &&& 3 = _ ∧ (packKeyW b >>> 19) &&& 3 = _ ∧
        (packKeyW b >>> 21) &&& 3 = _ ∧ (packKeyW b >>> 23) &&& 3 = _ ∧
        (packKeyW b >>> 25) &&& 3 = _ at hkw_ex
      rw [hk_eq]
      have hread : ∀ j : Nat, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read cuts.toList j = cuts.getD j 0 := by
        intro j
        simp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read,
          List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, Array.getElem?_toList]
      by_cases hkeq : k.val = b.key.val
      · have hkeq_fin : k = b.key := Fin.ext hkeq
        simp only [beq_self_eq_true, ↓reduceIte, hkeq_fin, decide_true, Bool.true_and,
          DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.contains]
        have hfin11 : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
            ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩,
            ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
        rw [hfin11]
        have hslot : ∀ (l h : Int), 0 ≤ l → l ≤ h →
            (Int.ofNat l.toNat = l ∧ l + Int.ofNat (h - l).toNat = h) := by
          intro l h hl hh
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast,
            Int.toNat_of_nonneg hl, Int.toNat_of_nonneg (Int.sub_nonneg.mpr hh)]
          exact ⟨rfl, by omega⟩
        have s1 := hslot _ _ h1.1 h1.2.2.1
        have s2 := hslot _ _ h2.1 h2.2.2.1
        have s3 := hslot _ _ h3.1 h3.2.2.1
        have s4 := hslot _ _ h4.1 h4.2.2.1
        have s5 := hslot _ _ h5.1 h5.2.2.1
        have s6 := hslot _ _ h6.1 h6.2.2.1
        have s7 := hslot _ _ h7.1 h7.2.2.1
        have s8 := hslot _ _ h8.1 h8.2.2.1
        have s9 := hslot _ _ h9.1 h9.2.2.1
        simp only [List.all_cons, List.all_nil, Bool.and_true, hread, slotOk,
          hl14_ex.1, hl14_ex.2.1, hl14_ex.2.2.1, hl14_ex.2.2.2,
          hl59_ex.1, hl59_ex.2.1, hl59_ex.2.2.1, hl59_ex.2.2.2.1, hl59_ex.2.2.2.2,
          hkw_ex.1, hkw_ex.2.1, hkw_ex.2.2.1, hkw_ex.2.2.2.1, hkw_ex.2.2.2.2.1,
          hkw_ex.2.2.2.2.2.1, hkw_ex.2.2.2.2.2.2.1, hkw_ex.2.2.2.2.2.2.2.1, hkw_ex.2.2.2.2.2.2.2.2,
          s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2, s5.1, s5.2,
          s6.1, s6.2, s7.1, s7.2, s8.1, s8.2, s9.1, s9.2,
          hl0, hh0, hl10, hh10]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
        exact ⟨fun ⟨a, b, c, d, x1, y1, x2, y2, x3, y3, x4, y4, x5, y5, x6, y6, x7, y7, x8, y8, x9, y9⟩ =>
            ⟨a, b, x1, y1, x2, y2, x3, y3, x4, y4, x5, y5, x6, y6, x7, y7, x8, y8, x9, y9, c, d⟩,
          fun ⟨a, b, x1, y1, x2, y2, x3, y3, x4, y4, x5, y5, x6, y6, x7, y7, x8, y8, x9, y9, c, d⟩ =>
            ⟨a, b, c, d, x1, y1, x2, y2, x3, y3, x4, y4, x5, y5, x6, y6, x7, y7, x8, y8, x9, y9⟩⟩
      · have hne_beq : (k.val == b.key.val) = false := beq_false_of_ne hkeq
        have hne_fin : k ≠ b.key := fun h => hkeq (congrArg Fin.val h)
        simp [hne_beq, hne_fin]
    · have hnone : page[r]? = none := Array.getElem?_eq_none (by omega)
      have hfalse : ¬((decide (p < 146) && decide (r < expected)) = true) := by simp [hr]
      rw [ite_eq_right (by simpa [expected] using hfalse), hnone]
  · have hnone : boxes[76 + p]? = none := Array.getElem?_eq_none (by omega)
    have hfalse : ¬((decide (p < 146) && decide (r < expected)) = true) := by simp [hp]
    rw [ite_eq_right (by simpa [expected] using hfalse), hnone, Option.bind_none]

private def boxAtFast (k : Fin 471) (word a : Nat) : Bool :=
  let idx := a % 40
  (((groupMask.getD k.val 0 >>> idx) &&& 1) != 0) &&
    inBoxFast k (wireActCuts idx word) (a / 40)

private theorem boxAtFast_eq (k : Fin 471) (word a : Nat) :
    boxAtFast k word a = boxAt k (decoded word) a := by
  let i : Fin 40 := ⟨a % 40, Nat.mod_lt a (by decide)⟩
  unfold boxAtFast boxAt
  change ((((groupMask.getD k.val 0 >>> i.val) &&& 1) != 0) && inBoxFast k (wireActCuts i.val word) (a / 40)) =
    (decide (poseOf i.val ∈ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.group k) &&
      inBox (wire k (fun j => decoded word (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act (poseOf i.val) j))) (a / 40))
  rw [groupMask_ok k i, inBoxFast_eq, wireActCuts_eq i word]
  unfold wire; rfl

@[no_expose] def atRowFast (k : Fin 471) (word tag : Nat) : Bool :=
  if tag = 0 then true
  else if tag ≥ 20000000 then
    Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.test (wireWord k word) (tag - 20000000)
  else if tag = 1 then
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.named (wireWord k word)
  else if tag = 2 then
    tip k (decoded word)
  else if tag ≥ 10000 then
    boxAtFast k word (tag - 10000)
  else if tag ≥ 3 then
    Metric.DomainCycles.verified (wireWord k word) (tag - 3)
  else false

@[csimp] theorem atRow_eq_fast : @atRow = @atRowFast := by
  funext k word tag
  unfold atRow atRowFast billed
  rw [wireWord_eq k word, boxAtFast_eq k word]

end FastAtRow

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
