module

public import DiskCovering.N29.Lower.B17.K10.Zero.ProfileData
meta import DiskCovering.N29.Lower.B17.K10.Zero.ProfileData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (counts)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators Fin.NatCast
noncomputable section

def ends (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) : Slot:=∑ k∈Finset.range (t.val+1),(g (k:Central.Classification.SeventeenCentral.Annular.ShellSlot):Slot)
def multiplicities (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) (i : Slot):=(Finset.univ.filter (fun t=>ends g t=i)).card
def codeProfile (code : Nat) := histogram (multiplicities (digit code))

theorem table : allowed=sourceProfiles ∧ originals.size=6197 ∧ originals.toList.Nodup ∧
    originals.toList.all (fun code=>decide (codeProfile code∈sourceProfiles))=true ∧
    sourceProfiles.map (fun prof=>(originals.toList.filter (fun code=>decide (codeProfile code=prof))).length)=originalCounts :=by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
open scoped Fin.CommRing in
theorem physical (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) :
    (∀ i,multiplicities (width C.cumulative p) i≤3) ∧ histogram (multiplicities (width C.cumulative p))∈sourceProfiles :=by
  have eq : ends (width C.cumulative p)=endAt C p:=by
    funext t
    unfold ends endAt cut
    exact (Nat.cast_sum _ _).symm
  have counts : multiplicities (width C.cumulative p)=count C p:=by funext i;rw [multiplicities,count,eq]
  rw [counts,←table.1]
  exact classes (count C p) (count_total C p) (original_counts C p M A hn full coarse cap)

structure Bounded (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Unpaid.Localized D Q hb cover where
  source_profiles : (origins D hb).card=0 →
    let C := toLocalized.toCoordinates
    (∀ i,multiplicities (width C.cumulative C.pose) i≤3) ∧ histogram (multiplicities (width C.cumulative C.pose))∈sourceProfiles ∧
      originals.size=6197 ∧ originalCounts=sourceProfiles.map (fun prof=>(originals.toList.filter (fun code=>decide (codeProfile code=prof))).length)
theorem original_profiles (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Unpaid.Localized D Q hb cover)) :
    Nonempty (Bounded D Q hb cover):=by
  obtain ⟨P⟩:=stock;refine ⟨⟨P,?_⟩⟩;intro _
  let C := P.toCoordinates
  have h:=physical C C.pose M A hn full coarse cap
  exact ⟨h.1,h.2,table.2.1,table.2.2.2.2.symm⟩
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles
