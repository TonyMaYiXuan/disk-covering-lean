module

public import DiskCovering.N29.Lower.B17.K10.Zero.MomentExit
meta import DiskCovering.N29.Lower.B17.K10.Zero.MomentExit

import DiskCovering.N29.Lower.Residual.Twelve.AreaForm
meta import DiskCovering.N29.Lower.Residual.Twelve.AreaForm

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.Certified

open scoped Fin.NatCast

abbrev Row := Fin 941
def words : Array Nat := #[0x91844c20a10207e83d81ea0f2078839c1ca0db06c83501a60b605582a8124082,
0x13989c849623911a06e436c1b40d606a83501870c105d42e615d0a084ec274138,
0x1d80e787263771ab0d3069633e1980cb864e3241910c7862e3151820bc0574286,
0x28b13909c24dd26d933c93e47022f91708a243321910c486042520f8fd07903c6,
0x311987cc3c61a30c97f0be85ed2f59790b9a5ba2d916a8b325972b41554aa852d,
0x3881bf0ddc6da36c9b60da46ca3649b18d886c334699accc065c32c18e8c6e62e,
0x3f51fa4fba7d63ea1f3cf8e7ae3c39e10f0077f3b39d84ebc75c3a89cf8e54726,
0x43d21dd0e086c429211d08a84441920b5056829413a08d0448164041fccfe07ee,
0x4b4a58d270937497246922e90747da3111748b945ba2d1136893448a24110a87e,
0x523a909474a2250f286d4169fd4fca7dd3d89d94e0a6c13329904c7a63531497b,
0x57dab795b6ad75672abd55aaa054e2a4150aa8154029fd4f0a57529a9494a2a50,
0x5bbadd56e6b6d5b3ad996c2b555a72d1965eb1b58d2c55628b0e5852c155fcafd,
0x5df2ea974eba65d1ae8573eb9c5ccae5d72cb905c5ae1d70cb855c22e0d704b78,
0x641b1a18c0c5d62cb15d8a8c5162530b5854c15606b0217d2be35e2af05780bbf,
0x6f537a1bcadde6ee3739b7ad8f6aa353da82d33689339d9cace166cb29992ac8f,
0x769bb3dd64eac74f3a3dd10e8173939c1caee5572a389dc24e0a701b809bf8dec,
0x7a93d41e9af4779fbce9e72f37799bcb1e4cf2278a3c49e1eef47773b99dc4edf,
0x7e9bf45f9afca7e43f19f88fbc7d4be9df36f917c63e05eeaf737b6bda5ecef65,
0x800bff9ffaffb7fd3fe5fecff17f7bfb5fd6fea7f33f91fc4fe17ee3f69fb2fd6,
0x81a40ce059028812c08604101e80ec06a03301780a404e02100f805c02a013008,
0x834418a0af053826412a091044821c10a08304081f40f607903b81d40e606d035,
0x850c27e135096847c23a11b08c845421610508183fc1fa0eb073837c1ba0d706a,
0x88fc4461fd0fb87d43ce1e30eb871c3721b70d986bc3561890c385e42ba15b0aa,
0x8aa453a28314089fc4f627313589a44ce263130896c4a624f126892c492247120,
0x8d2467232b1948c9464231f18d8c3c60630117c8bc45d22d51688b0c57e2b7157,
0x8fbc7ce3d91eb8f4476a3b31d28e646f23731b58da46c635d1ad8d5c6aa3511a6,
0x920c8f247723591948c646122f91748b6459225910c87a43521990c485e42d209,
0x934c9a24cd265932497e4bd25c92dc96a4af25692ac9524a7250926c93249724a,
0x96e4b665af2cd965cb1e5892c395fcaf25752b194b4a4e5212859414a064e126f,
0x98b4c56627310986cc326153099834c0e6032ff97e4bee5ef2f5979cbca5d92e0,
0x99e4ce666d3339984cb26553299934c96649323990cc8263d31d98e4c66631317,
0x9accd5e6ad3539a94d4269d34d9a54d266913479a2cd126873429a0ccfe67d33d,
0x9c44e1a70b3829bf4df26f13769b94dc66e136b9b44d9e6cb3649b0cd766b935a,
0x9f8cfc27dd3ed9f64fa27b73cc9e4cf2278d3c59e14efa7793b69d9cea674d39b,
0xa1fd0f6873436a1ad0ce86542ba14d096843419a09d0468074029fccfd67e73f2,
0xa7bd3c69df4e0a6fd31a96d47da3d51de8e5470a3751a28cf45da2cd12e889442,
0xab2557eab3547aa054fea7b53aa99d4a2a4f525a91547ea35515a88d436a17507,
0xacd5662b2f58fac6562eb11587ac35616b09583ac0d602aff57eabdd5e6ae5571,
0xaf7d7b6bd95e9af3578abbf5d3ae6d72ab915c7ae156fab6d5afad6569eb4359e,
0xb1758aac51626b11d886c3f617b0b584ec0d604b015802bfd5fbafc57dabe95f0,
0xb4d59fecfd67db3dd9e6ce9672b35d9a6ca7651b275936c8b642b1e58e2c69632,
0xb855c1ae0b702b805bf2df16f7b75dba2dcf6e3b665b26d7f6b7b5adac2d5369c,
0xb985cbee5b72ab94dc9ee4d725b925c7ae3b718b8bdc56e27712b88dc3ae1b70b,
0xbaddd66eaf756ba8dd32e97749ba3dd1ae89743ba15d02e7b73cb9d5ce6e71735,
0xbcd5e62f2f796bca5e4ef2378fbc5de22f0d781bbfddfaef977bbbd5dc6edb761,
0xbdddee6f717b7bdb5ed6f677b2bd85ebef5b7abbd55e9af437a0bcf5e76f3979b,
0xc04e00affd7fdbfe5feeff57f1bf5dfaafcb7e4be9df36f977cabe4df22f857c1,
0x1822]
def word (j : Row) : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id := ((words.getD (j.val/20) 0 >>> (13*(j.val%20)))%8192 : Nat)
def index (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) : Row := (address i-1 : Nat)

theorem inverse : ∀ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=2 → word (index i)=i := by native_decide
attribute [irreducible] words


open CommonResponse (proposal signedTest polynomial srcDegree residual angleTest)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal

private def proposalTable (L : Terms 72) : Gaussian.Table :=
  let (den, entries) := buildIntMatrix 72 L
  let entry := fun (i j : Fin (72 + 72)) =>
    (((entries.getD i.val #[]).getD j.val 0 : ℤ) : ℚ) / (den : ℚ)
  Array.ofFn fun a : Fin 72 => Array.ofFn fun b : Fin 72 =>
    let x := Gaussian.order a
    let y := Gaussian.order b
    (Gaussian.quantize (entry (ix false x) (ix false y)),
      Gaussian.quantize (-(entry (ix false x) (ix true y))))

private theorem proposalTable_eq (L : Terms 72) :
    proposalTable L = (Array.ofFn fun a : Fin 72 => Array.ofFn fun b : Fin 72 =>
      let x := Gaussian.order a
      let y := Gaussian.order b
      (Gaussian.quantize (matrix L (ix false x) (ix false y)),
        Gaussian.quantize (-(matrix L (ix false x) (ix true y))))) := by
  have hden : ((buildIntMatrix 72 L).1 : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (buildIntMatrix_den_pos 72 L))
  have entry_eq (i j : Fin (72 + 72)) :
      (((((buildIntMatrix 72 L).2.getD i.val #[]).getD j.val 0) : ℤ) : ℚ) /
        ((buildIntMatrix 72 L).1 : ℚ) = matrix L i j := by
    rw [buildIntMatrix_getD, mul_comm, mul_div_cancel_right₀ _ hden]
  unfold proposalTable
  simp only [entry_eq]

private def proposalFast (i : CommonResponse.Id) : Option Gaussian.Table :=
  (List.range 55).foldlM Gaussian.step (proposalTable (polynomial i))

private theorem proposalFast_eq (i : CommonResponse.Id) : proposalFast i = proposal i := by
  have run_eq (init : Gaussian.Table) :
      (_root_.Id.run (@Pure.pure _root_.Id _ _ ((List.range 55).foldlM Gaussian.step init)) : Option Gaussian.Table) =
        (List.range 55).foldlM Gaussian.step init := rfl
  simp only [proposalFast, proposal, proposalTable_eq, run_eq]
  exact congrArg (fun (entry : M 72) =>
    (List.range 55).foldlM Gaussian.step
      (Array.ofFn fun a : Fin 72 => Array.ofFn fun b : Fin 72 =>
        let x := Gaussian.order a
        let y := Gaussian.order b
        (Gaussian.quantize (entry (ix false x) (ix false y)),
          Gaussian.quantize (-(entry (ix false x) (ix true y))))))
    (Exact.Certificate.FiniteTable.materialize_get (matrix (polynomial i))).symm


open DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring (Pair mask)
open Residual.Twelve.Receiver.BridgeLeaf.Angles (Kind degree)
open scoped BigOperators Classical

private def coefficients (k : Kind) (w : Pair → ℚ × ℚ) : Vector (Vector (Vector ℚ 5) 17) 17 :=
  Vector.ofFn fun a : Fin 17 => Vector.ofFn fun b : Fin 17 =>
    Vector.ofFn fun j : Fin 5 => combination k w (a, b) j.val

private def coefficientPrepared (k : Kind) (w : Pair → ℚ × ℚ)
    (table : Vector (Vector (Vector ℚ 5) 17) 17) :
    _root_.Sym (Fin 17) (degree k) → ℚ :=
  fun t => ∑ p : Pair,
    let count := (t.val.map fun j => (mask p j).toNat).sum
    if h : count < 5 then (((table.get p.1).get p.2).get ⟨count, h⟩)
    else combination k w p count

private theorem coefficientPrepared_eq (k : Kind) (w : Pair → ℚ × ℚ)
    (t : _root_.Sym (Fin 17) (degree k)) : coefficientPrepared k w (coefficients k w) t = coefficient k w t := by
  unfold coefficientPrepared coefficient
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  split
  · simp only [coefficients, Exact.Certificate.FiniteTable.vector_get_ofFn, Prod.eta]
  · rfl

@[no_expose] def angleTestPrepared (k : Kind) (w : Pair → ℚ × ℚ) : Bool :=
  let table := coefficients k w
  decide (∀ t, CommonResponse.threshold ≤ coefficientPrepared k w table t)

@[csimp] theorem angleTest_eq_prepared : angleTest = angleTestPrepared := by
  funext k w
  simp only [angleTest, angleTestPrepared, coefficientPrepared_eq]

private def testProposal (i : CommonResponse.Id) (table : Option Gaussian.Table) : Bool :=
  match table with
  | none => false
  | some t =>
    let w := Gaussian.price t
    let d := if srcDegree i = 2 then Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind.gram else .cubic
    B15.Classification.OriginalHermitian.check (residual i w) &&
      (angleTest d w || angleTest .quartic w)

@[no_expose] def signedTestFast (i : CommonResponse.Id) : Bool :=
  testProposal i (proposalFast i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
attribute [local irreducible] proposal residual srcDegree Gaussian.price angleTest
  B15.Classification.OriginalHermitian.check in
private theorem signedTest_pointwise (i : CommonResponse.Id) : signedTest i = signedTestFast i := by
  have bridge (t : Option Gaussian.Table) (ht : proposal i = t) :
      signedTest i = testProposal i t := by
    unfold signedTest
    rw [ht]
    cases t <;> rfl
  exact bridge (proposalFast i) (proposalFast_eq i).symm

@[csimp] theorem signedTest_eq_fast : signedTest = signedTestFast :=
  funext signedTest_pointwise

def slice (start size : Nat) := (List.range size).all fun j=>signedTest (word ((start+j : Nat) : Row))
theorem at_slice {start size : Nat} (ok : slice start size=true) (k : Row) (lo : start≤k.val) (hi : k.val<start+size) :
    signedTest (word k)=true := by
  unfold slice at ok
  have h:=List.all_eq_true.mp ok (k.val-start) (List.mem_range.mpr (by omega))
  have e : ((start+(k.val-start):Nat):Row)=k := by
    apply Fin.ext
    change (start+(k.val-start))%941=k.val
    rw [Nat.add_sub_of_le lo,Nat.mod_eq_of_lt k.isLt]
  simpa only [e] using h

theorem joined {start a b : Nat} (h1 : slice start a = true) (h2 : slice (start + a) b = true) : slice start (a + b) = true := by
  unfold slice at h1 h2 ⊢
  apply List.all_eq_true.mpr
  intro j hj
  rw [List.mem_range] at hj
  by_cases h : j < a
  · exact List.all_eq_true.mp h1 j (List.mem_range.mpr h)
  · have h' := List.all_eq_true.mp h2 (j - a) (List.mem_range.mpr (by omega))
    have e : start + a + (j - a) = start + j := by omega
    simpa only [e] using h'

attribute [irreducible] slice
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.Certified
