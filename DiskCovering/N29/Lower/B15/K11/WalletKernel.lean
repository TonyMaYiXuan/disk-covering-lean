module

public import DiskCovering.N29.Lower.B15.K11.ResponseExit
public import DiskCovering.N29.Lower.B15.Four.CrossedWallet
public import DiskCovering.N29.Lower.Classification.AnnularCrossedAffine
public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Wallet
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators

def equalForms (p : Plan) (c : Row) : Prop := c.paid = paidOf p

def compatible (p : Plan) (c : Row) : Prop :=
  p.ring.val = c.ring ∧ p.kind = c.kind ∧ p.position = c.position ∧ p.coins.length = (menu p).length ∧
  0 < p.coins.sum ∧ (∀ f ∈ menu p, 0 < cap p f) ∧
  (∀ t ∈ p.faces, ∀ y ∈ [t.1, t.2.1, t.2.2], y.val < 11 + p.deep) ∧
  (∀ i, DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.row ((DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.table p.ring).get i) ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.centers (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt p.ring)) ∧ p.deep + p.faces.length ≤ 18 ∧
  ∀ f ∈ menu p, defined p f

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Wallet
