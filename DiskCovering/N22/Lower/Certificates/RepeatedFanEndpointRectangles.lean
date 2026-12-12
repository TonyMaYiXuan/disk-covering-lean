module

public import DiskCovering.N22.Lower.Certificates.FanDecoder
public import DiskCovering.N22.Lower.Certificates.FanPayload
meta import DiskCovering.N22.Lower.Certificates.FanDecoder
meta import DiskCovering.N22.Lower.Certificates.FanPayload

@[expose] public section

namespace DiskCovering.N22.Lower.Certificates.RepeatedFanEndpointRectangles

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Residual.EndpointRectangleCertificate in
def farOrdinaryParameters : Parameters := ⟨1, (53/10), (3/25), (553/1000)⟩

open Residual.EndpointRectangleCertificate in
def farOrdinaryDecoded : Option (Tree × Tree) := DiskCovering.N22.Lower.Certificates.FanDecoder.ordinary farOrdinaryParameters.minimum Residual.Compact.Data.FanPayload.farOrdinary
attribute [irreducible] farOrdinaryDecoded

open Residual.EndpointRectangleCertificate in
def farOrdinaryFallback : Tree := .leaf ⟨⟨0, 0⟩, false, ⟨false, 0⟩, ⟨0, 0⟩⟩

open Residual.EndpointRectangleCertificate in
def farOrdinaryTree : Tree := (farOrdinaryDecoded.getD (farOrdinaryFallback, farOrdinaryFallback)).1
open Residual.EndpointRectangleCertificate in
def farOrdinaryTail : Tree := (farOrdinaryDecoded.getD (farOrdinaryFallback, farOrdinaryFallback)).2

open Residual.EndpointRectangleCertificate in
theorem farOrdinary_check : check farOrdinaryParameters farOrdinaryTree farOrdinaryTail = true := by
  apply DiskCovering.N22.Lower.Certificates.FanDecoder.accepted (check farOrdinaryParameters) farOrdinaryFallback farOrdinaryDecoded
  native_decide

open Residual.RepeatedEndpointRectangleCertificate in
def farRepeatedParameters : Parameters := ⟨1, (53/10), (3/25), (661/1000)⟩

open Residual.RepeatedEndpointRectangleCertificate in
def farRepeatedDecoded : Option (Tree × Tree) := DiskCovering.N22.Lower.Certificates.FanDecoder.repeated farRepeatedParameters.minimum Residual.Compact.Data.FanPayload.farRepeated
attribute [irreducible] farRepeatedDecoded

open Residual.RepeatedEndpointRectangleCertificate in
def farRepeatedFallback : Tree := .leaf ⟨⟨0, 0⟩, false, ⟨false, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

open Residual.RepeatedEndpointRectangleCertificate in
def farRepeatedTree : Tree := (farRepeatedDecoded.getD (farRepeatedFallback, farRepeatedFallback)).1
open Residual.RepeatedEndpointRectangleCertificate in
def farRepeatedTail : Tree := (farRepeatedDecoded.getD (farRepeatedFallback, farRepeatedFallback)).2

open Residual.RepeatedEndpointRectangleCertificate in
theorem farRepeated_check : check farRepeatedParameters farRepeatedTree farRepeatedTail = true := by
  apply DiskCovering.N22.Lower.Certificates.FanDecoder.accepted (check farRepeatedParameters) farRepeatedFallback farRepeatedDecoded
  native_decide

open Residual.EndpointRectangleCertificate in
def farOtherParameters : Parameters := ⟨1, (141/100), (3/25), (69/250)⟩

open Residual.EndpointRectangleCertificate in
def farOtherDecoded : Option (Tree × Tree) := DiskCovering.N22.Lower.Certificates.FanDecoder.ordinary farOtherParameters.minimum Residual.Compact.Data.FanPayload.farOther
attribute [irreducible] farOtherDecoded

open Residual.EndpointRectangleCertificate in
def farOtherFallback : Tree := .leaf ⟨⟨0, 0⟩, false, ⟨false, 0⟩, ⟨0, 0⟩⟩

open Residual.EndpointRectangleCertificate in
def farOtherTree : Tree := (farOtherDecoded.getD (farOtherFallback, farOtherFallback)).1
open Residual.EndpointRectangleCertificate in
def farOtherTail : Tree := (farOtherDecoded.getD (farOtherFallback, farOtherFallback)).2

open Residual.EndpointRectangleCertificate in
theorem farOther_check : check farOtherParameters farOtherTree farOtherTail = true := by
  apply DiskCovering.N22.Lower.Certificates.FanDecoder.accepted (check farOtherParameters) farOtherFallback farOtherDecoded
  native_decide

open Residual.EndpointRectangleCertificate in
def farSharedParameters : Parameters := ⟨2, (73/100), (3/25), (26/125)⟩

open Residual.EndpointRectangleCertificate in
def farSharedDecoded : Option (Tree × Tree) := DiskCovering.N22.Lower.Certificates.FanDecoder.ordinary farSharedParameters.minimum Residual.Compact.Data.FanPayload.farShared
attribute [irreducible] farSharedDecoded

open Residual.EndpointRectangleCertificate in
def farSharedFallback : Tree := .leaf ⟨⟨0, 0⟩, false, ⟨false, 0⟩, ⟨0, 0⟩⟩

open Residual.EndpointRectangleCertificate in
def farSharedTree : Tree := (farSharedDecoded.getD (farSharedFallback, farSharedFallback)).1
open Residual.EndpointRectangleCertificate in
def farSharedTail : Tree := (farSharedDecoded.getD (farSharedFallback, farSharedFallback)).2

open Residual.EndpointRectangleCertificate in
theorem farShared_check : check farSharedParameters farSharedTree farSharedTail = true := by
  apply DiskCovering.N22.Lower.Certificates.FanDecoder.accepted (check farSharedParameters) farSharedFallback farSharedDecoded
  native_decide

open Residual.EndpointRectangleCertificate in
def nearOrdinaryParameters : Parameters := ⟨1, (82/25), (83/1000), (389/1000)⟩

open Residual.EndpointRectangleCertificate in
def nearOrdinaryDecoded : Option (Tree × Tree) := DiskCovering.N22.Lower.Certificates.FanDecoder.ordinary nearOrdinaryParameters.minimum Residual.Compact.Data.FanPayload.nearOrdinary
attribute [irreducible] nearOrdinaryDecoded

open Residual.EndpointRectangleCertificate in
def nearOrdinaryFallback : Tree := .leaf ⟨⟨0, 0⟩, false, ⟨false, 0⟩, ⟨0, 0⟩⟩

open Residual.EndpointRectangleCertificate in
def nearOrdinaryTree : Tree := (nearOrdinaryDecoded.getD (nearOrdinaryFallback, nearOrdinaryFallback)).1
open Residual.EndpointRectangleCertificate in
def nearOrdinaryTail : Tree := (nearOrdinaryDecoded.getD (nearOrdinaryFallback, nearOrdinaryFallback)).2

open Residual.EndpointRectangleCertificate in
theorem nearOrdinary_check : check nearOrdinaryParameters nearOrdinaryTree nearOrdinaryTail = true := by
  apply DiskCovering.N22.Lower.Certificates.FanDecoder.accepted (check nearOrdinaryParameters) nearOrdinaryFallback nearOrdinaryDecoded
  native_decide

open Residual.RepeatedEndpointRectangleCertificate in
def nearGammaOtherParameters : Parameters := ⟨1, (71/50), (83/1000), (179/500)⟩

open Residual.RepeatedEndpointRectangleCertificate in
def nearGammaOtherDecoded : Option (Tree × Tree) := DiskCovering.N22.Lower.Certificates.FanDecoder.repeated nearGammaOtherParameters.minimum Residual.Compact.Data.FanPayload.nearGammaOther
attribute [irreducible] nearGammaOtherDecoded

open Residual.RepeatedEndpointRectangleCertificate in
def nearGammaOtherFallback : Tree := .leaf ⟨⟨0, 0⟩, false, ⟨false, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

open Residual.RepeatedEndpointRectangleCertificate in
def nearGammaOtherTree : Tree := (nearGammaOtherDecoded.getD (nearGammaOtherFallback, nearGammaOtherFallback)).1
open Residual.RepeatedEndpointRectangleCertificate in
def nearGammaOtherTail : Tree := (nearGammaOtherDecoded.getD (nearGammaOtherFallback, nearGammaOtherFallback)).2

open Residual.RepeatedEndpointRectangleCertificate in
theorem nearGammaOther_check : check nearGammaOtherParameters nearGammaOtherTree nearGammaOtherTail = true := by
  apply DiskCovering.N22.Lower.Certificates.FanDecoder.accepted (check nearGammaOtherParameters) nearGammaOtherFallback nearGammaOtherDecoded
  native_decide

open Residual.EndpointRectangleCertificate in
def nearEOtherParameters : Parameters := ⟨1, (167/100), (83/1000), (69/250)⟩

open Residual.EndpointRectangleCertificate in
def nearEOtherDecoded : Option (Tree × Tree) := DiskCovering.N22.Lower.Certificates.FanDecoder.ordinary nearEOtherParameters.minimum Residual.Compact.Data.FanPayload.nearEOther
attribute [irreducible] nearEOtherDecoded

open Residual.EndpointRectangleCertificate in
def nearEOtherFallback : Tree := .leaf ⟨⟨0, 0⟩, false, ⟨false, 0⟩, ⟨0, 0⟩⟩

open Residual.EndpointRectangleCertificate in
def nearEOtherTree : Tree := (nearEOtherDecoded.getD (nearEOtherFallback, nearEOtherFallback)).1
open Residual.EndpointRectangleCertificate in
def nearEOtherTail : Tree := (nearEOtherDecoded.getD (nearEOtherFallback, nearEOtherFallback)).2

open Residual.EndpointRectangleCertificate in
theorem nearEOther_check : check nearEOtherParameters nearEOtherTree nearEOtherTail = true := by
  apply DiskCovering.N22.Lower.Certificates.FanDecoder.accepted (check nearEOtherParameters) nearEOtherFallback nearEOtherDecoded
  native_decide

open Residual.RepeatedEndpointRectangleCertificate in
def nearGammaSharedParameters : Parameters := ⟨2, (29/25), (83/1000), (339/1000)⟩

open Residual.RepeatedEndpointRectangleCertificate in
def nearGammaSharedDecoded : Option (Tree × Tree) := DiskCovering.N22.Lower.Certificates.FanDecoder.repeated nearGammaSharedParameters.minimum Residual.Compact.Data.FanPayload.nearGammaShared
attribute [irreducible] nearGammaSharedDecoded

open Residual.RepeatedEndpointRectangleCertificate in
def nearGammaSharedFallback : Tree := .leaf ⟨⟨0, 0⟩, false, ⟨false, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

open Residual.RepeatedEndpointRectangleCertificate in
def nearGammaSharedTree : Tree := (nearGammaSharedDecoded.getD (nearGammaSharedFallback, nearGammaSharedFallback)).1
open Residual.RepeatedEndpointRectangleCertificate in
def nearGammaSharedTail : Tree := (nearGammaSharedDecoded.getD (nearGammaSharedFallback, nearGammaSharedFallback)).2

open Residual.RepeatedEndpointRectangleCertificate in
theorem nearGammaShared_check : check nearGammaSharedParameters nearGammaSharedTree nearGammaSharedTail = true := by
  apply DiskCovering.N22.Lower.Certificates.FanDecoder.accepted (check nearGammaSharedParameters) nearGammaSharedFallback nearGammaSharedDecoded
  native_decide

open Residual.EndpointRectangleCertificate in
def nearESharedParameters : Parameters := ⟨2, (91/100), (83/1000), (107/500)⟩

open Residual.EndpointRectangleCertificate in
def nearESharedDecoded : Option (Tree × Tree) := DiskCovering.N22.Lower.Certificates.FanDecoder.ordinary nearESharedParameters.minimum Residual.Compact.Data.FanPayload.nearEShared
attribute [irreducible] nearESharedDecoded

open Residual.EndpointRectangleCertificate in
def nearESharedFallback : Tree := .leaf ⟨⟨0, 0⟩, false, ⟨false, 0⟩, ⟨0, 0⟩⟩

open Residual.EndpointRectangleCertificate in
def nearESharedTree : Tree := (nearESharedDecoded.getD (nearESharedFallback, nearESharedFallback)).1
open Residual.EndpointRectangleCertificate in
def nearESharedTail : Tree := (nearESharedDecoded.getD (nearESharedFallback, nearESharedFallback)).2

open Residual.EndpointRectangleCertificate in
theorem nearEShared_check : check nearESharedParameters nearESharedTree nearESharedTail = true := by
  apply DiskCovering.N22.Lower.Certificates.FanDecoder.accepted (check nearESharedParameters) nearESharedFallback nearESharedDecoded
  native_decide

end DiskCovering.N22.Lower.Certificates.RepeatedFanEndpointRectangles
