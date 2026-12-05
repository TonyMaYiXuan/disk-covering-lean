module

public import DiskCovering.N22.Lower.Certificates.FanDecoder
public import DiskCovering.N22.Lower.Certificates.FanPayload
meta import DiskCovering.N22.Lower.Certificates.FanDecoder
meta import DiskCovering.N22.Lower.Certificates.FanPayload
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N22.Lower.Compact.Data.Block000
meta import DiskCovering.N22.Lower.Residual.ScalarPointCertificate
meta import DiskCovering.N22.Lower.Residual.RadialFootprint
meta import DiskCovering.N22.Lower.Compact.Residual.RectanglePrimitives
meta import DiskCovering.N22.Lower.Compact.Residual.RectangleGate
meta import DiskCovering.N22.Lower.Residual.EndpointRectangleCertificate
meta import DiskCovering.N22.Lower.Residual.RepeatedEndpointRectangleCertificate

@[expose] public section

namespace DiskCovering.N22.Certificates.LargeFanEndpointRectangles

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Residual.EndpointRectangleCertificate in
def ordinaryParameters : Parameters := ⟨1, (15/2), (7/50), (73/100)⟩

open Residual.EndpointRectangleCertificate in
def ordinaryDecoded : Option (Tree × Tree) := FanDecoder.ordinary ordinaryParameters.minimum FanPayload.ordinary
attribute [irreducible] ordinaryDecoded

open Residual.EndpointRectangleCertificate in
def ordinaryFallback : Tree := .leaf ⟨⟨0, 0⟩, false, ⟨false, 0⟩, ⟨0, 0⟩⟩

open Residual.EndpointRectangleCertificate in
def ordinaryTree : Tree := (ordinaryDecoded.getD (ordinaryFallback, ordinaryFallback)).1
open Residual.EndpointRectangleCertificate in
def ordinaryTail : Tree := (ordinaryDecoded.getD (ordinaryFallback, ordinaryFallback)).2

open Residual.EndpointRectangleCertificate in
theorem ordinary_check : check ordinaryParameters ordinaryTree ordinaryTail = true := by
  apply FanDecoder.accepted (check ordinaryParameters) ordinaryFallback ordinaryDecoded
  native_decide

open Residual.EndpointRectangleCertificate in
def otherEndpointParameters : Parameters := ⟨1, (3/2), (7/50), (289/1000)⟩

open Residual.EndpointRectangleCertificate in
def otherEndpointDecoded : Option (Tree × Tree) := FanDecoder.ordinary otherEndpointParameters.minimum FanPayload.otherEndpoint
attribute [irreducible] otherEndpointDecoded

open Residual.EndpointRectangleCertificate in
def otherEndpointFallback : Tree := .leaf ⟨⟨0, 0⟩, false, ⟨false, 0⟩, ⟨0, 0⟩⟩

open Residual.EndpointRectangleCertificate in
def otherEndpointTree : Tree := (otherEndpointDecoded.getD (otherEndpointFallback, otherEndpointFallback)).1
open Residual.EndpointRectangleCertificate in
def otherEndpointTail : Tree := (otherEndpointDecoded.getD (otherEndpointFallback, otherEndpointFallback)).2

open Residual.EndpointRectangleCertificate in
theorem otherEndpoint_check : check otherEndpointParameters otherEndpointTree otherEndpointTail = true := by
  apply FanDecoder.accepted (check otherEndpointParameters) otherEndpointFallback otherEndpointDecoded
  native_decide

open Residual.EndpointRectangleCertificate in
def sharedVertexParameters : Parameters := ⟨2, (7/10), (7/50), (26/125)⟩

open Residual.EndpointRectangleCertificate in
def sharedVertexDecoded : Option (Tree × Tree) := FanDecoder.ordinary sharedVertexParameters.minimum FanPayload.sharedVertex
attribute [irreducible] sharedVertexDecoded

open Residual.EndpointRectangleCertificate in
def sharedVertexFallback : Tree := .leaf ⟨⟨0, 0⟩, false, ⟨false, 0⟩, ⟨0, 0⟩⟩

open Residual.EndpointRectangleCertificate in
def sharedVertexTree : Tree := (sharedVertexDecoded.getD (sharedVertexFallback, sharedVertexFallback)).1
open Residual.EndpointRectangleCertificate in
def sharedVertexTail : Tree := (sharedVertexDecoded.getD (sharedVertexFallback, sharedVertexFallback)).2

open Residual.EndpointRectangleCertificate in
theorem sharedVertex_check : check sharedVertexParameters sharedVertexTree sharedVertexTail = true := by
  apply FanDecoder.accepted (check sharedVertexParameters) sharedVertexFallback sharedVertexDecoded
  native_decide

end DiskCovering.N22.Certificates.LargeFanEndpointRectangles
