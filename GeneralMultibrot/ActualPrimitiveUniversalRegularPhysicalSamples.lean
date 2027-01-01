/- The sample type contains all physical primitive copies with their
own actual cap, disk, and marked label packets. An elected local patch
uniform over this type yields the exact AllActualRegularPatches
condition, rather than a separate cap or neighborhood for every copy. -/
module
public import GeneralMultibrot.ActualPrimitiveCopySizeAfterVariableCapPatches
public import GeneralMultibrot.ActualPrimitiveRegularPhysicalSampleDomain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveRegularCopyBoundaryLabel
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualPrimitiveBoundaryCoverPhysicalDiameter
open GeneralMultibrot.ActualPrimitiveRegularPhysicalSampleDomain
open GeneralMultibrot.ActualPrimitiveCopySizeAfterVariableCapPatches
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.ActualRepellingColandingLocus (parabolicReturnParameters)
namespace GeneralMultibrot.ActualPrimitiveUniversalRegularPhysicalSamples

structure RegularPhysicalSample {d:ℕ}(hd:2≤d)(Lmin:ℝ) where
  n:ℕ
  hp:3≤n+1
  c:ℂ
  σ:ℂ
  hs:σ^(d-1)=(d:ℂ)^n
  H:HyperbolicMultiplierChart d (n+1) c
  Copy:PrimitiveCopyMember (p:=n+1) hd H.center
  L:ℝ
  hL:Lmin≤L
  Disk:DiskCoordinates (domain (normalizedCriticalPolynomial d n σ) L H.center) H.center
  labels:∀z:↥(frontier (actualNarrowCopy hd Copy.E (n+1) Copy.A Copy.B Copy.r)\
    parabolicReturnParameters d (n+1)),ActualRegularCopyLabelPacket (c:=(z:ℂ)) hd Copy

namespace RegularPhysicalSample
variable {d:ℕ}{hd:2≤d}{Lmin:ℝ} (u:RegularPhysicalSample hd Lmin)
def N:Set ℂ:=actualNarrowCopy hd u.Copy.E (u.n+1) u.Copy.A u.Copy.B u.Copy.r
def U:Set ℂ:=domain (normalizedCriticalPolynomial d u.n u.σ) u.L u.H.center
def T:Type:=↥(frontier u.N\parabolicReturnParameters d (u.n+1))
def point:T u→ℂ:=Subtype.val
def label (z:T u):ℂ:=(u.labels z).model.a
end RegularPhysicalSample

theorem actual_universal_regular_samples_to_all_patches {d:ℕ}(hd:2≤d)
    {y:ℂ}{Lmin:ℝ}{V:Set ℂ}{m:ℕ}
    (hVo:IsOpen V)(hyV:y∈V)
    (hPatch:∀u:RegularPhysicalSample hd Lmin,
      ∃C:Finset ℂ,C.card≤m∧(∀v∈C,v∈u.U)∧
      ∀z:u.T,u.label z∈V→∃v∈C,‖φ (u.Disk.ψ v) (u.Disk.ψ (u.point z))‖≤1/2):
    ∃V:Set ℂ,∃m:ℕ,∃Lv:ℝ,IsOpen V∧y∈V∧∀L≥Lv,AllActualRegularPatches hd L V m:=by
  refine ⟨V,m,Lmin,hVo,hyV,?_⟩
  intro L hL n hp c σ H hs W N U D P
  let u:RegularPhysicalSample hd Lmin:=⟨n,hp,c,σ,hs,H,W,L,hL,D,P⟩
  exact hPatch u

end GeneralMultibrot.ActualPrimitiveUniversalRegularPhysicalSamples
