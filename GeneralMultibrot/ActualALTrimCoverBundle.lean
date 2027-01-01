/- The chosen actual thin physical geometry and outer trim supply one
   literal proper thin cover, the original finite source labels, and
   the exact analytic escape contour list on the SAME Arch. -/
module
public import GeneralMultibrot.ActualALProperTrimCover
public import GeneralMultibrot.ActualALLabelledTrimGeometry
public import GeneralMultibrot.ActualALProperTrimEscapeArch
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnPhysicalDiskLabels GeneralMultibrot.ActualALSewnPhysicalDiskFamily
open GeneralMultibrot.ActualALProperTrimCover GeneralMultibrot.ActualALProperTrimEscapeArch
open GeneralMultibrot.ActualALLabelledTrimGeometry GeneralMultibrot.ActualALProperThinComponents
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.RouteOrder
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALTrimCoverBundle
set_option maxHeartbeats 4200000
variable {d t e p τ m:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)
variable (F:Fin m≃Disk D w M)(J:Set ℂ)

structure TrimCoverBundle where
  maps:MapsTo R.G (thinSource D w M J) (thinTarget D w M J)
  cover:IsCoveringMap maps.restrict
  proper:IsProperMap maps.restrict
  holes:PhysicalHoles (region A.D J R.G) (fun i:Fin m=>closedDisk D w M (F i))
  P:Option (Fin m)→ℂ→ℂ
  h:Option (Fin m)→ℝ
  S:Sys (physicalDomain (region A.D J R.G) (fun i:Fin m=>closedDisk D w M (F i))) (physicalF (region A.D J R.G) (fun i:Fin m=>closedDisk D w M (F i))) P h
  conn:IsPreconnected (physicalDomain (region A.D J R.G) (fun i:Fin m=>closedDisk D w M (F i)))
  Ex:EndExhaustion (U:=(region A.D J R.G)) (K:=(fun i:Fin m=>closedDisk D w M (F i))) P h
  outerTurn:Turn (P none) (h none) 1
  innerTurn:∀i,Turn (P (some i)) (h (some i)) (-1)
  exactSource:physicalDomain (region A.D J R.G) (fun i:Fin m=>closedDisk D w M (F i))=thinSource D w M J
  arch:Arch ℂ (Option (Fin m))
  archW:arch.W=A.D
  archIsle:∀i,arch.isle i=endBoundary (region A.D J R.G) (fun i:Fin m=>closedDisk D w M (F i)) i
  archInner:∀i,arch.intr (some i)=openDisk D w M (F i)
  archOuter:arch.intr none=(closure (region A.D J R.G))ᶜ
  n:ℕ
  Γ:Fin n→ℝ→ℂ
  diff:∀i x,DifferentiableAt ℝ (Γ i) x
  contour:∀z∈A.D,(∃i,z∈arch.isle i∧z∉arch.intr i)→∃j,z∈Γ j '' Icc 0 1

theorem actual_trim_cover_bundle (hd:2≤d)(hCV:Disjoint Y' (criticalValueSet d c t))(hm:2≤m)
    (hJ:∀i,TauCeti.IsJordanDomain (M.V i))(hJV:∀i,closure (M.V i)⊆B.D)
    (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)
    (hDis:Pairwise (Disjoint on fun i=>closure (M.V i)))
    (hJ₀:TauCeti.IsJordanDomain J)(hJD:closure J⊆B.D)(hIn:∀i,closure (M.V i)⊆J)
    (hPunc:punctures R⊆⋃i:ZMod p,closure (M.V i))
    {X:Set ℂ}{N:ZMod p→Filter ℂ}{P:ZMod p→ℂ→ℂ}{h r:ZMod p→ℝ}
    (U₁:∀i,AF X (N i) (P i) (h i))(hr:∀i,0<r i)(hrh:∀i,r i<h i)
    (hFront:∀i,frontier (M.V i)=(fun x:ℝ=>P i ((x:ℂ)+(r i:ℂ)*I)) '' Icc 0 1)
    (hFReg:∀i,Disjoint (frontier (M.V i)) (punctures R))
    (P₀:ℂ→ℂ)(h₀ r₀:ℝ)(U₀:AF X (outerF B.D) P₀ h₀)(hr₀:0<r₀)(hr₀h:r₀<h₀)
    (hFront₀:frontier J=(fun x:ℝ=>P₀ ((x:ℂ)+(r₀:ℂ)*I)) '' Icc 0 1)
    (hFReg₀:Disjoint (frontier J) (punctures R))
    (hUo:IsOpen (region A.D J R.G))(hUs:IsSimplyConnected (region A.D J R.G))(hUc:IsCompact (closure (region A.D J R.G)))(hUi:interior (closure (region A.D J R.G))=(region A.D J R.G)):
    Nonempty (TrimCoverBundle D w M F J):=by
  obtain ⟨maps,hCov,hPr⟩:=actual_trim_return_cover D w M hd hJ hJV hReg (subset_closure.trans hJD) hPunc
  obtain ⟨holes,P',h',S',hConn,Ex',hOut,hInner,hEq⟩:=
    actual_labelled_trim_source_end_system D w M hd hJ hJV hReg hDis hIn hm F hUo hUs
  obtain ⟨_,_,Z,hW,hI,hO,hOI,_,n,Γ,hΓd,hΓ⟩:=
    actual_exact_trim_escape_arch D w M hd hJ hJV hReg hDis hCV U₁ hr hrh hFront hFReg hJ₀ hJD hIn
      P₀ h₀ r₀ U₀ hr₀ hr₀h hFront₀ hFReg₀ hUc hUi
  obtain ⟨Z',hW',hIsle,hInner',hOuter',hContour⟩:=
    actual_labelled_trim_arch D w M F Z hW hI hO hOI Γ hΓ
  exact ⟨⟨maps,hCov,hPr,holes,P',h',S',hConn,Ex',hOut,hInner,hEq,Z',hW',hIsle,hInner',hOuter',
    n,Γ,hΓd,hContour⟩⟩

end GeneralMultibrot.ActualALTrimCoverBundle
