/- The native Q/F/L provider is not a new assumption of the
paired Side proof. Construct it from the retained B8 full axes
and cross transport, using the genuine common registered root
ray as the prescribed root lift. -/
module
public import GeneralMultibrot.ActualB13RetainedPrescribedRootOrdinaryPinProvider
public import GeneralMultibrot.ActualB13RetainedRootRayAnchoredLift
public import GeneralMultibrot.ActualB13RetainedPhysicalSideInputs
@[expose] public section
noncomputable section
open GeneralMultibrot.CanonicalQuadCore (S)
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.AnnularCollarCover (annularExp)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000

structure ActualNativeStripPacket
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    (V:RetainedB8Tower T hc Hphys m H C)(X:RetainedB8Cross V Hlink C' Cx)(ARoot:ℝ) where
  θ : ℝ
  Cref : ℝ
  hθ : 0<θ
  hCref : 0≤Cref
  Q : ∀n i,LocalStrips T n i θ Cref
  F : ∀n i,Fin (T.q n)→ℂ→ℂ
  L : ∀n,Fin (T.p n)→ℂ→ℂ
  hΦ : ∀n i,(Q n i).Φ=(V.W n i).Φ
  hChild : ∀n i j,(Q n i).childLift j=((V.W n i).g j).T'∘F n i j
  hFm : ∀n i j,MapsTo (F n i j) (S θ) (S ((V.W n i).childH j))
  hFp : ∀n i j,∀z∈S θ,F n i j (z+1)=F n i j z+1
  hOld : ∀n i j u,(Q (n+1) (T.child n i j)).oldLift u=X.cross.G n i j u∘(Q n i).childLift j
  hLd : ∀n i,DifferentiableOn ℂ (L n i) (S θ)
  hLm : ∀n i,MapsTo (L n i) (S θ) (S ((V.W n i).A.h/2))
  hLP : ∀n i,∀z∈S θ,(V.W n i).A.P (L n i z)=ordinaryPx (V.W n i).A.φ z
  hLlow : ∀n i,∀ε>0,∃s>0,∀z∈S θ,z.im<s→(L n i z).im<ε
  hNorm : ∀n i j,∀z∈S θ,(V.W n i).p ((Q n i).oldLift j z)=
      (V.W n i).D.ψ ((V.W n i).A.J (annularExp (-I*L n i z)))
  hRoot : ARoot∈landingAngles d hd c (T.cell 1).y
  g₀ : Fin (T.p 0)→ℂ→ℂ
  hG₀ : ∀i,OuterAccessLift (V.W 0 i).p (V.W 0 i).R.P (V.W 0 i).A.h
      ((V.W 0 i).D.ψ∘(V.W 0 i).A.H∘landedPhysicalRay hd c
        ((criticalIter d c)^[i.val] (T.cell 1).y) ((d:ℝ)^i.val*ARoot)) (g₀ i)
  hRootOld : ∀i j,(Q 0 i).oldLift j=g₀ i ∘ L 0 i

theorem actual_native_strip_packet_from_retained
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    (V:RetainedB8Tower T hc Hphys m H C)(X:RetainedB8Cross V Hlink C' Cx)
    (hB:0<B)(hm:0<m)(hH:0<H)(hC:0≤C)(hCx:0≤Cx)
    {Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    {ARoot:ℝ}(hRoot:ARoot∈landingAngles d hd c (T.cell 1).y):
    Nonempty (ActualNativeStripPacket V X ARoot):=by
  have hA(i:Fin (T.p 0)):(d:ℝ)^i.val*ARoot∈landingAngles d hd c ((criticalIter d c)^[i.val] (T.cell 1).y):=
    GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=i.val) hd hc.1 hRoot
  obtain ⟨g₀,hG₀⟩:=actual_retained_root_registered_lift_family V (fun i=>(d:ℝ)^i.val*ARoot) hA
  obtain ⟨θ,Cref,hθ,hCref,Q,L,F,k,hΦ,hChild,hFm,hFp,hLd,hLm,hLP,hLlow,hNorm,_,_,hOld,hRootOld⟩:=
    actual_tower_local_strips_retaining_prescribed_root_pin T hB hc hm hH hC hCx hLs0 hLs V.W X.cross g₀
      (fun i=>(hG₀ i).holo) (fun i=>(hG₀ i).maps) (fun i=>(hG₀ i).proj)
  exact ⟨⟨θ,Cref,hθ,hCref,Q,F,L,hΦ,hChild,hFm,hFp,hOld,hLd,hLm,hLP,hLlow,hNorm,hRoot,
    g₀,hG₀,hRootOld⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
