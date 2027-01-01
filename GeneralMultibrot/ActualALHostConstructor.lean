/- Construct a coarse endpoint Host for the AL6.3 actual splice
from its genuine compact periodic flower, exact complete ordinary
covers, real coarse mark interval and its true local fan or
regular-island geometry. Periodic endpoint replacement and near
fine marked tip avoidance now follow from the selected actual
CertifiedFan, rather than extra premises of the Host. -/
module
public import GeneralMultibrot.ActualALAllContactSplice

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualALAllContactSplice GeneralMultibrot.ActualALPeriodicEndpointSlide
open GeneralMultibrot.ActualALPeriodicContactAllCases GeneralMultibrot.ActualALPeriodicEndCase
open GeneralMultibrot.ActualALRelativeFanCertifiedMark GeneralMultibrot.ActualALRelativeFanPresetMark
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
noncomputable section
namespace GeneralMultibrot.ActualALHostConstructor
set_option maxHeartbeats 2300000

theorem actual_AL_host_construct {d:ℕ}(hd:2≤d){c:ℂ}
    {ι:Type*}{Y Z Periodic Davo:Set ℂ}{A M W:ι→Set ℂ}
    {ψ ξ P:ι→ℂ→ℂ}{h:ι→ℝ}
    (RF:∀i,ReflectedOrdinaryEnd (ξ i) (P i) (h i))
    (i:ι){K O M₀:Set ℂ}{η:ℝ→ℂ}{φ θ Q:ℂ→ℂ}{k:ℝ}
    (EC:ExteriorPair K φ θ)(EF:ExteriorPair (A i) (ψ i) (ξ i))
    (C:UniversalEnd Y (𝓝ˢ K) θ Q k)(F:UniversalEnd Z (𝓝ˢ (A i)) (ξ i) (P i) (h i))
    (RC:ReflectedOrdinaryEnd θ Q k)
    (hK:IsCompact K)(hKn:K.Nonempty)(hA:IsCompact (A i))(hKF:K⊆filledJuliaSet d c)(hAF:A i⊆filledJuliaSet d c)
    (hKA:K⊆A i)(hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:Bornology.IsBounded O)(hAO:A i⊆O)
    (hYK:Y⊆Kᶜ)(hZA:Z⊆(A i)ᶜ)(hZY:Z⊆Y)(hOY:O\K⊆Y)(hOZ:O\(A i)⊆Z)
    (hMK:M₀⊆K)(hMM:M₀⊆M i)
    (hFin:(actualRayLandingPairs hd c M₀).Finite)(hN:(actualRayLandingPairs hd c M₀).Nonempty)
    (hTwo:∀p∈M₀,∀a b:ℝ,a<b→b<a+1→
      Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p)→
      Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p)→
      (K∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ (physicalStrip hd c (1,(a+b)/2))).Nonempty∧
      (K∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ (physicalStrip hd c (1,(b+a+1)/2))).Nonempty)
    (hFan:A i=K∨∃G:Fin (d-1)→Set ℂ,∃tip:Fin (d-1)→ℂ,
      Nonempty (CertifiedRelativeFan hd c K (A i) (M i) (W i) G tip η (ψ:=ψ i) (RF i))∧
      (∀j,tip j∉M₀)∧Continuous η∧η 0∈K∧∀t∈Ioc (0:ℝ) 1,η t∉A i)
    (hKP:K⊆Periodic)(hAvoid:(O\K)\(η '' Icc 0 1)⊆Davo)
    {a b:ℝ}(hC:a∈actualRealRayMarks hd c M₀ RC∧b∈actualRealRayMarks hd c M₀ RC∧Disjoint (actualRealRayMarks hd c M₀ RC) (Ioo a b))
    (hab:a<b)(hb1:b<a+1):
    ∃H:Host hd c Y Z Periodic Davo A M W ψ ξ P h RF i Q k,
      H.E.K=K∧H.E.M=M₀∧H.E.θ=θ∧HEq H.E.RC RC∧H.lo=a∧H.hi=b:=by
  have hPC(p:ℂ)(hp:p∈K)(hpM:p∉M i):ActualPeriodicEndCase hd c K (A i) (M i) (W i) η (ψ:=ψ i) (RF i) p:=by
    rcases hFan with hs|⟨G,tip,⟨Ge⟩,hTip,_⟩
    · exact Or.inl hs
    · exact Or.inr ⟨G,tip,⟨Ge.geom⟩,fun j he=>hpM (he.symm ▸ Ge.tipMark j)⟩
  let E:Endpoint hd c Y Z (A i) (M i) (P i) Q (h i) k (ξ i):={
    K:=K
    O:=O
    M:=M₀
    W:=W i
    η:=η
    φ:=φ
    θ:=θ
    ψ:=ψ i
    EC:=EC
    EF:=EF
    C:=C
    F:=F
    RC:=RC
    RF:=RF i
    Kcompact:=hK
    Knonempty:=hKn
    Acompact:=hA
    Kfilled:=hKF
    Afilled:=hAF
    Ksub:=hKA
    Oopen:=hO
    Osc:=hOs
    Obounded:=hOb
    AO:=hAO
    YK:=hYK
    ZA:=hZA
    ZY:=hZY
    OY:=hOY
    OZ:=hOZ
    MK:=hMK
    MM:=hMM
    finiteRays:=hFin
    nonemptyRays:=hN
    occupied:=hTwo
    periodicCase:=hPC}
  let H:Host hd c Y Z Periodic Davo A M W ψ ξ P h RF i Q k:=
    ⟨E,rfl,rfl,rfl,hFan,hKP,hAvoid,a,b,hC,hab,hb1⟩
  exact ⟨H,rfl,rfl,rfl,HEq.rfl,rfl,rfl⟩

end GeneralMultibrot.ActualALHostConstructor
