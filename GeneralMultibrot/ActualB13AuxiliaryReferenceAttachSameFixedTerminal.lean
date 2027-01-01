/- Exact final metric reference class: attach the SAME stable
old-prefix terminal connector at the chosen horizon, using the
true forward E and its registered arm on the same F. -/
module
public import GeneralMultibrot.ActualB13FixedEExtractTerminalClass
public import GeneralMultibrot.ActualB13PairedAllDepthAuxiliaryReference
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 5500000

theorem actual_fixed_terminal_forward_horizon
    {d N:ℕ}{c x:ℂ}{g:ℝ→ℂ}
    (G:LandedPath (horizonPunctures d c N)ᶜ x (criticalOrbit d c 1) g)
    (e:Fin N):
    LandedPath (finitePostcritical d c N)ᶜ ((criticalIter d c)^[e.val] x)
      (criticalOrbit d c (e.val+1)) ((criticalIter d c)^[e.val]∘g):=by
  have hf:Continuous (criticalIter d c):=continuous_id.pow d |>.add continuous_const
  refine ⟨(hf.iterate _).comp_continuousOn G.1,?_,by simp[G.2.2.1],?_⟩
  · intro t ht
    exact horizonPunctures_iff.1 (G.2.1 ht) e.val e.isLt
  · change (criticalIter d c)^[e.val] (g 1)=criticalOrbit d c (e.val+1)
    rw[G.2.2.2]
    simp[criticalOrbit,←iterate_add_apply]

theorem actual_attach_same_fixed_terminal_to_auxiliary_access
    {d N:ℕ}{hd:2≤d}{a b x y p q:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {P Q:ℕ}(hP:0<P)(hQ:0<Q)
    (hPerA:(criticalIter d a)^[P] x=x)(hPerB:(criticalIter d b)^[Q] y=y)
    {δ B A A':ℝ}(hδ:0<δ)
    (hA:A∈landingAngles d hd a x)(hA':A'∈landingAngles d hd b y)
    {ga gb:ℝ→ℂ}
    (gaP:LandedPath (horizonPunctures d a N)ᶜ x (criticalOrbit d a 1) ga)
    (gbP:LandedPath (horizonPunctures d b N)ᶜ y (criticalOrbit d b 1) gb)
    (e:Fin N)(F:ℂ≃ₜℂ)
    (hF:MapsTo F (finitePostcritical d a N)ᶜ (finitePostcritical d b N)ᶜ)
    (hArm:Lnd (finitePostcritical d b N)ᶜ
        (F∘(criticalIter d a)^[e.val]∘highPhysicalArm hd a x δ B A)
        ((criticalIter d b)^[e.val]∘highPhysicalArm hd b y δ B A'))
    (hE:Lnd (finitePostcritical d b N)ᶜ
      (F∘forwardAccess d a (join (highPhysicalArm hd a x δ B A) ga) (e.val+1))
      (forwardAccess d b (join (highPhysicalArm hd b y δ B A') gb) (e.val+1)))
    {R R':ℝ→ℂ}
    (hR:FullPath (finitePostcritical d a N)ᶜ p ((criticalIter d a)^[e.val] x) R)
    (hR':FullPath (finitePostcritical d b N)ᶜ q ((criticalIter d b)^[e.val] y) R')
    (hRC:Lnd (finitePostcritical d b N)ᶜ (F∘R) R'):
    let Etilde:=join R ((criticalIter d a)^[e.val]∘ga)
    let Etilde':=join R' ((criticalIter d b)^[e.val]∘gb)
    LandedPath (finitePostcritical d a N)ᶜ p (criticalOrbit d a (e.val+1)) Etilde∧
      LandedPath (finitePostcritical d b N)ᶜ q (criticalOrbit d b (e.val+1)) Etilde'∧
      Lnd (finitePostcritical d b N)ᶜ (F∘Etilde) Etilde':=by
  intro Etilde Etilde'
  let ra:=highPhysicalArm hd a x δ B A
  let rb:=highPhysicalArm hd b y δ B A'
  have hpa:(criticalIter d a)^[P] ((criticalIter d a)^[0] x)=(criticalIter d a)^[0] x:=by
    simpa using hPerA
  have hpb:(criticalIter d b)^[Q] ((criticalIter d b)^[0] y)=(criticalIter d b)^[0] y:=by
    simpa using hPerB
  have hRa:=actual_high_arm_horizon_full_path (N:=N) hd ha hP hpa hδ (A₀:=B) hA
  have hRb:=actual_high_arm_horizon_full_path (N:=N) hd hb hQ hpb hδ (A₀:=B) hA'
  have hfa:Continuous ((criticalIter d a)^[e.val]):=
    (show Continuous (criticalIter d a) from continuous_id.pow d |>.add continuous_const).iterate _
  have hfb:Continuous ((criticalIter d b)^[e.val]):=
    (show Continuous (criticalIter d b) from continuous_id.pow d |>.add continuous_const).iterate _
  have hMapA:MapsTo ((criticalIter d a)^[e.val]) (horizonPunctures d a N)ᶜ (finitePostcritical d a N)ᶜ:=
    fun z hz=>horizonPunctures_iff.1 hz e.val e.isLt
  have hMapB:MapsTo ((criticalIter d b)^[e.val]) (horizonPunctures d b N)ᶜ (finitePostcritical d b N)ᶜ:=
    fun z hz=>horizonPunctures_iff.1 hz e.val e.isLt
  have hFa:FullPath (finitePostcritical d a N)ᶜ ((criticalIter d a)^[e.val] (ra 0))
      ((criticalIter d a)^[e.val] x) ((criticalIter d a)^[e.val]∘ra):=by
    dsimp only [ra]
    rw[hRa.2.2.1]
    exact hRa.compOn hfa.continuousOn hMapA
  have hFb:FullPath (finitePostcritical d b N)ᶜ ((criticalIter d b)^[e.val] (rb 0))
      ((criticalIter d b)^[e.val] y) ((criticalIter d b)^[e.val]∘rb):=by
    dsimp only [rb]
    rw[hRb.2.2.1]
    exact hRb.compOn hfb.continuousOn hMapB
  have hga:=actual_fixed_terminal_forward_horizon gaP e
  have hgb:=actual_fixed_terminal_forward_horizon gbP e
  have hTail:=actual_extract_forward_terminal_from_same_fixed_E F e.val hFa hFb hga hgb hF hArm hE
  have hCA:=(hR.refl_class.cat (Lnd.refl hga.1 hga.2.1) (hR.2.2.2.trans hga.2.2.1.symm)).left_path
  have hCB:=(hR'.refl_class.cat (Lnd.refl hgb.1 hgb.2.1) (hR'.2.2.2.trans hgb.2.2.1.symm)).left_path
  refine ⟨⟨hCA.1,hCA.2.1,(join_zero _ _).trans hR.2.2.1,(join_one _ _).trans hga.2.2.2⟩,
    ⟨hCB.1,hCB.2.1,(join_zero _ _).trans hR'.2.2.1,(join_one _ _).trans hgb.2.2.2⟩,?_⟩
  exact actual_reference_terminal_pair_transport F hR hR'
    ⟨hga.1,hga.2.1,hga.2.2.1,rfl⟩ ⟨hgb.1,hgb.2.1,hgb.2.2.1,rfl⟩ hRC hTail

end GeneralMultibrot.ActualNormalizedFilledEnd
