/- Exact simultaneous original-deck entrance and inverse
injectivity for the true joint physical phase rings. This is the
critical interface which turns equality after the full return
into equality at every intermediate actual phase. Unverified. -/
module
public import GeneralMultibrot.ActualCrossOuterPhysicalPull
public import GeneralMultibrot.ActualB13EveryChildJointRingPackage
public import GeneralMultibrot.ActualB13CrossBasedPetalInverse
public import GeneralMultibrot.ActualB13ForwardDeckInPetalRing
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6500000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_every_child_joint_ring_factor_control {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}{n:ℕ}{i:Fin (T.p n)}{j:Fin (T.q n)}
    (D:EveryChildJointRingPackage V n i j){J Kmap:ℂ→ℂ}
    (hJd:DifferentiableOn ℂ J 𝔻)(hJm:MapsTo J 𝔻 𝔻)(hJ0:J 0=0)
    (hKd:DifferentiableOn ℂ Kmap 𝔻)(hKm:MapsTo Kmap 𝔻 𝔻)(hK0:Kmap 0=0)
    (hK:∀z∈𝔻,(criticalIter d c)^[(T.child n i j).val] ((V.W n (zeroPhase T n)).Φ (Kmap z))=(V.W n i).Φ z)
    (hJ:∀z∈𝔻,(criticalIter d c)^[T.p (n+1)-(T.child n i j).val] ((V.W n i).Φ (J z))=(V.W n (zeroPhase T n)).Φ z):
    let L:=(V.W n (zeroPhase T n)).g (zeroChild T n)
    let Im:=(D.phaseRing.M.L.T'∘D.phaseRing.M.R.T) '' S D.phaseRing.M.A.h
    (∀j:ℤ,J (L.T' (L.T 0+j))∈Im)∧InjOn Kmap Im:=by
  intro L Im
  let i₀:=zeroPhase T n
  let j₀:=zeroChild T n
  let W₀:=V.W n i₀
  let W₁:=V.W n i
  let f:=criticalIter d c
  let F:=f^[(T.child n i j).val]
  let G:=f^[T.p (n+1)-(T.child n i j).val]
  let M₀:=D.sourceRing.M
  let Mₜ:=D.targetRing.M
  let Mᵢ:=D.phaseRing.M
  let T₀:=phaseChild T n i₀ j₀
  let Tᵢ:=phaseChild T n i j
  let W:=D.collar.U
  let X:=D.Wᵢ
  let g₀:=D.H₀.g
  let gᵢ:=D.Hᵢ.g
  let b₀:=W₀.σ
  let bᵢ:=W₁.σ
  have hF:=iterate_holo d c (T.child n i j).val
  have hWΩ:W⊆phaseHost T n i₀:=D.collar.subU.trans sdiff_subset
  have hXΩ:X⊆phaseHost T n i:=D.phaseSafe.trans sdiff_subset
  have hVΩ:D.collar.V⊆phaseHost T n i₀:=D.collar.subV.trans sdiff_subset
  have hT₀W:T₀⊆W:=(D.H₀.children j₀).1.trans D.collar.containsK
  have hT₀V:T₀⊆D.collar.V:=(D.H₀.children j₀).1.trans D.collar.containsL
  have hTᵢX:Tᵢ⊆X:=(D.Hᵢ.children j).1.trans D.phasePetalSub
  obtain ⟨hFT,hGT⟩:=actual_every_absolute_phase_child_image T n i j
  change F '' T₀ = Tᵢ at hFT
  change G '' Tᵢ = T₀ at hGT
  have hShiftImage:X=F '' W:=D.shiftImage
  have hPi:∀x∈phaseHost T n i,bᵢ (gᵢ x)=x:=D.Hᵢ.physical
  have hPo:∀x∈phaseHost T n i₀,b₀ (g₀ x)=x:=D.H₀.physical
  let ψ:=invFunOn F W
  have hψb:BijOn ψ X W:=hShiftImage.symm ▸ D.shiftInj.bijOn_image.symm D.shiftInj.bijOn_image.invOn_invFunOn.symm
  have hψd:DifferentiableOn ℂ ψ X:=by
    rw[hShiftImage]
    exact (hF.differentiableOn (s:=W)).invFunOn D.collar.openU D.shiftInj
  have hψF:∀x∈X,F (ψ x)=x:=by
    intro x hx
    exact D.shiftInj.bijOn_image.invOn_invFunOn.2 (D.shiftImage ▸ hx)
  have hψLeft:∀x∈W,ψ (F x)=x:=D.shiftInj.leftInvOn_invFunOn
  have hBi (z:ℂ)(hz:z∈Mᵢ.W):bᵢ z∈X∧gᵢ (bᵢ z)=z:=by
    obtain ⟨x,hx,rfl⟩:=D.phaseRing.host ▸ hz
    rw[hPi _ (hXΩ hx)]
    exact ⟨hx,rfl⟩
  have hBt (z:ℂ)(hz:z∈Mₜ.W):b₀ z∈D.collar.V∧g₀ (b₀ z)=z:=by
    obtain ⟨x,hx,rfl⟩:=D.targetRing.host ▸ hz
    rw[hPo _ (hVΩ hx)]
    exact ⟨hx,rfl⟩
  have hBᵢd:DifferentiableOn ℂ bᵢ 𝔻:=W₁.A.Qdiff.comp W₁.D.φd W₁.D.φb.mapsTo
  have hB₀c:ContinuousOn b₀ 𝔻:=(W₀.A.Qdiff.comp W₀.D.φd W₀.D.φb.mapsTo).continuousOn
  have hBᵢreg:∀z∈𝔻,deriv bᵢ z≠0:=by
    intro z hz
    have hφ:=ProperExterior.deriv_ne_zero_of_injOn isOpen_ball W₁.D.φd W₁.D.φb.injOn hz
    have hQ:=W₁.A.Qregular _ (W₁.D.φb.mapsTo hz)
    have hQd:HasDerivAt W₁.A.Q (deriv W₁.A.Q (W₁.D.φ z)) (W₁.D.φ z):=
      (W₁.A.Qdiff.differentiableAt (W₁.A.Dopen.mem_nhds (W₁.D.φb.mapsTo hz))).hasDerivAt
    have hφd:HasDerivAt W₁.D.φ (deriv W₁.D.φ z) z:=
      (W₁.D.φd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have H:=(hQd.comp z hφd).deriv
    -- The deriv field of the composition is the actual regular product.
    rw[show bᵢ=W₁.A.Q∘W₁.D.φ from rfl,H]
    exact mul_ne_zero hQ hφ
  have hMᵢD:Mᵢ.W⊆𝔻:=by
    rintro z hz
    obtain ⟨x,hx,rfl⟩:=D.phaseRing.host ▸ hz
    exact D.Hᵢ.gm (hXΩ hx)
  let σ:=g₀∘ψ∘bᵢ
  have hσd:DifferentiableOn ℂ σ Mᵢ.W:=
    (D.H₀.gd.mono hWΩ).comp (hψd.comp (hBᵢd.mono hMᵢD) (fun z hz=>(hBi z hz).1))
      (fun z hz=>hψb.mapsTo ((hBi z hz).1))
  have hσi:InjOn σ Mᵢ.W:=by
    intro z hz w hw he
    have hI:=D.H₀.gi (hWΩ (hψb.mapsTo ((hBi z hz).1))) (hWΩ (hψb.mapsTo ((hBi w hw).1))) he
    have hB:=hψb.injOn ((hBi z hz).1) ((hBi w hw).1) hI
    exact ((hBi z hz).2).symm.trans ((congrArg gᵢ hB).trans (hBi w hw).2)
  have hCapᵢ:gᵢ ''Tᵢ⊆Mᵢ.W:=image_mono hTᵢX |>.trans (by rw[D.phaseRing.host])
  have hσcap:σ '' (gᵢ ''Tᵢ)=g₀ ''T₀:=by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      obtain ⟨y,hy,rfl⟩:=hFT.symm ▸ hx
      change g₀ (ψ (bᵢ (gᵢ (F y))))∈g₀ ''T₀
      rw[hPi _ (hXΩ (hTᵢX (hFT ▸ mem_image_of_mem F hy))),hψLeft _ (hT₀W hy)]
      exact mem_image_of_mem g₀ hy
    · rintro ⟨y,hy,rfl⟩
      have hFY:F y∈Tᵢ:=hFT ▸ mem_image_of_mem F hy
      refine ⟨gᵢ (F y),mem_image_of_mem _ hFY,?_⟩
      change g₀ (ψ (bᵢ (gᵢ (F y))))=g₀ y
      rw[hPi _ (hXΩ (hTᵢX hFY)),hψLeft _ (hT₀W hy)]
  have hσm:MapsTo σ (Mᵢ.W\gᵢ ''Tᵢ) (M₀.W\g₀ ''T₀):=by
    intro z hz
    refine ⟨?_,?_⟩
    · rw[D.sourceRing.host]
      exact mem_image_of_mem _ (hψb.mapsTo ((hBi z hz.1).1))
    · intro h
      obtain ⟨w,hw,he⟩:=hσcap.symm ▸ h
      exact hz.2 (hσi (hCapᵢ hw) hz.1 he ▸ hw)
  have hσPhys:∀z∈Mᵢ.W,F (b₀ (σ z))=bᵢ z:=by
    intro z hz
    change F (b₀ (g₀ (ψ (bᵢ z))))=bᵢ z
    rw[hPo _ (hWΩ (hψb.mapsTo ((hBi z hz).1))),hψF _ ((hBi z hz).1)]
  have ha₀:phaseDivider T n i₀∈W:=D.collar.containsK ((D.H₀.petals j₀).2.2.2.2.2.1)
  have haᵢ:phaseDivider T n i∈X:=D.phasePetalSub ((D.Hᵢ.petals j).2.2.2.2.2.1)
  have hShiftA:F (phaseDivider T n i₀)=phaseDivider T n i :=by
    have hK:(T.child n i j).val=j.val*T.p n+i.val:=rfl
    obtain ⟨hPer,_⟩:=actual_next_state_anchor hd (T.qBound n).1 (T.yPeriod n)
      (T.L n) (T.L (n+1)) (T.cell n) (T.cell (n+1))
    change f^[(T.child n i j).val] ((T.cell (n+1)).y)=f^[i.val] ((T.cell (n+1)).y)
    rw[hK,Nat.mul_comm j.val (T.p n),Nat.add_comm,iterate_add_apply]
    exact congrArg (f^[i.val]) ((show IsPeriodicPt f (T.p n) (T.cell (n+1)).y from hPer.periodic.2).mul_const j.val)
  have hAngle:σ (W₁.p 0)=W₀.p 0:=by
    change g₀ (ψ (bᵢ (W₁.p 0)))=W₀.p 0
    rw[←D.Hᵢ.divider,show bᵢ (D.Hᵢ.g (phaseDivider T n i))=phaseDivider T n i from D.Hᵢ.physical _ (hXΩ haᵢ),←hShiftA,hψLeft _ ha₀]
    exact D.H₀.divider
  have hPhysF:DifferentiableOn ℂ (F∘b₀) 𝔻:=hF.differentiableOn.comp
    (W₀.A.Qdiff.comp W₀.D.φd W₀.D.φb.mapsTo) (mapsTo_univ _ _)
  let hp:GeneralMultibrot.CanonicalHyperbolic.Univ W₁.Ω W₁.p:=
    ⟨W₁.cover.diff,W₁.cover.maps,W₁.cover.deriv_ne,W₁.cover.lift⟩
  obtain ⟨_,hReg⟩:=actual_filled_projection_regular W₁.A W₁.D hp sdiff_subset
  have hIinj:InjOn Kmap Im:=actual_cross_based_petal_inverse_from_physical (bᵢ:=bᵢ) M₀ Mᵢ W₀.cover sdiff_subset
    hPhysF hKd hKm hK0 hReg hK hσd hσi hCapᵢ
    (mapsTo_image _ _ |>.mono_right hσcap.le) hσm
    (fun z hz=>hσPhys _ hz.1) hAngle
  have hTarget:MapsTo b₀ (Mₜ.W\g₀ ''T₀) (D.collar.V\T₀):=by
    intro z hz
    refine ⟨(hBt _ hz.1).1,?_⟩
    intro h
    exact hz.2 ((hBt _ hz.1).2 ▸ mem_image_of_mem _ h)
  obtain ⟨k,hLine⟩:=D.targetRing.sameLine
  have hDeck:=actual_forward_deck_in_same_petal_ring Mₜ Mᵢ W₀.cover W₁.cover
    sdiff_subset sdiff_subset hB₀c hBᵢd hBᵢreg hJd.continuousOn hJm hJ0 hJ hTarget
    D.phaseComp hTᵢX (show MapsTo G Tᵢ T₀ from hGT ▸ mapsTo_image _ _) (D.Hᵢ.gd.continuousOn.mono hXΩ)
    (D.Hᵢ.gm.mono_left hXΩ) (D.Hᵢ.gi.mono hXΩ) (fun z hz=>D.Hᵢ.physical _ (hXΩ hz))
    D.phaseRing.host.symm rfl
    (by rw[←D.Hᵢ.divider];exact D.Hᵢ.physical _ (hXΩ haᵢ)) D.Hᵢ.divider L hLine
  exact ⟨hDeck,hIinj⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
