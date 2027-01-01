/- Uniform exponential original-plane peripheral width after a
fixed last primitive prefix, or a base period of one. The initial
primitive chart contributes only one fixed multiplicative constant,
not an extra dilatation at each satellite step. -/
module
public import GeneralMultibrot.ActualGRArbitraryPrefixGeometry
public import GeneralMultibrot.ActualGRExponentialPeripheralWidth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ENNReal
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualGRRoundImageTower
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRLocalControlledReturn
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualGRThreeStageUniformTubing GeneralMultibrot.ActualGRAllFiniteTypesUniform
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualUniformGRPrincipal
open GeneralMultibrot.ActualGRRingLeafModulus GeneralMultibrot.ActualGRPeripheralHeightInclusion
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open NoWanderingDomains
namespace GeneralMultibrot.ActualGRArbitraryPrefixWidth
set_option maxHeartbeats 2500000

/-- Physical small round-image collar in the original plane after
one fixed initial prefix chart and k controlled satellite charts. -/
structure PrefixRoundGR {d p:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e p)(k:ℕ)(Λ:ℝ) where
  J:ℂ≃ₜℂ
  bJ:NoWanderingDomains.BeltramiCoeff
  qc:NoWanderingDomains.IsQCAnalytic J bJ
  Kbound:bJ.K≤Λ
  inner:sourceFlower T k 0⊆J.symm '' ball (0:ℂ) 4
  green:J.symm '' closedBall (0:ℂ) 8⊆{z|greenPotential d c z<3/4}
  exclude : ∀ (i : ℕ), (0 < i) → (i < towerPeriod p T.q k) →
    Disjoint (J.symm '' closedBall (0:ℂ) 8) (sourceFlower T k i)

lemma actual_model_filled_in_round4 {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d):
    filledJuliaSet d a⊆ball (0:ℂ) 4:=by
  have hC:‖a‖≤2:=mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd ha)
  exact (filledJuliaSet_subset_closedBall hd a).trans (closedBall_subset_ball (by linarith))

/-- Entire original-plane nested round-image collar with one fixed
prefix factor Λ. The required prefix primitive separation is exactly
the theorem supplied for the last genuine primitive marked child by
ActualPrimitiveMixedBoundaryBridge; no condition on later angles. -/
theorem actual_arbitrary_prefix_round_tower {d p:ℕ}(hd:2≤d)(hp:0<p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c e:ℂ}(hc:c∈RepellingInfinite d){b:ℕ}{Δ:ℝ}(hΔ:1≤Δ)
    (hAll:∀ (a:ℂ)(q s t:ℕ),q≤b→s≤b→t≤b→
      ∀ (P:Stage hd E a 1 q)(C:Stage hd E a (1*q) s)(D:Stage hd E a ((1*q)*s) t),
      ∀c∈D.copy,Nonempty (GRStep d (1*q) ((1*q)*s) c (stageZeroSurvivor P c) (stageZeroSurvivor C c) Δ))
    (T:PhysicalTower d hd E c e p)(hB:∀i,T.q i≤b)
    (P:MarkedReturnData d p c)
    (hPrim:∀ (i : ℕ), (i < p) → (0 < i) → Disjoint (littleFill P.L) ((criticalIter d c)^[i] '' littleFill P.L))
    (hInit:sourceZero T 0⊆littleFill P.L):
    ∃ Λ≥1,∀k:ℕ,Nonempty (PrefixRoundGR T k (Λ*Δ^k)):=by
  obtain ⟨Q,hQ,hGreen,hSep⟩:=actual_primitive_prefix_separated_return hd hp P hPrim
  have hInitQ:sourceZero T 0⊆littleFill Q.L:=by rw [hQ];exact hInit
  obtain ⟨Λ,hΛ,G,ha,T',hRel,hP',hF⟩:=actual_arbitrary_base_model_tower hd hp E hE hc T hB Q hInitQ
  let J:=G.J
  let U:=J.symm '' closedBall (0:ℂ) 8
  have hGIn:U⊆Q.L.V:=G.roundCollar.trans
    ((subset_closure.trans G.R.L.closureIn).trans G.targetSub)
  have hInitG:sourceZero T 0⊆littleFill G.R.L:=by rw [G.fillEq];exact hInitQ
  have hSepG:∀ (i : ℕ), (i < p) → (0 < i) → Disjoint U ((criticalIter d c)^[i] '' littleFill G.R.L):=by
    intro i hi hi0
    rw [G.fillEq,hQ]
    exact (hSep i hi hi0).mono_left hGIn
  have hResid(k i:ℕ)(hi:i%p≠0):Disjoint U (sourceFlower T k i):=
    sourceFlower_nonzero_residue_excluded hE T G.R hp hInitG hSepG k i hi
  have hImage(k i:ℕ):J '' sourceFlower T k (p*i)=T'.flower k i:=
    sourceFlower_exact_model_image hE T G.R hInitG J G.conjugacy T' hRel hP' hF k i
  refine ⟨Λ,hΛ,?_⟩
  intro k
  by_cases hk:k=0
  · subst k
    have hSub:sourceFlower T 0 0⊆littleFill G.R.L:=by
      have H:=sourceFlower_prefix_residue hE T G.R hInitG 0 0
      simpa only [Nat.zero_mod,iterate_zero,image_id] using H
    have hK4:sourceFlower T 0 0⊆J.symm '' ball (0:ℂ) 4:=by
      intro z hz
      have he:G.J z∈filledJuliaSet d G.a:=G.fillImage ▸ mem_image_of_mem G.J (G.fillEq ▸ hSub hz)
      exact ⟨J z,actual_model_filled_in_round4 hd G.aM he,J.symm_apply_apply z⟩
    refine ⟨⟨J,G.bJ,G.qc,by simpa using G.Kbound,hK4,hGIn.trans hGreen,?_⟩⟩
    intro i hi hii
    change i<p at hii
    have himod:i%p≠0:=by rw [Nat.mod_eq_of_lt hii];exact hi.ne'
    exact hResid 0 i himod
  · have hk0:0<k:=Nat.pos_of_ne_zero hk
    obtain ⟨W⟩:=actual_all_depth_round_image_tower hd E hE hΔ hAll k hk0 ha T'
    let J₁:=J.trans W.J
    obtain ⟨bJ,hJ,hJK⟩:=actual_qc_comp_bound W.qc G.qc
    have hJB:bJ.K≤Λ*Δ^k:=by
      rw [mul_comm]
      exact hJK.trans (mul_le_mul W.Kbound G.Kbound (zero_le_one.trans G.bJ.one_le_K) (pow_nonneg (zero_le_one.trans hΔ) _))
    have hInc:J₁.symm '' closedBall (0:ℂ) 8⊆U:=by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨W.J.symm z,ball_subset_closedBall (actual_green_three_quarters_in_round8 hd G.aM
        (W.green (mem_image_of_mem W.J.symm hz))),rfl⟩
    have hImage0:J '' sourceFlower T k 0=T'.flower k 0:=by simpa only [Nat.mul_zero] using hImage k 0
    have hK4:sourceFlower T k 0⊆J₁.symm '' ball (0:ℂ) 4:=by
      intro z hz
      have hz':J z∈T'.flower k 0:=hImage0 ▸ mem_image_of_mem J hz
      have hZ:J₁ z∈filledJuliaSet d W.a:=W.fillImage ▸
        mem_image_of_mem W.J (ActualGRRoundImageTower.BoundedTower.actual_central_bouquet_subset_previous T' hE k hk0 hz')
      exact ⟨J₁ z,actual_model_filled_in_round4 hd W.aM hZ,J₁.symm_apply_apply z⟩
    refine ⟨⟨J₁,bJ,hJ,hJB,hK4,hInc.trans (hGIn.trans hGreen),?_⟩⟩
    intro i hi hii
    by_cases he:i%p=0
    · let j:=i/p
      have hij:i=p*j:=by
        have h:=Nat.mod_add_div i p
        rw [he,zero_add] at h
        exact h.symm
      have hj:0<j:=Nat.pos_of_ne_zero (fun hj0=>hi.ne' (by simpa only [hj0,mul_zero] using hij))
      have hPval:p*T'.period k=towerPeriod p T.q k:=by rw [hP'];exact towerPeriod_factor p T.q k
      have hji:j<T'.period k:=by
        rw [hij,←hPval] at hii
        exact Nat.lt_of_mul_lt_mul_left hii
      refine disjoint_left.2 ?_
      intro z hz hzF
      have hW:J z∈W.J.symm '' closedBall (0:ℂ) 8:=by
        obtain ⟨v,hv,rfl⟩:=hz
        exact ⟨v,hv,by simp [J₁]⟩
      have hz':J z∈T'.flower k j:=by rw [hij] at hzF;exact hImage k j ▸ mem_image_of_mem J hzF
      exact disjoint_left.1 (W.exclude j hj hji) hW hz'
    · exact (hResid k i he).mono_left hInc

/-- Generic physical modulus estimate for a genuine QC round-image
collar around a true peripheral mark. -/
theorem actual_prefix_round_peripheral_width {K Y:Set ℂ}{J:ℂ≃ₜℂ}{bJ:BeltramiCoeff}
    (hJ:IsQCAnalytic J bJ){Λ:ℝ}(hΛ:bJ.K≤Λ)
    (hK:IsCompact K)(hKn:K.Nonempty)(hK4:K⊆J.symm '' ball (0:ℂ) 4)
    (hUY:(J.symm '' ball (0:ℂ) 8)\K⊆Y)
    {φ θ P:ℂ→ℂ}{h:ℝ}(Ext:ExteriorPair K φ θ)(A:UniversalEnd Y (𝓝ˢ K) θ P h):
    (ENNReal.ofReal h)⁻¹≤ENNReal.ofReal Λ*ENNReal.ofReal (2*Real.pi/Real.log (6/4)):=by
  let U:=J.symm '' ball (0:ℂ) 8
  have hU:IsOpen U:=J.symm.isOpenMap _ isOpen_ball
  have hUs:IsSimplyConnected U:=(J.symm.image (ball (0:ℂ) 8)).toHomotopyEquiv.simplyConnectedSpace_iff.mp
    ((convex_ball (0:ℂ) 8).isSimplyConnected ⟨0,mem_ball_self (by norm_num)⟩)
  have hC:closure U=J.symm '' closedBall (0:ℂ) 8:=by
    change closure (J.symm '' ball (0:ℂ) 8)=J.symm '' closedBall (0:ℂ) 8
    rw [←J.symm.image_closure,closure_ball _ (by norm_num:(8:ℝ)≠0)]
  have hUc:IsCompact (closure U):=hC.symm ▸ (isCompact_closedBall _ _).image J.symm.continuous
  have hUb:Bornology.IsBounded U:=hUc.isBounded.subset subset_closure
  have hKU:K⊆U:=hK4.trans (image_mono (ball_subset_ball (by norm_num)))
  obtain ⟨C,hHeight⟩:=actual_one_hole_height_le_peripheral Ext A hK hKn hU hUs hUb hKU hUY
  have hWidth:=actual_ring_height_inverse_le_round_image_modulus hU hUc hK hKU C J rfl hK4
  obtain ⟨bI,hIn,hI⟩:=hJ.inverse_isQCAnalytic'
  have hJE:hJ.1.1.homeomorph (⇑J)=J:=Homeomorph.ext (fun z=>IsHomeomorph.homeomorph_apply _ _ _)
  have hInv:IsQCAnalytic J.symm bI:=by rwa [hJE] at hI
  have hMod:=geometric_ring_modulus_transport (geom_of_analytic hInv)
    (z₀:=(0:ℂ)) (r:=4) (R:=6) (by norm_num) (by norm_num)
  have hKB:bI.K≤Λ:=(coeffK_mono hIn).trans hΛ
  have hInvH:(ENNReal.ofReal h)⁻¹≤(ENNReal.ofReal C.h)⁻¹:=
    ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hHeight)
  exact hInvH.trans (hWidth.trans (hMod.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hKB) le_rfl)))

/-- Final original-plane GR for a true bounded pure-satellite suffix
following a genuine primitive prefix (or base p=1). Δ depends ONLY
on d,b; B is one constant fixed by the actual initial prefix. -/
theorem actual_eventual_bounded_satellite_gr_width {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)(b:ℕ):
    ∃ Δ≥1,∀{c e:ℂ}{p:ℕ},0<p→c∈RepellingInfinite d→
      ∀(T:PhysicalTower d hd E c e p), (∀i,T.q i≤b)→
      ∀ P:MarkedReturnData d p c,
        (∀ (i : ℕ), (i < p) → (0 < i) → Disjoint (littleFill P.L) ((criticalIter d c)^[i] '' littleFill P.L))→
        sourceZero T 0⊆littleFill P.L→
        ∃ B>0,∀k:ℕ,∀{φ θ P':ℂ→ℂ}{h:ℝ},
          ExteriorPair (sourceFlower T k 0) φ θ→
          UniversalEnd (sourceReservoir T k) (𝓝ˢ (sourceFlower T k 0)) θ P' h→
          IsCompact (sourceFlower T k 0)→(sourceFlower T k 0).Nonempty→h⁻¹≤B*Δ^k:=by
  obtain ⟨Δ,hΔ,hAll⟩:=actual_all_bounded_three_stage_uniform_tubing hd E hE b
  have hΔn:0≤Δ:=zero_le_one.trans hΔ
  refine ⟨Δ,hΔ,?_⟩
  intro c e p hp hc T hB P hPrim hInit
  obtain ⟨Λ,hΛ,hCollar⟩:=actual_arbitrary_prefix_round_tower hd hp E hE hc hΔ hAll T hB P hPrim hInit
  let C:ℝ:=2*Real.pi/Real.log (6/4)
  have hC:0<C:=div_pos (by positivity) (Real.log_pos (by norm_num))
  have hΛP:0<Λ:=zero_lt_one.trans_le hΛ
  refine ⟨Λ*C,mul_pos hΛP hC,?_⟩
  intro k φ θ P' h Ext A hK hKn
  obtain ⟨G⟩:=hCollar k
  let K:=sourceFlower T k 0
  have hUY:(G.J.symm '' ball (0:ℂ) 8)\K⊆sourceReservoir T k:=by
    intro z hz
    obtain ⟨w,hw,hez⟩:=hz.1
    have hzCl:z∈G.J.symm '' closedBall (0:ℂ) 8:=⟨w,ball_subset_closedBall hw,hez⟩
    have hG:greenPotential d c z<1:=(G.green hzCl).trans (show (3/4:ℝ)<1 by norm_num)
    refine ⟨hG,?_⟩
    intro hzF
    obtain ⟨i,hi,hi'⟩:=mem_iUnion₂.1 hzF
    by_cases h0:i=0
    · subst i
      exact hz.2 hi'
    · exact disjoint_left.1 (G.exclude i (Nat.pos_of_ne_zero h0) (Finset.mem_range.1 hi)) hzCl hi'
  have hW:=actual_prefix_round_peripheral_width G.qc G.Kbound hK hKn G.inner hUY Ext A
  change (ENNReal.ofReal h)⁻¹≤ENNReal.ofReal (Λ*Δ^k)*ENNReal.ofReal C at hW
  rw [←ENNReal.ofReal_inv_of_pos A.af.h_pos,←ENNReal.ofReal_mul (mul_nonneg hΛP.le (pow_nonneg hΔn _)),
    show Λ*Δ^k*C=Λ*C*Δ^k by ring] at hW
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hΛP.le hC.le) (pow_nonneg hΔn _))).1 hW
end GeneralMultibrot.ActualGRArbitraryPrefixWidth
