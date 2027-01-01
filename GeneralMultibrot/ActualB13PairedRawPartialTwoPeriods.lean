/- Same finite occurrence dictionary covers every recursively
chosen raw bridge and its partial terminal cap at arbitrary
absolute phase. The target raw census may have one common
integer shift, but no independent angular reselection is used. -/
module
public import GeneralMultibrot.ActualB13CompleteRawPrefixNativeCorrection
public import GeneralMultibrot.ActualB13OrderedFullPartialBridgeTransport
public import GeneralMultibrot.ActualB13ArbitraryUnwrappedRankCaps
public import GeneralMultibrot.ActualB13HighArmBaseChange
public import GeneralMultibrot.ActualB13PairedStableRankDeck
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 5000000

theorem actual_paired_forward_raw_partial_one_registry_two_periods
    {d P P' N:ℕ}{hd:2≤d}{a b a₀ b₀ x y:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hP:0<P)(hP':0<P')
    (ha₀:(criticalIter d a)^[P] a₀=a₀)(hb₀:(criticalIter d b)^[P'] b₀=b₀)
    {A B A' B' H H':ℝ}{Qa Wa Qb Wb:Set ℂ}
    (Ra:RawRankCensus hd a P a₀ A B H Qa Wa)
    (Rb:RawRankCensus hd b P' b₀ A' B' H' Qb Wb)
    (hCa:∀j,Ra.w j=Ra.v (rankSuccessor hd j))
    (hCb:∀j,Rb.w j=Rb.v (rankSuccessor hd j))
    (z:ℤ)(hA:A'=A+z)(hB:B'=B+z)(hBA:B<A+1)
    (hRanks:∀j,Rb.Uall j=Ra.Uall j+z∧Rb.Vall j=Ra.Vall j+z)
    (k:Fin d){α α' s s':ℝ}
    (hα:α∈landingAngles d hd a x)(hα':α'∈landingAngles d hd b y)
    (hαI:α∈Icc A B)(hα'I:α'∈Icc A' B')
    (hαPhase:phaseAngle α=phaseAngle α')
    (hσ:0<s)(hσ':0<s')(e:ℕ)
    (hx:(criticalIter d a)^[e] x∉positivePostcritical d a)
    (hy:(criticalIter d b)^[e] y∉positivePostcritical d b)
    {δ:ℝ}(hδ:0<δ)(F:ℂ≃ₜℂ)
    (hF:MapsTo F (finitePostcritical d a N)ᶜ (finitePostcritical d b N)ᶜ)
    (hOuter:∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    {ι:Type}(X Y:ι→ℂ)(Θ:ι→ℝ)
    (L R:Fin d→ι)(u:ι)
    (hL:∀j,X (L j)=(criticalIter d a)^[e] (Ra.v j)∧
      Y (L j)=(criticalIter d b)^[e] (Rb.v j)∧
      phaseAngle ((d:ℝ)^e*Ra.Uall j)=phaseAngle (Θ (L j)))
    (hR:∀j,X (R j)=(criticalIter d a)^[e] (Ra.w j)∧
      Y (R j)=(criticalIter d b)^[e] (Rb.w j)∧
      phaseAngle ((d:ℝ)^e*Ra.Vall j)=phaseAngle (Θ (R j)))
    (hu:X u=(criticalIter d a)^[e] x∧Y u=(criticalIter d b)^[e] y∧
      phaseAngle ((d:ℝ)^e*α)=phaseAngle (Θ u))
    (hArm:∀v:ι,∀θ:ℝ,phaseAngle θ=phaseAngle (Θ v)→
      Lnd (finitePostcritical d b N)ᶜ (F∘highPhysicalArm hd a (X v) δ 0 θ)
        (highPhysicalArm hd b (Y v) δ 0 θ)):
    Lnd (finitePostcritical d b N)ᶜ
      (F∘(criticalIter d a)^[e]∘actual_rank_partial_bridge Ra k x α s)
      ((criticalIter d b)^[e]∘actual_rank_partial_bridge Rb k y α' s'):=by
  let D:ℝ:=(d:ℝ)^e
  let dz:ℤ:=(d:ℤ)^e*z
  have hdz:(dz:ℝ)=D*(z:ℝ):=by dsimp[dz,D];push_cast;rfl
  have hα'I':α'-(z:ℝ)∈Icc A B:=by
    rw[hA,hB] at hα'I
    exact ⟨by linarith[hα'I.1],by linarith[hα'I.2]⟩
  have hPhase':phaseAngle (α'-(z:ℝ))=phaseAngle α:=by
    rw[show α'-(z:ℝ)=α'+((-z:ℤ):ℝ) by push_cast;ring,phaseAngle_add_int,hαPhase]
  have hαEq:α'=α+z:=by
    have h:=actual_rank_angle_phase_inj hBA hα'I' hαI hPhase'
    linarith
  have hUv(j:Fin d):D*Rb.Uall j=D*Ra.Uall j+(dz:ℝ):=by rw[(hRanks j).1,hdz];ring
  have hVv(j:Fin d):D*Rb.Vall j=D*Ra.Vall j+(dz:ℝ):=by rw[(hRanks j).2,hdz];ring
  have hαv:D*α'=D*α+(dz:ℝ):=by rw[hαEq,hdz];ring
  have hva(j:Fin d):(criticalIter d a)^[P] (Ra.v j)=a₀:=by
    have he:(Ra.v j)∈{x|x∈Qa∧(criticalIter d a)^[P] x=a₀}:=Ra.vFiber ▸ mem_range_self j
    exact he.2
  have hvb(j:Fin d):(criticalIter d b)^[P'] (Rb.v j)=b₀:=by
    have he:(Rb.v j)∈{x|x∈Qb∧(criticalIter d b)^[P'] x=b₀}:=Rb.vFiber ▸ mem_range_self j
    exact he.2
  have hSa(j:Fin d):(criticalIter d a)^[e] (Ra.v j)∉positivePostcritical d a:=
    actual_raw_rank_forward_safe ha hP ha₀ (hva j) e
  have hSb(j:Fin d):(criticalIter d b)^[e] (Rb.v j)∉positivePostcritical d b:=
    actual_raw_rank_forward_safe hb hP' hb₀ (hvb j) e
  have hLA(j:Fin d):D*Ra.Uall j∈landingAngles d hd a ((criticalIter d a)^[e] (Ra.v j)):=
    GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd ha.1 (Ra.vLand j)
  have hLB(j:Fin d):D*Ra.Uall j∈landingAngles d hd b ((criticalIter d b)^[e] (Rb.v j)):=by
    have h:=GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd hb.1 (Rb.vLand j)
    rw[hUv] at h
    exact (by simpa using landingAngles_add_int h (-dz))
  have hRA(j:Fin d):D*Ra.Vall j∈landingAngles d hd a ((criticalIter d a)^[e] (Ra.w j)):=
    GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd ha.1 (Ra.wLand j)
  have hRB(j:Fin d):D*Ra.Vall j∈landingAngles d hd b ((criticalIter d b)^[e] (Rb.w j)):=by
    have h:=GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd hb.1 (Rb.wLand j)
    rw[hVv] at h
    exact (by simpa using landingAngles_add_int h (-dz))
  have hxA:=GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd ha.1 hα
  have hyA:D*α∈landingAngles d hd b ((criticalIter d b)^[e] y):=by
    have h:=GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd hb.1 hα'
    rw[hαv] at h
    exact (by simpa using landingAngles_add_int h (-dz))
  have hArmL(j:Fin d):Lnd (finitePostcritical d b N)ᶜ
      (F∘highPhysicalArm hd a ((criticalIter d a)^[e] (Ra.v j)) δ 0 (D*Ra.Uall j))
      (highPhysicalArm hd b ((criticalIter d b)^[e] (Rb.v j)) δ 0 (D*Ra.Uall j)):=by
    simpa[(hL j).1,(hL j).2.1] using hArm (L j) (D*Ra.Uall j) (hL j).2.2
  have hArmR(j:Fin d):Lnd (finitePostcritical d b N)ᶜ
      (F∘highPhysicalArm hd a ((criticalIter d a)^[e] (Ra.w j)) δ 0 (D*Ra.Vall j))
      (highPhysicalArm hd b ((criticalIter d b)^[e] (Rb.w j)) δ 0 (D*Ra.Vall j)):=by
    simpa[(hR j).1,(hR j).2.1] using hArm (R j) (D*Ra.Vall j) (hR j).2.2
  have hArmX:Lnd (finitePostcritical d b N)ᶜ
      (F∘highPhysicalArm hd a ((criticalIter d a)^[e] x) δ 0 (D*α))
      (highPhysicalArm hd b ((criticalIter d b)^[e] y) δ 0 (D*α)):=by
    simpa[hu.1,hu.2.1] using hArm u (D*α) hu.2.2
  have hF0:F ((criticalIter d a)^[e] a₀)=(criticalIter d b)^[e] b₀:=by
    let j:Fin d:=⟨0,by omega⟩
    have h:=(hArmL j).ends.2
    simpa[highPhysicalArm,j,Ra.v0,Rb.v0] using h
  have hD:0<D:=by dsimp[D];positivity
  have hFull(j:Fin d)(hj:j.val<k.val):Lnd (finitePostcritical d b N)ᶜ
      (F∘directPhysicalRankCap hd a ((criticalIter d a)^[e] (Ra.v j)) ((criticalIter d a)^[e] (Ra.w j))
        (D*Ra.Uall j) (D*Ra.Vall j) (D*s))
      (directPhysicalRankCap hd b ((criticalIter d b)^[e] (Rb.v j)) ((criticalIter d b)^[e] (Rb.w j))
        (D*Rb.Uall j) (D*Rb.Vall j) (D*s')):=by
    rw[hUv,hVv,actual_raw_cap_common_integer_shift hd _ _ _ dz]
    exact actual_paired_rank_caps_from_high_arms hd ha.1 hb.1 hδ
      (hLA j) (hRA j) (hLB j) (hRB j) (hSa j) (by rw[hCa];exact hSa _)
      (hSb j) (by rw[hCb];exact hSb _) F hF (hArmL j) (hArmR j)
      (mul_pos hD hσ) (mul_pos hD hσ')
  have hPartial:Lnd (finitePostcritical d b N)ᶜ
      (F∘directPhysicalRankCap hd a ((criticalIter d a)^[e] (Ra.v k)) ((criticalIter d a)^[e] x)
        (D*Ra.Uall k) (D*α) (D*s))
      (directPhysicalRankCap hd b ((criticalIter d b)^[e] (Rb.v k)) ((criticalIter d b)^[e] y)
        (D*Rb.Uall k) (D*α') (D*s')):=by
    rw[hUv,hαv,actual_raw_cap_common_integer_shift hd _ _ _ dz]
    exact actual_paired_rank_caps_from_high_arms hd ha.1 hb.1 hδ
      (hLA k) hxA (hLB k) hyA (hSa k) hx (hSb k) hy F hF (hArmL k) hArmX
      (mul_pos hD hσ) (mul_pos hD hσ')
  have hZa:(finitePostcritical d a N)ᶜᶜ⊆filledJuliaSet d a:=by
    rw[compl_compl]
    exact fun _ hz=>actual_positive_postcritical_in_filled hd ha.1 (finitePostcritical_subset_positive d a N hz)
  have hZb:(finitePostcritical d b N)ᶜᶜ⊆filledJuliaSet d b:=by
    rw[compl_compl]
    exact fun _ hz=>actual_positive_postcritical_in_filled hd hb.1 (finitePostcritical_subset_positive d b N hz)
  exact actual_forward_rank_partial_bridge_transport ha.1 hb.1 Ra Rb hCa hCb k hα hα' hσ hσ' e F hZa hZb
    (fun j hj=>hSa j (finitePostcritical_subset_positive d a N hj))
    (fun j hj=>hSb j (finitePostcritical_subset_positive d b N hj))
    (fun hz=>hx (finitePostcritical_subset_positive d a N hz))
    (fun hz=>hy (finitePostcritical_subset_positive d b N hz)) hF0 hFull hPartial

/-- The rotated angle may have been selected independently in
the two actual rectangles, but equality of its physical phase
and strict rank interior force SAME ordinal rank. This is the
adapter to actual_paired_forward_raw_partial_one_registry_two_periods. -/
theorem actual_selected_rotated_ranks_match_two_periods
    {d P P':ℕ}{hd:2≤d}{a b a₀ b₀:ℂ}
    {A B A' B' H H':ℝ}{Qa Wa Qb Wb:Set ℂ}
    (Ra:RawRankCensus hd a P a₀ A B H Qa Wa)
    (Rb:RawRankCensus hd b P' b₀ A' B' H' Qb Wb)
    (z:ℤ)(hA:A'=A+z)(hB:B'=B+z)(hBA:B<A+1)
    (hRanks:∀j,Rb.Uall j=Ra.Uall j+z∧Rb.Vall j=Ra.Vall j+z)
    (ka kb:Fin d){α β:ℝ}
    (ha:Ra.Uall ka<α∧α<Ra.Vall ka)(hb:Rb.Uall kb<β∧β<Rb.Vall kb)
    (hPhase:phaseAngle α=phaseAngle β):
    ka=kb∧β=α+z∧α∈Icc A B∧β∈Icc A' B':=by
  obtain ⟨hk,hα⟩:=actual_partial_rank_common_deck Ra Rb hA hB hBA hRanks ha hb hPhase
  exact ⟨hk,hα,⟨(Ra.bounds ka).1.trans ha.1.le,ha.2.le.trans (Ra.bounds ka).2.2⟩,
    ⟨(Rb.bounds kb).1.trans hb.1.le,hb.2.le.trans (Rb.bounds kb).2.2⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
