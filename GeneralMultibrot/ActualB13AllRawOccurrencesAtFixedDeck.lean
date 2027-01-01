/- The SAME FIXED HIGH collar for all horizons. One genuine exterior twist calibrates the selected one-turn
representatives, but the complete raw occurrence family may
have repeated phases and independently unwrapped angles.
Recover every occurrence by actual landing uniqueness and
its OWN exact high turn; the same integer is used on both
model sides. All prescribed finite cap/terminal paths lie in
Extra and are fixed after calibration. -/
module
public import GeneralMultibrot.ActualB13FixedRankPatchControl
public import GeneralMultibrot.ActualB13CommonDeckQCComparison
public import GeneralMultibrot.ActualB13PairedRankCapsFromHighArms
public import GeneralMultibrot.ActualB13ArbitraryUnwrappedRankCaps
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSHomotheticLogLift
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_all_raw_occurrences_after_fixed_common_deck {d M:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (F:ℂ≃ₜℂ){βF:NoWanderingDomains.BeltramiCoeff}(hF:NoWanderingDomains.IsQCAnalytic F βF)
    (hMk:∀j∈Icc (1:ℕ) M,F (criticalOrbit d a j)=criticalOrbit d b j)
    {H:ℝ}(hH:0<H)
    (hHigh:∀t≥H,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    {ι κ:Type*}[Finite κ](i₀:κ)(x y:ι→ℂ)(Ba Bb:ι→ℝ)
    (hPhase:∀i,phaseAngle (Ba i)=phaseAngle (Bb i))
    (hBa:∀i,Ba i∈landingAngles d hd a (x i))(hBb:∀i,Bb i∈landingAngles d hd b (y i))
    (hX:∀i,x i∉positivePostcritical d a)(hY:∀i,y i∉positivePostcritical d b)
    (hy:∀i,y i∈filledJuliaSet d b)
    (rep:κ→ι)(k:κ→ℤ)
    (hOneA:∀u,Ba (rep u)+k u∈Ico (Ba (rep i₀)+k i₀) (Ba (rep i₀)+k i₀+1))
    (hOneB:∀u,Bb (rep u)+k u∈Ico (Bb (rep i₀)+k i₀) (Bb (rep i₀)+k i₀+1))
    (hCover:∀i,∃u:κ,phaseAngle (Ba (rep u))=phaseAngle (Ba i))
    (ka kb:ℤ)
    (hArm:∀i,Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a (x i) H 0 (Ba i+ka))
      (highPhysicalArm hd b (y i) H 0 (Bb i+kb)))
    {Extra Target:Set ℂ}(hTarget:F '' Extra⊆Target)
    {r R:ℝ}(hr:1<r)(hrR:r<R)(hRH:R≤Real.exp H)
    (hTw:∀k:ℤ,∃T:ℂ≃ₜℂ,∃βT:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic T βT∧EqOn T id (filledJuliaSet d b∪Target)∧
      ∃L:ℂ→ℂ,Continuous L∧(∀z,(L z).re=z.re)∧
        (∀z:ℂ,0<z.re→T (globalChi d hd b (exp z))=globalChi d hd b (exp (L z)))∧
        (∀z,‖exp z‖≤r→L z=z-(k:ℂ)*angularDeck)∧
        (∀z,R≤‖exp z‖→L z=z)):

    ∃F':ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic F' β ∧ EqOn F' F Extra∧
      (∀j∈Icc (1:ℕ) M,F' (criticalOrbit d a j)=criticalOrbit d b j)∧
      (∀t≥H,∀θ:ℝ,F' (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))∧
        (∀i,∀U:ℝ,phaseAngle U=phaseAngle (Ba i)→Lnd (finitePostcritical d b M)ᶜ
          (F'∘highPhysicalArm hd a (x i) H 0 U)
          (highPhysicalArm hd b (y i) H 0 U))∧
        ∀i j,∀U V s s':ℝ,phaseAngle U=phaseAngle (Ba i)→phaseAngle V=phaseAngle (Ba j)→
          0<s→0<s'→Lnd (finitePostcritical d b M)ᶜ
          (F'∘directPhysicalRankCap hd a (x i) (x j) U V s)
          (directPhysicalRankCap hd b (y i) (y j) U V s'):=by
  let Bra:κ→ℝ:=fun u=>Ba (rep u)+k u
  let Brb:κ→ℝ:=fun u=>Bb (rep u)+k u
  let X:κ→ℂ:=x∘rep
  let Y:κ→ℂ:=y∘rep
  have hPhaseRep(u:κ):phaseAngle (Bra u)=phaseAngle (Brb u):=by
    dsimp[Bra,Brb]
    rw[phaseAngle_add_int,phaseAngle_add_int,hPhase]
  have hLandA(u:κ)(j:ℤ):Bra u+j∈landingAngles d hd a (X u):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (Ba (rep u)+k u+j))) _ _
    rw[phaseAngle_add_int,phaseAngle_add_int];exact hBa (rep u)
  have hLandB(u:κ)(j:ℤ):Brb u+j∈landingAngles d hd b (Y u):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (Bb (rep u)+k u+j))) _ _
    rw[phaseAngle_add_int,phaseAngle_add_int];exact hBb (rep u)
  have hLandA₀(u:κ):Bra u∈landingAngles d hd a (X u):=by simpa using hLandA u 0
  have hLandB₀(u:κ):Brb u∈landingAngles d hd b (Y u):=by simpa using hLandB u 0
  have hMap:=actual_direct_finite_postcritical_complement_transport F hMk
  have hRepArm(u:κ):Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a (X u) H 0 (Bra u+ka))
      (highPhysicalArm hd b (Y u) H 0 (Brb u+kb)):=by
    have hA':Ba (rep u)+ka∈landingAngles d hd a (X u):=by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (Ba (rep u)+ka))) _ _
      rw[phaseAngle_add_int];exact hBa (rep u)
    have hB':Bb (rep u)+kb∈landingAngles d hd b (Y u):=by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (Bb (rep u)+kb))) _ _
      rw[phaseAngle_add_int];exact hBb (rep u)
    have h:=actual_paired_high_arm_integer_shift hd ha hb hH le_rfl hA' hB' F hMap hHigh (hArm (rep u)) (k u)
    simpa[Bra,Brb,add_right_comm] using h
  obtain ⟨l,hl⟩:=actual_one_turn_shared_deck Bra Brb i₀ hOneA hOneB hPhaseRep
  let shift:ℤ:=kb-ka-l
  have hShift(u:κ):Brb u+kb-(shift:ℝ)=Bra u+ka:=by
    dsimp[shift]
    push_cast
    rw[hl u]
    ring
  obtain ⟨T,βT,hT,hFix,L,hLc,hLr,hLE,hLow,hUp⟩:=hTw shift
  let F':=F.trans T
  obtain ⟨β,hβ⟩:=qc_comp hT hF
  have hβ':NoWanderingDomains.IsQCAnalytic F' β:=hβ
  have hFill:EqOn T id (filledJuliaSet d b):=fun z hz=>hFix (Or.inl hz)
  have hFixMark:∀j∈Icc (1:ℕ) M,T (criticalOrbit d b j)=criticalOrbit d b j:=by
    intro j hj
    exact hFill (actual_positive_postcritical_in_filled hd hb (finitePostcritical_subset_positive d b M ⟨j,hj,rfl⟩))
  have hMapT:=actual_direct_finite_postcritical_complement_transport T hFixMark
  have hMk':∀j∈Icc (1:ℕ) M,F' (criticalOrbit d a j)=criticalOrbit d b j:=by
    intro j hj
    change T (F (criticalOrbit d a j))=criticalOrbit d b j
    rw[hMk j hj,hFixMark j hj]
  have hEq:EqOn F' F Extra:=fun z hz=>hFix (Or.inr (hTarget (mem_image_of_mem F hz)))
  have hHi:∀t≥H,∀θ:ℝ,F' (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ):=by
    intro t ht θ
    let z:ℂ:=(t:ℂ)+(2*Real.pi*θ:ℝ)*I
    have hz:0<z.re:=by simpa[z,add_re,mul_re] using hH.trans_le ht
    have hNorm:R≤‖exp z‖:=by
      rw[norm_exp,show z.re=t by simp[z,add_re,mul_re]]
      exact hRH.trans (Real.exp_le_exp.mpr ht)
    have hZb:directPhysicalStrip hd b (t,θ)=globalChi d hd b (exp z):=by
      dsimp[directPhysicalStrip,rayPt,phaseAngle,z]
      rw[exp_add,←ofReal_exp]
    change T (F (directPhysicalStrip hd a (t,θ)))=_
    rw[hHigh t ht θ,hZb,hLE z hz,hUp z hNorm]
  have hArm'(u:κ):Lnd (finitePostcritical d b M)ᶜ
      (F'∘highPhysicalArm hd a (X u) H 0 (Bra u+ka))
      (highPhysicalArm hd b (Y u) H 0 (Bra u+ka)):=by
    have Ht:=actual_physical_twist_high_arm_class (A₀ := 0) hd hb (hy (rep u)) T hFill hr shift hLc hLr hLE hLow
      hUp hH hRH (hLandB u kb)
    rw[hShift u] at Ht
    exact ((hRepArm u).comp T.continuous hMapT).trans
      (Ht.mono (compl_subset_compl.2 (finitePostcritical_subset_positive d b M)))
  have hMap':=actual_direct_finite_postcritical_complement_transport F' hMk'
  have hRaw(i:ι)(U:ℝ)(hU:phaseAngle U=phaseAngle (Ba i)):
      Lnd (finitePostcritical d b M)ᶜ
        (F'∘highPhysicalArm hd a (x i) H 0 U)
        (highPhysicalArm hd b (y i) H 0 U):=by
    obtain ⟨u,hu⟩:=hCover i
    have hxEq:X u=x i:=tendsto_nhds_unique (hu ▸ hBa (rep u)) (hBa i)
    have hyEq:Y u=y i:=by
      have he:phaseAngle (Bb (rep u))=phaseAngle (Bb i):=by rw[←hPhase,←hPhase,hu]
      exact tendsto_nhds_unique (he ▸ hBb (rep u)) (hBb i)
    have hPh:phaseAngle U=phaseAngle (Bra u+ka):=by
      dsimp[Bra]
      rw[phaseAngle_add_int,phaseAngle_add_int,hu,hU]
    obtain ⟨l,hl⟩:=phaseAngle_eq_iff.1 hPh
    have hB':Bra u+ka∈landingAngles d hd b (Y u):=by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (Bra u+ka))) _ _
      rw[phaseAngle_add_int,hPhaseRep];exact hLandB₀ u
    have h:=actual_paired_high_arm_integer_shift hd ha hb hH le_rfl (hLandA u ka) hB' F' hMap' hHi (hArm' u) l
    simpa[hxEq,hyEq,←hl] using h
  refine ⟨F',β,hβ',hEq,hMk',hHi,hRaw,?_⟩
  intro i j U V s s' hU hV hs hs'
  have hUax:U∈landingAngles d hd a (x i):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle U)) _ _
    rw[hU];exact hBa i
  have hVax:V∈landingAngles d hd a (x j):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle V)) _ _
    rw[hV];exact hBa j
  have hUby:U∈landingAngles d hd b (y i):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle U)) _ _
    rw[hU,hPhase];exact hBb i
  have hVby:V∈landingAngles d hd b (y j):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle V)) _ _
    rw[hV,hPhase];exact hBb j
  exact actual_paired_rank_caps_from_high_arms hd ha hb hH
    hUax hVax hUby hVby (hX i) (hX j) (hY i) (hY j) F' hMap' (hRaw i U hU) (hRaw j V hV) hs hs'

end GeneralMultibrot.ActualNormalizedFilledEnd
