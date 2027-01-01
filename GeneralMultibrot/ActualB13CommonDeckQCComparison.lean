/- Calibrate the common real deck of the same true normalized
QC comparison. The two one-turn arrays must be genuinely
matched by their physical phase dictionary; their unique
common integer is then corrected by a genuine QC exterior
twist, fixing all finite marked and terminal paths. The
result transports every absolute high arm with the SAME
real lower angle and all literal rank caps. -/
module
public import GeneralMultibrot.ActualB13ChoosePhysicalDeckTwist
public import GeneralMultibrot.ActualB13PhysicalTwistArmClass
public import GeneralMultibrot.ActualB13HighArmBaseChange
public import GeneralMultibrot.ActualB13OneTurnDeckSynchronization
public import GeneralMultibrot.ActualB13NormalizedCapHeights
public import GeneralMultibrot.ActualB13CapCommonDeck
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.AnnularCollarCover
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3100000
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_common_deck_QC_comparison {d M:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (F:ℂ≃ₜℂ){βF:NoWanderingDomains.BeltramiCoeff}(hF:NoWanderingDomains.IsQCAnalytic F βF)
    (hMk:∀k∈Icc (1:ℕ) M,F (criticalOrbit d a k)=criticalOrbit d b k)
    {R H:ℝ}(hR:0<R)(hRH:R≤H)
    (hHigh:∀t≥R,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    {ι:Type*}[Finite ι](i₀:ι)(x y:ι→ℂ)(Ba Bb:ι→ℝ)
    (hOneA:∀i,Ba i∈Ico (Ba i₀) (Ba i₀+1))
    (hOneB:∀i,Bb i∈Ico (Bb i₀) (Bb i₀+1))
    (hPhase:∀i,phaseAngle (Ba i)=phaseAngle (Bb i))
    (hBa:∀i,Ba i∈landingAngles d hd a (x i))(hBb:∀i,Bb i∈landingAngles d hd b (y i))
    (hX:∀i,x i∉positivePostcritical d a)(hY:∀i,y i∉positivePostcritical d b)
    (hy:∀i,y i∈filledJuliaSet d b)
    (ka kb:ℤ)
    (hArm:∀i,Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a (x i) H 0 (Ba i+ka))
      (highPhysicalArm hd b (y i) H 0 (Bb i+kb)))
    (hCap:∀i j,Lnd (finitePostcritical d b M)ᶜ
      (F∘directPhysicalRankCap hd a (x i) (x j) (Ba i+ka) (Ba j+ka) 1)
      (directPhysicalRankCap hd b (y i) (y j) (Bb i+kb) (Bb j+kb) 1))
    {Extra:Set ℂ}(hExtra:IsCompact Extra):
    ∃F':ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic F' β ∧ EqOn F' F Extra∧
      (∀j∈Icc (1:ℕ) M,F' (criticalOrbit d a j)=criticalOrbit d b j)∧
      ∃R' H':ℝ,0<R'∧R'≤H' ∧
        (∀t≥R',∀θ:ℝ,F' (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))∧
        (∀i,Lnd (finitePostcritical d b M)ᶜ
          (F'∘highPhysicalArm hd a (x i) H' 0 (Ba i+ka))
          (highPhysicalArm hd b (y i) H' 0 (Ba i+ka)))∧
        ∀i j,∀s s':ℝ,0<s→0<s'→Lnd (finitePostcritical d b M)ᶜ
          (F'∘directPhysicalRankCap hd a (x i) (x j) (Ba i+ka) (Ba j+ka) s)
          (directPhysicalRankCap hd b (y i) (y j) (Ba i+ka) (Ba j+ka) s'):=by
  classical
  obtain ⟨l,hl⟩:=actual_one_turn_shared_deck Ba Bb i₀ hOneA hOneB hPhase
  let k:ℤ:=kb-ka-l
  have hk(i:ι):Bb i+kb-(k:ℤ)=Ba i+ka:=by dsimp[k];push_cast;rw[hl i];ring
  let E:=F '' Extra∪⋃i:ι,⋃j:ι,directPhysicalRankCap hd b (y i) (y j) (Bb i+kb) (Bb j+kb) 1 '' I₁
  have hAa(i:ι):Ba i+ka∈landingAngles d hd a (x i):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (Ba i+ka))) _ _
    rw[phaseAngle_add_int]
    exact hBa i
  have hAb(i:ι):Bb i+kb∈landingAngles d hd b (y i):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (Bb i+kb))) _ _
    rw[phaseAngle_add_int]
    exact hBb i
  have hAb'(i:ι):Ba i+ka∈landingAngles d hd b (y i):=by
    rw[←hk i]
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (Bb i+kb-(k:ℤ)))) _ _
    rw[show Bb i+kb-(k:ℤ)=Bb i+kb+(-k:ℤ) by push_cast;ring,phaseAngle_add_int]
    exact hAb i
  have hEc:IsCompact E:=(hExtra.image F.continuous).union (isCompact_iUnion fun i=>isCompact_iUnion fun j=>
    isCompact_Icc.image_of_continuousOn
      ((actual_direct_rank_cap_height_class hd hb (hAb i) (hAb j) one_pos one_pos
        (actual_positive_postcritical_in_filled hd hb) (hY i) (hY j)).left_path.1))
  obtain ⟨T,βT,hT,hFix,r,Rt,hr,hrRt,L,hLc,hLr,hLE,hLow,hHigh'⟩:=
    actual_choose_physical_deck_twist hd hb hEc k
  let F':=F.trans T
  obtain ⟨β',hβ'⟩:=qc_comp hT hF
  have hF' :NoWanderingDomains.IsQCAnalytic F' β':=hβ'
  have hFixFill:EqOn T id (filledJuliaSet d b):=fun z hz=>hFix (Or.inl hz)
  have hMkt:∀j∈Icc (1:ℕ) M,T (criticalOrbit d b j)=criticalOrbit d b j:=by
    intro j hj
    exact hFixFill (actual_positive_postcritical_in_filled hd hb (finitePostcritical_subset_positive d b M ⟨j,hj,rfl⟩))
  have hMapT:=actual_direct_finite_postcritical_complement_transport T hMkt
  have hMapF:=actual_direct_finite_postcritical_complement_transport F hMk
  have hMk':∀j∈Icc (1:ℕ) M,F' (criticalOrbit d a j)=criticalOrbit d b j:=by
    intro j hj
    change T (F (criticalOrbit d a j))=_
    rw[hMk j hj,hMkt j hj]
  have hMap':=actual_direct_finite_postcritical_complement_transport F' hMk'
  have hFix':EqOn F' F Extra:=fun z hz=>hFix (Or.inr (Or.inl (mem_image_of_mem _ hz)))
  let R':ℝ:=max R (Real.log Rt)
  let H':ℝ:=max H R'
  have hR':0<R':=hR.trans_le (le_max_left _ _)
  have hRH':R'≤H':=le_max_right _ _
  have hH':0<H':=hR'.trans_le hRH'
  have hRt:0<Rt:=((zero_lt_one.trans hr).trans hrRt)
  have hRtH:Rt≤Real.exp H':=(Real.log_le_iff_le_exp hRt).1 ((le_max_right _ _).trans hRH')
  have hHigh'':∀t≥R',∀θ:ℝ,F' (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ):=by
    intro t ht θ
    have ht0:0<t:=hR'.trans_le ht
    have htR:R≤t:=(le_max_left _ _).trans ht
    let z:ℂ:=(t:ℂ)+(2*Real.pi*θ:ℝ)*I
    have hZ:0<z.re:=by simpa[z,add_re,mul_re] using ht0
    have hE:Rt≤‖exp z‖:=by
      rw[norm_exp]
      apply (Real.log_le_iff_le_exp hRt).1
      simpa[z,add_re,mul_re] using (le_max_right R (Real.log Rt)).trans ht
    have hZb:directPhysicalStrip hd b (t,θ)=globalChi d hd b (exp z):=by
      dsimp[directPhysicalStrip,rayPt,phaseAngle,z]
      rw[exp_add,←ofReal_exp]
    change T (F (directPhysicalStrip hd a (t,θ)))=_
    rw[hHigh t htR θ,hZb,hLE _ hZ,hHigh' _ hE]
  refine ⟨F',β',hF',hFix',hMk',R',H',hR',hRH',hHigh'',?_,?_⟩
  · intro i
    have Ha:=actual_paired_high_arm_base_change hd ha hb (A₀':=0) hR hRH
      ((le_max_left _ _).trans hRH') (hAa i) (hAb i) F hMapF hHigh (hArm i)
    have Ht:=actual_physical_twist_high_arm_class (A₀ := 0) hd hb (hy i) T hFixFill hr k hLc hLr hLE hLow
      hHigh' hH' hRtH (hAb i)
    rw[hk i] at Ht
    exact (Ha.comp T.continuous hMapT).trans
      (Ht.mono (compl_subset_compl.2 (finitePostcritical_subset_positive d b M)))
  · intro i j s s' hs hs'
    have Hc:=(hCap i j).comp T.continuous hMapT
    have he:EqOn (T∘directPhysicalRankCap hd b (y i) (y j) (Bb i+kb) (Bb j+kb) 1)
        (directPhysicalRankCap hd b (y i) (y j) (Ba i+ka) (Ba j+ka) 1) I₁:=by
      intro t ht
      change T (directPhysicalRankCap hd b (y i) (y j) (Bb i+kb) (Bb j+kb) 1 t)=_
      rw[hFix (Or.inr (Or.inr (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨j,t,ht,rfl⟩⟩)))]
      change directPhysicalRankCap hd b (y i) (y j) (Bb i+kb) (Bb j+kb) 1 t=_
      have H1:Bb i+kb=(Ba i+ka)+(k:ℤ):=by linarith[hk i]
      have H2:Bb j+kb=(Ba j+ka)+(k:ℤ):=by linarith[hk j]
      rw[H1,H2,actual_direct_cap_common_deck]
    have Hc':Lnd (finitePostcritical d b M)ᶜ (F'∘directPhysicalRankCap hd a (x i) (x j) (Ba i+ka) (Ba j+ka) 1)
      (directPhysicalRankCap hd b (y i) (y j) (Ba i+ka) (Ba j+ka) 1):=Hc.congr (fun _ _=>rfl) he
    exact actual_normalized_paired_cap_heights hd ha hb hs hs' (hAa i) (hAa j) (hAb' i) (hAb' j)
      (hX i) (hX j) (hY i) (hY j) F' F'.continuous hMap' Hc'

end GeneralMultibrot.ActualNormalizedFilledEnd
