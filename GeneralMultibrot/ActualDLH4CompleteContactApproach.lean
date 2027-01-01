/- Turn the true local new ordinary approach into a compact
completed old-strip contact path, retaining the exact ideal new
mark and the actual old interior contact. A half reparametrization
keeps the opposite endpoint strictly inside the genuine new strip;
no physical boundary continuity is used. -/
module
public import GeneralMultibrot.ActualDLH4CommonRingTerminalContact
public import GeneralMultibrot.TauCeti.Topology.Order.ExtendIoo
public import GeneralMultibrot.CanonicalActualFanPrefixExtraction
@[expose] public section
open Set Function Filter Topology Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1100000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_complete_contact_approach {h:ℝ}{J:ℂ→ℂ}{η:ℝ}{w:ℂ}
    {γ:ℝ→ℂ}(γc:ContinuousOn γ Ipar)(γm:MapsTo γ Ipar (S h))
    (Jc:ContinuousOn J (S h))
    (hγ:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)))
    (hJγ:Tendsto (J∘γ) (𝓝[>] (0:ℝ)) (𝓝 w)):
    ∃g γ':ℝ→ℂ,ContinuousOn g (Icc (0:ℝ) 1)∧g 0=w∧
      (∀t∈Ipar,γ' t∈S h∧g t=J (γ' t))∧Tendsto γ' (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)):=by
  let r:ℝ→ℝ:=fun t=>t/2
  have rc:Continuous r:=continuous_id.div_const _
  have rm:MapsTo r Ipar Ipar:=fun t ht=>⟨by dsimp [r];linarith [ht.1],by dsimp [r];linarith [ht.2]⟩
  have r0:Tendsto r (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply (actual_positive_scale_lower_nhds (show (0:ℝ)<1/2 by norm_num)).congr
    intro t;dsimp [r];ring
  let γ':ℝ→ℂ:=γ∘r
  let F:ℝ→ℂ:=J∘γ'
  have Fc:ContinuousOn F Ipar:=Jc.comp (γc.comp rc.continuousOn rm) (γm.comp rm)
  have F0:Tendsto F (𝓝[>] (0:ℝ)) (𝓝 w):=hJγ.comp r0
  have r1:Tendsto r (𝓝[<] (1:ℝ)) (𝓝 (1/2:ℝ)):=by
    have h:Tendsto r (𝓝[<] (1:ℝ)) (𝓝 (r 1)):=rc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [r] using h
  have hHalf:(1/2:ℝ)∈Ipar:=by norm_num
  have F1:Tendsto F (𝓝[<] (1:ℝ)) (𝓝 (F 1)):=by
    have hg:ContinuousAt γ (1/2:ℝ):=γc.continuousAt (isOpen_Ioo.mem_nhds hHalf)
    have hj:ContinuousAt J (γ (1/2)):=Jc.continuousAt ((isOpen_S _).mem_nhds (γm hHalf))
    exact (hj.tendsto.comp (hg.tendsto.comp r1))
  let g:=TauCeti.extendIoo (0:ℝ) 1 w (F 1) F
  refine ⟨g,γ',TauCeti.continuousOn_Icc_extendIoo Fc F0 F1,TauCeti.extendIoo_apply_of_le_left le_rfl,?_,hγ.comp r0⟩
  intro t ht
  exact ⟨γm (rm ht),TauCeti.extendIoo_apply_of_mem_Ioo ht⟩

end GeneralMultibrot.ActualDLRealAttachment
