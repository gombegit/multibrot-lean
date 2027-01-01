/- Source recovery: projected lagged version, fresh kernel check pending.
 The actual selected complete old-strip prefix and original
canonical old leaf have exactly the SAME common physical ring
lift, including the terminal interior point. The equal lower
real mark fixes the integer (not just the phase). -/
module
public import GeneralMultibrot.ActualDLH4CommonRingPrefix
public import GeneralMultibrot.ActualDLH4CommonRingTerminalContact
@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_H4_projected_prefix_pin_common_lift {U K V B Y:Set ℂ}{N:Filter ℂ}
    (A:RingCoordinates U K)(Ao:RingCoordinates V B)
    {rho sigma Q:ℂ→ℂ}{k:ℝ}(Q₀:AF Y N Q k)
    (Es:EndTransport A.P Ao.P rho A.h Ao.h)(Eg:EndTransport Q Ao.P sigma k Ao.h)
    {g ζ:ℝ→ℂ}(gc:Continuous g)(ζc:ContinuousOn ζ (Ioc (0:ℝ) 1))
    (gm:MapsTo g Ipar (S A.h))(ζm:MapsTo ζ (Ioc (0:ℝ) 1) (S k))
    {x u:ℝ}(hg0:g 0=(x:ℂ))(hζ0:Tendsto ζ (𝓝[>] 0) (𝓝[S k] (u:ℂ)))
    (h0:Es.k x=Eg.k u)(hPhys:∀t∈Ipar,rho (A.P (g t))=sigma (Q (ζ t)))
    (hg1:g 1∈S A.h):Es.T (g 1)=Eg.T (ζ 1)∧∀t∈Ipar,Es.T (g t)=Eg.T (ζ t):=by
  let f:=Es.T∘g
  let F:=Eg.T∘ζ
  have fm:MapsTo f Ipar (S Ao.h):=Es.m.comp gm
  have ζm':MapsTo ζ Ipar (S k):=ζm.mono_left Ioo_subset_Ioc_self
  have Fm:MapsTo F Ipar (S Ao.h):=Eg.m.comp ζm'
  have fc:ContinuousOn f Ipar:=Es.d.continuousOn.comp gc.continuousOn gm
  have Fc:ContinuousOn F (Ioc (0:ℝ) 1):=Eg.d.continuousOn.comp ζc ζm
  have hP:∀t∈Ipar,Ao.P (f t)=Ao.P (F t):=by
    intro t ht
    change Ao.P (Es.T (g t))=Ao.P (Eg.T (ζ t))
    rw [Es.c _ (gm ht),Eg.c _ (ζm' ht),hPhys _ ht]
  let t₀:ℝ:=1/2
  have ht₀:t₀∈Ipar:=by norm_num [t₀]
  obtain ⟨n,hn⟩:=Ao.fibers _ (fm ht₀) _ (Fm ht₀) (hP _ ht₀)
  have hAll:∀t∈Ipar,F t=f t+n:=Ao.chart.af.uniq isPreconnected_Ioo (Fc.mono Ioo_subset_Ioc_self)
    (fc.add continuousOn_const) Fm
    (fun t ht=>by change Ao.P (F t)=Ao.P (f t+n);rw [Ao.chart.af.per (fm ht) n,hP _ ht]) ht₀ hn
  have hgL:Tendsto g (𝓝[>] (0:ℝ)) (𝓝[S A.h] (x:ℂ)):=tendsto_nhdsWithin_iff.2
    ⟨hg0 ▸ (gc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
      (show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ipar from Ioo_mem_nhdsGT one_pos).mono fun t ht=>gm ht⟩
  have hfL:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (Es.k x:ℂ)):=(Es.low x).comp hgL
  have hFL:Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (Eg.k u:ℂ)):=(Eg.low u).comp hζ0
  have hEq:Tendsto F (𝓝[>] (0:ℝ)) (𝓝 ((Es.k x:ℂ)+n)):=(hfL.add_const _).congr'
    ((show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ipar from Ioo_mem_nhdsGT one_pos).mono fun t ht=>(hAll _ ht).symm)
  have hn0:n=0:=by
    have he:=tendsto_nhds_unique hFL hEq
    rw [h0] at he
    have he0:(n:ℂ)=0:=add_left_cancel (show (Eg.k u:ℂ)+n=(Eg.k u:ℂ)+0 by simpa using he.symm)
    exact_mod_cast he0
  have hI:∀t∈Ipar,f t=F t:=fun t ht=>by simpa only [hn0,Int.cast_zero,add_zero] using (hAll _ ht).symm
  have hf1:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (f 1)):=by
    have he:ContinuousAt Es.T (g 1):=Es.d.continuousOn.continuousAt ((isOpen_S _).mem_nhds hg1)
    exact ((he.comp gc.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
  have hF1:Tendsto F (𝓝[<] (1:ℝ)) (𝓝 (F 1)):=by
    have h:=Fc.continuousWithinAt (show (1:ℝ)∈Ioc (0:ℝ) 1 by norm_num)
    have hl:𝓝[<] (1:ℝ)≤𝓝[Ioc (0:ℝ) 1] (1:ℝ):=le_inf nhdsWithin_le_nhds (le_principal_iff.2 ((show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ipar from Ioo_mem_nhdsLT one_pos).mono fun t ht=>⟨ht.1,ht.2.le⟩))
    exact h.tendsto.mono_left hl
  exact ⟨tendsto_nhds_unique hf1 (hF1.congr' ((show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ipar from Ioo_mem_nhdsLT one_pos).mono fun t ht=>(hI _ ht).symm)),hI⟩

end GeneralMultibrot.ActualDLRealAttachment
