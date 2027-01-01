/- Actual scaled cap approaches and same-ray sheet seed, preserving
physical positive heights and local filled cap coordinates. The
selected cover need not globally inject into the physical plane.
Reconstructed unverified source. -/
module
public import GeneralMultibrot.ActualB13AuxiliaryScaledCapTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_scaled_cap_endpoint_approaches {d:ℕ}(hd:2≤d){c:ℂ}
    {s A B:ℝ}(hs:0 < s){F:ℂ→ℂ}{g:ℝ→ℂ}
    (hgc:ContinuousOn g (Icc 0 1))(hgm:MapsTo g (Icc 0 1) 𝔻)
    (hP:∀t∈Ioo (0:ℝ) 1,F (g t)=physicalStrip hd c (s*actualRayLoopPotential t,actualRayLoopAngle A B t)):
    let u:=fun t:ℝ=>g (t/s)
    let v:=fun t:ℝ=>g (1-t/s)
    ContinuousOn u (Ioo 0 s)∧MapsTo u (Ioo 0 s) 𝔻∧
    Tendsto u (𝓝[>]0) (𝓝 (g 0))∧
    (∀ᶠ t in 𝓝[>]0,u t∈𝔻∧F (u t)=physicalStrip hd c (t,A))∧
    ContinuousOn v (Ioo 0 s)∧MapsTo v (Ioo 0 s) 𝔻∧
    Tendsto v (𝓝[>]0) (𝓝 (g 1))∧
    (∀ᶠ t in 𝓝[>]0,v t∈𝔻∧F (v t)=physicalStrip hd c (t,B)):=by
  intro u v
  let f:=fun t:ℝ=>t/s
  let k:=fun t:ℝ=>1-t/s
  have hf:Continuous f:=continuous_id.div_const _
  have hk:Continuous k:=continuous_const.sub (continuous_id.div_const _)
  have hfm:MapsTo f (Ioo 0 s) (Ioo 0 1):=fun t ht=>⟨div_pos ht.1 hs,(div_lt_one hs).2 ht.2⟩
  have hkm:MapsTo k (Ioo 0 s) (Ioo 0 1):=fun t ht=>⟨sub_pos.2 (hfm ht).2,sub_lt_self _ (hfm ht).1⟩
  have hfL:Tendsto f (𝓝[>]0) (𝓝[Icc (0:ℝ) 1] 0):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa[f] using (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · exact Filter.eventually_of_mem (Ioo_mem_nhdsGT hs) fun t ht=>Ioo_subset_Icc_self (hfm ht)
  have hkL:Tendsto k (𝓝[>]0) (𝓝[Icc (0:ℝ) 1] 1):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa[k] using (hk.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · exact Filter.eventually_of_mem (Ioo_mem_nhdsGT hs) fun t ht=>Ioo_subset_Icc_self (hkm ht)
  have huL:Tendsto u (𝓝[>]0) (𝓝 (g 0)):=(hgc 0 ⟨le_rfl,zero_le_one⟩).tendsto.comp hfL
  have hvL:Tendsto v (𝓝[>]0) (𝓝 (g 1)):=(hgc 1 ⟨zero_le_one,le_rfl⟩).tendsto.comp hkL
  refine ⟨hgc.comp hf.continuousOn (hfm.mono_right Ioo_subset_Icc_self),hgm.comp (hfm.mono_right Ioo_subset_Icc_self),
    huL,?_,hgc.comp hk.continuousOn (hkm.mono_right Ioo_subset_Icc_self),hgm.comp (hkm.mono_right Ioo_subset_Icc_self),
    hvL,?_⟩
  · filter_upwards[Ioo_mem_nhdsGT (show 0 < s/3 by positivity)] with t ht
    have ht':t∈Ioo 0 s:=⟨ht.1,by linarith[ht.2]⟩
    have hB:f t≤1/3:=(div_le_iff₀ hs).2 (by linarith[ht.2])
    refine ⟨hgm (Ioo_subset_Icc_self (hfm ht')),?_⟩
    change F (g (f t))=physicalStrip hd c (t,A)
    rw[hP _ (hfm ht'),(actualRayLoop_beg A B hB).1,(actualRayLoop_beg A B hB).2]
    congr 1
    exact Prod.ext (by dsimp[f];field_simp[hs.ne']) rfl
  · filter_upwards[Ioo_mem_nhdsGT (show 0 < s/3 by positivity)] with t ht
    have ht':t∈Ioo 0 s:=⟨ht.1,by linarith[ht.2]⟩
    have hT:t/s≤1/3:=(div_le_iff₀ hs).2 (by linarith[ht.2])
    have hB:2/3≤k t:=by dsimp[k];linarith
    refine ⟨hgm (Ioo_subset_Icc_self (hkm ht')),?_⟩
    change F (g (k t))=physicalStrip hd c (t,B)
    rw[hP _ (hkm ht'),(actualRayLoop_end A B hB).1,(actualRayLoop_end A B hB).2]
    congr 1
    exact Prod.ext (by dsimp[k];field_simp[hs.ne'];ring) rfl

theorem actual_relative_same_ray_seed {d:ℕ}(hd:2≤d){c x:ℂ}(hc:c∈multibrotSet d)
    {Y K Z:Set ℂ}(A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (hx:x∈K){p l:ℂ→ℂ}(hp:Univ Z p)(hZD:Z⊆𝔻)
    (Q:RingCoordinates 𝔻 (D.ψ '' A.C))
    {a:ℝ}(ha:a∈landingAngles d hd c x)
    {v:ℂ}(hv:v∈𝔻)(hpv:p v=D.ψ (A.H x))
    (L:RelativeOuterAccessLift p Q.P Q.h (D.ψ∘A.H∘landedPhysicalRay hd c x a) v l)
    {g:ℝ→ℂ}(hg:Tendsto g (𝓝[>]0) (𝓝 v))
    (hPhys:∀ᶠ t in 𝓝[>]0,g t∈𝔻∧A.Q (D.φ (p (g t)))=physicalStrip hd c (t,a)):
    ∀ᶠ t in 𝓝[>]0,g t∈l '' S Q.h:=by
  obtain ⟨ε,hε,γ,hγc,hγP,hγL⟩:=L.arc
  obtain ⟨U,hU,hUv,hPi⟩:=hp.inj_near (mem_ball_zero_iff.1 hv)
  have hNorm:=actual_auxiliary_filled_ray_lift_near hd hc A D hx hp hZD hv hpv ha hg hPhys
  filter_upwards[Ioo_mem_nhdsGT hε,hγL.eventually (hU.mem_nhds hUv),hg.eventually (hU.mem_nhds hUv),hNorm]
    with t ht hγU hgU hNorm
  have he:p (l (γ t))=p (g t):=by
    rw[L.proj _ (hγP t ht).1,(hγP t ht).2,hNorm]
    simp[landedPhysicalRay,ne_of_gt ht.1]
  exact ⟨γ t,(hγP t ht).1,hPi hγU hgU he⟩

theorem actual_relative_true_ray_of_component {d:ℕ}(hd:2≤d){c x:ℂ}(hc:c∈multibrotSet d)
    {Y K Z:Set ℂ}(A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (hx:x∈K){p l:ℂ→ℂ}(hp:Univ Z p)(hZD:Z⊆𝔻)
    (Q:RingCoordinates 𝔻 (D.ψ '' A.C))(hQZ:𝔻\D.ψ '' A.C⊆Z)
    (hQo:IsOpen (𝔻\D.ψ '' A.C))
    (hl:DifferentiableOn ℂ l (S Q.h))(hlm:MapsTo l (S Q.h) 𝔻)
    (hlp:∀z∈S Q.h,p (l z)=Q.P z)
    {a:ℝ}(ha:a∈landingAngles d hd c x)
    {v:ℂ}(hv:v∈𝔻)(hpv:p v=D.ψ (A.H x))
    {g:ℝ→ℂ}{ε:ℝ}(hε:0 < ε)(hgc:ContinuousOn g (Ioo 0 ε))
    (hgm:MapsTo g (Ioo 0 ε) 𝔻)(hg:Tendsto g (𝓝[>]0) (𝓝 v))
    (hPhys:∀ᶠ t in 𝓝[>]0,g t∈𝔻∧A.Q (D.φ (p (g t)))=physicalStrip hd c (t,a))
    (hImage:∀ᶠ t in 𝓝[>]0,g t∈l '' S Q.h):
    RelativeOuterAccessLift p Q.P Q.h (D.ψ∘A.H∘landedPhysicalRay hd c x a) v l:=by
  have hNorm:=actual_auxiliary_filled_ray_lift_near hd hc A D hx hp hZD hv hpv ha hg hPhys
  obtain ⟨r,hr,hR⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 (hNorm.and (hImage.and (Ioo_mem_nhdsGT hε)))
  let κ:=D.ψ∘A.H∘landedPhysicalRay hd c x a
  have hRel:∀t∈Ioo 0 r,p (g t)=κ t:=by
    intro t ht
    simpa[κ,landedPhysicalRay,ne_of_gt ht.1] using (hR ht).1
  have hκ:MapsTo κ (Ioo 0 r) (𝔻\D.ψ '' A.C):=by
    intro t ht
    obtain ⟨w,hw,he⟩:g t∈l '' S Q.h:=(hR ht).2.1
    rw[←hRel t ht,←he,hlp _ hw]
    exact Q.chart.af.maps hw
  have ht:r/2∈Ioo 0 r:=⟨half_pos hr,half_lt_self hr⟩
  exact actual_relative_access_from_image hp Q hQZ hl hlm hlp hQo hr
    (hgc.mono fun t ht=>(hR ht).2.2) (hgm.mono_left fun t ht=>(hR ht).2.2) hRel hκ hg ht (hR ht).2.1

end GeneralMultibrot.ActualNormalizedFilledEnd
