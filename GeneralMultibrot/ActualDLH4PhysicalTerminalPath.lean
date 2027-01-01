/- The completed earlier H4 contact supplies a true short
access in the ORIGINAL selected physical small collar. Only a
local piece inside the embedded cap is used, so the physical
projection need not be globally injective on the sewn source.
The actual real ideal mark is preserved after positive scaling. -/
module
public import GeneralMultibrot.ActualDLH4PhysicalMarkerReturnPhase
public import GeneralMultibrot.CanonicalActualFanPrefixExtraction
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_physical_terminal_path {Y K X E B:Set ℂ}
    (A₀:FilledEnd Y K)(hX:IsOpen X)(hE:IsCompact E)(hEX:E⊆X)(hXV:X⊆A₀.V)
    (A:RingCoordinates A₀.D B)(D:RingCoordinates A₀.D (A₀.H ''E))
    (RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    {J:ℂ→ℂ}(Jm:MapsTo J (S D.h) (S A.h))(Je:∀z∈S D.h,A.P (J z)=D.P z)
    {g ξ:ℝ→ℂ}(gc:ContinuousOn g (Icc 0 1))
    (hg:∀t∈Ipar,ξ t∈S D.h∧g t=J (ξ t))
    {η:ℝ}(hη:Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)))
    {v:ℂ}(hv:v∈E)(hg0:g 0∈S A.h)(hV:A.P (g 0)=A₀.H v):
    ∃w:ℂ,∃Γ:Path v w,
      (∀t∈Ioo (0:I) 1,Γ t∈X\E)∧
      Tendsto (D.theta∘A₀.H∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase η)):=by
  let P:=A.P∘g
  have hgF:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (g 0)):=by
    have he:𝓝[>] (0:ℝ)≤𝓝[Icc (0:ℝ) 1] 0:=le_inf nhdsWithin_le_nhds
      (le_principal_iff.2 ((show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ipar from Ioo_mem_nhdsGT one_pos).mono fun t ht=>⟨ht.1.le,ht.2.le⟩))
    exact (gc.continuousWithinAt (show (0:ℝ)∈Icc 0 1 by norm_num)).tendsto.mono_left he
  have hPL:Tendsto P (𝓝[>] (0:ℝ)) (𝓝 (A₀.H v)):=hV ▸
    (A.chart.af.diff.continuousOn.continuousAt ((isOpen_S _).mem_nhds hg0)).tendsto.comp hgF
  have hOX:IsOpen (A₀.H ''X):=A₀.H.isOpenMap X hX
  obtain ⟨ε,hε,hεm⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 (hPL.eventually (hOX.mem_nhds (mem_image_of_mem _ (hEX hv))))
  have hεpos:0<ε:=hε
  let δ:=min (1/2:ℝ) (ε/2)
  have hδ:0<δ:=lt_min (by norm_num) (by positivity)
  have hδ1:δ<1:=(min_le_left _ _).trans_lt (by norm_num)
  have hδε:δ<ε:=(min_le_right _ _).trans_lt (by linarith)
  let r:I→ℝ:=fun t=>δ*(t:ℝ)
  have rc:Continuous r:=continuous_const.mul continuous_subtype_val
  have hr:MapsTo r univ (Icc (0:ℝ) 1):=fun t _=>⟨mul_nonneg hδ.le t.2.1,(mul_le_mul_of_nonneg_left t.2.2 hδ.le).trans (by simpa using hδ1.le)⟩
  have hrPos:∀t:I,0<t → r t∈Ipar:=fun t ht=>⟨mul_pos hδ (show 0 < (t:ℝ) from ht),(mul_le_mul_of_nonneg_left t.2.2 hδ.le).trans_lt (by simpa using hδ1)⟩
  have hgm:∀t:I,g (r t)∈S A.h:=by
    intro t
    by_cases ht:t=0
    · simpa [ht,r] using hg0
    · have ht':0<t:=lt_of_le_of_ne (by norm_num) (Ne.symm ht)
      rw [(hg _ (hrPos t ht')).2]
      exact Jm (hg _ (hrPos t ht')).1
  have hPX:∀t:I,P (r t)∈A₀.H ''X:=by
    intro t
    by_cases ht:t=0
    · simpa [ht,r,P,hV] using mem_image_of_mem A₀.H (hEX hv)
    · have ht':0<t:=lt_of_le_of_ne (by norm_num) (Ne.symm ht)
      exact hεm ⟨(hrPos t ht').1,(mul_le_mul_of_nonneg_left t.2.2 hδ.le).trans_lt (by simpa using hδε)⟩
  have hPD:∀t:I,P (r t)∈A₀.D:=fun t=>A₀.HV (image_mono hXV (hPX t))
  have hCont:Continuous (fun t:I=>P (r t)):=A.chart.af.diff.continuousOn.comp_continuous
    (gc.comp_continuous rc (fun t=>hr (mem_univ t))) hgm
  let w:=A₀.Q (P (r 1))
  let Γ:Path v w:=
    {toFun:=fun t=>A₀.Q (P (r t))
     continuous_toFun:=A₀.Qdiff.continuousOn.comp_continuous hCont hPD
     source':=by
       change A₀.Q (A.P (g (δ*0)))=v
       rw [mul_zero,hV]
       exact A₀.QH (hXV (hEX hv))
     target':=rfl}
  have hH:∀t:I,A₀.H (Γ t)=P (r t):=by
    intro t
    obtain ⟨z,hz,he⟩:=hPX t
    change A₀.H (A₀.Q (P (r t)))=P (r t)
    rw [←he,show A₀.Q (A₀.H z)=z from A₀.QH (hXV hz)]
  have hΓX:∀t:I,Γ t∈X:=by
    intro t
    obtain ⟨z,hz,he⟩:=hPX t
    change A₀.Q (P (r t))∈X
    rw [←he,show A₀.Q (A₀.H z)=z from A₀.QH (hXV hz)]
    exact hz
  have hΓP:∀t:I,0<t → A₀.H (Γ t)=D.P (ξ (r t)):=by
    intro t ht
    rw [hH]
    change A.P (g (r t))=D.P (ξ (r t))
    rw [(hg _ (hrPos t ht)).2,Je _ (hg _ (hrPos t ht)).1]
  have hΓ:∀t∈Ioo (0:I) 1,Γ t∈X\E:=by
    intro t ht
    refine ⟨hΓX t,?_⟩
    intro he
    exact (D.chart.af.maps ((hg _ (hrPos t ht.1)).1)).2 (hΓP t ht.1 ▸ mem_image_of_mem A₀.H he)
  have hsc:Tendsto (fun t:ℝ=>δ*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=actual_positive_scale_lower_nhds hδ
  have hξL:Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝[S D.h] (η:ℂ)):=tendsto_nhdsWithin_iff.2
    ⟨hη,(show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ipar from Ioo_mem_nhdsGT one_pos).mono fun t ht=>(hg t ht).1⟩
  have hOrd:=((actual_reflected_general_phase RD η).comp hξL).comp hsc
  refine ⟨w,Γ,hΓ,hOrd.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  change D.theta (D.P (ξ (δ*t)))=D.theta (A₀.H (Γ.extend t))
  rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,hΓP ⟨t,ht.1.le,ht.2.le⟩ ht.1]

end GeneralMultibrot.ActualDLRealAttachment
