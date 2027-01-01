/- A literal actual good leaf's essential middle begins on the
selected inflated compact bush. Its sufficiently short initial
piece belongs to the actual physical cap neighborhood; applying
the genuine embedded cap H gives the needed sewn access, with
literal original parameters and QH=id. No global continuation
of the middle or global injectivity of Q is required. -/
module
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.CanonicalActualFanPrefixExtraction
@[expose] public section
open Set Function Topology Filter Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualFilledEndData
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1300000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_H4_embedded_terminal_access {Y K T:Set ℂ}(A:FilledEnd Y K)(hTK:T⊆K)
    {g ζ:ℝ→ℂ}(gc:ContinuousOn g Ipar){s t:ℝ}(hs:s∈Ipar)(hst:s<t)(ht:t≤1)
    (hp:g s∈T)(hOff:∀r∈Ipar,g (s+r*(t-s))∉T)
    {P:ℂ→ℂ}(hMid:∀r∈Ipar,P (ζ r)=g (s+r*(t-s))):
    ∃r₀∈Ioo (0:ℝ) 1,∃q:ℂ,∃Γ:Path (A.H (g s)) q,
      (∀u∈Ioo (0:I) 1,Γ u∈A.D\(A.H ''T))∧
      (∀u∈Ipar,A.Q (Γ.extend u)=P (ζ (r₀*u)))∧
      MapsTo (fun u:ℝ=>r₀*u) Ipar Ipar∧
      Tendsto (fun u:ℝ=>r₀*u) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
  have hAt:ContinuousAt g s:=gc.continuousAt (isOpen_Ioo.mem_nhds hs)
  have hV:A.V∈𝓝 (g s):=A.Vjordan.isOpen.mem_nhds (A.KV (hTK hp))
  have hN:g⁻¹'A.V∈𝓝 s:=hAt.preimage_mem_nhds hV
  obtain ⟨ε,hε,hεm⟩:=Metric.mem_nhds_iff.1 hN
  let r₀:=min (1/2) (ε/(2*(t-s)))
  have hst':0<t-s:=sub_pos.mpr hst
  have hr:0<r₀:=lt_min (by norm_num) (div_pos hε (by positivity))
  have hr1:r₀<1:=(min_le_left _ _).trans_lt (by norm_num)
  have hrε:r₀*(t-s)<ε:=by
    have he:r₀≤ε/(2*(t-s)):=min_le_right _ _
    have h':r₀*(2*(t-s))≤ε:=(le_div_iff₀ (by positivity:0<2*(t-s))).1 he
    nlinarith
  let b:I→ℝ:=fun u=>s+r₀*(u:ℝ)*(t-s)
  have bc:Continuous b:=by dsimp [b];fun_prop
  have bm:MapsTo b univ Ipar:=by
    intro u _
    have hNon:0≤r₀*(u:ℝ)*(t-s):=mul_nonneg (mul_nonneg hr.le u.2.1) hst'.le
    have hLt:r₀*(u:ℝ)*(t-s)<t-s:=mul_lt_of_lt_one_left hst' ((mul_le_mul_of_nonneg_left u.2.2 hr.le).trans_lt (by simpa using hr1))
    exact ⟨by dsimp [b];linarith [hs.1],by dsimp [b];linarith⟩
  have hBV:∀u:I,g (b u)∈A.V:=by
    intro u;apply hεm
    rw [Metric.mem_ball,Real.dist_eq,show b u-s=r₀*(u:ℝ)*(t-s) by dsimp [b];ring,abs_of_nonneg (mul_nonneg (mul_nonneg hr.le u.2.1) hst'.le)]
    exact (mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left u.2.2 hr.le) hst'.le).trans_lt hrε
  let q:=A.H (g (b 1))
  let Γ:Path (A.H (g s)) q:=
    {toFun:=fun u=>A.H (g (b u))
     continuous_toFun:=A.H.continuous.comp (gc.comp_continuous bc (fun u=>bm (mem_univ u)))
     source':=by change A.H (g (b 0))=A.H (g s);congr 2;dsimp [b];ring
     target':=rfl}
  refine ⟨r₀,⟨hr,hr1⟩,q,Γ,?_,?_,?_,actual_positive_scale_lower_nhds hr⟩
  · intro u hu
    change A.H (g (b u))∈A.D\(A.H ''T)
    refine ⟨A.HV (mem_image_of_mem _ (hBV u)),?_⟩
    rintro ⟨w,hw,he⟩
    have hOff':g (b u)∉T:=hOff _ ⟨mul_pos hr hu.1,(mul_lt_mul_of_pos_left (show (u:ℝ)<1 from hu.2) hr).trans (by simpa using hr1)⟩
    exact hOff' (A.H.injective he ▸ hw)
  · intro u hu
    let u':I:=⟨u,hu.1.le,hu.2.le⟩
    rw [Path.extend_apply _ ⟨hu.1.le,hu.2.le⟩]
    change A.Q (A.H (g (b u')))=P (ζ (r₀*u))
    have hQw:A.Q (A.H (g (b u')))=g (b u'):=A.QH (hBV u')
    rw [hQw,hMid _ ⟨mul_pos hr hu.1,by nlinarith [hu.2,hr1,mul_pos (sub_pos.mpr hu.2) hr]⟩]
  · intro u hu
    exact ⟨mul_pos hr hu.1,by nlinarith [hu.2,hr1,mul_pos (sub_pos.mpr hu.2) hr]⟩

end GeneralMultibrot.ActualDLRealAttachment
