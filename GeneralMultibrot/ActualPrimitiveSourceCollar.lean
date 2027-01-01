/- The strict height gain of the actual holomorphic central funnel
separates the ENTIRE closed source domain from the outer target circle.
It supplies an actual polynomial-like source-to-target annular modulus,
not merely target-to-little-fill collar height. -/
module
public import GeneralMultibrot.ActualPrimitiveShiftedRing
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric Bornology
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualPrimitiveShiftedRing
namespace GeneralMultibrot.ActualPrimitiveSourceCollar
set_option maxHeartbeats 2000000

/-- Literal target collar above a uniform source-depth bound excludes
both the open source and its true compact frontier. This transfers the
strict analytic funnel gain to the actual source-closure ring modulus. -/
theorem actual_source_closure_ring_from_low_gain {K Y U V:Set ℂ}
    {φ θ P Q J:ℂ→ℂ}{h k s t a:ℝ}
    (hK:K.Nontrivial)(hY:Y⊆Kᶜ)(E:ExteriorPair K φ θ)
    (A:UniversalEnd Y (𝓝ˢ K) θ P h)
    (hUJ:TauCeti.IsJordanDomain U)(hVJ:TauCeti.IsJordanDomain V)
    (hNest:closure U⊆V)(hKU:K⊆U)
    (hUex:Q '' S t=U\K)
    (hUfr:frontier U=(fun r:ℝ=>Q ((r:ℂ)+(t:ℂ)*I)) '' Icc 0 1)
    (hVex:P '' S s=V\K)
    (hFib:∀z∈S (h/2),∀w∈S (h/2),P z=P w→∃n:ℤ,w=z+n)
    (Jm:MapsTo J (S k) (S h))(Jcomm:∀z∈S k,P (J z)=Q z)
    (ht:0<t)(htk:t<k)(ha:0≤a)(has:a<s)(hsh:s<h/2)
    (hGain:∀z∈S k,z.im≤t→(J z).im≤a):
    ∃ C:RingCoordinates V (closure U),s-a≤C.h:=by
  obtain ⟨hC,hCco,hCf,hCn⟩:=jordan_closure_full_nontrivial hUJ
  have hKC:K⊆closure U:=hKU.trans subset_closure
  have hMid:∀z∈S h,a<z.im→z.im<s→P z∈V\closure U:=by
    intro z hz haz hzs
    have hzV:P z∈V\K:=hVex ▸ (mem_image_of_mem P ⟨hz.1,hzs⟩:P z∈P '' S s)
    refine ⟨hzV.1,?_⟩
    intro hzU
    have hLift:∃w∈S k,w.im≤t∧Q w=P z:=by
      by_cases hzI:P z∈U
      · obtain ⟨w,hw,he⟩:=hUex.symm ▸ (show P z∈U\K from ⟨hzI,hzV.2⟩)
        exact ⟨w,⟨hw.1,hw.2.trans htk⟩,hw.2.le,he⟩
      · have hzFr:P z∈frontier U:=hUJ.isOpen.frontier_eq.symm ▸ ⟨hzU,hzI⟩
        obtain ⟨r,hr,he⟩:=hUfr ▸ hzFr
        exact ⟨(r:ℂ)+(t:ℂ)*I,by simp [S,ht,htk],by simp,he⟩
    obtain ⟨w,hw,hwt,hwe⟩:=hLift
    have hJw:(J w).im≤a:=hGain w hw hwt
    have hJmem:J w∈S (h/2):=⟨(Jm hw).1,hJw.trans_lt (has.trans hsh)⟩
    obtain ⟨n,hn⟩:=hFib _ ⟨hz.1,hzs.trans hsh⟩ _ hJmem ((Jcomm w hw).trans hwe).symm
    have he:=congrArg Complex.im hn
    simp only [Complex.add_im,Complex.intCast_im,add_zero] at he
    linarith
  exact actual_shifted_funnel_ring_height hK hY E A hC hCco hCf hCn hKC hNest hVJ
    ha (sub_pos.mpr has) (by linarith [A.af.h_pos])
    (fun z hz h₁ h₂=>hMid z hz h₁ (by linarith))
    (fun z hz w hw h₁ h₂ h₃ h₄ he=>hFib _ ⟨hz.1,by linarith⟩ _ ⟨hw.1,by linarith⟩ he)

end GeneralMultibrot.ActualPrimitiveSourceCollar
