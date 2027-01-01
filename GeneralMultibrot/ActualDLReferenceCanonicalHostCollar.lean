/- Proper actual target canonical paths automatically enter the
chosen whole physical host collar. The reflected degree-one
transport comes from the actual lower end, so its small positive
vertical lift lands in the canonical low strip. The entire latter
strip is in this same connected component, not an uncalibrated
covering sheet. -/
module
public import GeneralMultibrot.ActualDLH4ReferenceInclusion
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1200000

theorem actual_H4_canonical_low_in_whole_host {ι:Type*}{Y W O:Set ℂ}
    {N:ι → Filter ℂ}{Q:ι → ℂ → ℂ}{k:ι → ℝ}(HT:Sys Y N Q k){e:ι}
    {P:ℂ → ℂ}{h:ℝ}{M:Filter ℂ}(A:AF W M P h)(E:EndTransport P (Q e) id h (k e))
    (hW:IsOpen W)(hWY:W⊆Y)(hO:O∈N e)(hOW:O∩Y⊆W):
    ∃r∈Ioo 0 (k e),∀z∈S r,z∈E.T ''S h:=by
  obtain ⟨r,hr,hPr⟩:=actual_H4_fine_low_physical (HT.af e) hO hOW
  have hL:Tendsto (E.T∘fun t:ℝ=>vert 0 t) (𝓝[>] (0:ℝ)) (𝓝 (E.k 0:ℂ)):=(E.low 0).comp
    (actual_lower_strip_radial_tendsto A.h_pos 0)
  have hi:∀ᶠ t:ℝ in 𝓝[>] 0, (E.T (vert 0 t)).im<r:=
    ((continuous_im.tendsto _).comp hL).eventually (gt_mem_nhds (by simpa using hr.1))
  obtain ⟨t,ht,ht'⟩:=((show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo 0 h from Ioo_mem_nhdsGT A.h_pos).and hi).exists
  have hz:vert 0 t∈S h:=vert_mem ht
  have hTr:E.T (vert 0 t)∈S r:=⟨(E.m hz).1,ht'⟩
  refine ⟨r,hr,?_⟩
  exact actual_H4_low_strip_in_one_collar HT A hW hWY E.d.continuousOn E.m
    (fun z hz=>E.c z hz) hr.1 continuousOn_id (fun z hz=>⟨hz.1,hz.2.trans hr.2⟩)
    hPr hTr (mem_image_of_mem _ hz)

end GeneralMultibrot.ActualDLRealAttachment
