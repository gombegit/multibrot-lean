/- Every actual retained essential middle uses the SAME old
canonical lift once both actual whole attached collar
components are pinned. The lower collar gives a single deck
integer; the far collar excludes it unless zero. The paths
may approach their ends without finite physical terminal
points. This proves exact all-leaf H4 compatibility. -/
module
public import GeneralMultibrot.ActualDLH4ReferenceInclusion
public import GeneralMultibrot.ActualDLReferenceConnectorPin
@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDLRoofDeckUniqueness
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1400000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_H4_same_selected_open_middle_lifts {ι:Type*}
    {Y W₀ W₁:Set ℂ}{N:ι → Filter ℂ}{P:ι → ℂ → ℂ}{h:ι → ℝ}(H:Sys Y N P h)(b:Arc P h)
    {Q₀ Q₁ L₀ L₁:ℂ → ℂ}{r₀ r₁:ℝ}{M₀ M₁:Filter ℂ}
    (A₀:AF W₀ M₀ Q₀ r₀)(A₁:AF W₁ M₁ Q₁ r₁)
    (hW₁:IsOpen W₁)(hWY₁:W₁⊆Y)
    (L₀m:MapsTo L₀ (S r₀) (S (h b.e)))(L₀e:∀z∈S r₀,P b.e (L₀ z)=Q₀ z)
    (L₀p:∀z∈S r₀,∀n:ℤ,L₀ (z+(n:ℂ))=L₀ z+n)
    (hFib₀:∀z∈S r₀,∀w∈S r₀,Q₀ z=Q₀ w → ∃n:ℤ,w=z+n)
    (L₁d:DifferentiableOn ℂ L₁ (S r₁))(L₁m:MapsTo L₁ (S r₁) (S (h b.f)))
    (L₁e:∀z∈S r₁,P b.f (L₁ z)=Q₁ z)
    (hFib₁:∀z∈S r₁,∀w∈S r₁,Q₁ z=Q₁ w → ∃n:ℤ,w=z+n)
    (L₁low:∃ε>0,∀z∈S r₁,z.im<ε → L₁ z∈S (h b.f/2))
    {g j:ℝ → ℂ}(gc:ContinuousOn g Ipar)(jc:ContinuousOn j Ipar)
    (gm:MapsTo g Ipar (S (h b.e)))(jm:MapsTo j Ipar (S (h b.e)))
    (hPhys:∀t∈Ipar,P b.e (g t)=P b.e (j t))
    (hLow:∀ᶠ t:ℝ in 𝓝[>] 0,g t∈L₀ '' S r₀ ∧ j t∈L₀ '' S r₀)
    (hFar:∀ᶠ t:ℝ in 𝓝[<] 1,g t∈(b.T' ∘ L₁) '' S r₁ ∧ j t∈(b.T' ∘ L₁) '' S r₁):
    ∀t∈Ipar,g t=j t:=by
  obtain ⟨t₀,ht₀,hg₀,hj₀⟩:=((show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ipar from Ioo_mem_nhdsGT one_pos).and hLow).exists
  obtain ⟨n,hn⟩:=actual_H4_same_lower_collar_deck (H.af b.e) A₀ L₀m L₀e L₀p hFib₀ hg₀ hj₀ (hPhys _ ht₀)
  have hEq:∀t∈Ipar,j t=g t+n:=(H.af b.e).uniq isPreconnected_Ioo jc (gc.add continuousOn_const) jm
    (fun t ht=>by rw [(H.af b.e).per (gm ht) n];exact (hPhys _ ht).symm) ht₀ hn
  obtain ⟨t₁,ht₁,hg₁,hj₁⟩:=((show ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ipar from Ioo_mem_nhdsLT one_pos).and hFar).exists
  let Lfar:=b.T' ∘ L₁
  have Lc:ContinuousOn Lfar (S r₁):=b.L.d'.continuousOn.comp L₁d.continuousOn L₁m
  have Lm:MapsTo Lfar (S r₁) (S (h b.e)):=b.L.m'.comp L₁m
  have Le:∀z∈S r₁,P b.e (Lfar z)=Q₁ z:=by
    intro z hz;change P b.e (b.T' (L₁ z))=Q₁ z
    rw [b.L.symm.c _ (L₁m hz),L₁e _ hz]
  obtain ⟨w,hw,he⟩:=hg₁
  change Lfar w=g t₁ at he
  have hMem:Lfar w+(n:ℂ)∈connectedComponentIn (S (h b.e)∩(P b.e)⁻¹'W₁) (Lfar w):=by
    rw [actual_whole_collar_component H A₁ hW₁ hWY₁ Lc Lm Le w hw,he,←hEq _ ht₁]
    exact hj₁
  have hn₀:=actual_whole_collar_translate_zero H b A₁ hW₁ hWY₁ L₁d L₁m L₁e hFib₁ L₁low w hw n hMem
  intro t ht;simpa [hn₀] using (hEq t ht).symm

end GeneralMultibrot.ActualDLRealAttachment
