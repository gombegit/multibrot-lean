/- Whole nontrivial proper Arc in any genuine common
universal upper half-plane, with both whole ordinary end
lines and literal projected physical path. No canonical
geodesic parametrization is substituted for the given
physical path. Recovered source pending fresh checking. -/
module
public import GeneralMultibrot.ActualALWholeArcEqvPin
public import GeneralMultibrot.ActualALProperPathCommonHP
public import GeneralMultibrot.ActualALPhysicalPairedRepick
public import GeneralMultibrot.CanonicalActualStripStandardAvoidance

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.ActualALProperPathCommonHP
open GeneralMultibrot.CanonicalActualStripStandardAvoidance
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2300000

def actual_AL_strip_HP_homeomorph {h:ℝ}(hh:0<h):S h≃ₜ upperHP:=
  { toFun:=fun z=>⟨se h z,se_maps hh z.2⟩
    invFun:=fun z=>⟨sl h z,sl_maps hh z.2⟩
    left_inv:=fun z=>Subtype.ext (sl_se hh z.2)
    right_inv:=fun z=>Subtype.ext (se_sl hh z.2)
    continuous_toFun:=((se_diff _).continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun:=((continuousOn_iff_continuous_domRestrict.mp (sl_diff _).continuousOn)).subtype_mk _ }

def actual_AL_plane_HP_homeomorph {h:ℝ}(hh:0<h):ℂ≃ₜ upperHP:=
  (actual_plane_canonical_strip hh).trans (actual_AL_strip_HP_homeomorph hh)

theorem actual_AL_proper_arc_HP_path {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(D:Arc P h)
    {base:ι}{U U':ℂ→ℂ}(L:Lift (P D.e) (P base) (h D.e) (h base) U U')
    (α:ProperIdealPath (h D.e) 0 (h D.e) univ D.J):
    ∃v:ℝ,∃γ:Path (hpEndMark H L (α.path 0).re:ℂ) (hpEndMark H (D.L.symm.trans L) v:ℂ),
      (∀t∈Ioo (0:I) 1,γ t∈upperHP)∧
      (∀t∈Ioo (0:I) 1,γ t=se (h base) (U (α.path t)))∧
      (∀t∈Ioo (0:I) 1,physicalHP (P base) (h base) (γ t)=P D.e (α.path t)):=by
  obtain ⟨_,_,_,_,C⟩:=H.cf D.L D.N
  obtain ⟨v,hv⟩:=C.lim_up D.L.m α.finish.1
  have hRe:α.path 1=((α.path 1).re:ℂ)+(h D.e:ℂ)*Complex.I:=by apply Complex.ext <;> simp [α.finish.2]
  rw [←hRe] at hv
  have hComm:∀z∈S (h D.e),(U∘D.T') (D.T z)=U z:=by
    intro z hz;change U (D.T' (D.T z))=U z;rw [D.L.l _ hz]
  obtain ⟨γ,hγ,hγU,hγP⟩:=actual_proper_marked_to_common_HP H D.L L (D.L.symm.trans L) hComm α
    ((show Tendsto D.T (𝓝[S (h D.e)] (α.path 1)) (𝓝[S (h D.f)] (v:ℂ)) from
      tendsto_nhdsWithin_iff.mpr ⟨hv,eventually_mem_nhdsWithin.mono fun _ hz=>D.L.m hz⟩).comp
      (actual_AL_terminal_strip_limit α))
  exact ⟨v,γ,hγ,hγU,hγP⟩

end GeneralMultibrot.ActualALMeasuredSelection
