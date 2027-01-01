/- Genuine noncritical phase comparison for actual satellite GR/AL:
lift the entire target peripheral strip under z^d+c, calibrate
its deck exactly on a simply connected ordinary outer neighborhood
of the true full target bouquet not containing c, and propagate
the period-one lift on the full strip. No assumed auxiliary fine
cover or hypothetical width ratio. -/
module
public import GeneralMultibrot.ActualPrimitiveOuterWidth
public import GeneralMultibrot.ActualFineIslandLocalDegree
public import GeneralMultibrot.CanonicalIdealA
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.ActualPrimitiveOuterWidth
namespace GeneralMultibrot.ActualGRNoncriticalPeripheralWidth
set_option maxHeartbeats 1900000

/-- Exact local injection at every noncritical physical preimage. -/
private theorem local_f_inj {d:ℕ}(hd:2≤d)(c:ℂ){x:ℂ}(hx:x≠0):
    ∃ V:Set ℂ,IsOpen V∧x∈V∧InjOn (criticalIter d c) V:=by
  have hf:DifferentiableOn ℂ (criticalIter d c) univ:=
    fun z _=>(hasDerivAt_criticalIter d c z).differentiableAt.differentiableWithinAt
  have hne:deriv (criticalIter d c) x≠0:=by
    rw [(hasDerivAt_criticalIter d c x).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hx)
  have H:=((hf.analyticAt (isOpen_univ.mem_nhds (mem_univ x))).hasStrictDerivAt).hasStrictFDerivAt_equiv hne
  let V:=(H.toOpenPartialHomeomorph (criticalIter d c)).source
  exact ⟨V,(H.toOpenPartialHomeomorph _).open_source,H.mem_toOpenPartialHomeomorph_source,(H.toOpenPartialHomeomorph _).injOn⟩

/-- Explicit holomorphic dth-root continuation over a true simply
connected chart, with any specified genuine physical root. -/
private theorem root_branch {d:ℕ}(hd:2≤d)(c:ℂ)
    {D:Set ℂ}(hDo:IsOpen D)(hDs:IsSimplyConnected D)
    {T:ℂ→ℂ}(Td:DifferentiableOn ℂ T D)(hAvoid:∀z∈D,T z≠c)
    {w x:ℂ}(hw:w∈D)(hx:criticalIter d c x=T w):
    ∃g:ℂ→ℂ,DifferentiableOn ℂ g D∧(∀z∈D,criticalIter d c (g z)=T z)∧g w=x:=by
  obtain ⟨L,Ld,Lexp⟩:=holomorphic_log hDo hDs (Td.sub_const c)
    (fun z hz=>sub_ne_zero.2 (hAvoid z hz))
  let q:ℂ→ℂ:=fun z=>exp (L z/(d:ℂ))
  have hd0:(d:ℂ)≠0:=Nat.cast_ne_zero.2 (by omega)
  have hPow(z:ℂ)(hz:z∈D):q z^d=T z-c:=by
    dsimp[q]
    rw [←exp_nat_mul,show (d:ℂ)*(L z/(d:ℂ))=L z by field_simp,Lexp z hz]
  let ω:=x/q w
  have hXP:x^d=T w-c:=by
    change x^d+c=T w at hx
    linear_combination hx
  have hwN:T w-c≠0:=sub_ne_zero.2 (hAvoid w hw)
  have hω:ω^d=1:=by dsimp[ω];rw [div_pow,hXP,hPow w hw,div_self hwN]
  let g:ℂ→ℂ:=fun z=>ω*q z
  refine ⟨g,(Ld.div_const (d:ℂ)).cexp.const_mul ω,?_,?_⟩
  · intro z hz
    change (ω*q z)^d+c=T z
    rw [mul_pow,hω,one_mul,hPow z hz,sub_add_cancel]
  · dsimp[g,ω]
    exact div_mul_cancel₀ _ (exp_ne_zero _)

/-- Actual unramified one-step inverse peripheral lift is degree one
on the entire strip. In particular its genuine source height is
at least the full target height; no distortion constant is needed. -/
theorem actual_noncritical_peripheral_height_ge {d:ℕ}(hd:2≤d)(c:ℂ)
    {K L Y:Set ℂ}(hK:IsConnected K)(hL:IsCompact L)(hLc:IsConnected L)
    (hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)(hImage:criticalIter d c '' K=L)
    (hLavoid:c∉L)(hYavoid:c∉Y)(hPre:(criticalIter d c) ⁻¹' Y⊆Y)
    {φ θ P Q:ℂ→ℂ}{h k:ℝ}
    (A:UniversalEnd Y (𝓝ˢ K) φ P h)(B:UniversalEnd Y (𝓝ˢ L) θ Q k):
    k≤h:=by
  let F:=criticalIter d c
  have hF:Continuous F:=by unfold F criticalIter;fun_prop
  obtain ⟨x₀,hx₀⟩:=hK.nonempty
  let w₀:=F x₀
  have hw₀:w₀∈L:=hImage ▸ mem_image_of_mem F hx₀
  obtain ⟨O,hOo,hOc,hOb,hOf,hLO,hOsub⟩:=actual_connected_full_neighborhood hL hLc.isPreconnected hLf hLn
    isClosed_singleton.isOpen_compl (show L⊆({c}:Set ℂ)ᶜ from fun z hz h=>hLavoid ((mem_singleton_iff.mp h) ▸ hz))
  have hOcV:c∉O:=fun hcO=>hOsub hcO (mem_singleton c)
  have hwO:w₀∈O:=hLO hw₀
  have hOs:IsSimplyConnected O:=by
    have H:=simply_connected_component_full_complement hOo hOb hOf hwO
    rwa [hOc.connectedComponentIn hwO] at H
  obtain ⟨g₀,hg₀,hF₀,hLeft₀⟩:=root_branch hd c hOo hOs differentiableOn_id
    (fun z hz he=>hOcV (he ▸ hz)) hwO (show F x₀=w₀ from rfl)
  have hFK:MapsTo F K L:=fun z hz=>hImage ▸ mem_image_of_mem F hz
  have hFKO:MapsTo F K O:=hFK.mono_right hLO
  have hKne:∀z∈K,z≠0:=by
    intro z hz he
    have h:=hFK hz
    change criticalIter d c z∈L at h
    rw [he,PolynomialCovering.criticalIter_zero (by omega:d>0) c] at h
    exact hLavoid h
  have hLeft:∀z∈K,z=g₀ (F z):=CanonicalIdeal.local_lift_eq hK.isPreconnected continuousOn_id
    (hg₀.continuousOn.comp hF.continuousOn hFKO)
    (fun z hz=>local_f_inj hd c (hKne z hz))
    (fun z hz=>(hF₀ (F z) (hFKO hz)).symm) hx₀ hLeft₀.symm
  have hgK:MapsTo g₀ L K:=by
    intro w hw
    obtain ⟨z,hz,rfl⟩:=hImage.symm ▸ hw
    rw [←hLeft z hz]
    exact hz
  obtain ⟨δ,hδ,hNear⟩:=B.af.low O (hOo.mem_nhdsSet.mpr hLO)
  let r:=min δ k/2
  have hr:0<r:=half_pos (lt_min hδ B.af.h_pos)
  have hrδ:r<δ:=(half_lt_self (lt_min hδ B.af.h_pos)).trans_le (min_le_left _ _)
  have hrk:r<k:=(half_lt_self (lt_min hδ B.af.h_pos)).trans_le (min_le_right _ _)
  have hSub:S r⊆S k:=fun z hz=>⟨hz.1,hz.2.trans hrk⟩
  have hQO:MapsTo Q (S r) O:=fun z hz=>hNear z (hSub hz) (hz.2.trans hrδ)
  let z₀:ℂ:=(r/2:ℝ)*I
  have hz₀:z₀∈S r:=by simp[z₀,S,hr]
  have hSc:IsSimplyConnected (S k):=(convex_S k).isSimplyConnected ⟨z₀,hSub hz₀⟩
  obtain ⟨g,gd,hg,hgAnchor⟩:=root_branch hd c (isOpen_S k) hSc B.af.diff
    (fun z hz he=>hYavoid (he ▸ B.af.maps hz)) (hSub hz₀) (hF₀ _ (hQO hz₀))
  have hgN:∀z∈S k,g z≠0:=by
    intro z hz he
    have h:=hg z hz
    rw [he,PolynomialCovering.criticalIter_zero (by omega:d>0) c] at h
    exact hYavoid (h ▸ B.af.maps hz)
  have hEq:∀z∈S r,g z=g₀ (Q z):=CanonicalIdeal.local_lift_eq (convex_S r).isPreconnected
    (gd.continuousOn.mono hSub) (hg₀.continuousOn.comp (B.af.diff.continuousOn.mono hSub) hQO)
    (fun z hz=>local_f_inj hd c (hgN z (hSub hz)))
    (fun z hz=> (hg z (hSub hz)).trans (hF₀ _ (hQO hz)).symm) hz₀ hgAnchor
  have hz₁:z₀+1∈S r:=by simpa [S] using hz₀
  have hPer0:g (z₀+1)=g z₀:=by rw [hEq _ hz₁,hEq _ hz₀,B.af.period _ (hSub hz₀)]
  have hShift:MapsTo (fun z:ℂ=>z+1) (S k) (S k):=fun z hz=>by simpa [S] using hz
  have hPer:∀z∈S k,g (z+1)=g z:=CanonicalIdeal.local_lift_eq (convex_S k).isPreconnected
    (gd.continuousOn.comp (by fun_prop) hShift) gd.continuousOn
    (fun z hz=>local_f_inj hd c (hgN _ (hShift hz)))
    (fun z hz=>by rw [hg _ (hShift hz),hg _ hz,B.af.period _ hz]) (hSub hz₀) hPer0
  have hgm:MapsTo g (S k) Y:=by
    intro z hz
    apply hPre
    change criticalIter d c (g z) ∈ Y
    rw [hg z hz]
    exact B.af.maps hz
  have hEnd : ∀ W ∈ 𝓝ˢ K, ∃ ε > 0, ∀ z ∈ S k, (z.im < ε) → g z ∈ W := by
    intro W hW
    let V:=O∩g₀ ⁻¹' interior W
    have hVo:IsOpen V:=hg₀.continuousOn.isOpen_inter_preimage hOo isOpen_interior
    have hLV:L⊆V:=fun z hz=>⟨hLO hz,mem_interior_iff_mem_nhds.2
      (mem_nhdsSet_iff_forall.1 hW _ (hgK hz))⟩
    obtain ⟨ε,hε,hLow⟩:=B.af.low V (hVo.mem_nhdsSet.mpr hLV)
    refine ⟨min ε r,lt_min hε hr,?_⟩
    intro z hz hzi
    have hzr:z∈S r:=⟨hz.1,hzi.trans_le (min_le_right _ _)⟩
    rw [hEq z hzr]
    exact interior_subset (hLow z hz (hzi.trans_le (min_le_left _ _))).2
  exact actual_periodic_strip_lower_height B.af.h_pos A.af A.onto gd hgm hPer hEnd
end GeneralMultibrot.ActualGRNoncriticalPeripheralWidth
