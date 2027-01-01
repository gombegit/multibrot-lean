/- Reconstructed genuine quasiconformal sewing across a closed locally finite-contact
seam. Continuity at endpoints and actual energy-integrable
line derivatives provide global ACL. The SAME a.e. pointwise
dilatation bound is retained, no dependence on seam size. -/
module
public import GeneralMultibrot.ActualPrimitiveNarrowSewingCore
public import GeneralMultibrot.ActualPrimitiveNarrowFiniteSeamACL
public import GeneralMultibrot.ActualAKLSAbsoluteLineData
public import GeneralMultibrot.ActualPrimitiveNarrowOpenLocalACL
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualPrimitiveNarrowSewingCore GeneralMultibrot.ActualPrimitiveNarrowFiniteSeamACL
open GeneralMultibrot.ActualAKLSAbsoluteLineData GeneralMultibrot.ActualPrimitiveNarrowOpenLocalACL
namespace GeneralMultibrot.ActualPrimitiveLocallyFiniteQCSeam
set_option maxHeartbeats 3000000

/-- Finite seam times can be joined exactly once by the true
absolute-continuity union lemma. -/
theorem actual_AC_from_locally_finite_seam {f:ℝ→ℂ}{E:Set ℝ}(hE:∀a b:ℝ,(E∩Ioo a b).Finite)
    (hInterior:∀a b:ℝ,a<b→Disjoint (Ioo a b) E→AbsolutelyContinuousOnInterval f a b):
    ∀a b:ℝ,AbsolutelyContinuousOnInterval f a b:=by
  classical
  have hAux(S:Finset ℝ)(a b:ℝ)(hab:a≤b)(hS:E∩Ioo a b⊆S):
      AbsolutelyContinuousOnInterval f a b:=by
    induction S using Finset.induction_on generalizing a b with
    | empty=>
      by_cases he:a=b
      · subst b;exact AbsolutelyContinuousOnInterval.refl _ _
      apply hInterior a b (lt_of_le_of_ne hab he)
      exact disjoint_left.2 fun z hz hzE=>by have h:=hS ⟨hzE,hz⟩;simpa using h
    | @insert p S hp ih=>
      by_cases hP:p∈E∩Ioo a b
      · have hL:E∩Ioo a p⊆S:=by
          intro z hz
          have hm:=hS ⟨hz.1,⟨hz.2.1,hz.2.2.trans hP.2.2⟩⟩
          exact (Finset.mem_insert.1 hm).resolve_left hz.2.2.ne
        have hR:E∩Ioo p b⊆S:=by
          intro z hz
          have hm:=hS ⟨hz.1,⟨hP.2.1.trans hz.2.1,hz.2.2⟩⟩
          exact (Finset.mem_insert.1 hm).resolve_left hz.2.1.ne'
        exact (ih a p hP.2.1.le hL).trans (ih p b hP.2.2.le hR)
      · refine ih a b hab ?_
        intro z hz
        exact (Finset.mem_insert.1 (hS hz)).resolve_left (fun he=>hP (he ▸ hz))
  intro a b
  rcases le_total a b with h|h
  · exact hAux (hE a b).toFinset a b h (fun z hz=>(hE a b).mem_toFinset.2 hz)
  · exact (hAux (hE b a).toFinset b a h (fun z hz=>(hE b a).mem_toFinset.2 hz)).symm


/-- A genuine global homeomorphism with local analytic QC germs
off a closed seam, finite line contacts a.e., and actual a.e.
Wirtinger bound is globally analytic QC with that same bound.
The local germ's *global* dilatation need not be uniformly bounded. -/
theorem actual_locally_finite_contact_QC_sew {H:ℂ→ℂ}(hH:IsHomeomorph H)
    {S:Set ℂ}(hS:IsClosed S){K:ℝ}(hK:1≤K)
    (hAE:∀ᵐ z:ℂ,DifferentiableAt ℝ H z∧dz H z≠0∧
      ‖dzbar H z/dz H z‖≤(K-1)/(K+1))
    (hFX:∀ᵐ y:ℝ,∀a b:ℝ,({x:ℝ|(⟨x,y⟩:ℂ)∈S}∩Ioo a b).Finite)
    (hFY:∀ᵐ x:ℝ,∀a b:ℝ,({y:ℝ|(⟨x,y⟩:ℂ)∈S}∩Ioo a b).Finite)
    (hLocal:∀z∉S,∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic g b∧g=ᶠ[𝓝 z]H):
    ∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic H β∧β.K≤K:=by
  obtain ⟨_,hGX,hGY⟩:=actual_AE_derivative_energy hH hK hAE
  obtain ⟨hDX,hDY⟩:=actual_AE_line_derivatives (hAE.mono fun _ hz=>hz.1)
  obtain ⟨hLX,hLY⟩:=actual_local_ACL_of_QC_germs hS.isOpen_compl hLocal
  have hIX:=actual_slice_intervalIntegrable_horizontal (actual_partial_locallyIntegrable hGX)
  have hIY:=actual_slice_intervalIntegrable_vertical (actual_partial_locallyIntegrable hGY)
  apply actual_qc_of_ACL_and_ratio hH hK hAE
  · filter_upwards [hFX,hDX,hLX,hIX] with y hF hD hL hI
    apply actual_AC_from_locally_finite_seam hF
    intro a b hab hDisj
    have hline:Continuous (fun t:ℝ=>H ⟨t,y⟩):=by
      apply hH.continuous.comp
      have e:(fun t:ℝ=>(⟨t,y⟩:ℂ))=(fun t:ℝ=>(t:ℂ)+(y:ℂ)*I):=by
        funext t;apply Complex.ext <;> simp
      change Continuous (fun t:ℝ=>(⟨t,y⟩:ℂ))
      rw [e];fun_prop
    refine actual_AC_across_open_interval_endpoints hab hline (hI a b) hD ?_
    intro t ht
    exact hL t (fun h=>Set.disjoint_left.mp hDisj ht h)
  · filter_upwards [hFY,hDY,hLY,hIY] with x hF hD hL hI
    apply actual_AC_from_locally_finite_seam hF
    intro a b hab hDisj
    have hline:Continuous (fun t:ℝ=>H ⟨x,t⟩):=by
      apply hH.continuous.comp
      have e:(fun t:ℝ=>(⟨x,t⟩:ℂ))=(fun t:ℝ=>(x:ℂ)+(t:ℂ)*I):=by
        funext t;apply Complex.ext <;> simp
      change Continuous (fun t:ℝ=>(⟨x,t⟩:ℂ))
      rw [e];fun_prop
    refine actual_AC_across_open_interval_endpoints hab hline (hI a b) hD ?_
    intro t ht
    exact hL t (fun h=>Set.disjoint_left.mp hDisj ht h)

end GeneralMultibrot.ActualPrimitiveLocallyFiniteQCSeam
