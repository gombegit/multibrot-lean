/- Uniform strict hyperbolic contraction from a genuine omitted
point whose actual universal-cover lift lies in a compact subdisk. -/
module
public import GeneralMultibrot.ActualOmittedDiskSchwarz
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.ActualOmittedDiskSchwarz
namespace GeneralMultibrot.ActualOmittedCoverDensity

theorem actual_omitted_cover_density_uniform {a:ℝ}(ha:0<a)(ha1:a<1):
    ∃c:ℝ,0<c∧c<1∧∀{U V:Set ℂ}{P:ℂ→ℂ}{z:ℂ},
      IsOpen U → IsOpen V → U⊆V → z∈U → Univ V P → P 0=z →
      ∀w:ℂ,‖w‖≤a → P w∉U → lam V z≤c*lam U z:=by
  obtain ⟨b,hb0,hb1,hb⟩:=actual_omitted_disk_uniform_deriv ha ha1
  let c:=(1+b)/2
  have hc0:0<c:=by dsimp[c];linarith
  have hc1:c<1:=by dsimp[c];linarith
  have hbc:b≤c:=by dsimp[c];linarith
  refine ⟨c,hc0,hc1,?_⟩
  intro U V P z hU hV hUV hz hP hPz w hw hwU
  have hD:0<‖deriv P 0‖:=norm_pos_iff.2 (hP.deriv_ne _ h00)
  have hLam:=hP.lam_mul hV h00
  rw [hPz,norm_zero,zero_pow (by norm_num : 2≠0),sub_zero,div_one] at hLam
  have hLo:2/(c*‖deriv P 0‖)≤lam U z:=by
    apply le_csInf (lam_nonempty hU hz)
    rintro l ⟨f,hf,hm,hfz,hfn,hl⟩
    obtain ⟨G,hG,hGm,hGP,hG0⟩:=hP.lift f hf (hm.mono_right hUV) 0 h00 0 h00
      (hPz.trans hfz.symm)
    have hOmit:∀t∈ball (0:ℂ) 1,G t≠w:=by
      intro t ht H
      exact hwU (by rw [←H,hGP t ht];exact hm ht)
    have hGd:‖deriv G 0‖≤c:=(hb hG hGm hG0 w hw hOmit).trans hbc
    have hPDer:HasDerivAt P (deriv P 0) (G 0):=by
      rw [hG0]
      exact (hP.diff.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have he:deriv f 0=deriv P 0*deriv G 0:=by
      have hcomp:=hPDer.comp (0:ℂ) ((hG.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt)
      apply (hcomp.congr_of_eventuallyEq ?_).deriv
      filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with t ht using (hGP t ht).symm
    have hNorm:‖deriv f 0‖≤c*‖deriv P 0‖:=by
      rw [he,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right hGd hD.le
    rw [hl]
    exact div_le_div_of_nonneg_left (by norm_num) (norm_pos_iff.2 hfn) hNorm
  have hUpper:=mul_le_mul_of_nonneg_left hLo hc0.le
  have hEq:c*(2/(c*‖deriv P 0‖))=lam V z:=by
    apply (mul_right_cancel₀ hD.ne')
    rw [show lam V z*‖deriv P 0‖=2 from hLam]
    field_simp
  rwa [hEq] at hUpper

end GeneralMultibrot.ActualOmittedCoverDensity
