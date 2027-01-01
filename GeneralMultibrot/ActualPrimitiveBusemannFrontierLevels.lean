/- Every disk Busemann level through a compact subset of the
open disk meets its ambient frontier. Explicit Cayley
coordinates give a whole connected horocycle escaping to
the genuine unit boundary point, without any local
connectivity or fullness assumption. -/
module
public import GeneralMultibrot.ActualPrimitiveDiskBusemann
public import Mathlib.Topology.Connected.Basic
public import GeneralMultibrot.TauCeti.Topology.Frontier
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualPrimitiveDiskBusemann
namespace GeneralMultibrot.ActualPrimitiveBusemannFrontierLevels
set_option maxHeartbeats 3000000

def cayley(ζ z:ℂ):ℂ:=(ζ+z)/(ζ-z)
def uncayley(ζ w:ℂ):ℂ:=ζ*(w-1)/(w+1)

theorem actual_cayley_real_poiss {ζ z:ℂ}(hζ:‖ζ‖=1)(hz:‖z‖<1):
    (cayley ζ z).re=poiss ζ z:=by
  have hne:ζ-z≠0:=by
    intro he
    have he':ζ=z:=sub_eq_zero.1 he
    rw[←he',hζ] at hz
    exact lt_irrefl _ hz
  have hζsq:ζ.re*ζ.re+ζ.im*ζ.im=1:=by
    rw[←Complex.normSq_apply,Complex.normSq_eq_norm_sq,hζ]
    norm_num
  dsimp[cayley,poiss]
  rw[Complex.div_re,Complex.normSq_eq_norm_sq,norm_sub_rev ζ z,Complex.sq_norm z,Complex.normSq_apply]
  simp only[Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  field_simp[norm_ne_zero_iff.2 (sub_ne_zero.2 (sub_ne_zero.1 hne).symm)]
  <;> nlinarith

theorem actual_uncayley_mem_disk {ζ w:ℂ}(hζ:‖ζ‖=1)(hw:0<w.re):
    ‖uncayley ζ w‖<1:=by
  have hEq:‖w+1‖^2-‖w-1‖^2=4*w.re:=by
    simp only[Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  have hlt:‖w-1‖<‖w+1‖:=by
    by_contra! he
    have he2:=pow_le_pow_left₀ (norm_nonneg _) he 2
    linarith
  dsimp[uncayley]
  rw[norm_div,norm_mul,hζ,one_mul,div_lt_one (lt_of_le_of_lt (norm_nonneg _) hlt)]
  exact hlt

private theorem actual_cayley_uncayley {ζ w:ℂ}(hζ:‖ζ‖=1)(hw:0<w.re):
    cayley ζ (uncayley ζ w)=w:=by
  have hζ0:ζ≠0:=norm_ne_zero_iff.1 (by rw[hζ];norm_num)
  have hw0:w+1≠0:=by
    intro he
    have h:=congrArg Complex.re he
    simp at h
    linarith
  have hD:ζ-uncayley ζ w≠0:=by
    intro he
    have he':ζ=uncayley ζ w:=sub_eq_zero.1 he
    have hh:=actual_uncayley_mem_disk hζ hw
    rw[←he',hζ] at hh
    exact lt_irrefl _ hh
  unfold cayley
  apply (div_eq_iff hD).2
  dsimp[uncayley]
  field_simp[hw0]
  ring

private theorem actual_uncayley_cayley {ζ z:ℂ}(hζ:‖ζ‖=1)(hz:‖z‖<1):
    uncayley ζ (cayley ζ z)=z:=by
  have hζ0:ζ≠0:=norm_ne_zero_iff.1 (by rw[hζ];norm_num)
  have hD:ζ-z≠0:=by
    intro he
    have he':ζ=z:=sub_eq_zero.1 he
    rw[←he',hζ] at hz
    exact lt_irrefl _ hz
  have hRe:0<(cayley ζ z).re:=by rw[actual_cayley_real_poiss hζ hz];exact actual_disk_poiss_pos hζ hz
  have hw0:cayley ζ z+1≠0:=by
    intro he
    have h:=congrArg Complex.re he
    simp at h
    linarith
  unfold uncayley
  apply (div_eq_iff hw0).2
  dsimp[cayley]
  field_simp[hD]
  ring

/-- All real Busemann values of the compact set are realized
on its ambient frontier. Connectedness of the compact set
is not required for this exact equality. -/
theorem actual_busemann_frontier_image {A:Set ℂ}(hA:IsCompact A)
    (hDisk:A⊆ball (0:ℂ) 1){ζ:ℂ}(hζ:‖ζ‖=1):
    buse ζ ''A=buse ζ ''frontier A:=by
  apply subset_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    have hzD:‖z‖<1:=mem_ball_zero_iff.1 (hDisk hz)
    let w:=cayley ζ z
    have hw:0<w.re:=by
      change 0<(cayley ζ z).re
      rw[actual_cayley_real_poiss hζ hzD];exact actual_disk_poiss_pos hζ hzD
    let W(t:ℝ):ℂ:=w+(t:ℂ)*Complex.I
    let f(t:ℝ):ℂ:=uncayley ζ (W t)
    have hWre(t:ℝ):(W t).re=w.re:=by simp[W,Complex.add_re,Complex.mul_re]
    have hW(t:ℝ):0<(W t).re:=by rw[hWre];exact hw
    have hFdisk(t:ℝ):‖f t‖<1:=actual_uncayley_mem_disk hζ (hW t)
    have hf0:f 0=z:=by simpa[f,W,w] using actual_uncayley_cayley hζ hzD
    have hfLevel(t:ℝ):buse ζ (f t)=buse ζ z:=by
      dsimp[buse]
      rw[←actual_cayley_real_poiss hζ (hFdisk t),←actual_cayley_real_poiss hζ hzD]
      change Real.log (cayley ζ (uncayley ζ (W t))).re=Real.log (cayley ζ z).re
      rw[actual_cayley_uncayley hζ (hW t),hWre]
    have hDen(t:ℝ):W t+1≠0:=by
      intro he
      have h:=congrArg Complex.re he
      simp only[Complex.add_re,Complex.one_re,Complex.zero_re,hWre] at h
      linarith
    have hWcont:Continuous W:=by dsimp[W];fun_prop
    have hfCont:Continuous f:=by
      dsimp[f,uncayley]
      exact (continuous_const.mul (hWcont.sub continuous_const)).div (hWcont.add continuous_const) hDen
    have hζA:ζ∉A:=by
      intro he
      have h:=mem_ball_zero_iff.1 (hDisk he)
      rw[hζ] at h
      exact lt_irrefl _ h
    obtain ⟨ε,hε,hOutside⟩:=Metric.mem_nhds_iff.1 (hA.isClosed.isOpen_compl.mem_nhds hζA)
    let t:ℝ:=|w.im|+2/ε+1
    have ht:2/ε<(W t+1).im:=by
      dsimp[W,t]
      simp only[Complex.add_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,Complex.ofReal_im,Complex.I_re,mul_one,zero_mul,add_zero]
      linarith [neg_abs_le w.im]
    have hDenLt:2/ε<‖W t+1‖:=ht.trans_le (le_abs_self _ |>.trans (Complex.abs_im_le_norm _))
    have hfDist:dist (f t) ζ=2/‖W t+1‖:=by
      rw[dist_eq_norm]
      have he:f t-ζ=(-2:ℂ)*ζ/(W t+1):=by
        dsimp[f,uncayley]
        field_simp[hDen t]
        ring
      rw[he,norm_div,norm_mul,norm_neg,norm_ofNat,hζ,mul_one]
    have htOutside:f t∉A:=hOutside (mem_ball.2 (by
      rw[hfDist]
      apply (div_lt_iff₀ (norm_pos_iff.2 (hDen t))).2
      exact (div_lt_iff₀ hε).1 hDenLt |>.trans_eq (mul_comm _ _)))
    have hFco:IsPreconnected (range f):=isPreconnected_range hfCont
    obtain ⟨v,hv,hvF⟩:=hFco.inter_frontier_nonempty
      ⟨z,⟨0,hf0⟩,hz⟩ ⟨f t,mem_range_self t,htOutside⟩
    obtain ⟨q,rfl⟩:=hv
    exact ⟨f q,hvF,hfLevel q⟩
  · exact image_mono (frontier_subset_closure.trans hA.isClosed.closure_eq.subset)
end GeneralMultibrot.ActualPrimitiveBusemannFrontierLevels
