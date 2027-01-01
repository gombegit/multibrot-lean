/- A true round boundary limit yields a full limit of a specified
continuous strip lift. The branch is fixed on the connected
intersection of a small ball and the actual vertical strip, hence no
sequence-dependent winding choice is permitted. -/
module
public import GeneralMultibrot.AnnularCollarCover
public import GeneralMultibrot.CanonicalWinding
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric Complex
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.CanonicalWinding
namespace GeneralMultibrot.ActualPrimitiveStripLogBoundary
set_option maxHeartbeats 1800000

theorem actual_strip_lift_boundary_limit {h:ℝ}{T:ℂ→ℂ}{z₀ u:ℂ}
    (hTc:ContinuousOn T (verticalStrip h)) (hz₀:z₀∈closure (verticalStrip h))
    (hu:u≠0)
    (hLim:Tendsto (annularExp∘T) (𝓝[verticalStrip h]z₀) (𝓝 u)):
    ∃v:ℂ,Tendsto T (𝓝[verticalStrip h]z₀) (𝓝 v):=by
  let A:ℂ:=2*(Real.pi:ℂ)
  have hA:A≠0:=by dsimp[A];exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  let Q:ℂ→ℂ:=fun z=>annularExp (T z)/u
  have hQ:Tendsto Q (𝓝[verticalStrip h]z₀) (𝓝 1):=by simpa[Q,Function.comp_def,hu] using hLim.div_const u
  have hQc:ContinuousOn Q (verticalStrip h):=
    ((show Continuous annularExp from by unfold annularExp;fun_prop).comp_continuousOn hTc).div_const _
  have hNear:∀ᶠ z in 𝓝[verticalStrip h]z₀,Q z∈slitPlane:=
    hQ.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
  obtain ⟨U,hU,hUS⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hNear
  obtain ⟨r,hr,hrU⟩:=Metric.mem_nhds_iff.mp hU
  let B:=ball z₀ r∩verticalStrip h
  have hBS:B⊆verticalStrip h:=inter_subset_right
  have hB:IsPreconnected B:=((convex_ball _ _).inter (strip_convex _)).isPreconnected
  obtain ⟨x,hx,hdist⟩:=Metric.mem_closure_iff.1 hz₀ r hr
  have hxB:x∈B:=⟨by simpa[dist_comm,mem_ball] using hdist,hx⟩
  have hSl:∀z∈B,Q z∈slitPlane:=fun z hz=>hUS ⟨hrU hz.1,hz.2⟩
  let L:ℂ→ℂ:=fun z=>Complex.log (Q z)+Complex.log u
  have hLc:ContinuousOn L B:=((hQc.mono hBS).clog hSl).add continuousOn_const
  have hTsc:ContinuousOn (fun z=>A*T z) B:=continuousOn_const.mul (hTc.mono hBS)
  have hE:∀z∈B,exp (A*T z)=exp (L z):=by
    intro z hz
    change annularExp (T z)=exp (Complex.log (Q z)+Complex.log u)
    rw[exp_add,exp_log (slitPlane_ne_zero (hSl z hz)),exp_log hu]
    exact (div_mul_cancel₀ _ hu).symm
  let C:=A*T x-L x
  have hSame:∀z∈B,T z=(L z+C)/A:=by
    intro z hz
    have hh:=log_unique hB hTsc hLc hE hxB hz
    apply (eq_div_iff hA).2
    dsimp[C] at *
    linear_combination hh
  have hL:Tendsto L (𝓝[verticalStrip h]z₀) (𝓝 (Complex.log u)):=by
    have ht:=((continuousAt_clog one_mem_slitPlane).tendsto.comp hQ).add_const (Complex.log u)
    simpa[L,Function.comp_def] using ht
  have hLt:= (hL.add_const C).div_const A
  have hBnhds:B∈𝓝[verticalStrip h] z₀:=by
    rw[mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨ball z₀ r,ball_mem_nhds _ hr,subset_rfl⟩
  exact ⟨(Complex.log u+C)/A,hLt.congr' (mem_of_superset hBnhds fun z hz=>(hSame z hz).symm)⟩
end GeneralMultibrot.ActualPrimitiveStripLogBoundary
