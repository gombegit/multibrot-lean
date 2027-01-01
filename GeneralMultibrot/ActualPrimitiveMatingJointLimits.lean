/- Genuine normalized QC compactness with both inverse and forward
maps, and joint locally uniform analytic moving-parameter limits.
Degree-neutral parts adapted from pinned Kurik MLC/TnED and LyB2. -/
module
public import GeneralMultibrot.RigidityCompactness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPrimitiveMatingJointLimits
set_option maxHeartbeats 2200000

def Joint (F:ℕ → ℂ → ℂ)(G:ℂ → ℂ)(z:ℂ):Prop:=
  Tendsto (fun u:ℕ × ℂ=>F u.1 u.2) (atTop ×ˢ 𝓝 z) (𝓝 (G z))

lemma Joint.at {F:ℕ → ℂ → ℂ}{G:ℂ → ℂ}{z:ℂ}(h:Joint F G z)
    {ι:Type*}{l:Filter ι}{n:ι → ℕ}{w:ι → ℂ}(hn:Tendsto n l atTop)(hw:Tendsto w l (𝓝 z)):
    Tendsto (fun i=>F (n i) (w i)) l (𝓝 (G z)):=h.comp (hn.prodMk hw)

lemma Joint.pt {F:ℕ → ℂ → ℂ}{G:ℂ → ℂ}{z:ℂ}(h:Joint F G z):
    Tendsto (fun n=>F n z) atTop (𝓝 (G z)):=h.at tendsto_id tendsto_const_nhds

theorem actual_joint_iff_local {F:ℕ → ℂ → ℂ}{G:ℂ → ℂ}(hG:Continuous G):
    TendstoLocallyUniformly F G atTop↔∀z,Joint F G z:=by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  refine forall_congr' fun z=>?_
  have h1:Tendsto (fun u:ℕ × ℂ=>G u.2) (atTop ×ˢ 𝓝 z) (𝓝 (G z)):=(hG.tendsto z).comp tendsto_snd
  constructor
  · intro h
    refine Metric.tendsto_nhds.2 fun ε hε=>?_
    filter_upwards [h (Metric.dist_mem_uniformity (half_pos hε)),Metric.tendsto_nhds.1 h1 (ε/2) (half_pos hε)] with u h2 h3
    have h2:dist (G u.2) (F u.1 u.2)<ε/2:=h2
    linarith [dist_triangle_left (F u.1 u.2) (G z) (G u.2)]
  · intro h
    exact (h1.prodMk h).mono_right (nhds_prod_eq.symm.le.trans (nhds_le_uniformity _))

theorem actual_joint_local_on {F:ℕ → ℂ → ℂ}{G:ℂ → ℂ}{U:Set ℂ}
    (hG:ContinuousOn G U)(h:∀z∈U,Joint F G z):
    TendstoLocallyUniformlyOn F G atTop U:=by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have h1:Tendsto (fun u:ℕ × ℂ=>G u.2) (atTop ×ˢ 𝓝[U] z) (𝓝 (G z)):=(hG z hz).tendsto.comp tendsto_snd
  have h2:Tendsto (fun u:ℕ × ℂ=>F u.1 u.2) (atTop ×ˢ 𝓝[U] z) (𝓝 (G z)):=(h z hz).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  exact (h1.prodMk h2).mono_right (nhds_prod_eq.symm.le.trans (nhds_le_uniformity _))

theorem actual_joint_holomorphic_near {F:ℕ → ℂ → ℂ}{G:ℂ → ℂ}{z:ℂ}
    (hG:Continuous G)(h:∀w,Joint F G w)
    (hF:∀ᶠ u:ℕ × ℂ in atTop ×ˢ 𝓝 z,DifferentiableAt ℂ (F u.1) u.2):
    DifferentiableAt ℂ G z:=by
  obtain ⟨p,hp,q,hq,h1⟩:=eventually_prod_iff.1 hF
  obtain ⟨B,hB,hBo,hz⟩:=_root_.mem_nhds_iff.1 hq
  have h2:=actual_joint_local_on hG.continuousOn (fun w (_:w∈B)=>h w)
  have h3:∀ᶠ n in atTop,DifferentiableOn ℂ (F n) B:=hp.mono fun n hn w hw=>(h1 hn (hB hw)).differentiableWithinAt
  exact (h2.differentiableOn h3 hBo).differentiableAt (hBo.mem_nhds hz)

/-- Actual QC compactness in both directions; no convergence of
inverse charts is inferred just from pointwise forward convergence. -/
theorem actual_normalized_QC_subseq_pair {D:ℕ → ℂ≃ₜℂ}{K:ℝ}
    (hD:∀j,NoWanderingDomains.IsQCGeometric (D j) K)
    (h0:∀j,D j 0=0)(h1:∀j,D j 1=1):
    ∃φ:ℕ → ℕ,∃E:ℂ≃ₜℂ,StrictMono φ∧NoWanderingDomains.IsQCGeometric E K∧
      (∀z,Joint (fun n=>D (φ n)) E z)∧
      (∀z,Joint (fun n=>(D (φ n)).symm) E.symm z):=by
  obtain ⟨φ,G,hφ,hG,hLim⟩:=NoWanderingDomains.exists_subseq_tendstoLocallyUniformly_isQCGeometric
    hD (zero_ne_one: (0:ℂ)≠1) (zero_ne_one:(0:ℂ)≠1) h0 h1
  have hInv(j:ℕ):NoWanderingDomains.IsQCGeometric ((D (φ j)).symm) K:=by
    have he:(hD (φ j)).2.1.isHomeomorph.homeomorph (⇑(D (φ j)))=D (φ j):=
      Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
    have hi:=NoWanderingDomains.isQCGeometric_inv_of_isQCGeometric (hD (φ j))
    rwa [he] at hi
  obtain ⟨τ,G',hτ,hG',hLim'⟩:=NoWanderingDomains.exists_subseq_tendstoLocallyUniformly_isQCGeometric
    hInv (zero_ne_one:(0:ℂ)≠1) (zero_ne_one:(0:ℂ)≠1)
    (fun n=>by rw [Homeomorph.symm_apply_eq,h0]) (fun n=>by rw [Homeomorph.symm_apply_eq,h1])
  let E:=hG.2.1.isHomeomorph.homeomorph G
  have hE:(⇑E:ℂ → ℂ)=G:=funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  have hEQ:NoWanderingDomains.IsQCGeometric E K:=hE.symm ▸ hG
  have j1:∀z,Joint (fun n=>D (φ n)) E z:=(actual_joint_iff_local E.continuous).1 (by rwa [hE])
  have j2:∀z,Joint (fun n=>(D (φ (τ n))).symm) G' z:=
    (actual_joint_iff_local hG'.2.1.isHomeomorph.continuous).1 hLim'
  have j3:∀z,Joint (fun n=>D (φ (τ n))) E z:=
    fun z=>(j1 z).at (hτ.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hComp:∀z,E (G' z)=z:=by
    intro z
    exact tendsto_nhds_unique ((j3 (G' z)).at tendsto_id (j2 z).pt)
      (tendsto_const_nhds.congr fun n=>((D (φ (τ n))).apply_symm_apply z).symm)
  have hG'E:G'=E.symm:=funext fun z=>by rw [←E.symm_apply_apply (G' z),hComp]
  refine ⟨φ∘τ,E,hφ.comp hτ,hEQ,j3,?_⟩
  rwa [←hG'E]

end GeneralMultibrot.ActualPrimitiveMatingJointLimits
