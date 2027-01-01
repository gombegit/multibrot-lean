/- Reconstructed near-conformal normal-family statement. The
normalization at 0 and 1 is literal, and the limit has distortion
one by passing the actual geometric modulus inequality. -/
module
public import GeneralMultibrot.RigidityLocalQC
public import NoWanderingDomains.QC.Calculus.Compactness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityWeyl
open NoWanderingDomains
namespace GeneralMultibrot.ActualPrimitiveSmallQCCompactness
set_option maxHeartbeats 2800000

lemma actual_geom_QC_mono {H:ℂ→ℂ}{K L:ℝ}(hH:IsQCGeometric H K)(hKL:K≤L):
    IsQCGeometric H L:=by
  refine ⟨hH.1.trans hKL,hH.2.1,fun Q=>?_⟩
  exact (hH.2.2 Q).trans (by gcongr)

lemma actual_geom_QC_at_one {H:ℂ→ℂ}(h:∀K>1,IsQCGeometric H K):IsQCGeometric H 1:=by
  refine ⟨le_rfl,(h 2 (by norm_num)).2.1,fun Q=>?_⟩
  have hT:Tendsto (fun K:ℝ=>ENNReal.ofReal K*Q.modulus) (𝓝[>] (1:ℝ))
      (𝓝 (ENNReal.ofReal 1*Q.modulus)):=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal nhdsWithin_le_nhds) (Or.inl (by simp))
  apply ge_of_tendsto hT
  filter_upwards [self_mem_nhdsWithin] with K hK
  exact (h K hK).2.2 Q

/-- A geometric one-QC whole-plane map fixing 0 and 1 is the identity.
Weyl regularity is supplied by the actual analytic QC theorem. -/
theorem actual_normalized_one_QC_eq_id {H:ℂ→ℂ}(hH:IsQCGeometric H 1)(h0:H 0=0)(h1:H 1=1):
    H=id:=by
  obtain ⟨b,hb,hQ⟩:=isQCAnalytic_of_isQCGeometric le_rfl hH
  have hb0:b.normInf=0:=le_antisymm (by simpa using hb) b.normInf_nonneg
  have hAE:∀ᵐ z:ℂ,DifferentiableAt ℂ H z:=by
    filter_upwards[hQ.ae_differentiableAt,hQ.2.2,ae_norm_le_normInf b] with z hd he hμ
    have hμ0:b.μ z=0:=norm_eq_zero.1 (le_antisymm (hb0▸hμ) (norm_nonneg _))
    apply differentiableAt_complex_of_dzbar_zero hd
    change NoWanderingDomains.dzbar H z=b.μ z*NoWanderingDomains.dz H z at he
    change NoWanderingDomains.dzbar H z=0
    simpa[hμ0] using he
  have hHol:Differentiable ℂ H:=by
    rw[←differentiableOn_univ]
    exact holomorphicOn_of_weakGradient_ae_complex isOpen_univ hQ.1.1.continuous.continuousOn
      (qc_weakActualGradient hQ) (hAE.mono (fun _ h _=>h))
  obtain ⟨a,c,ha,hEq⟩:=eq_affine_of_differentiable_of_injective hHol hQ.1.1.injective
  have hc:c=0:=by have h:=congrFun hEq 0;simpa[h0] using h.symm
  have ha1:a=1:=by have h:=congrFun hEq 1;simpa[h1,hc] using h.symm
  funext z
  simpa[hc,ha1] using congrFun hEq z

theorem actual_small_QC_uniform_identity {C:Set ℂ}(hC:IsCompact C){η:ℝ}(hη:0<η):
    ∃δ>0,∀{H:ℂ→ℂ},IsQCGeometric H (1+δ)→H 0=0→H 1=1→
      ∀z∈C,‖H z-z‖<η:=by
  classical
  by_contra! hn
  have hBad(n:ℕ):∃H:ℂ→ℂ,IsQCGeometric H (1+1/(n+1:ℝ))∧
      H 0=0∧H 1=1∧∃z∈C,η≤‖H z-z‖:=
    hn (1/(n+1:ℝ)) (by positivity)
  choose H hH h0 h1 z hz hBad' using hBad
  have h2:∀n,IsQCGeometric (H n) 2:=fun n=>actual_geom_QC_mono (hH n) (by
    have h:(1:ℝ)/(n+1:ℝ)≤1:=(div_le_one (show 0<(n:ℝ)+1 by positivity)).2 (by linarith[show 0≤(n:ℝ) by positivity])
    linarith)
  obtain ⟨σ,G,hσ,hG,hLim⟩:=exists_subseq_tendstoLocallyUniformly_isQCGeometric h2
    (zero_ne_one: (0:ℂ)≠1) (zero_ne_one:(0:ℂ)≠1) h0 h1
  have hL:TendstoLocallyUniformlyOn (fun j=>H (σ j)) G atTop (univ:Set ℂ):=hLim.tendstoLocallyUniformlyOn
  have hG0:G 0=0:=tendsto_nhds_unique (hL.tendsto_at (mem_univ 0))
    (tendsto_const_nhds.congr fun j=>(h0 (σ j)).symm)
  have hG1:G 1=1:=tendsto_nhds_unique (hL.tendsto_at (mem_univ 1))
    (tendsto_const_nhds.congr fun j=>(h1 (σ j)).symm)
  have hAll:∀K>1,IsQCGeometric G K:=by
    intro K hK
    obtain ⟨N,hN⟩:=exists_nat_one_div_lt (show 0<K-1 by linarith)
    have hTail(j:ℕ):IsQCGeometric (H (σ (N+j))) K:=by
      apply actual_geom_QC_mono (hH _)
      have hNL:N≤σ (N+j):=(Nat.le_add_right _ _).trans (hσ.id_le _)
      have hB:1/(σ (N+j)+1:ℝ)≤1/(N+1:ℝ):=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.succ_le_succ hNL))
      linarith
    obtain ⟨τ,F,hτ,hF,hLF⟩:=exists_subseq_tendstoLocallyUniformly_isQCGeometric hTail
      (zero_ne_one: (0:ℂ)≠1) (zero_ne_one:(0:ℂ)≠1)
      (fun j=>h0 _) (fun j=>h1 _)
    have hFG:F=G:=by
      funext w
      have hT:Tendsto (fun j:ℕ=>N+τ j) atTop atTop:=tendsto_atTop_mono
        (fun j=>(hτ.id_le j).trans (Nat.le_add_left _ _)) tendsto_id
      exact tendsto_nhds_unique (hLF.tendstoLocallyUniformlyOn.tendsto_at (mem_univ w))
        ((hL.tendsto_at (mem_univ w)).comp hT)
    rwa[←hFG]
  have hId:=actual_normalized_one_QC_eq_id (actual_geom_QC_at_one hAll) hG0 hG1
  have hUni:=((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).1 (hL.mono (subset_univ C)))
  rw[hId] at hUni
  have hE:=Metric.tendstoUniformlyOn_iff.1 hUni η hη
  obtain ⟨j,hj⟩:=hE.exists
  have hB:=hj (z (σ j)) (hz (σ j))
  change dist (id (z (σ j))) (H (σ j) (z (σ j)))<η at hB
  rw[dist_comm,dist_eq_norm,id_eq] at hB
  exact (not_lt_of_ge (hBad' (σ j))) hB

end GeneralMultibrot.ActualPrimitiveSmallQCCompactness
