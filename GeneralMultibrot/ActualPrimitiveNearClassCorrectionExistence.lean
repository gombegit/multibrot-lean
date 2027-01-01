/- True near-class correction on the original physical plane.
The normalized limiting hybrid core is auxiliary: no connectedness of
the moving original polynomial, no equality of its original filled set
with the virtual core, and no globally invariant Beltrami field of the
pseudo-map are presumed. The genuine old admissible collar prevents
support revisits for p steps and yields exact original phase separation. -/
module
public import GeneralMultibrot.ActualPrimitiveNormalizedCorrection
public import GeneralMultibrot.ActualPrimitivePowerFactorLimit
public import GeneralMultibrot.ActualPrimitivePowerCoreRotation
public import GeneralMultibrot.ActualPrimitiveCorrectionSimilarity
public import GeneralMultibrot.ActualPrimitiveAdmissibleNormalizedPower
public import GeneralMultibrot.ActualPrimitiveNearClassCycleFromCorrection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveNearClassCycleFromCorrection
open GeneralMultibrot.ActualPrimitiveNormalizedCorrection
open GeneralMultibrot.ActualPrimitivePowerFactorLimit
open GeneralMultibrot.ActualPrimitivePowerCoreRotation
open GeneralMultibrot.ActualPrimitiveCorrectionSimilarity
open GeneralMultibrot.ActualPrimitiveAdmissibleNormalizedPower
namespace GeneralMultibrot.ActualPrimitiveNearClassCorrectionExistence
set_option maxHeartbeats 4500000

/-- The actual conjugacy on the entire compact core supplies surjectivity
of the limiting return, by full invariance of the genuine model fill. -/
theorem actual_hybrid_core_image {d:ℕ}(hd:2≤d){K:Set ℂ}{a:ℂ}{J:ℂ≃ₜℂ}{g:ℂ→ℂ}
    (hJ:J '' K=filledJuliaSet d a)
    (hConj:∀z∈K,J (g z)=criticalIter d a (J z)):
    g '' K=K:=by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    have hzM:J z∈filledJuliaSet d a:=hJ▸mem_image_of_mem J hz
    have hG:criticalIter d a (J z)∈filledJuliaSet d a:=by
      change J z∈(criticalIter d a)⁻¹'filledJuliaSet d a
      rwa[preimage_filledJuliaSet hd a]
    rw[←hConj _ hz,←hJ] at hG
    obtain ⟨x,hx,he⟩:=hG
    exact (J.injective he)▸hx
  · intro z hz
    obtain ⟨w,hw⟩:=criticalIter_surjective d (by omega) a (J z)
    have hwM:w∈filledJuliaSet d a:=by
      rw[←preimage_filledJuliaSet hd a]
      change criticalIter d a w∈filledJuliaSet d a
      rw[hw,←hJ];exact mem_image_of_mem _ hz
    rw[←hJ] at hwM
    obtain ⟨x,hx,rfl⟩:=hwM
    exact ⟨x,hx,J.injective ((hConj _ hx).trans hw)⟩

/-- Comprehensive degree-d near-class correction existence from the
actual normalized holomorphic return convergence and fixed admissible
collar containing a neighborhood of the limiting connected model core.
The assumptions may be arranged by deleting finitely many terms of
the already selected sequence; no common period is required. -/
theorem actual_near_class_primitive_cycle {d:ℕ}(hd:2≤d)
    {p:ℕ→ℕ}(hp:∀j,0<p j){c Z:ℕ→ℂ}
    (D:∀j,AdmissibleSource d (p j) (c j))
    (hE:∀j,(D j).E=connectedComponentIn
      (((criticalIter d (c j))^[p j])⁻¹' (D j).V) 0)
    (hVb:∀j,IsBounded (D j).V) (hVf:∀j,IsPreconnected (D j).Vᶜ)
    (hZ:∀j,Z j=(criticalIter d (c j))^[p j] 0) (hZ0:∀j,Z j≠0)
    {K N:Set ℂ}(hK:IsCompact K) (hConn:IsPreconnected K)
    (hFull:IsPreconnected Kᶜ) (hNon:K.Nontrivial) (hK0:0∈K)
    (hN:IsOpen N) (hNc:IsPreconnected N) (hKN:K⊆N)
    (hScale:∀j,∀z∈N,Z j*z∈(D j).E)
    {g:ℂ→ℂ}(hConv:TendstoLocallyUniformlyOn
      (fun j z=>(criticalIter d (c j))^[p j] (Z j*z)/Z j) g atTop N)
    {a:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0) (hJ:J ''K=filledJuliaSet d a)
    (hConj:∀z∈K,J (g z)=criticalIter d a (J z)):
    ∀b>0,∀e:ℝ,0<e→e≤1/4→
      ∀ᶠ j in atTop,Nonempty (ActualCycle d (p j) (c j) (D j) (Z j) K b e):=by
  let G:ℕ→ℂ→ℂ:=fun j z=>(criticalIter d (c j))^[p j] (Z j*z)/Z j
  let V:ℕ→ℂ→ℂ:=fun j s=>(criticalIter d (c j))^[p j-1] ((Z j)^d*s+c j)/Z j
  have hData:∀j,Differentiable ℂ (V j)∧V j 0=1∧
      (∀z:ℂ,V j (z^d)=G j z)∧
      ∀x∈N,∀y∈N,V j (x^d)=V j (y^d)→x^d=y^d:=fun j=>
    actual_normalized_admissible_power_factor hd (hp j) (D j)
      (hE j) (hVb j) (hVf j) (hZ j) (hZ0 j) (hScale j)
  have hgK:g ''K=K:=actual_hybrid_core_image hd hJ hConj
  have hgn:∃x∈N,∃y∈N,g x≠g y:=by
    obtain ⟨a₁,ha₁,a₂,ha₂,hneq⟩:=hNon
    rw[←hgK] at ha₁ ha₂
    obtain ⟨x,hx,hex⟩:=ha₁
    obtain ⟨y,hy,hey⟩:=ha₂
    exact ⟨x,hKN hx,y,hKN hy,fun he=>hneq (hex.symm.trans (he.trans hey))⟩
  let W:=(fun z:ℂ=>z^d) ''N
  obtain ⟨hW,hWc,v,hvd,hvi,hVL,hvg⟩:=actual_limit_power_factor hd hN hNc
    (fun j=>(hData j).1) (fun j z hz=>(hData j).2.2.1 z)
    (fun j=>(hData j).2.2.2) hConv hgn
  have hW0:0∈W:=⟨0,hKN hK0,zero_pow (by omega:d≠0)⟩
  have hv0:v 0=1:=tendsto_nhds_unique (hVL.tendsto_at hW0)
    (tendsto_const_nhds.congr fun j=>(hData j).2.1.symm)
  have hComplete: (fun z:ℂ=>z^d) ⁻¹' ((fun z:ℂ=>z^d) ''K)=K:=
    actual_hybrid_power_core_complete hd hKN hK0 (fun z hz=>(hvg z hz).symm)
      hvi hJ0 hJ hConj
  have hRot:∀ω z:ℂ,ω^d=1→z∈K→ω*z∈K:=by
    intro ω z hω hz
    rw[←hComplete]
    exact ⟨z,hz,by simp[mul_pow,hω]⟩
  have hVi:∀j,InjOn (V j) W:=by
    intro j x hx y hy he
    obtain ⟨a,ha,rfl⟩:=hx
    obtain ⟨b,hb,rfl⟩:=hy
    exact (hData j).2.2.2 a ha b hb he
  intro b hb e he he4
  obtain ⟨C,hC,hCN,hCdata⟩:=actual_normalized_power_correction (by omega:0<d)
    hK hK0 hN hKN hW rfl hComplete
    (fun j=>(hData j).1.differentiableOn) hVi hvd hvi (fun j=>(hData j).2.1) hv0 hVL
    (fun j=>(hData j).2.2.1) hvg hb
  filter_upwards[hCdata e he he4] with j hj
  obtain ⟨φ,q,hφ0,hφ,hq,hSmall,hOff,hEquiv,hReturn⟩:=hj
  obtain ⟨ψ,Q,hψ0,hψ,hQ,hQsmall,hQoff,hψEquiv,hψScale⟩:=
    actual_correction_similarity (d:=d) (hZ0 j) he.le hφ0 hφ hq hSmall hOff hEquiv
  let A:=(fun z:ℂ=>Z j*z) ''K
  let C':=(fun z:ℂ=>Z j*z) ''C
  have hC'comp:IsCompact C':=hC.image (continuous_const.mul continuous_id)
  have hC'E:C'⊆(D j).E:=by
    rintro _ ⟨z,hz,rfl⟩
    exact hScale j z (hCN hz).1
  have hC'close:C'⊆(fun z:ℂ=>Z j*z) ''thickening b K:=image_mono (hCN.trans inter_subset_right)
  have hAE:A⊆(D j).E:=by rintro _ ⟨z,hz,rfl⟩;exact hScale j z (hKN hz)
  let F:=criticalIter d (c j)∘ψ
  have hEq:∀z∈K,F^[p j] (Z j*z)=Z j*g z:=by
    intro z hz
    rw[actual_pseudo_source_iterate (D j) hC'E hQoff (Z j*z) (hScale j _ (hKN hz)) _ (hp j) le_rfl,
      hψScale]
    have heq:=hReturn z hz
    change ((criticalIter d (c j))^[p j] (Z j*φ z))/Z j=g z at heq
    exact ((div_eq_iff (hZ0 j)).1 heq).trans (mul_comm _ _)
  have hRet:F^[p j] ''A=A:=by
    rw[←image_comp]
    have he:EqOn (F^[p j]∘(fun z:ℂ=>Z j*z)) ((fun z:ℂ=>Z j*z)∘g) K:=hEq
    rw[he.image_eq, image_comp,hgK]
  exact actual_near_class_cycle_from_correction hd (hp j) (D j) (hE j) (hVb j) (hVf j)
    hK hConn hFull hNon (hZ0 j) hK0 he.le (lt_of_le_of_lt he4 (by norm_num))
    hC'comp hC'E hC'close hψ0 hψ hQ hQsmall hQoff hψEquiv hRot hAE hRet

end GeneralMultibrot.ActualPrimitiveNearClassCorrectionExistence
