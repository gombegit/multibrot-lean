/- Complete preimage of the virtual compact hybrid core in a true
degree-d limiting frame. The degree is used on every root, and
the entire trapped set is not yet assumed equal to the core. -/
module
public import GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
public import GeneralMultibrot.PolynomialCovering
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualPrimitiveJetFreeCoreComplete
set_option maxHeartbeats 2400000

theorem actual_frame_hybrid_core_complete {d:ℕ}(hd:2≤d){g:ℂ→ℂ}
    (L:RecoveryFrame d g){K:Set ℂ}(hKU:K⊆L.U)(hK0:0∈K)
    {a:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0)(hJ:J ''K=filledJuliaSet d a)
    (hConj:∀z∈K,J (g z)=criticalIter d a (J z)):
    MapsTo g K K∧L.U∩g⁻¹'K=K:=by
  have hd0:0<d:=by omega
  have h0U:=hKU hK0
  have hInv:MapsTo g K K:=by
    intro z hz
    have hzM:J z∈filledJuliaSet d a:=hJ▸mem_image_of_mem _ hz
    have hG:criticalIter d a (J z)∈filledJuliaSet d a:=by
      change J z∈(criticalIter d a)⁻¹'filledJuliaSet d a
      rwa[preimage_filledJuliaSet hd a]
    rw[←hConj _ hz,←hJ] at hG
    obtain ⟨x,hx,he⟩:=hG
    exact J.injective he▸hx
  refine ⟨hInv,subset_antisymm ?_ (fun z hz=>⟨hKU hz,hInv hz⟩)⟩
  rintro z ⟨hzU,hzK⟩
  let w:=L.source.ψ z
  have hwD:w∈ball (0:ℂ) 1:=L.source.ψb.mapsTo hzU
  have hxW:L.source.φ w=z:=L.source.left _ hzU
  have hPow:g z=L.target.φ (L.ω*w^d):=by rw[←hxW,L.power _ hwD]
  have hω0:L.ω≠0:=norm_ne_zero_iff.1 (L.phase.symm▸one_ne_zero)
  have hPowD:∀v∈ball (0:ℂ) 1,L.ω*v^d∈ball (0:ℂ) 1:=by
    intro v hv
    rw[mem_ball_zero_iff,norm_mul,L.phase,one_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hv) hd0.ne'
  by_cases he:g z=g 0
  · have h0Pow:g 0=L.target.φ 0:=by simpa[L.source.φ0,zero_pow hd0.ne'] using L.power 0 (mem_ball_self one_pos)
    have hW:L.ω*w^d=0:=L.target.φb.injOn (hPowD _ hwD) (mem_ball_self one_pos) (hPow.symm.trans (he.trans h0Pow))
    have hw0:w=0:=by
      by_contra hn;exact mul_ne_zero hω0 (pow_ne_zero _ hn) hW
    rw[hw0,L.source.φ0] at hxW
    exact hxW▸hK0
  have hw0:w≠0:=by
    intro h
    apply he
    have hz0:z=0:=by rw[←hxW,h,L.source.φ0]
    rw[hz0]
  have hJc:J (g 0)=a:=by rw[hConj _ hK0,hJ0,PolynomialCovering.criticalIter_zero hd0]
  have hval:J (g z)≠a:=fun h=>he (J.injective (h.trans hJc.symm))
  let R:Set ℂ:={x|criticalIter d a x=J (g z)}
  let S:Set ℂ:=J.symm ''R
  let T:Set ℂ:=L.source.ψ ''S
  have hRK:R⊆filledJuliaSet d a:=by
    intro x hx
    rw[←preimage_filledJuliaSet hd a]
    change criticalIter d a x∈filledJuliaSet d a
    rw[hx,←hJ];exact mem_image_of_mem J hzK
  have hSK:S⊆K:=by
    rintro _ ⟨x,hx,rfl⟩
    have hm:=hRK hx
    rw[←hJ] at hm
    obtain ⟨u,hu,rfl⟩:=hm
    simpa using hu
  let A:Set ℂ:={v|v^d=w^d}
  have hTA:T⊆A:=by
    rintro _ ⟨x,hx,rfl⟩
    have hxU:=hKU (hSK hx)
    have hxD:L.source.ψ x∈ball (0:ℂ) 1:=L.source.ψb.mapsTo hxU
    have hgEq:g x=g z:=by
      obtain ⟨v,hv,rfl⟩:=hx
      apply J.injective
      rw[hConj _ (hSK ⟨v,hv,rfl⟩),J.apply_symm_apply]
      exact hv
    have hxPow:g x=L.target.φ (L.ω*(L.source.ψ x)^d):=by
      conv_lhs=>rw[←L.source.left _ hxU]
      exact L.power _ hxD
    have heq:L.ω*(L.source.ψ x)^d=L.ω*w^d:=
      L.target.φb.injOn (hPowD _ hxD) (hPowD _ hwD) (hxPow.symm.trans (hgEq.trans hPow))
    exact mul_left_cancel₀ hω0 heq
  have hSc:S.ncard=d:=by
    dsimp[S];rw[ncard_image_of_injective _ J.symm.injective]
    exact criticalIter_fiber_natCard d hd0 a _ hval
  have hTc:T.ncard=d:=by
    change (L.source.ψ '' S).ncard=d
    rw[(L.source.ψb.injOn.mono (hSK.trans hKU)).ncard_image,hSc]
  have hAc:A.ncard=d:=powerFiber_natCard d hd0 (w^d) (pow_ne_zero _ hw0)
  have hAf:A.Finite:=powerFiber_finite d hd0 (w^d) (pow_ne_zero _ hw0)
  have hTAeq:T=A:=eq_of_subset_of_ncard_le hTA (by rw[hTc,hAc]) hAf
  have hwT:w∈T:=by rw[hTAeq];rfl
  obtain ⟨x,hx,hxw⟩:=hwT
  have hxK:=hSK hx
  have heq:x=z:=L.source.ψb.injOn (hKU hxK) hzU hxw
  exact heq▸hxK
end GeneralMultibrot.ActualPrimitiveJetFreeCoreComplete
