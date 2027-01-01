/- Actual compact separating source contour inside any physical thin
domain, with no identification of the outer end as a finite hole.
A whole proper homotopy retains a specified inner low shell. -/
module
public import GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
namespace GeneralMultibrot.ActualPrimitiveUniformPhysicalShell
set_option maxHeartbeats 2500000
variable {X:Set ℂ}(A:ℂ≃ₜℂ)(r:ℝ)(hS:A ''sphere 0 r⊆X)
def shell:Set X:={z | ‖A.symm (z:ℂ)‖=r}
include hS in
theorem shell_compact:IsCompact (shell (X:=X) A r):=by
  rw [Subtype.isCompact_iff]
  have he:Subtype.val ''shell (X:=X) A r=A ''sphere (0:ℂ) r:=by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨A.symm (x:ℂ),?_,A.apply_symm_apply _⟩
      simpa [shell,mem_sphere,dist_zero_right] using hx
    · rintro ⟨v,hv,rfl⟩
      let x:X:=⟨A v,hS ⟨v,hv,rfl⟩⟩
      refine ⟨x,?_,rfl⟩
      change ‖A.symm (A v)‖=r
      rw [A.symm_apply_apply]
      simpa [mem_sphere,dist_zero_right] using hv
  rw [he]
  exact (isCompact_sphere (0:ℂ) r).image A.continuous
variable (H:I₀×J→X)(hH:IsProperMap H)
include hS hH in
theorem actual_uniform_shell_low
    (hInit:∃δ>0,∀t:J,(t:ℝ)<δ→‖A.symm (H (0,t):ℂ)‖<r):
    ∃δ>0,∀(s:I₀)(t:J),(t:ℝ)<δ→‖A.symm (H (s,t):ℂ)‖<r:=by
  obtain ⟨a,ha,hA⟩:=hInit
  obtain ⟨b,hb,hB⟩:=proper_avoids_uniform H hH (shell_compact A r hS)
  refine ⟨min a b,lt_min ha hb,fun s t ht=>?_⟩
  have hStart:‖A.symm (H (0,t):ℂ)‖<r:=hA t (ht.trans_le (min_le_left _ _))
  let f:I₀→ℝ:=fun s=>‖A.symm (H (s,t):ℂ)‖
  have hf:Continuous f:=((A.symm.continuous.comp
    (continuous_subtype_val.comp (hH.continuous.comp (continuous_id.prodMk continuous_const))))).norm
  have hAvoid:∀s:I₀,f s≠r:=fun s he=>hB s t (Or.inl (ht.trans_le (min_le_right _ _))) he
  by_contra! h
  have hOrd:OrdConnected (range f):=(isPreconnected_range hf).ordConnected
  obtain ⟨v,hv⟩:=hOrd.out ⟨0,rfl⟩ ⟨s,rfl⟩ ⟨hStart.le,h⟩
  exact hAvoid v hv
include hS hH in
theorem actual_uniform_shell_high
    (hInit:∃δ>0,∀t:J,1-δ<(t:ℝ)→‖A.symm (H (0,t):ℂ)‖<r):
    ∃δ>0,∀(s:I₀)(t:J),1-δ<(t:ℝ)→‖A.symm (H (s,t):ℂ)‖<r:=by
  let R:J≃ₜJ:=⟨⟨revJ,revJ,revJ_revJ,revJ_revJ⟩,revJ_cont,revJ_cont⟩
  let T:I₀×J≃ₜI₀×J:=(Homeomorph.refl _).prodCongr R
  have hHP:IsProperMap (H∘T):=hH.comp T.isProperMap
  obtain ⟨δ,hδ,hA⟩:=hInit
  have hI:∃δ>0,∀t:J,(t:ℝ)<δ→‖A.symm ((H∘T) (0,t):ℂ)‖<r:=
    ⟨δ,hδ,fun t ht=>hA (revJ t) (by change 1-δ<1-(t:ℝ);linarith)⟩
  obtain ⟨ε,hε,hD⟩:=actual_uniform_shell_low A r hS (H∘T) hHP hI
  refine ⟨ε,hε,fun s t ht=>?_⟩
  have h:=hD s (revJ t) (by change 1-(t:ℝ)<ε;linarith)
  change ‖A.symm (H (s,revJ (revJ t)):ℂ)‖<r at h
  simpa only [revJ_revJ] using h
end GeneralMultibrot.ActualPrimitiveUniformPhysicalShell
#print axioms GeneralMultibrot.ActualPrimitiveUniformPhysicalShell.actual_uniform_shell_low
#print axioms GeneralMultibrot.ActualPrimitiveUniformPhysicalShell.actual_uniform_shell_high
