/- True selected raw proper Seg-class equality transfers to the
same marked attached center class. Uniform end control comes from
literal compact separating shell circles and properness of the
original raw thin-domain PHom, not an assumed properness of inclusion. -/
module
public import GeneralMultibrot.ActualPrimitiveRawAttachedClassFromHom
public import GeneralMultibrot.ActualPrimitiveBufferedPhysicalShell
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveUniformPhysicalShell
open GeneralMultibrot.ActualPrimitiveRawAttachedClassFromHom
namespace GeneralMultibrot.ActualPrimitiveRawProperClassAdapter
set_option maxHeartbeats 5000000
theorem actual_path_near_low_shell (A:ℂ≃ₜℂ)(γ:C(I₀,ℂ))(r:ℝ)(h0:‖A.symm (γ 0)‖<r):
    ∃δ>0,∀t:J,(t:ℝ)<δ→‖A.symm (γ (clos t))‖<r:=by
  let Q:Set I₀:={t|‖A.symm (γ t)‖<r}
  have hQ:IsOpen Q:=isOpen_Iio.preimage ((A.symm.continuous.comp γ.continuous).norm)
  have hN:Q∈nhds (0:I₀):=hQ.mem_nhds h0
  obtain ⟨δ,hδ,hD⟩:=Metric.mem_nhds_iff.mp hN
  refine ⟨δ,hδ,fun t ht=>hD ?_⟩
  rw [mem_ball]
  change dist (t:ℝ) 0<δ
  rwa [Real.dist_eq,sub_zero,abs_of_pos t.property.1]
theorem actual_path_near_high_shell (A:ℂ≃ₜℂ)(γ:C(I₀,ℂ))(r:ℝ)(h1:‖A.symm (γ 1)‖<r):
    ∃δ>0,∀t:J,1-δ<(t:ℝ)→‖A.symm (γ (clos t))‖<r:=by
  let Q:Set I₀:={t|‖A.symm (γ t)‖<r}
  have hQ:IsOpen Q:=isOpen_Iio.preimage ((A.symm.continuous.comp γ.continuous).norm)
  have hN:Q∈nhds (1:I₀):=hQ.mem_nhds h1
  obtain ⟨δ,hδ,hD⟩:=Metric.mem_nhds_iff.mp hN
  refine ⟨δ,hδ,fun t ht=>hD ?_⟩
  rw [mem_ball]
  change dist (t:ℝ) 1<δ
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr t.property.2)]
  linarith

variable {X:Set ℂ}{ι:Type*}(E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(hB:∀i,1<B i)
variable (hD:Pairwise (Disjoint on broad E B))(i j:ι)
variable (φ:X→ext E)(hφ:Continuous φ)
variable (A₀ A₁:ℂ≃ₜℂ)(r₀ r₁:ℝ)
variable (hS₀:A₀ ''sphere 0 r₀⊆X)(hS₁:A₁ ''sphere 0 r₁⊆X)
variable (hSh₀:∀z:X,‖A₀.symm (z:ℂ)‖<r₀→(φ z:ℂ)∈broad E B i)
variable (hSh₁:∀z:X,‖A₁.symm (z:ℂ)‖<r₁→(φ z:ℂ)∈broad E B j)
variable (γ:C(I₀,ℂ))(hγ₀:‖A₀.symm (γ 0)‖<r₀)(hγ₁:‖A₁.symm (γ 1)‖<r₁)
variable (v₀ v₁:J→X)(hγ:∀t:J,(v₀ t:ℂ)=γ (clos t))(hP:PHom v₀ v₁)
variable (β₀ β₁:J→ext E)(hβ₀:Continuous β₀)(hβ₁:Continuous β₁)
variable (hRaw₀:∀t:J,β₀ (middleAt (clos t))=φ (v₀ t))
variable (hRaw₁:∀t:J,β₁ (middleAt (clos t))=φ (v₁ t))
variable (hL₀:∀t:J,(t:ℝ)≤1/3→(β₀ t:ℂ)∈broad E B i)
variable (hR₀:∀t:J,2/3≤(t:ℝ)→(β₀ t:ℂ)∈broad E B j)
variable (hL₁:∀t:J,(t:ℝ)≤1/3→(β₁ t:ℂ)∈broad E B i)
variable (hR₁:∀t:J,2/3≤(t:ℝ)→(β₁ t:ℂ)∈broad E B j)
variable (hLo₀:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β₀ i t‖<1+ε)
variable (hHi₀:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β₀ j t‖<1+ε)
variable (hLo₁:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β₁ i t‖<1+ε)
variable (hHi₁:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β₁ j t‖<1+ε)
include hB hD hφ hS₀ hS₁ hSh₀ hSh₁ hγ₀ hγ₁ hγ hP hβ₀ hβ₁ hRaw₀ hRaw₁ hL₀ hR₀ hL₁ hR₁ hLo₀ hHi₀ hLo₁ hHi₁ in
theorem actual_raw_proper_class_adapter:PHom β₀ β₁:=by
  obtain ⟨H,hH,h0,h1⟩:=hP
  obtain ⟨a,ha,hA⟩:=actual_path_near_low_shell A₀ γ r₀ hγ₀
  obtain ⟨b,hb,hB'⟩:=actual_path_near_high_shell A₁ γ r₁ hγ₁
  have hI₀:∃δ>0,∀t:J,(t:ℝ)<δ→‖A₀.symm (H (0,t):ℂ)‖<r₀:=by
    refine ⟨a,ha,fun t ht=>?_⟩;rw [h0,hγ];exact hA t ht
  have hI₁:∃δ>0,∀t:J,1-δ<(t:ℝ)→‖A₁.symm (H (0,t):ℂ)‖<r₁:=by
    refine ⟨b,hb,fun t ht=>?_⟩;rw [h0,hγ];exact hB' t ht
  obtain ⟨δ,hδ,hU₀⟩:=actual_uniform_shell_low A₀ r₀ hS₀ H hH hI₀
  obtain ⟨ε,hε,hU₁⟩:=actual_uniform_shell_high A₁ r₁ hS₁ H hH hI₁
  let q:=min (min δ ε) (1/2)/2
  have hq:0<q:=half_pos (lt_min (lt_min hδ hε) (by norm_num))
  have hq':q<1/2:=by dsimp [q];linarith [min_le_right (min δ ε) (1/2:ℝ)]
  have hqD:q<δ:=by dsimp [q];have h: min (min δ ε) (1/2:ℝ)≤δ:=(min_le_left _ _).trans (min_le_left _ _);linarith
  have hqE:q<ε:=by dsimp [q];have h: min (min δ ε) (1/2:ℝ)≤ε:=(min_le_left _ _).trans (min_le_right _ _);linarith
  apply actual_raw_attached_class_transfer E B hB hD i j φ hφ H hH.continuous q hq hq' β₀ β₁ hβ₀ hβ₁
  · intro t;rw [h0];exact hRaw₀ t
  · intro t;rw [h1];exact hRaw₁ t
  · intro s t ht;exact hSh₀ _ (hU₀ s t (ht.trans_lt hqD))
  · intro s t ht;exact hSh₁ _ (hU₁ s t (by linarith))
  · exact hL₀
  · exact hR₀
  · exact hL₁
  · exact hR₁
  · exact hLo₀
  · exact hHi₀
  · exact hLo₁
  · exact hHi₁
end GeneralMultibrot.ActualPrimitiveRawProperClassAdapter
#print axioms GeneralMultibrot.ActualPrimitiveRawProperClassAdapter.actual_raw_proper_class_adapter
