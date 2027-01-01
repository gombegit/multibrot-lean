/- Reflection of actual full-plane proper class into a bounded Jordan
domain containing the literal compact paths and all removed cores.
The outer radial cap is the identity on both true low homotopy tails
by compact separating sphere avoidance. This is a proper homotopy,
not an arbitrary ordinary compression. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformPhysicalShell
public import GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
public import GeneralMultibrot.RouteArcCountB
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
open GeneralMultibrot.ActualPrimitiveUniformPhysicalShell
namespace GeneralMultibrot.ActualPrimitiveBoundedClassRecovery
set_option maxHeartbeats 4500000
variable (A:ℂ≃ₜℂ)(r:ℝ)(hr:0<r)
def radialCap(z:ℂ):ℂ:=if ‖z‖≤r then z else (r/‖z‖) • z
include hr in
theorem radialCap_cont:Continuous (radialCap r):=by
  have h₁:ContinuousOn (fun z:ℂ=>(r/‖z‖) • z) {z|r≤‖z‖}:=
    (continuousOn_const.div continuous_norm.continuousOn (fun z hz=>ne_of_gt (hr.trans_le hz))).smul continuousOn_id
  have h₂:ContinuousOn (fun z:ℂ=>z) {z|‖z‖≤r}:=continuous_id.continuousOn
  let S:Set ℂ:={z|‖z‖≤r}
  let T:Set ℂ:={z|r≤‖z‖}
  have hS:IsClosed S:=isClosed_Iic.preimage continuous_norm
  have hT:IsClosed T:=isClosed_Ici.preimage continuous_norm
  have hST:S∪T=univ:=by
    ext z
    exact ⟨fun _=>mem_univ _,fun _=>show ‖z‖≤r∨r≤‖z‖ from le_total _ _⟩
  have hEqS:EqOn (radialCap r) id S:=fun z hz=>if_pos hz
  have hEqT:EqOn (radialCap r) (fun z=>(r/‖z‖) • z) T:=by
    intro z hz
    unfold radialCap
    split_ifs with h
    · have he:‖z‖=r:=le_antisymm h hz
      change z=(r/‖z‖) • z
      rw [he,div_self hr.ne',one_smul]
    · rfl
  apply continuousOn_univ.1
  rw [←hST]
  exact ContinuousOn.union_of_isClosed (h₂.congr hEqS) (h₁.congr hEqT) hS hT
theorem radialCap_fixed {z:ℂ}(hz:‖z‖≤r):radialCap r z=z:=if_pos hz
include hr in
theorem radialCap_norm(z:ℂ):‖radialCap r z‖≤r:=by
  unfold radialCap
  split_ifs with hz
  · exact hz
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr (hr.trans (not_le.1 hz))),div_mul_cancel₀ _ (ne_of_gt (hr.trans (not_le.1 hz)))]
include hr in
theorem radialCap_outer {z:ℂ}(hz:r<‖z‖):‖radialCap r z‖=r:=by
  rw [radialCap,if_neg hz.not_ge,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr (hr.trans hz)),div_mul_cancel₀ _ (ne_of_gt (hr.trans hz))]
def cap(z:ℂ):ℂ:=A (radialCap r (A.symm z))
include hr in
theorem cap_cont:Continuous (cap A r):=A.continuous.comp ((radialCap_cont r hr).comp A.symm.continuous)
theorem cap_fixed{z:ℂ}(hz:‖A.symm z‖≤r):cap A r z=z:=by rw [cap,radialCap_fixed r hz,A.apply_symm_apply]
variable {K:Set ℂ}(hCore:K⊆A ''ball (0:ℂ) r)(hr₁:r<1)
def Y:Set ℂ:=A ''ball (0:ℂ) 1\K
include hr hCore hr₁ in
theorem cap_maps:MapsTo (cap A r) Kᶜ (Y A (K:=K)):=by
  intro z hz
  have hB:cap A r z∈A ''ball (0:ℂ) 1:=⟨radialCap r (A.symm z),mem_ball_zero_iff.2 ((radialCap_norm r hr _).trans_lt hr₁),rfl⟩
  refine ⟨hB,?_⟩
  by_cases he:‖A.symm z‖≤r
  · rw [cap_fixed A r he];exact hz
  · intro h
    obtain ⟨w,hw,he'⟩:=hCore h
    have he'':w=radialCap r (A.symm z):=A.injective he'
    have hm:=mem_ball_zero_iff.1 hw
    rw [he'',radialCap_outer r hr (not_le.1 he)] at hm
    exact lt_irrefl _ hm
include hCore in
theorem shell_outside: A ''sphere (0:ℂ) r⊆Kᶜ:=by
  rintro z ⟨w,hw,rfl⟩ h
  obtain ⟨v,hv,hv'⟩:=hCore h
  have he:v=w:=A.injective hv'
  subst v
  have hN:‖w‖=r:=by simpa [mem_sphere,dist_zero_right] using hw
  exact (mem_ball_zero_iff.1 hv).ne hN

variable (a b:J→↥(Kᶜ))(hAB:PHom a b)
variable (ha:∀t:J,‖A.symm (a t:ℂ)‖<r)(hb:∀t:J,‖A.symm (b t:ℂ)‖<r)
def inY(f:J→↥(Kᶜ))(hf:∀t:J,‖A.symm (f t:ℂ)‖<r)(t:J):Y A (K:=K):=
  ⟨f t,⟨⟨A.symm (f t:ℂ),mem_ball_zero_iff.2 ((hf t).trans hr₁),A.apply_symm_apply _⟩,(f t).property⟩⟩
include hr hCore hAB in
theorem actual_bounded_class_reflection:PHom (inY A r hr₁ a ha) (inY A r hr₁ b hb):=by
  obtain ⟨H,hH,h0,h1⟩:=hAB
  let Z:I₀×J→Y A (K:=K):=fun z=>⟨cap A r (H z:ℂ),cap_maps A r hr hCore hr₁ (H z).property⟩
  have hc:Continuous Z:=((cap_cont A r hr).comp (continuous_subtype_val.comp hH.continuous)).subtype_mk _
  have hLow:∃δ>0,∀t:J,(t:ℝ)<δ→‖A.symm (H (0,t):ℂ)‖<r:=⟨1,one_pos,fun t _=>by rw [h0];exact ha t⟩
  have hHi:∃δ>0,∀t:J,1-δ<(t:ℝ)→‖A.symm (H (0,t):ℂ)‖<r:=⟨1,one_pos,fun t _=>by rw [h0];exact ha t⟩
  obtain ⟨δ,hδ,hD⟩:=actual_uniform_shell_low A r (shell_outside A r hCore) H hH hLow
  obtain ⟨ε,hε,hE⟩:=actual_uniform_shell_high A r (shell_outside A r hCore) H hH hHi
  let i:Y A (K:=K)→↥(Kᶜ):=fun z=>⟨z,z.property.2⟩
  have hi:Continuous i:=continuous_subtype_val.subtype_mk _
  have hZ:IsProperMap Z:=by
    apply actual_uniform_proper _ hc
    intro C hC
    obtain ⟨η,hη,hAvoid⟩:=proper_avoids_uniform H hH (hC.image hi)
    let s:=min (min δ ε) η
    refine ⟨s,lt_min (lt_min hδ hε) hη,fun u t ht hC'=>?_⟩
    have htη:(t:ℝ)<η∨1-η<(t:ℝ):=by
      rcases ht with h|h
      · exact Or.inl (h.trans_le (min_le_right _ _))
      · exact Or.inr (lt_of_le_of_lt (sub_le_sub_left (min_le_right (min δ ε) η) 1) h)
    have hNorm:‖A.symm (H (u,t):ℂ)‖≤r:=by
      rcases ht with h|h
      · exact (hD u t (h.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).le
      · have he:1-ε<(t:ℝ):=lt_of_le_of_lt (sub_le_sub_left ((min_le_left _ _).trans (min_le_right _ _)) 1) h
        exact (hE u t he).le
    have he:i (Z (u,t))=H (u,t):=Subtype.ext (cap_fixed A r hNorm)
    apply hAvoid u t htη
    exact ⟨Z (u,t),hC',he⟩
  refine ⟨Z,hZ,?_,?_⟩
  · intro t;apply Subtype.ext;change cap A r (H (0,t):ℂ)=a t;rw [h0];exact cap_fixed A r (ha t).le
  · intro t;apply Subtype.ext;change cap A r (H (1,t):ℂ)=b t;rw [h1];exact cap_fixed A r (hb t).le
end GeneralMultibrot.ActualPrimitiveBoundedClassRecovery
#print axioms GeneralMultibrot.ActualPrimitiveBoundedClassRecovery.actual_bounded_class_reflection
