/- Actual inner-ended bounded peripheral triviality pushes to the
whole marked compact-core complement. The separating outer circle
forces the new peripheral path to remain on the inner side; the same
proper homotopy is pushed using the checked uniform-tail lemma.
The cap of any full-plane compact set union that circle is the actual
bounded avoidance test. No properness of inclusion is assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundedFullClassPush
public import GeneralMultibrot.ActualPrimitiveCompactTrivialReflection
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
open GeneralMultibrot.ActualPrimitiveUniformPhysicalShell
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery
open GeneralMultibrot.ActualPrimitiveTrimClassReflection
open GeneralMultibrot.ActualPrimitiveBoundedFullClassPush
namespace GeneralMultibrot.ActualPrimitiveBoundedFullTrivialPush
set_option maxHeartbeats 3300000
variable {K:Set ℂ}(O:ℂ≃ₜℂ)(r:ℝ)(hr:0<r)(hr₁:r<1)(hCore:K⊆O ''ball 0 r)
variable (a:J→Y O (K:=K))
variable (ha:∀t:J,‖O.symm (a t:ℂ)‖<r)
include hr hr₁ hCore ha in
theorem actual_bounded_full_trivial_push(hT:PTriv a):PTriv (fullIncl O∘a):=by
  letI:PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  intro C hC
  let capMap:↥(Kᶜ)→Y O (K:=K):=fun z=>⟨cap O r (z:ℂ),cap_maps O r hr hCore hr₁ z.property⟩
  have hc:Continuous capMap:=((cap_cont O r hr).comp continuous_subtype_val).subtype_mk _
  have hShell:O ''sphere (0:ℂ) r⊆Y O (K:=K):=by
    intro z hz
    refine ⟨?_,shell_outside O r hCore hz⟩
    obtain ⟨u,hu,rfl⟩:=hz
    exact mem_image_of_mem _ ((closedBall_subset_ball hr₁) (sphere_subset_closedBall hu))
  obtain ⟨b,hAB,hAvoid⟩:=hT (capMap '' C∪shell (X:=Y O (K:=K)) O r)
    ((hC.image hc).union (shell_compact O r hShell))
  have hFull:=actual_bounded_full_class_push O r hr hr₁ hCore a b ⟨1,one_pos,fun t _=>ha t⟩ ⟨1,one_pos,fun t _=>ha t⟩ hAB
  obtain ⟨H,hH,h0,h1⟩:=hAB
  have hβ:Continuous b:=(hH.continuous.comp (continuous_const.prodMk continuous_id)).congr (fun t=>h1 t)
  obtain ⟨δ,hδ,hL⟩:=actual_uniform_shell_low O r hShell H hH ⟨1,one_pos,fun t _=>by rw[h0];exact ha t⟩
  let t₀:J:=⟨min (δ/2) (1/2),lt_min (half_pos hδ) (by norm_num),(min_le_right _ _).trans_lt (by norm_num)⟩
  have hInit:‖O.symm (b t₀:ℂ)‖<r:=by
    rw[←h1 t₀]
    exact hL 1 t₀ ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hRange(t:J):‖O.symm (b t:ℂ)‖<r:=by
    let f:J→ℝ:=fun s=>‖O.symm (b s:ℂ)‖
    have hf:Continuous f:=(O.symm.continuous.comp (continuous_subtype_val.comp hβ)).norm
    by_contra! hBig
    obtain ⟨s,hs⟩:r∈range f:=(isPreconnected_range hf).ordConnected.out ⟨t₀,rfl⟩ ⟨t,rfl⟩ ⟨hInit.le,hBig⟩
    exact hAvoid s (Or.inr hs)
  refine ⟨fullIncl O∘b,hFull,fun t ht=>hAvoid t (Or.inl ?_)⟩
  refine ⟨(fullIncl O) (b t),ht,?_⟩
  exact Subtype.ext (cap_fixed O r (hRange t).le)
end GeneralMultibrot.ActualPrimitiveBoundedFullTrivialPush
#print axioms GeneralMultibrot.ActualPrimitiveBoundedFullTrivialPush.actual_bounded_full_trivial_push
