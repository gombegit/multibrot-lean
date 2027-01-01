/- Push a genuine proper homotopy from the bounded actual original
punctured domain to the full actual compact-core complement.
Inclusion is NOT itself proper. Instead true compact separating
sphere controls both homotopy tails uniformly, so every compact
full-plane obstacle can be tested inside the bounded domain.
This is needed to project the exact marked canonical class through
the full center marking and its actual iterate square. -/
module
public import GeneralMultibrot.ActualPrimitiveTrimClassReflection
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
open GeneralMultibrot.ActualPrimitiveUniformPhysicalShell
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery
open GeneralMultibrot.ActualPrimitiveTrimClassReflection
namespace GeneralMultibrot.ActualPrimitiveBoundedFullClassPush
set_option maxHeartbeats 3000000
variable {K:Set ℂ}(O:ℂ≃ₜℂ)(r:ℝ)(hr:0<r)(hr₁:r<1)(hCore:K⊆O ''ball 0 r)
variable (a b:J→Y O (K:=K))
variable (haL:∃δ>0,∀t:J,(t:ℝ)<δ→‖O.symm (a t:ℂ)‖<r)
variable (haR:∃δ>0,∀t:J,1-δ<(t:ℝ)→‖O.symm (a t:ℂ)‖<r)
include hr hr₁ hCore haL haR in
theorem actual_bounded_full_class_push (h:PHom a b):PHom (fullIncl O∘a) (fullIncl O∘b):=by
  obtain ⟨H,hH,h0,h1⟩:=h
  have hShell:O ''sphere (0:ℂ) r⊆Y O (K:=K):=by
    intro z hz
    refine ⟨?_,shell_outside O r hCore hz⟩
    obtain ⟨u,hu,rfl⟩:=hz
    exact mem_image_of_mem _ ((closedBall_subset_ball hr₁) (sphere_subset_closedBall hu))
  obtain ⟨δ,hδ,hL⟩:=actual_uniform_shell_low O r hShell H hH (by
    obtain ⟨s,hs,hS⟩:=haL;exact ⟨s,hs,fun t ht=>by rw [h0];exact hS t ht⟩)
  obtain ⟨ε,hε,hR⟩:=actual_uniform_shell_high O r hShell H hH (by
    obtain ⟨s,hs,hS⟩:=haR;exact ⟨s,hs,fun t ht=>by rw [h0];exact hS t ht⟩)
  let Z:=fullIncl O∘H
  have hZc:Continuous Z:=(continuous_subtype_val.subtype_mk _).comp hH.continuous
  let Rmap:↥(Kᶜ)→Y O (K:=K):=fun z=>⟨cap O r (z:ℂ),cap_maps O r hr hCore hr₁ z.property⟩
  have hRc:Continuous Rmap:=((cap_cont O r hr).comp continuous_subtype_val).subtype_mk _
  have hZ:IsProperMap Z:=by
    apply actual_uniform_proper _ hZc
    intro C hC
    obtain ⟨s,hs,hAvoid⟩:=proper_avoids_uniform H hH (hC.image hRc)
    let e:=min (min δ ε) s
    refine ⟨e,lt_min (lt_min hδ hε) hs,fun u t ht hZC=>?_⟩
    have heL:e≤δ:=(min_le_left _ _).trans (min_le_left _ _)
    have heR:e≤ε:=(min_le_left _ _).trans (min_le_right _ _)
    have heS:e≤s:=min_le_right _ _
    have hz:‖O.symm (H (u,t):ℂ)‖≤r:=by
      rcases ht with ht|ht
      · exact (hL u t (ht.trans_le heL)).le
      · exact (hR u t (lt_of_le_of_lt (sub_le_sub_left heR 1) ht)).le
    have heq:Rmap (Z (u,t))=H (u,t):=Subtype.ext (cap_fixed O r hz)
    have htail:(t:ℝ)<s∨1-s<(t:ℝ):=by
      rcases ht with h|h
      · exact Or.inl (h.trans_le heS)
      · exact Or.inr (lt_of_le_of_lt (sub_le_sub_left heS 1) h)
    exact hAvoid u t htail ⟨Z (u,t),hZC,heq⟩
  exact ⟨Z,hZ,fun t=>congrArg (fullIncl O) (h0 t),fun t=>congrArg (fullIncl O) (h1 t)⟩
end GeneralMultibrot.ActualPrimitiveBoundedFullClassPush
#print axioms GeneralMultibrot.ActualPrimitiveBoundedFullClassPush.actual_bounded_full_class_push
