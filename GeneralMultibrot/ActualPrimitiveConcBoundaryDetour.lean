/-
Reconstructed after executor reset (unverified). True compact
Jordan-disk connector may be detoured along the literal outer
boundary. The fixed-end homotopy occurs in the newly filled disk,
which is disjoint from the old holes. Thus the older proper class is
preserved while the detour avoids the whole old core in that disk.
-/
module
public import GeneralMultibrot.ActualPrimitiveBroadConcReplacement
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
@[expose] public section
noncomputable section
open Set Topology Metric Function AffineMap
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveConcJoinClass
namespace GeneralMultibrot.ActualPrimitiveConcBoundaryDetour
set_option maxHeartbeats 2500000
local notation "I₀"=>unitInterval
theorem conc_enlarge {X:Type*}[TopologicalSpace X]{D Z:Set X}
    (hDZ:D⊆Z){L:List C(I₀,X)}{b:C(I₀,X)}(h:Conc D L b):Conc Z L b:=by
  induction h with
  | single a=>exact Conc.single _
  | cons a e b L h1 h2 he hb ih=>exact Conc.cons _ _ _ _ h1 h2 (fun t=>hDZ (he t)) ih

variable (E:ℂ≃ₜℂ)
def filled:Set ℂ:=E '' closedBall 0 1
def contour:Set ℂ:=E '' sphere 0 1

theorem actual_boundary_detour (e:C(I₀,ℂ))(he:range e⊆filled E)
    (h0:e 0∈contour E)(h1:e 1∈contour E):
    ∃b:C(I₀,ℂ),range b⊆contour E∧b 0=e 0∧b 1=e 1∧
      ∃H:C(I₀×I₀,ℂ),(∀t,H (0,t)=e t)∧(∀t,H (1,t)=b t)∧
        (∀s,H (s,0)=e 0)∧(∀s,H (s,1)=e 1)∧∀z,H z∈filled E:=by
  have hCon:IsPathConnected (contour E):=
    (isPathConnected_sphere (by rw [Complex.rank_real_complex];norm_num) (0:ℂ) (by norm_num : (0:ℝ)≤1)).image E.continuous
  letI:PathConnectedSpace (contour E):=isPathConnected_iff_pathConnectedSpace.1 hCon
  let p:Path (⟨e 0,h0⟩:contour E) ⟨e 1,h1⟩:=PathConnectedSpace.somePath _ _
  let b:C(I₀,ℂ):=⟨fun t=>p t,continuous_subtype_val.comp p.continuous⟩
  have hb:range b⊆contour E:=by rintro _ ⟨t,rfl⟩;exact (p t).property
  have hb0:b 0=e 0:=by change (p 0:ℂ)=e 0;rw [p.source]
  have hb1:b 1=e 1:=by change (p 1:ℂ)=e 1;rw [p.target]
  have hFB:contour E⊆filled E:=image_mono sphere_subset_closedBall
  let a₀(t:I₀):ℂ:=E.symm (e t)
  let a₁(t:I₀):ℂ:=E.symm (b t)
  have ha₀(t:I₀):a₀ t∈closedBall (0:ℂ) 1:=by
    obtain ⟨z,hz,heq⟩:=he ⟨t,rfl⟩
    dsimp [a₀];rw [←heq,E.symm_apply_apply];exact hz
  have ha₁(t:I₀):a₁ t∈closedBall (0:ℂ) 1:=by
    obtain ⟨z,hz,heq⟩:=hFB (hb ⟨t,rfl⟩)
    dsimp [a₁];rw [←heq,E.symm_apply_apply];exact hz
  let H:C(I₀×I₀,ℂ):=⟨fun z=>E (lineMap (a₀ z.2) (a₁ z.2) (z.1:ℝ)),by
    apply E.continuous.comp
    dsimp [a₀,a₁];fun_prop⟩
  refine ⟨b,hb,hb0,hb1,H,?_,?_,?_,?_,?_⟩
  · intro t;change E (lineMap (a₀ t) (a₁ t) 0)=e t;simp [a₀]
  · intro t;change E (lineMap (a₀ t) (a₁ t) 1)=b t;simp [a₁]
  · intro s;change E (lineMap (a₀ 0) (a₁ 0) (s:ℝ))=e 0;simp [a₀,a₁,hb0]
  · intro s;change E (lineMap (a₀ 1) (a₁ 1) (s:ℝ))=e 1;simp [a₀,a₁,hb1]
  · intro z
    exact ⟨_,(convex_closedBall (0:ℂ) 1).segment_subset (ha₀ _) (ha₁ _)
      (lineMap_mem_segment ℝ _ _ z.1.property),rfl⟩
end GeneralMultibrot.ActualPrimitiveConcBoundaryDetour
