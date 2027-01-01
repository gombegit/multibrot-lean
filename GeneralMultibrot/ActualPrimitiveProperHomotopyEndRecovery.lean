/-
Actual whole-parameter proper homotopy retains the same physical
low end collars. A separating contour is compact in the genuine
complement, so no slice can cross it at sufficiently low time.
This is the noncompact-plane version; there is no false assumption
that the exterior of all collars is compact.
-/
module
public import GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
public import Mathlib.Analysis.Normed.Module.Connected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
namespace GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
set_option maxHeartbeats 2400000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)(B:ι→ℝ)
variable (hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))

/-- Every contour of radius strictly between 1 and the true broad
radius is an actual compact subset of the hole complement. -/
def contour (k:ι)(R:ℝ):Set (ext E):={z|‖(E k).symm (z:ℂ)‖=R}
include hB hDis in
theorem actual_contour_compact (k:ι){R:ℝ}(hR:1<R)(hRB:R≤B k):IsCompact (contour E k R):=by
  rw [Subtype.isCompact_iff]
  have he:Subtype.val ''contour E k R=E k ''sphere (0:ℂ) R:=by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨(E k).symm (x:ℂ),?_,(E k).apply_symm_apply _⟩
      simpa [contour,mem_sphere,dist_zero_right] using hx
    · rintro ⟨z,hz,rfl⟩
      have hn:‖z‖=R:=by simpa [mem_sphere,dist_zero_right] using hz
      let x:ext E:=⟨E k z,exterior_of_annulus E B hB hDis k (hn.symm ▸ hR) (hn.symm ▸ hRB)⟩
      refine ⟨x,?_,rfl⟩
      change ‖(E k).symm (E k z)‖=R
      rwa [(E k).symm_apply_apply]
  rw [he]
  exact (isCompact_sphere (0:ℂ) R).image (E k).continuous

theorem proper_avoids_uniform {Y:Type*}[TopologicalSpace Y]
    (H:I₀×J→Y)(hH:IsProperMap H){C:Set Y}(hC:IsCompact C):
    ∃δ>0,∀(s:I₀)(t:J),(t:ℝ)<δ∨1-δ<(t:ℝ)→H (s,t)∉C:=by
  let P:=Prod.snd '' (H ⁻¹' C)
  have hP:IsCompact P:=(hH.isCompact_preimage hC).image continuous_snd
  rcases eq_empty_or_nonempty P with h|h
  · refine ⟨1,one_pos,fun s t _ ht=>?_⟩
    have htP:t∈P:=⟨(s,t),ht,rfl⟩
    rw [h] at htP
    exact htP
  · obtain ⟨l,hl,hmin⟩:=hP.exists_isMinOn h continuous_subtype_val.continuousOn
    obtain ⟨r,hr,hmax⟩:=hP.exists_isMaxOn h continuous_subtype_val.continuousOn
    let e:=min (l:ℝ) (1-(r:ℝ))
    refine ⟨e,lt_min l.property.1 (sub_pos.2 r.property.2),fun s t ht hT=>?_⟩
    have hTP:t∈P:=⟨(s,t),hT,rfl⟩
    rcases ht with ht|ht
    · exact (ht.trans_le (min_le_left _ _)).not_ge (hmin hTP)
    · have hE:e≤1-(r:ℝ):=min_le_right _ _
      have hM:=hmax hTP
      change (t:ℝ)≤(r:ℝ) at hM
      linarith

include hB hDis in
/-- A single genuine low end remains the same for all homotopy
times. The intermediate-value argument uses the actual separating
circle, not just a label or an abstract boundary mark. -/
theorem actual_uniform_low_end
    (H:I₀×J→ext E)(hH:IsProperMap H)(k:ι)
    (hInit:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(E k).symm (H (0,t):ℂ)‖<1+ε):
    ∀ε>0,∃δ>0,∀(s:I₀)(t:J),(t:ℝ)<δ→‖(E k).symm (H (s,t):ℂ)‖<1+ε:=by
  intro ε hε
  let u:=min ε (B k-1)/2
  have hu:0<u:=half_pos (lt_min hε (sub_pos.2 (hB k)))
  have hU1:1<1+u:=by linarith
  have hU2:1+u≤B k:=by dsimp [u];linarith [min_le_right ε (B k-1),hB k]
  have hU3:1+u<1+ε:=by dsimp [u];linarith [min_le_left ε (B k-1),hε]
  obtain ⟨a,ha,hA⟩:=hInit u hu
  obtain ⟨b,hb,hB'⟩:=proper_avoids_uniform H hH (actual_contour_compact E B hB hDis k hU1 hU2)
  refine ⟨min a b,lt_min ha hb,fun s t ht=>?_⟩
  have hStart:‖(E k).symm (H (0,t):ℂ)‖<1+u:=hA t (ht.trans_le (min_le_left _ _))
  let f:I₀→ℝ:=fun s=>‖(E k).symm (H (s,t):ℂ)‖
  have hf:Continuous f:=((E k).symm.continuous.comp
    (continuous_subtype_val.comp (hH.continuous.comp (continuous_id.prodMk continuous_const)))).norm
  have hAvoid:∀s:I₀,f s≠1+u:=fun s he=>hB' s t (Or.inl (ht.trans_le (min_le_right _ _))) he
  have hLt:f s<1+u:=by
    by_contra! hn
    have hInt:IsPreconnected (range f):=isPreconnected_range hf
    have hOrd:OrdConnected (range f):=hInt.ordConnected
    have he:1+u∈range f:=hOrd.out ⟨0,rfl⟩ ⟨s,rfl⟩ ⟨hStart.le,hn⟩
    obtain ⟨r,hr⟩:=he
    exact hAvoid r hr
  exact hLt.trans hU3

include hB hDis in
theorem actual_uniform_high_end
    (H:I₀×J→ext E)(hH:IsProperMap H)(k:ι)
    (hInit:∀ε>0,∃δ>0,∀t:J,1-δ<(t:ℝ)→‖(E k).symm (H (0,t):ℂ)‖<1+ε):
    ∀ε>0,∃δ>0,∀(s:I₀)(t:J),1-δ<(t:ℝ)→‖(E k).symm (H (s,t):ℂ)‖<1+ε:=by
  let R:J≃ₜJ :=
    ⟨⟨revJ,revJ,revJ_revJ,revJ_revJ⟩,revJ_cont,revJ_cont⟩
  let T:I₀×J≃ₜI₀×J:=(Homeomorph.refl _).prodCongr R
  have hHP:IsProperMap (H∘T):=hH.comp T.isProperMap
  have hI:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(E k).symm ((H∘T) (0,t):ℂ)‖<1+ε:=by
    intro ε he
    obtain ⟨δ,hδ,hD⟩:=hInit ε he
    refine ⟨δ,hδ,fun t ht=>?_⟩
    change ‖(E k).symm (H (0,revJ t):ℂ)‖<1+ε
    exact hD _ (by change 1-δ<1-(t:ℝ);linarith)
  intro ε he
  obtain ⟨δ,hδ,hD⟩:=actual_uniform_low_end E B hB hDis (H∘T) hHP k hI ε he
  refine ⟨δ,hδ,fun s t ht=>?_⟩
  have h:=hD s (revJ t) (by change 1-(t:ℝ)<δ;linarith)
  change ‖(E k).symm (H (s,revJ (revJ t)):ℂ)‖<1+ε at h
  simpa using h
end GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
#print axioms GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery.actual_uniform_low_end
#print axioms GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery.actual_uniform_high_end
