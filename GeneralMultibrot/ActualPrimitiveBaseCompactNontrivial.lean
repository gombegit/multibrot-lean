/- Nontriviality of the actual compact center base representative.
The bounded original marked path is not made peripheral by passing
to the whole-plane coherent marked class: a pair-local compact
outer radius and actual proper triviality reflection suffice. The
radius is only a topology certificate, never a width constant. -/
module
public import GeneralMultibrot.ActualPrimitiveBaseCompactFamily
public import GeneralMultibrot.ActualPrimitiveCompactTrivialReflection
public import GeneralMultibrot.PrimitiveCanonicalProperNontrivial
public import GeneralMultibrot.ActualPrimitiveCanonicalPhysicalBuffers
@[expose] public section
noncomputable section
open Set Function Topology Metric Filter
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.PrimitiveCanonicalProperNontrivial
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily
open GeneralMultibrot.ActualPrimitiveLiteralProjectField
open GeneralMultibrot.ActualPrimitiveProjectedCompactClass
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad ext)
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveCompactKahnClass GeneralMultibrot.ActualPrimitiveCompactTrivialReflection
open GeneralMultibrot.ActualPrimitiveCanonicalPhysicalBuffers (actual_compact_outer_radius)
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
open GeneralMultibrot.ActualPrimitiveTrimClassReflection (fullIncl)
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
namespace GeneralMultibrot.ActualPrimitiveBaseCompactNontrivial
set_option maxHeartbeats 4000000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(At:Atlas Q 0 V)
variable (O:ℂ≃ₜℂ)(hO:V=O ''ball 0 1)
variable (a:Arc At.P At.h)(A:MarkedPath (Y:=physicalDomain V (Q.P 0).E) a)
variable (i j:Fin (Q.P 0).n)(he:a.e=some i)(hf:a.f=some j)
include hO he hf in
theorem actual_marked_base_outer_radius:
    ∃R:ℝ,0<R∧R<1∧core G L 0⊆O ''ball 0 R∧∀t:J,‖O.symm (A.path t:ℂ)‖<R:=by
  have hC0:IsCompact (core G L 0):=by rw [(Q.P 0).actual_whole_union];exact isCompact_iUnion (Q.P 0).compact
  have hSub:core G L 0⊆V:=by rw [(Q.P 0).actual_whole_union];exact iUnion_subset At.holes.sub
  have hNon:(core G L 0).Nonempty:=(Q.P 0).nonempty i |>.mono ((Q.P 0).sub i)
  obtain ⟨R₀,hR₀,hR₁,hRad⟩:=actual_compact_outer_radius O (core G L 0) hC0 hNon (hO ▸ hSub)
  let U₀:=O ''ball (0:ℂ) R₀
  have hU:IsOpen U₀:=O.isOpenMap _ isOpen_ball
  have hCore:core G L 0⊆U₀:=fun z hz=>⟨O.symm z,mem_ball_zero_iff.2 (hRad z hz),O.apply_symm_apply z⟩
  have hU0:U₀∈physicalF V (Q.P 0).E a.e:=by rw [he];exact hU.mem_nhdsSet.2 ((Q.P 0).sub i |>.trans hCore)
  have hU1:U₀∈physicalF V (Q.P 0).E a.f:=by rw [hf];exact hU.mem_nhdsSet.2 ((Q.P 0).sub j |>.trans hCore)
  obtain ⟨r₀,hr₀,h0⟩:=(At.H.af a.e).low U₀ hU0
  obtain ⟨r₁,hr₁,h1⟩:=(At.H.af a.f).low U₀ hU1
  obtain ⟨δ,hδ,hδL⟩:=A.start r₀ hr₀
  obtain ⟨ε,hε,hεR⟩:=A.finish r₁ hr₁
  let J₀:Set J:=Subtype.val ⁻¹'Icc (min (δ/2) (1/4)) (1-min (ε/2) (1/4))
  have hδ₀:0<min (δ/2) (1/4:ℝ):=lt_min (half_pos hδ) (by norm_num)
  have hε₀:0<min (ε/2) (1/4:ℝ):=lt_min (half_pos hε) (by norm_num)
  have hJC:IsCompact J₀:=by
    rw [Subtype.isCompact_iff,Subtype.image_preimage_coe,inter_eq_right.2]
    · exact isCompact_Icc
    · exact fun x hx=>⟨hδ₀.trans_le hx.1,hx.2.trans_lt (sub_lt_self _ hε₀)⟩
  let C:=core G L 0∪(Subtype.val∘A.path) ''J₀
  have hC:IsCompact C:=hC0.union (hJC.image (continuous_subtype_val.comp (path_cont At.H A)))
  have hCV:C⊆V:=union_subset hSub (by rintro z ⟨t,ht,rfl⟩;exact (A.path t).property.1)
  obtain ⟨R,hR,hR',hCR⟩:=actual_compact_outer_radius O C hC (hNon.mono subset_union_left) (hO ▸ hCV)
  let s:=max R R₀
  refine ⟨s,hR.trans_le (le_max_left _ _),max_lt hR' hR₁,?_,?_⟩
  · intro z hz;exact ⟨O.symm z,mem_ball_zero_iff.2 ((hCR z (Or.inl hz)).trans_le (le_max_left _ _)),O.apply_symm_apply z⟩
  · intro t
    by_cases hM:t∈J₀
    · exact (hCR (A.path t) (Or.inr ⟨t,hM,rfl⟩)).trans_le (le_max_left _ _)
    have hTail:(t:ℝ)<δ∨1-ε<(t:ℝ):=by
      by_contra! hn
      apply hM
      exact ⟨(min_le_left _ _).trans (by linarith [t.property.1]),by linarith [min_le_left (ε/2) (1/4:ℝ), t.property.2]⟩
    have hMem:(A.path t:ℂ)∈U₀:=by
      rcases hTail with ht|ht
      · rw [←A.projects];exact h0 _ (A.maps t) (hδL t ht)
      · rw [←A.projects,←a.L.c _ (A.maps t)];exact h1 _ (a.L.m (A.maps t)) (hεR t ht)
    obtain ⟨z,hz,he'⟩:=hMem
    rw [←he',O.symm_apply_apply]
    exact (mem_ball_zero_iff.1 hz).trans_le (le_max_right _ _)

variable (E:Fin (P.P 0).n→ℂ≃ₜℂ)(hE:core F K 0=⋃i,disk E i)
variable (γ:C(I₀,ℂ))(hγ:Proper (⋃i,disk E i) γ)
variable (hClass:PHom ((M.H 0).symm∘fullBaseIncl (Q:=Q) V∘A.path) (targetCoreHomeo E hE∘actualGap E γ hγ))
include hO he hf hγ hClass in
theorem actual_base_compact_nontrivial:¬Trivial (⋃i,disk E i) γ:=by
  intro hT
  have h0:=actual_compact_trivial_ptriv E γ hγ hT
  have h1:=ptriv_congr hClass (ptriv_push (targetCoreHomeo E hE) h0)
  have h2:=ptriv_push (M.H 0) h1
  have heq:(M.H 0)∘(M.H 0).symm∘fullBaseIncl (Q:=Q) V∘A.path=fullBaseIncl (Q:=Q) V∘A.path:=by funext t;exact (M.H 0).apply_symm_apply _
  rw[heq] at h2
  obtain ⟨R,hR,hR1,hC,hRad⟩:=actual_marked_base_outer_radius V At O hO a A i j he hf
  have hY:Y O (K:=core G L 0)=physicalDomain V (Q.P 0).E:=by
    rw [Y,←hO];exact congrArg (fun K:Set ℂ=>V\K) (Q.P 0).actual_whole_union
  let e:↥(physicalDomain V (Q.P 0).E)≃ₜY O (K:=core G L 0):=Homeomorph.setCongr hY.symm
  have hT':PTriv (fullIncl O∘e∘A.path):=h2
  have hB:=actual_bounded_ptriv_reflection O R hR hR1 hC (e∘A.path) hRad hT'
  have hBA:=ptriv_push e.symm hB
  have he':e.symm∘e∘A.path=A.path:=by funext t;exact e.symm_apply_apply _
  rw [he'] at hBA
  exact actual_nontrivial At.H At.lowPlan.low At.holes.openDomain A hBA
end GeneralMultibrot.ActualPrimitiveBaseCompactNontrivial
#print axioms GeneralMultibrot.ActualPrimitiveBaseCompactNontrivial.actual_base_compact_nontrivial
